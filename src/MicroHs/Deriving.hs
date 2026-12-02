module MicroHs.Deriving(deriveStrat, expandField, mkGetName, getPrefix, etaReduce, mkTypeableInst, largeRecordFieldLimit) where
import qualified Prelude(); import MHSPrelude
import Control.Monad
import Data.Char
import Data.Function
import Data.List
import Data.Maybe(fromMaybe)
import MicroHs.Builtin
import MicroHs.Error(mhsError)
import MicroHs.Expr
import MicroHs.Fixity(defaultFixity)
import MicroHs.Ident
import qualified MicroHs.IdentMap as M
import MicroHs.List
import MicroHs.Names
import MicroHs.TCMonad
--import Debug.Trace

-- Deriving runs when types level names are resolved, but not value level names.
-- To get access to names that might not be in scope, the module Mhs.Builtin
-- re-exports all names needed here.  This module is automagically imported as B@
-- Generated names should be like
--   type/class names fully qualified
--   method names (on lhs) unqualified
--   constructor names in the derived type unqualified
--   all other names should be qualified with B@

deriveStrat :: StandM -> Bool -> LHS -> [Constr] -> DerStrategy -> (Int, EConstraint) -> T [EDef]
deriveStrat mctx newt lhs cs strat (narg, acls) =  -- narg is the number of arguments that need eta reducing
--  trace ("deriveStrat " ++ show (mctx, newt, lhs, cs, strat, narg, cls)) $
  let c = cs!!0; cls = dropForallContext acls in
  case strat of
    DerNone | newt && useNewt cls -> do
                via <- getViaM narg lhs c
                maybe (deriveNoHdr mctx narg lhs cs cls) (newtypeDer mctx narg lhs c acls) via
            | otherwise           -> deriveNoHdr mctx narg lhs cs  cls
    DerStock                      -> deriveNoHdr mctx narg lhs cs  cls
    DerNewtype | newt             -> newtypeDer  mctx narg lhs  c acls =<< getVia narg lhs c
    DerAnyClass                   -> anyclassDer mctx narg lhs     cls
    DerVia via | not newt && isGenerically via -> deriveNoHdr mctx narg lhs cs  cls
               | otherwise                     -> newtypeDer  mctx narg lhs  c acls via
    _                             -> cannotDerive lhs cls
  where isGenerically v = unIdent (unQualIdent (getAppCon v)) == "Generically"
        useNewt d = unIdent (getAppCon d) `notElem`
          ["Data.Data_Class.Data", "Data.Typeable.Typeable", "GHC.Generics.Generic", "GHC.Generics.Generic1",
           "Language.Haskell.TH.Syntax.Lift", "Text.Read.Internal.Read", "Text.Show.Show"]

type DeriverT = Int -> LHS -> [Constr] -> EConstraint -> T [EDef]
type Deriver = StandM -> DeriverT
-- StandM is
--   Nothing for regular deriving
--   Just (instance-context, qualified-type-name) for standalone
type StandM = Maybe (EConstraint, Ident)

derivers :: [(String, Deriver)]
derivers =
  [("Data.Bounded.Bounded",            derBounded)
  ,("Data.Enum_Class.Enum",            derEnum)
  ,("Data.Data_Class.Data",            derData)
  ,("Data.Eq.Eq",                      derEq)
  ,("Data.Foldable.Foldable",          derFoldable)
  ,("Data.Functor.Functor",            derFunctor)
  ,("Data.Ix.Ix",                      derIx)
  ,("Data.Monoid.Internal.Monoid",     derMonoid)
  ,("Data.Monoid.Internal.Semigroup",  derSemigroup)
  ,("Data.Ord.Ord",                    derOrd)
  ,("Data.Traversable.Traversable",    derTraversable)
  ,("Data.Typeable.Typeable",          derTypeable)
  ,("GHC.Generics.Generic",            derGeneric)
  ,("GHC.Generics.Generic1",           derGeneric1)
  ,("Language.Haskell.TH.Syntax.Lift", derLift)
  ,("Text.Read.Internal.Read",         derRead)
  ,("Text.Show.Show",                  derShow)
  ]

deriveNoHdr :: StandM -> DeriverT
deriveNoHdr mctx narg lhs cs d = do
  --traceM ("deriveNoHdr " ++ show (narg, lhs, d))
  case getDeriver d of
    Just f -> f mctx narg lhs cs d
    _      -> cannotDerive lhs d

getDeriver :: EConstraint -> Maybe Deriver
getDeriver d = lookup (unIdent $ getAppCon d) derivers

{-
derNotYet :: Deriver
derNotYet _ _ _ _ d = do
  notYet d
  return []

notYet :: EConstraint -> T ()
notYet d =
  traceM ("Warning: cannot derive " ++ show d ++ " yet, " ++ showSLoc (getSLoc d))
-}

-- We will never have Template Haskell, but we pretend we can derive Lift for it.
derLift :: Deriver
derLift _ _ _ _ _ = return []

-- Get the name of the module where the type is defined.
-- For regular deriving it's the current module, for standalone it's elsewhere.
getDefModuleName :: StandM -> T IdentModule
getDefModuleName mctx = maybe (gets moduleName) (pure . qualOf . snd) mctx

-- Get a fixity lookup function.
-- The fixity table has qualified names as keys, so qualify first.
getFixLookup :: StandM -> T (Ident -> Fixity)
getFixLookup mctx = do
  mn <- getDefModuleName mctx
  fxt <- gets fixTable
  pure $ \ i -> fromMaybe defaultFixity (M.lookup (qualIdent mn i) fxt)

--------------------------------------------

expandField :: EDef -> T [EDef]
expandField def@(Data    lhs cs ds) | not (doNotDerive ds) = (++ [def]) <$> genHasFields lhs cs
expandField def@(Newtype lhs  c ds) | not (doNotDerive ds) = (++ [def]) <$> genHasFields lhs [c]
expandField def                                            = return [def]

-- Records with more fields than this skip the generated SetField
-- instances; record updates on them go through case desugaring instead
-- (see needDsCase in MicroHs.TypeCheck, which uses the same limit).
largeRecordFieldLimit :: Int
largeRecordFieldLimit = 128

genHasFields :: LHS -> [Constr] -> T [EDef]
genHasFields lhs cs = do
  let -- filter out fields with existential variables, the selector type makes no sense for there.
      fldtys = nubBy ((==) `on` fst) [ (fld, ty)
                                     | Constr evks _ _ _ (Right fs) <- cs
                                     , let evs = map idKindIdent evks  -- existential variables
                                     , (fld, (_, ty)) <- fs
                                     , null (freeTyVars [ty] `intersect` evs) ]
  concat <$> mapM (genHasField lhs cs) fldtys

genHasField :: LHS -> [Constr] -> (Ident, EType) -> T [EDef]
genHasField (tycon, iks) cs (fld, fldty) = do
  mn <- gets moduleName
  let loc = getSLoc tycon
      qtycon = qualIdent mn tycon
      eFld = EVar fld
      ufld = unIdent fld
      undef = mkExn loc ufld "recSelError"
      iHasField = mkIdentSLoc loc nameHasField
      iSetField = mkIdentSLoc loc nameSetField
      igetField = mkIdentSLoc loc namegetField
      isetField = mkIdentSLoc loc namesetField
      hdrGet = eForall iks $ eApp3 (EVar iHasField)
                                   (ELit loc (LStr ufld))
                                   (eApps (EVar qtycon) (map (EVar . idKindIdent) iks))
                                   fldty
      hdrSet = eForall iks $ eApp3 (EVar iSetField)
                                   (ELit loc (LStr ufld))
                                   (eApps (EVar qtycon) (map (EVar . idKindIdent) iks))
                                   fldty
      conEqnGet (Constr _ _ c _ (Left ts))   = eEqn [eApps (EVar c) (map (const eDummy) ts)] undef
      conEqnGet (Constr _ _ c _ (Right fts)) = eEqn [conApp] $ if fld `elem` fs then rhs else undef
        where fs = map fst fts
              -- Bind only the wanted field; dummies elsewhere keep
              -- selector desugaring linear in the number of fields.
              conApp = eApps (EVar c) [ if f == fld then eFld else eDummy | f <- fs ]
              rhs = eFld
      conEqnSet (Constr _ _ c _ (Left ts))   = eEqn [eDummy, eApps (EVar c) (map (const eDummy) ts)] undef
      conEqnSet (Constr _ _ c _ (Right fts)) = eEqn [eDummy, conApp] $ if fld `elem` fs then rhs else undef
        where fs = map fst fts
              -- The updated field is shadowed by eLam below, so bind a
              -- dummy for it in the pattern.
              conApp = eApps (EVar c) [ if f == fld then eDummy else EVar f | f <- fs ]
              rhs = eLam [eFld] (eApps (EVar c) (map EVar fs))
      getName = mkGetName tycon fld

      -- XXX A hack, we can't handle forall yet.
      validType EForall{} = False
      validType _ = True

      -- Large records skip the SetField instance: one instance per field,
      -- each rebuilding the whole constructor, is quadratic in the number
      -- of fields. Record updates on large records are desugared via case
      -- (see needDsCase) instead.
      largeRec = any (> largeRecordFieldLimit) [ length fs | Constr _ _ _ _ (Right fs) <- cs ]

  pure $ [ Sign [getName] $ eForall iks $ lhsToType (qtycon, iks) `tArrow` fldty
         , Fcn getName $ map conEqnGet cs ]
    ++ if not (validType fldty) then [] else
         [ Instance hdrGet [Fcn igetField [eEqn [eDummy] $ EVar getName] ] [] ]
         ++ if largeRec then [] else
              [ Instance hdrSet [Fcn isetField $ map conEqnSet cs] [] ]

-- Given a (qualified) type name and a field name,
-- return the name of the selector function.
mkGetName :: Ident -> Ident -> Ident
mkGetName tycon fld = qualIdent (mkIdent getPrefix) $ qualIdent tycon fld

getPrefix :: String
getPrefix = "get$"

--------------------------------------------

derTypeable :: Deriver
derTypeable mctx 0 (i, _) _ _ = do
  -- The module name we need is the current module for regular deriving,
  -- and the module of the type for standalone deriving.
  -- We use mctx to decide which it is.
  mn <- getDefModuleName mctx
  return [mkTypeableInst mn i]
derTypeable _ _ lhs _ e = cannotDerive lhs e

-- Generate a Typeable instance given a module and type/class name.
mkTypeableInst :: IdentModule -> Ident -> EDef
mkTypeableInst mn i =
  let
    loc = getSLoc i
    itypeRep  = mkIdentSLoc loc "typeRep"
    i_mkTyCon = mkBuiltin loc "_mkTyCon"
    etyp = EVar (mkIdentSLoc loc nameDataTypeableTypeable)
    hdr = EApp etyp (EVar $ qualIdent mn i)
    mdl = ELit loc $ LStr $ unIdent mn
    nam = ELit loc $ LStr $ unIdent i
    eqns = eEqns [] $ eAppI2 i_mkTyCon mdl nam
    inst = Instance hdr [Fcn itypeRep eqns] []
  in inst

--------------------------------------------

getFieldTys :: Either [SType] [ConstrField] -> [EType]
getFieldTys (Left ts) = map snd ts
getFieldTys (Right ts) = map (snd . snd) ts

conFieldTys :: Constr -> [EType]
conFieldTys (Constr evs ctx _ _ as) = map (subst gadtSub) (getFieldTys as)
  where
    evNames = map idKindIdent evs
    -- Equalities from refined (GADT) constructors, either orientation.
    -- Only the built-in (~) counts: a user-defined operator must never
    -- trigger substitution here.
    rawEqs = [ (t1, t2) | EApp (EApp (EVar eq) t1) t2 <- ctx
                        , eq == identTypeEq || eq == mkIdent "~" ]
    -- Equivalence classes over variables: a var-var equality merges
    -- both sides whatever the orientation, so a reversed chain like
    -- (b$ ~ y), (y ~ x) keeps b$ instead of overwriting (y := b$)
    -- with (y := x) and losing the LHS parameter.
    (classes, prefs) = foldl step ([], []) rawEqs
    step (cls, prs) (t1, t2) =
      case (t1, t2) of
        (EVar v1, EVar v2) | not (isConIdent v1) && not (isConIdent v2) -> (mergeClass v1 v2 cls, prs)
        (EVar v, t) | v `elem` evNames -> (cls, prs ++ [(v, t)])
        (t, EVar v) | v `elem` evNames -> (cls, prs ++ [(v, t)])
        _ -> (cls, prs)
    mergeClass v1 v2 cls =
      let hit  = [ cl | cl <- cls, any (`elem` [v1, v2]) cl ]
          rest = [ cl | cl <- cls, not (any (`elem` [v1, v2]) cl) ]
      in  nub (v1 : v2 : concat hit) : rest
    -- Position of each variable's last occurrence.  The representative
    -- of a class is the latest non-existential variable (e.g. Diag's
    -- b$ for the class {a$, b$, x}), so later equalities win just like
    -- before; an all-existential class maps to its latest member.
    occ = [ (v, idx) | (idx, (t1, t2)) <- zip [(0 :: Int) ..] rawEqs
                     , v <- freeTyVars [t1] ++ freeTyVars [t2] ]
    lastPos v = maximum [ idx | (w, idx) <- occ, w == v ]
    maxPos (v : vs) = foldl (\ a b -> if lastPos a > lastPos b then a else b) v vs
    maxPos [] = impossible
    rep cl = case filter (`notElem` evNames) cl of
               []  -> maxPos cl
               nxs -> maxPos nxs
    -- Only existentials are substituted; other class members only
    -- serve as representatives (a variable refined against several
    -- LHS parameters maps to the last one, which is the parameter
    -- Functor/Foldable/Traversable derive over).
    repSub = [ (v, EVar r) | cl <- classes, let r = rep cl
                           , v <- cl, v /= r, v `elem` evNames ]
    -- Directed preferences (existential against a non-variable type)
    -- override class representatives; later equalities win, and the
    -- occurs check keeps the substitution acyclic.
    inserted = foldl insert repSub prefs
    insert s (v, t) =
      let t' = subst s t
      in  if v `elem` freeTyVars [t'] then s
          else (v, t') : filter ((/= v) . fst) s
    -- Chain through intermediate existentials (x -> y, y -> Int).
    gadtSub = iterate close inserted !! length inserted
    close s = [ (v, subst s t) | (v, t) <- s ]

-- If there is no mctx we use the default strategy to derive the instance context.
-- The default strategy basically is to require the class constraint for every
-- constructor argument (except direct recursion) with free type variables.
-- E.g.  data T a = C a | D (a, Int) deriving Eq
-- will get context  (Eq a, Eq (a, Int))
-- Used for regular deriving, not standalone.
mkHdr :: StandM -> LHS -> [Constr] -> EConstraint -> T EConstraint
mkHdr mctx lhs cs cls = mkHdrWithTyVarConstraint mctx lhs cs cls Nothing

mkHdrWithTyVarConstraint :: StandM -> LHS -> [Constr] -> EConstraint -> Maybe EConstraint -> T EConstraint
mkHdrWithTyVarConstraint (Just (ctx, _)) _ _ _ _ = return ctx
mkHdrWithTyVarConstraint _ lhs@(_, iks) cs cls tyVarConstraint = do
  ty <- mkLhsTy 0 lhs
  let ctys :: [EType]  -- All top level types used by the constructors.
      ctys = nubBy eqEType [ tt
                           | c@(Constr evs _ _ _ _) <- cs
                           , tt <- conFieldTys c
                           , not (ty `eqEType` tt)
                           , not $ null $ freeTyVars [tt] \\ map idKindIdent evs
                           ]
      tyVars = map (EVar . idKindIdent) iks  -- type variables in type definition
      iks' = map (`IdKind` EVar dummyIdent) (freeTyVars [cls])  -- free type variables in the derived class
      tyVarConstraints = maybe [] (\c -> map (tApp c) tyVars) tyVarConstraint
--  traceM $ "mkHdrWithTyVarConstraints: " ++ show (cls, iks')
  pure $ eForall (iks' ++ iks) $ addConstraints (map (tApp cls) ctys ++ tyVarConstraints) $ tApp cls ty

-- instance header for Functor, Foldable, Traversable
mkHdr1 :: StandM -> LHS -> [Constr] -> EConstraint -> T EConstraint
mkHdr1 mctx lhs cs = mkHdr1WithFields mctx lhs [(evs, conFieldTys c) | c@(Constr evs _ _ _ _) <- cs]

mkHdr1WithFields :: StandM -> LHS -> [([IdKind], [EType])] -> EConstraint -> T EConstraint
mkHdr1WithFields (Just (ctx, _)) _ _ _ = return ctx
mkHdr1WithFields _ lhs@(_, iks) fields cls = do
  ty' <- mkLhsTy 1 lhs
  let tvar = idKindIdent $ last iks               -- safe, because iks is non-null when calling mkHdr1
      ctys :: [EType]                             -- All top level types used by the constructors.
      ctys = nubBy eqEType [ tt
                           | (evs, ts) <- fields
                           , t <- ts
                           , tt <- mkCtx t
                           , not (tt `eqEType` ty')
                           , not $ null $ freeTyVars [tt] \\ map idKindIdent evs
                           ]
      mkCtx :: EType -> [EType]
      mkCtx (EForall _ qs t) =
        [ c | c <- mkCtx t, all (`notElem` freeTyVars [c]) (map idKindIdent qs) ]
      mkCtx t | Just (_, r) <- getImplies t = mkCtx r
      mkCtx t | unIdent (getAppCon cls) == "Data.Functor.Functor", Just (_, r) <- getArrow t = mkCtx r
      mkCtx t =
        case getExprTuple t of
          Just ts -> concatMap mkCtx ts
          Nothing ->
            case getAppM t of
              Just (con, ts@(_:_)) ->
                let tt = eApps (EVar con) (init ts) in
                case last ts of
                  EVar v | v == tvar -> [tt]
                         | otherwise -> []
                  _ ->
                    case mkCtx (last ts) of
                      [] -> []
                      tts -> tt : tts
              _ -> []
  pure $ eForall (init iks) $ addConstraints (map (tApp cls) ctys) $ tApp cls ty'

-- Used for regular deriving, not standalone.
mkLhsTy :: Int -> LHS -> T EType
mkLhsTy narg (t, iks) = do
  mn <- gets moduleName
  return $ tApps (qualIdent mn t) $ map tVarK $ dropEnd narg iks

mkPat :: Constr -> String -> (EPat, [Expr])
mkPat (Constr _ _ c _ flds) s =
  let n = either length length flds
      vs = mkVars (getSLoc c) n s
  in  (tApps c vs, vs)

mkVars :: SLoc -> Int -> String -> [Expr]
mkVars loc n s = map (EVar . mkIdentSLoc loc . (s ++) . show) [1..n]

cannotDerive :: LHS -> EConstraint -> T [EDef]
cannotDerive (c, _) e = tcError (getSLoc e) $ "Cannot derive " ++ showEType (EApp e (EVar c))

--------------------------------------------

derEq :: Deriver
derEq mctx 0 lhs cs eeq = do
  hdr <- mkHdr mctx lhs cs eeq
  let loc = getSLoc eeq
      mkEqn c =
        let (xp, xs) = mkPat c "x$"
            (yp, ys) = mkPat c "y$"
        in  eEqn [xp, yp] $ if null xs then eTrue else foldr1 eAnd $ zipWith eEq xs ys
      eqns = if null cs then [eEqn [eDummy, eDummy] eTrue] else map mkEqn cs ++ [eEqn [eDummy, eDummy] eFalse]
      iEq = mkIdentSLoc loc "=="
      eEq = eAppI2 (mkBuiltin loc "==")
      eAnd = eAppI2 (mkBuiltin loc "&&")
      eTrue = EVar $ mkBuiltin loc "True"
      eFalse = EVar $ mkBuiltin loc "False"
      inst = Instance hdr [Fcn iEq eqns] []
--  traceM $ showEDefs [inst]
  return [inst]
derEq _ _ lhs _ e = cannotDerive lhs e

--------------------------------------------

derSemigroup :: Deriver
derSemigroup mctx 0 lhs cs@[c@(Constr _ _ con _ _)] esem = do
  hdr <- mkHdr mctx lhs cs esem
  let loc = getSLoc esem
      (xp, xs) = mkPat c "x$"
      (yp, ys) = mkPat c "y$"
      eAppend = eAppI2 (mkBuiltin loc "<>")
      rhs = tApps con (zipWith eAppend xs ys)
      iAppend = mkIdentSLoc loc "<>"
      inst = Instance hdr [Fcn iAppend [eEqn [xp, yp] rhs]] []
  return [inst]
derSemigroup _ _ lhs _ e = cannotDerive lhs e

derMonoid :: Deriver
derMonoid mctx 0 lhs cs@[c@(Constr _ _ con _ _)] emon = do
  hdr <- mkHdr mctx lhs cs emon
  let loc = getSLoc emon
      (_, xs) = mkPat c "x$"
      -- Qualified with B@: an unqualified mempty would break under
      -- NoImplicitPrelude and could capture a user-local mempty.
      eMempty = EVar (mkBuiltin loc "mempty")
      rhs = tApps con (map (const eMempty) xs)
      iMempty = mkIdentSLoc loc "mempty"
      inst = Instance hdr [Fcn iMempty [eEqn [] rhs]] []
  return [inst]
derMonoid _ _ lhs _ e = cannotDerive lhs e

--------------------------------------------

derOrd :: Deriver
derOrd mctx 0 lhs cs eord = do
  hdr <- mkHdr mctx lhs cs eord
  let loc = getSLoc eord
      mkEqn c =
        let (xp, xs) = mkPat c "x$"
            (yp, ys) = mkPat c "y$"
        in  [eEqn [xp, yp] $ if null xs then eEQ else foldr1 eComb $ zipWith eCompare xs ys
            ,eEqn [xp, eDummy] eLT
            ,eEqn [eDummy, yp] eGT]
      iToInt = mkIdentSLoc loc "toInt$"
      x = EVar (mkIdentSLoc loc "x$")
      y = EVar (mkIdentSLoc loc "y$")
      (eqns, extra)
        | null cs = ([eEqn [eDummy, eDummy] eEQ], [])
        | all isNullary cs =
            ([eEqn [x, y] $ eApp2 intCompare (eAppI iToInt x) (eAppI iToInt y)],
             [Fcn iToInt (fromEnumEqns loc cs)])
        | otherwise = (concatMap mkEqn cs, [])
      -- PrimIntCompare is also used when deriving Ord in Data.Ord itself,
      -- before the Ord Int dictionary is in scope.
      intCompare = ELit loc (LPrim (POther "icmp"))
      iCompare = mkIdentSLoc loc "compare"
      eCompare = eAppI2 (mkBuiltin loc "compare")
      eComb = eAppI2 (mkBuiltin loc "<>")
      eEQ = EVar $ mkBuiltin loc "EQ"
      eLT = EVar $ mkBuiltin loc "LT"
      eGT = EVar $ mkBuiltin loc "GT"
      inst = Instance hdr [Fcn iCompare eqns] extra
--  traceM $ showEDefs [inst]
  return [inst]
derOrd _ _ lhs _ e = cannotDerive lhs e

--------------------------------------------

derBounded :: Deriver
derBounded mctx 0 lhs cs@(c0:_) ebnd = do
  hdr <- mkHdr mctx lhs cs ebnd
  let loc = getSLoc ebnd
      mkEqn bnd (Constr _ _ c _ flds) =
        let n = either length length flds
        in  eEqn [] $ tApps c (replicate n bnd)

      iMinBound = mkIdentSLoc loc "minBound"
      iMaxBound = mkIdentSLoc loc "maxBound"
      eMinBound = EVar (mkBuiltin loc "minBound")
      eMaxBound = EVar (mkBuiltin loc "maxBound")
      minEqn = mkEqn eMinBound c0
      maxEqn = mkEqn eMaxBound (last cs)
      inst = Instance hdr [Fcn iMinBound [minEqn], Fcn iMaxBound [maxEqn]] []
  -- traceM $ showEDefs [inst]
  return [inst]
derBounded _ _ lhs _ e = cannotDerive lhs e

--------------------------------------------

derEnum :: Deriver
derEnum mctx 0 lhs cs@(c0:_) enm | all isNullary cs = do
  hdr <- mkHdr mctx lhs cs enm
  let loc = getSLoc enm

      eFirstCon = case c0 of Constr _ _ c _ _ -> tCon c
      eLastCon = case last cs of Constr _ _ c _ _ -> tCon c

      iFromEnum = mkIdentSLoc loc "fromEnum"
      eFromEnum = eAppI (mkBuiltin loc "fromEnum")
      iToEnum = mkIdentSLoc loc "toEnum"
      iEnumFrom = mkIdentSLoc loc "enumFrom"
      iEnumFromThen = mkIdentSLoc loc "enumFromThen"
      eEnumFromTo = eAppI2 (mkBuiltin loc "enumFromTo")
      eEnumFromThenTo = eAppI3 (mkBuiltin loc "enumFromThenTo")
      enumFromEqn =
        -- enumFrom x = enumFromTo x (last cs)
        let x = EVar (mkIdentSLoc loc "x")
        in eEqn [x] (eEnumFromTo x eLastCon)
      enumFromThenEqn =
        -- enumFromThen x1 x2 = if fromEnum x2 >= fromEnum x1 then enumFromThenTo x1 x2 (last cs) else enumFromThenTo x1 x2 (head cs)
        let
          x1 = EVar (mkIdentSLoc loc "x1")
          x2 = EVar (mkIdentSLoc loc "x2")
        in eEqn [x1, x2] (EIf (eAppI2 (mkBuiltin loc ">=") (eFromEnum x2) (eFromEnum x1)) (eEnumFromThenTo x1 x2 eLastCon) (eEnumFromThenTo x1 x2 eFirstCon))
      inst = Instance hdr [Fcn iFromEnum (fromEnumEqns loc cs), Fcn iToEnum (toEnumEqns loc cs), Fcn iEnumFrom [enumFromEqn], Fcn iEnumFromThen [enumFromThenEqn]] []
  return [inst]
derEnum _ _ lhs _ e = cannotDerive lhs e

isNullary :: Constr -> Bool
isNullary (Constr _ _ _ _ flds) = either null null flds

fromEnumEqns :: SLoc -> [Constr] -> [Eqn]
fromEnumEqns loc cs = zipWith mkFrom cs [0..]
  where
    mkFrom (Constr _ _ c _ _) i = eEqn [EVar c] $ ELit loc (LInt i)

toEnumEqns :: SLoc -> [Constr] -> [Eqn]
toEnumEqns loc cs = zipWith mkTo cs [0..] ++ [eEqn [eDummy] $ eAppI (mkBuiltin loc "error") (ELit loc (LStr "toEnum: out of range"))]
  where
    mkTo (Constr _ _ c _ _) i = eEqn [ELit loc (LInt i)] $ EVar c

--------------------------------------------

derIx :: Deriver
derIx mctx 0 lhs cs@(c0:cs') eix = do
  hdr <- mkHdr mctx lhs cs eix
  let loc = getSLoc eix
      iRange       = mkIdentSLoc loc "range"
      iUnsafeIndex = mkIdentSLoc loc "unsafeIndex"
      iInRange     = mkIdentSLoc loc "inRange"
  if all isNullary cs then do
    let iToInt = mkIdentSLoc loc "toInt"
        iFromInt = mkIdentSLoc loc "fromInt"
        eToInt = eAppI iToInt
        eFromInt = eAppI iFromInt
        eEnumFromTo = eAppI2 (mkBuiltin loc "enumFromTo")
        eSub = eAppI2 (mkBuiltin loc "-")
        eAnd = eAppI2 (mkBuiltin loc "&&")
        eLE = eAppI2 (mkBuiltin loc "<=")
        x = EVar (mkIdentSLoc loc "x")
        y = EVar (mkIdentSLoc loc "y")
        z = EVar (mkIdentSLoc loc "z")
        w = EVar (mkIdentSLoc loc "w")
        rangeEqn = eEqn [ETuple [x, y]] $ EListish (LCompr (eFromInt z) [SBind z (eEnumFromTo (eToInt x) (eToInt y))])
        unsafeIndexEqn = eEqn [ETuple [x, eDummy], y] $ eSub (eToInt y) (eToInt x)
        inRangeEqn = eEqn [ETuple [x, y], z] $ ECase (eToInt z) [(w, oneAlt $ eAnd (eLE (eToInt x) w) (eLE w (eToInt y)))]
        inst = Instance hdr [Fcn iRange [rangeEqn], Fcn iUnsafeIndex [unsafeIndexEqn], Fcn iInRange [inRangeEqn]] [Fcn iToInt (fromEnumEqns loc cs), Fcn iFromInt (toEnumEqns loc cs)]
    return [inst]
  else if null cs' then do
    let Constr _ _ iC0 _ _ = c0
        eAnd = eAppI2 (mkBuiltin loc "&&")
        eAdd = eAppI2 (mkBuiltin loc "+")
        eMul = eAppI2 (mkBuiltin loc "*")
        eRange           = eAppI  (mkBuiltin loc "range")
        eUnsafeIndex     = eAppI2 (mkBuiltin loc "unsafeIndex")
        eInRange         = eAppI2 (mkBuiltin loc "inRange")
        eUnsafeRangeSize = eAppI  (mkBuiltin loc "unsafeRangeSize")
        (xp, xs) = mkPat c0 "x$"
        (yp, ys) = mkPat c0 "y$"
        (zp, zs) = mkPat c0 "z$"
        rangeEqn = eEqn [ETuple [xp, yp]] $ EListish (LCompr (tApps iC0 zs) (zipWith3 (\x y z -> SBind z (eRange (ETuple [x, y]))) xs ys zs))
        unsafeIndexEqn =
          let mkUnsafeIndex x y z = eUnsafeIndex (ETuple [x, y]) z
              mkUnsafeRangeSize x y = eUnsafeRangeSize (ETuple [x, y])
          in eEqn [ETuple [xp, yp], zp] $ foldl (\ acc (x, y, z) -> eAdd (mkUnsafeIndex x y z) (eMul (mkUnsafeRangeSize x y) acc)) (mkUnsafeIndex (head xs) (head ys) (head zs)) $ zip3 (tail xs) (tail ys) (tail zs)
        inRangeEqn = eEqn [ETuple [xp, yp], zp] $ foldr1 eAnd $ zipWith3 (\x y z -> eInRange (ETuple [x, y]) z) xs ys zs
        inst = Instance hdr [Fcn iRange [rangeEqn], Fcn iUnsafeIndex [unsafeIndexEqn], Fcn iInRange [inRangeEqn]] []
    return [inst]
  else
    cannotDerive lhs eix
derIx _ _ lhs _ e = cannotDerive lhs e

--------------------------------------------

derShow :: Deriver
derShow mctx 0 lhs cs eshow = do
  hdr <- mkHdr mctx lhs cs eshow
  fixLookup <- getFixLookup mctx  -- fixity lookup function.  Not used yet.
  let loc = getSLoc eshow
      mkEqn c@(Constr _ _ name isInfix fields) =
        let (xp, xs) = mkPat c "x$"
        in  eEqn [varp, xp] $ showRHS name isInfix xs fields

      var = EVar . mkBuiltin loc
      varp = EVar $ mkIdentSLoc loc "p"
      lit = ELit loc

      iShowsPrec = mkIdentSLoc loc "showsPrec"
      eShowsPrec n = eApp2 (var "showsPrec") (lit (LInt n))
      eShowString s = EApp (var "showString") (lit (LStr s))
      eParen n = eApp2 (var "showParen") (eApp2 (var ">") varp (lit (LInt n)))
      eShowL s = foldr1 ejoin . intersperse (eShowString s)
      ejoin = eApp2 (var ".")

      showRHS nm _ [] _ = eShowString (unIdentPar nm)
      showRHS nm inf xs (Left   _) = showRHSN nm inf xs
      showRHS nm _ xs (Right fs) = showRHSR nm $ zip (map fst fs) xs

      showRHSN nm inf xs =
        if inf then
          let p = snd $ fixLookup nm
          in eParen p $ eShowL " " [eShowsPrec (p + 1) (xs !! 0), eShowString (unIdentTick nm), eShowsPrec (p + 1) (xs !! 1)]
        else
          eParen 10 $ eShowL " " $ eShowString (unIdentPar nm) : map (eShowsPrec 11) xs

      showRHSR nm fxs =
        eShowString (unIdentPar nm ++ " {") `ejoin`
        eShowL ", " (map fld fxs) `ejoin`
        eShowString "}"
          where fld (f, x) = eShowString (unIdentPar f ++ " = ") `ejoin` eShowsPrec 0 x

      eqns = map mkEqn cs
      inst = Instance hdr [Fcn iShowsPrec eqns] []
--  traceM $ showEDefs [inst]
  return [inst]
derShow _ _ lhs _ e = cannotDerive lhs e

unIdentPar :: Ident -> String
unIdentPar i =
  let s = unIdent i
  in  if isAlpha (head s) then s else "(" ++ s ++ ")"

unIdentTick :: Ident -> String
unIdentTick i =
  let s = unIdent i
  in  if isAlpha (head s) then "`" ++ s ++ "`" else s

--------------------------------------------

derRead :: Deriver
derRead mctx 0 lhs cs eread = do
  hdr <- mkHdr mctx lhs cs eread
  fixLookup <- getFixLookup mctx -- fixity lookup function
  let
    loc = getSLoc eread
    iReadPrec = mkIdentSLoc loc "readPrec"
    eReadPrec = EVar (mkBuiltin loc "readPrec")
    iReadList = mkIdentSLoc loc "readList"
    iReadListPrec = mkIdentSLoc loc "readListPrec"
    eReadListDefault = EVar (mkBuiltin loc "readListDefault")
    eReadListPrecDefault = EVar (mkBuiltin loc "readListPrecDefault")
    eParens = eAppI (mkBuiltin loc "parens")
    eChoice = eAppI2 (mkBuiltin loc "+++")
    ePrec n = eAppI2 (mkBuiltin loc "prec") (ELit loc (LInt n))
    iExpectP = mkBuiltin loc "expectP"
    eExpectIdent s = eAppI iExpectP (eAppI (mkBuiltin loc "Ident") (ELit loc (LStr s)))
    eExpectPunc s = eAppI iExpectP (eAppI (mkBuiltin loc "Punc") (ELit loc (LStr s)))
    eExpectSymbol s = eAppI iExpectP (eAppI (mkBuiltin loc "Symbol") (ELit loc (LStr s)))
    eReadField = eAppI (mkBuiltin loc "step") eReadPrec
    eReadNamedField name = eAppI2 (mkBuiltin loc "readField") (ELit loc (LStr name)) (eAppI (mkBuiltin loc "reset") eReadPrec)
    eReturn = eAppI (mkBuiltin loc "return")
    ePfail = EVar (mkBuiltin loc "pfail")
    readConstr c@(Constr _ _ ident isInfix fields) =
      let (xe, xs) = mkPat c "x$"
          name = unIdent ident
          readName = map SThen $ if isAlpha (head name) then [eExpectIdent name] else [eExpectPunc "(", eExpectSymbol name, eExpectPunc ")"]
          readNameInfix = map SThen $ if isAlpha (head name) then [eExpectPunc "`", eExpectIdent name, eExpectPunc "`"] else [eExpectSymbol name]
      in case fields of
        Left _ ->
          if isInfix then
            ePrec (snd $ fixLookup ident) $ EDo Nothing $ [SBind (xs !! 0) eReadField] ++ readNameInfix ++ [SBind (xs !! 1) eReadField, SThen (eReturn xe)]
          else if null xs then
            EDo Nothing $ readName ++ [SThen $ eReturn xe]
          else
            ePrec 10 $ EDo Nothing $ readName ++ map (\x -> SBind x eReadField) xs ++ [SThen $ eReturn xe]
        Right fs -> ePrec 11 $ EDo Nothing $ readName ++ [SThen $ eExpectPunc "{"] ++ intersperse (SThen $ eExpectPunc ",") (zipWith (\(f, _) x -> SBind x (eReadNamedField (unIdentPar f))) fs xs) ++ [SThen $ eExpectPunc "}", SThen $ eReturn xe]
    readPrecEqn = eEqn [] $ if null cs then ePfail else eParens $ foldr1 eChoice (map readConstr cs)
    readListEqn = eEqn [] eReadListDefault
    readListPrecEqn = eEqn [] eReadListPrecDefault
    inst = Instance hdr [Fcn iReadPrec [readPrecEqn], Fcn iReadList [readListEqn], Fcn iReadListPrec [readListPrecEqn]] []
  return [inst]
derRead _ _ lhs _ e = cannotDerive lhs e

--------------------------------------------

-- Deriving for the Data class.
--  data T a = A
derData :: Deriver
derData mctx _ lhs@(utyname, _) cs edata = do
  let
    loc = getSLoc edata
    mkB = mkBuiltin loc
    mkI = mkIdentSLoc loc
    lit = ELit loc
    str = lit . LStr . unIdentPar
    eList = EListish . LList
    etyp = EVar (mkI nameDataTypeableTypeable)
  hdr <- mkHdrWithTyVarConstraint mctx lhs cs edata (Just etyp)
  mn <- getDefModuleName mctx
  let
    tyname = qualIdent mn utyname
    iMkDataType = mkB "mkDataType"
    iMkConstrTag = mkB "mkConstrTag"
    iConstrIndex = mkB "constrIndex"
    iPrefix = mkB "Prefix"
    iInfix = mkB "Infix"
    eK = EVar $ mkI "k$"
    eZ = EVar $ mkI "z$"
    eC = EVar $ mkI "c$"
    enum = not (null cs) && all plainNullary cs
      where plainNullary c@(Constr evs ctx _ _ _) = null evs && null ctx && isNullary c
    eX = EVar (mkIdentSLoc loc "x$")
    iToInt = mkI "toInt$"
    iValues = mkI "values$"
    enumDefs =
      [ Fcn iToInt (fromEnumEqns loc cs)
      , Fcn iValues [eEqn [] $ eList [EVar name | Constr _ _ name _ _ <- cs]]
      ]
    at = eAppI2 (mkB "!!")
    gfoldlDef = Fcn (mkI "gfoldl") $ map con cs
      where con c@(Constr _ _ name _ _) = eEqn [eK, eZ, p] $ foldl (eApp2 eK) (EApp eZ (EVar name)) xs
                                          where (p, xs) = mkPat c "x$"
    gunfoldDef = Fcn (mkI "gunfold") [eEqn [eK, eZ, eC] rhs]
      where
        index = eAppI iConstrIndex eC
        rhs | enum = EApp eZ $ at (EVar iValues) $ eAppI2 (mkB "-") index (lit $ LInt 1)
            | otherwise = ECase index $ zipWith con [1..] cs
        con k (Constr _ _ name _ eflds) = (lit $ LInt k, oneAlt $ foldr EApp (EApp eZ (EVar name)) (replicate n eK))
                                          where n = either length length eflds
    toConstrDef = Fcn (mkI "toConstr") $
      if enum then [eEqn [eX] (at (EVar iConstrs) (eAppI iToInt eX))]
              else zipWith con cs eConDefs
      where con c e = eEqn [fst $ mkPat c "x$"] e
    dataTypeOfDef = Fcn (mkI "dataTypeOf") [eEqn [eDummy] $ EVar iTyDef]
    hdrCtxs :: EType -> [EConstraint]
    hdrCtxs (EForall _ _ t) = hdrCtxs t
    hdrCtxs (EParen t)      = hdrCtxs t
    hdrCtxs t | Just (c, t') <- getImplies t = flatCtx c ++ hdrCtxs t'
              | otherwise = []
    flatCtx (ETuple cs') = concatMap flatCtx cs'
    flatCtx (EParen c')  = flatCtx c'
    flatCtx c'           = [c']
    -- The instance head's actual arguments, not the data declaration's
    -- variables: with standalone deriving the two can differ, and testing
    -- vks instead would silently drop (or wrongly keep) dataCast1/2.
    headArgs =
      case getAppM (dropForallContext hdr) of
        Just (_, ts@(_:_)) ->
          case getAppM (last ts) of
            Just (_, args) -> args
            Nothing        -> []
        _ -> []
    ctxs = hdrCtxs hdr
    hasDataArg t = any (eqEType (tApp edata t)) ctxs
    dataCastDef | all hasDataArg headArgs =
                    case length headArgs of
                      1 -> mk "1"
                      2 -> mk "2"
                      _ -> []
                | otherwise = []
                    where mk s = [Fcn (mkI $ "dataCast" ++ s) [eEqn [] $ EVar $ mkB $ "gcast" ++ s]]
    iTyDef = mkI "ty$"
    iConstrs = mkI "constrs$"
    tyDef = Fcn iTyDef [eEqn [] $ eAppI2 iMkDataType (str tyname) (EVar iConstrs)]
    constrsDef = Fcn iConstrs [eEqn [] $ eList entries]
      where entries | enum = zipWith constrInfo [1..] cs
                    | otherwise = eConDefs
    iConDefs = [ mkI $ "con$" ++ show i | i <- [1 .. length cs] ]
    eConDefs = map EVar iConDefs
    constrInfo k (Constr _ _ name infx eflds) =
      eApps (EVar iMkConstrTag) [ EVar iTyDef,
                                  str name,
                                  lit $ LInt k,
                                  eList $ map str flds,
                                  EVar $ if infx then iInfix else iPrefix
                                ]
        where flds = case eflds of Left _ -> []; Right xs -> map fst xs

    mdefs = (if null cs then [] else [gfoldlDef, gunfoldDef, toConstrDef]) ++
            dataCastDef ++ [dataTypeOfDef]
    edefs = tyDef : constrsDef :
      if enum then enumDefs
              else zipWith3 (\ k i c -> Fcn i [eEqn [] $ constrInfo k c]) [1..] iConDefs cs
    inst = Instance hdr mdefs edefs
--  traceM (show inst)
  return [inst]

--------------------------------------------

derFunctor :: Deriver
derFunctor mctx 1 lhs@(_, tyvs@(_:_)) cs efunctor = do
  syns <- gets synTable
  let fields = [ (evs, map (expandSyn' syns) (conFieldTys c)) | c@(Constr evs _ _ _ _) <- cs ]
  hdr <- mkHdr1WithFields mctx lhs fields efunctor
  eqns <- zipWithM mkEqn cs (map snd fields)
  return [Instance hdr [Fcn (mkIdentSLoc loc "fmap") eqns] []]
  where
    loc = getSLoc efunctor
    var = idKindIdent (last tyvs)
    eF = EVar (mkIdentSLoc loc "f$")

    mkEqn c@(Constr _ _ con _ _) ts = do
      let (xp, xs) = mkPat c "x$"
      fs <- zipWithM mapField ts xs
      return (eEqn [eF, xp] (tApps con fs))

    varies t = var `elem` freeTyVars [t]

    mapField t x | not (varies t) = return x
    mapField (EForall _ _ t) x = mapField t x
    mapField t x | Just (_, r) <- getImplies t = mapField r x
    mapField t x | Just (a, r) <- getArrow t, not (varies a) = do
      v <- EVar <$> newIdent loc "arg"
      eLam [v] <$> mapField r (EApp x v)
    mapField t x | Just ts <- getExprTuple t = do
      vs <- mapM (\_ -> EVar <$> newIdent loc "arg") ts
      ys <- zipWithM mapField ts vs
      return (ECase x [(ETuple vs, oneAlt (ETuple ys))])
    mapField t x =
      case getAppM t of
        Just (v, []) | v == var -> return (EApp eF x)
        Just (con, ts@(_:_)) | not (varies (tApps con (init ts))) -> do
          v <- EVar <$> newIdent loc "arg"
          f <- eLam [v] <$> mapField (last ts) v
          return (eAppI2 (mkBuiltin loc "fmap") f x)
        _ -> tcError loc ("Cannot derive Functor through field type " ++ showEType t)
derFunctor _ _ lhs _ e = cannotDerive lhs e

--------------------------------------------

derFoldable :: Deriver
derFoldable mctx 1 lhs@(_, tyvs@(_:_)) cs efoldable = do
  hdr <- mkHdr1 mctx lhs cs efoldable
  let loc = getSLoc efoldable
      var = idKindIdent (last tyvs)
      eqns = map mkEqn cs
      mkEqn c =
        let (xp, xs) = mkPat c "x$"
            ts = conFieldTys c
            rhs = foldr EApp eZ (zipWith EApp (map (mkFold eF) ts) xs)
        in  eEqn [EVar iF, EVar iZ, xp] rhs

      mkFold :: Expr -> EType -> Expr   -- result has type a->b->b
      mkFold _ t | var `notElem` freeTyVars [t] = eFlipConst
      mkFold f t =
        case getExprTuple t of
          Just ts ->
            let fs = map (mkFold eF) ts
                ft = mkBuiltin loc ("foldTuple" ++ show (length ts))
            in  eApps (EVar ft) fs
          Nothing ->
            case getAppM t of
              Just (con, []) | con == var -> f
              Just (_, ts@(_:_)) -> eFfoldr (mkFold f (last ts))
              _ -> eFlipConst

      iF = mkIdentSLoc loc "f"
      eF = EVar iF
      iZ = mkIdentSLoc loc "z"
      eZ = EVar iZ
      iFoldr = mkIdentSLoc loc "foldr"
      eFfoldr = eAppI (mkBuiltin loc "ffoldr")
      eFlipConst = EVar (mkBuiltin loc "flipConst")
      inst = Instance hdr [Fcn iFoldr eqns] []
  --traceM $ showEDefs [inst]
  return [inst]
derFoldable _ _ lhs _ e = cannotDerive lhs e


--------------------------------------------

derTraversable :: Deriver
derTraversable mctx 1 lhs@(_, tyvs@(_:_)) cs eTraversable = do
  hdr <- mkHdr1 mctx lhs cs eTraversable
  let loc = getSLoc eTraversable
      var = idKindIdent (last tyvs)
      eqns = map mkEqn cs
      mkEqn c@(Constr _ _ con _ _) =
        let (xp, xs) = mkPat c "x$"
            ts = conFieldTys c
            rhs = foldl eAp (EApp ePure (EVar con)) $ zipWith EApp (map (mkTrav eF) ts) xs
        in  eEqn [EVar iF, xp] rhs

      mkTrav :: Expr -> EType -> Expr    -- result has type a->f b
      mkTrav _ t | var `notElem` freeTyVars [t] = ePure
      mkTrav f t =
        case getExprTuple t of
          Just ts ->
            let fs = map (mkTrav eF) ts
                ft = mkBuiltin loc ("travTuple" ++ show (length ts))
            in  eApps (EVar ft) fs
          Nothing ->
            case getAppM t of
              Just (con, []) | con == var -> f
              Just (_, ts@(_:_)) -> eTrav (mkTrav f (last ts))
              _ -> ePure

      iF = mkIdentSLoc loc "f"
      eF = EVar iF
      ePure = EVar (mkBuiltin loc "pure")
      eAp = eAppI2 (mkBuiltin loc "<*>")
      iTrav = mkIdentSLoc loc "traverse"
      eTrav = eAppI (mkBuiltin loc "traverse")
      inst = Instance hdr [Fcn iTrav eqns] []
  --traceM $ showEDefs [inst]
  return [inst]
derTraversable _ _ lhs _ e = cannotDerive lhs e

--------------------------------------------

-- If we have C :: Type -> Constraint and
--  newtype N = MkN T deriving C via V
-- we will derive
--  instance C N where
--    ... coerce @N @V ...   -- covariant use of N, flip for contravariant
-- assuming we already have
--  instance C V
-- this will be type correct.
-- In case there is no 'via V' we use V=T.
--
-- For a constructor class, CC :: (Type->Type) -> Constraint
--  newtype CN a - MkCN (CT a) deriving CC via CV
-- we will derive
--  instance CC CN where
--    ... coerce @CN @CV ...   -- covariant use of CN, flip for contravariant
-- assuming we already have
--  instance CC CV
-- this will be type correct.
-- In case there is no 'via V' we use CV=CT.
-- Note the use of CT, not (CT a).  So the type wrapped by MkCN needs to be eta reduced.

getViaM :: Int -> LHS -> Constr -> T (Maybe EType)
getViaM narg (_, iks) con = do
  syns <- gets synTable
  -- Eta-reducing a synonym before expansion can lose the information
  -- that its last parameter is phantom or occurs under another functor.
  let oldty = expandSyn' syns (conFieldTys con !! 0)
  return $ case etaReduce (takeEnd narg iks) oldty of
    ([], rt) -> Just rt
    _ -> Nothing

getVia :: Int -> LHS -> Constr -> T EType
getVia narg lhs con =
  getViaM narg lhs con >>= maybe (tcError (getSLoc lhs) "Bad newtype deriving") return

newtypeDer :: StandM -> Int -> LHS -> Constr -> EConstraint -> EType -> T [EDef]
newtypeDer mctx narg lhs@(_tycon, iks) _con acls viaty = do
  let loc = getSLoc cls
      (clsIks, cls) = unForall acls
--  traceM ("newtypeDer: " ++ show (hdr, viaty))
  let qiCls = getAppCon cls
      clsQual = qualOf qiCls
  ct <- gets classTable
  (ClassInfo _ supers clsCon mits _) <-
    case M.lookup qiCls ct of
      Nothing -> tcError loc $ "not a class " ++ showIdent qiCls
      Just x -> return x
  hdr <-
    case mctx of
      Just (h, _) -> pure h
      Nothing -> do
        newtyr <- mkLhsTy narg lhs                    -- the newtype, eta reduced
        let
          cdef = tApp cls newtyr       -- the instance we are trying to make
          ctxOld = tApp cls viaty
          ctx = filter (not . null . freeTyVars . (:[])) [ctxOld]
          iks' = dropEnd narg iks
          -- clsCon is the class constructor type
          --   forall ... t1 -> t2 -> C v1 ... vn
          -- extract v1...vn from this
          supVs = map unEVar $ snd $ getApp $ snd $ getArrows $ dropForallContext clsCon
            where unEVar (EVar i) = i; unEVar _ = impossible
          curTs = snd $ getApp cdef   -- extract the actual types in the instance
          xctx = filter hasTyVars $ map (subst s) supers     -- add the superclasses as extra context (if they have tyvars)
            where s = zip supVs curTs                        -- substitution to get the supers to use the right types
                  hasTyVars t = not $ null $ freeTyVars [t]
--        traceM $ "newtypeDer newtyr=" ++ show newtyr ++ ", acls=" ++ show acls ++ ", clsIks=" ++ show clsIks ++
--                 ", supers=" ++ show supers ++ ", xiks=" ++ show xiks ++ ", (iks, iks')=" ++ show (iks, iks') ++
--                 ", clsCon=" ++ show clsCon ++ ", xctx=" ++ show xctx
--        traceM $ "newtypeDer " ++ show (xctx, ctx)
        pure $ eForall (clsIks ++ iks') $ addConstraints (xctx ++ ctx) cdef
  -- hdr looks like forall vs . ctx => C t1 ... tn
  let (_, newtys) = getApp $ dropForallContext hdr
      mkMethod (mi, amty) = do
        let (tvs, mty) =
              case amty of
                EForall _ xs (EApp (EApp _implies _Ca) t) -> (map idKindIdent xs, t)
                _ -> impossiblePP amty
            qvar t = EQVar t kType
            nty = subst (zip tvs newtys) mty
            -- Any leading quantifier in nty (used in the method signature)
            -- also scopes over vty (used in the method body).
            -- The substitution above might have changed the bound variables.
            -- Redo the alpha conversion for vty before substituting in the viaty.
            vty  = subst (zip tvs (init newtys ++ [viaty])) $ dropForallContext $
                   case (mty, nty) of
                     (EForall _ iks' t, EForall _ iks'' _) -> subst alpha t
                       where alpha = zipWith (\ (IdKind i' _) (IdKind i'' _) -> (i', EVar i'')) iks' iks''
                     _ -> mty
            msign = Sign [mi] (qvar nty)
            qmi = EQVar (EVar $ qualIdent clsQual mi) amty   -- Use a qualified name for the method
            body = Fcn mi [eEqn [] $ eAppI2 (mkBuiltin loc "coerce") (ETypeArg $ qvar vty) qmi]
--        traceM $ "mkMethod: mi=" ++ show mi ++ "\n  mty=" ++ show mty ++ "\n  tvs=" ++ show tvs ++ "\n  newtys=" ++ show newtys ++ "\n  viaty=" ++ show viaty ++ "\n  nty=" ++ show nty ++ "\n  vty=" ++ show vty
        unless (length tvs == length newtys) $
          mhsError "mkMethod: arity"
        return [msign, body]
--  traceM $ "newtypeDer " ++ show (hdr) -- , newtys, xiks, supers, hdr)
  body <- concat <$> mapM mkMethod mits

--  traceM $ "newtypeDer: " ++ show (Instance hdr body [])
  return [Instance hdr body []]

-- Eta reduce as many of the variables as possible.
-- E.g. etaReduce [a,b] (T a b) = ([], T)
--      etaReduce [a,b] (T Int b) = ([a], T Int)
etaReduce :: [IdKind] -> EType -> ([IdKind], EType)
etaReduce ais = eta (reverse ais)
  where eta (IdKind i _ : is) (EApp t (EVar i')) | i == i' && i `notElem` freeTyVars [t] = eta is t
        eta is t = (reverse is, t)

anyclassDer :: StandM -> Int -> LHS -> EConstraint -> T [EDef]
anyclassDer mctx _ lhs cls = do
  hdr <- mkHdr mctx lhs [] cls
  return [Instance hdr [] []]

--------------------------------------------

-- Split at the midpoint for both the representation type and the
-- corresponding term. This gives sums and products logarithmic depth.
balanced :: b -> (a -> b) -> (b -> b -> b) -> [a] -> b
balanced empty leaf branch = go
  where
    go [] = empty
    go [a] = leaf a
    go as = let (ls, rs) = splitAt (length as `div` 2) as
            in branch (go ls) (go rs)

derGeneric :: Deriver
derGeneric mctx 0 lhs@(name, vars) cs egeneric = do
  hdr <- mkHdr mctx lhs [] egeneric
  mn <- getDefModuleName mctx
  here <- gets moduleName
  pkg <- gets modulePackage
  dtable <- gets dataTable
  fixity <- getFixLookup mctx
  let loc = getSLoc egeneric
      ty = last (snd (getApp (dropForallContext hdr)))
      args = snd (getApp ty)
      fieldSub = zip (map idKindIdent vars) args
      qname = qualIdent mn name
      isNewtype = case M.lookup qname dtable of
                    Just Newtype{} -> True
                    _              -> False
      genericName = if here == genericsMdl then genericsMdl else genericsAlias
      gen s = qualIdent genericName (mkIdentSLoc loc s)
      app s = tApps (gen s)
      atom s = app s []
      prom s = atom ("'" ++ s)
      lit = ELit loc . LStr
      builtin s = mkBuiltin loc s
      bool b = EVar $ builtin (if b then "'True" else "'False")
      -- Standalone base instances may also be compiled from source when
      -- no package build is active.
      declaredPackage = if here == genericsMdl && pkg == "main" then "base" else pkg
      datatypeMeta = app "'MetaData" [lit (unIdent name), lit (unIdent mn), lit declaredPackage, bool isNewtype]
      constructorMeta (Constr _ _ c infx fs) =
        app "'MetaCons" [lit (unIdent c), constructorFixity c infx, bool (isRecord fs)]
      constructorFixity c True =
        let (assoc, precedence) = fixity c
            associativity = case assoc of
                              AssocLeft  -> "LeftAssociative"
                              AssocRight -> "RightAssociative"
                              AssocNone  -> "NotAssociative"
        in app "'InfixI" [prom associativity, ELit loc (LInteger (toInteger precedence))]
      constructorFixity _ False = prom "PrefixI"
      isRecord (Right _) = True
      isRecord (Left _)  = False
      fieldInfo (Left fs) = [ (EVar (builtin "'Nothing"), strict) | (strict, _) <- fs ]
      fieldInfo (Right fs) =
        [ (tApps (builtin "'Just") [lit (unIdent f)], strict) | (f, (strict, _)) <- fs ]
      selector ((label, strict), fieldTy) =
        let strictness = if strict then "SourceStrict" else "NoSourceStrictness"
            decided = if strict then "DecidedStrict" else "DecidedLazy"
            meta = app "'MetaSel" [label, prom "NoSourceUnpackedness", prom strictness, prom decided]
        in app "S1" [meta, app "Rec0" [EQVar (subst fieldSub fieldTy) kType]]
      constructor c@(Constr _ _ _ _ fs) =
        app "C1" [constructorMeta c, balanced (atom "U1") selector (bin ":*:") (zip (fieldInfo fs) (conFieldTys c))]
      bin s a b = app s [a, b]
      rep = app "D1" [datatypeMeta, balanced (atom "V1") constructor (bin ":+:") cs]
      tyInst = TypeInst [] (qualIdent genericsMdl (mkIdentSLoc loc "Rep")) [ty] rep

      wrap s e = app s [e]
      m1 = wrap "M1"
      field = m1 . wrap "K1"
      conTerms c =
        let (pat, xs) = mkPat c "x$"
        in (pat, m1 (balanced (atom "U1") field (bin ":*:") xs))
      sumTerms = balanced [] (\c -> [conTerms c]) combine cs
      combine ls rs = tag "L1" ls ++ tag "R1" rs
      tag con = map (\(pat, repr) -> (pat, wrap con repr))
      x = EVar (mkIdentSLoc loc "x$")
      emptyCase = ECase x []
      fromEqns = case sumTerms of
                   [] -> [eEqn [x] (m1 emptyCase)]
                   _  -> [eEqn [pat] (m1 repr) | (pat, repr) <- sumTerms]
      toEqns = case sumTerms of
                 [] -> [eEqn [m1 x] emptyCase]
                 _  -> [eEqn [m1 repr] pat | (pat, repr) <- sumTerms]
      methods = [Fcn (mkIdentSLoc loc "from") fromEqns, Fcn (mkIdentSLoc loc "to") toEqns]
  unless (all vanilla cs) $ void (cannotDerive lhs egeneric)
  return [Instance hdr (tyInst : methods) []]
  where
    vanilla (Constr vs ctx _ _ _) = null vs && null ctx
derGeneric _ _ lhs _ e = cannotDerive lhs e

derGeneric1 :: Deriver
derGeneric1 mctx 1 lhs cs egeneric1 = do
  hdr <- mkHdr1 mctx lhs cs egeneric1
  let
    inst = Instance hdr [] []
  return [inst]
derGeneric1 _ _ lhs _ e = cannotDerive lhs e
