-- Copyright 2023-2025 Lennart Augustsson
-- See LICENSE file for full license.
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns -Wno-unused-imports -Wno-unused-do-bind #-}
module MicroHs.TypeCheck(
  typeCheck, derivesGeneric,
  TModule(..), showTModule,
  GlobTables, emptyGlobTables, mergeGlobTables, deleteModuleGlobTables,
  impossible, impossibleShow,
  mkClassConstructor,
  mkSuperSel,
  setBindings,
  boolPrefix,
  listPrefix,
  ValueExport(..), TypeExport(..),
  Symbols,
  isInstId,
  showValueExport, showTypeExport, showTypeExportAssocs,
  ) where
import qualified Prelude(); import MHSPrelude
import Control.Applicative
import Control.Monad
import qualified Data.ByteString.Char8 as BS
import Data.Char
import Data.Function
import Data.List
import Data.Maybe
import Data.Traversable(traverse)
import MicroHs.Builtin
import MicroHs.Deriving
import MicroHs.EncodeData(maxConstructors, maxFields)
import MicroHs.Error(MhsError(MhsTypeError))
import MicroHs.Expr
import MicroHs.Fixity
import MicroHs.Flags
import MicroHs.Graph
import MicroHs.Ident
import qualified MicroHs.IdentMap as M
import qualified Mhs.IntMap as IM
import MicroHs.List
import MicroHs.Names
import MicroHs.Lex(readInt)
import MicroHs.Parse(dotDotIdent)
import MicroHs.SymTab
import MicroHs.TCMonad
import Mhs.Text.PrettyPrint.HughesPJLiteClass
import Debug.Trace

--primitiveKinds :: [String]
--primitiveKinds = [nameType, nameConstraint, nameSymbol, nameNat]

deriveClassTypeable :: Bool
deriveClassTypeable = True

----------------------

-- Certain data structures persist during the entire compilation
-- session.  The information is needed beyond the scope where it was defined.
data GlobTables = GlobTables {
  gSynTable   :: SynTable,        -- type synonyms are needed for expansion
  gDataTable  :: DataTable,       -- data/newtype definitions
  gClassTable :: ClassTable,      -- classes are needed for superclass expansion etc
  gInstInfo   :: InstTable,       -- instances are implicitely global
  gFamTable   :: M.Map FamInfo    -- type/data families, indexed by QIdent
  }

instance NFData GlobTables where
  rnf (GlobTables a b c d e) = rnf a `seq` rnf b `seq` rnf c `seq` rnf d `seq` rnf e

emptyGlobTables :: GlobTables
emptyGlobTables = GlobTables { gSynTable = M.empty, gDataTable = M.fromList dataTuples, gClassTable = M.empty, gInstInfo = M.empty, gFamTable = M.empty }
  -- XXX Could fill the initial symbol table from this
  where dataTuples :: [(Ident, EDef)]
        dataTuples = [ (con, Data (con, map (\ v -> IdKind v eDummy) vs) [Constr [] [] con False (Left $ map (\v-> (False, EVar v)) vs)] [])
                     | n <- 0:[2..maxTuple]
                     , let con = tupleConstr noSLoc n
                     , let vs = map (mkIdent . ("a" ++) . show) [1 .. n] ]

mergeGlobTables :: GlobTables -> GlobTables -> GlobTables
mergeGlobTables g1 g2 =
  GlobTables { gSynTable = M.merge (gSynTable g1) (gSynTable g2),
               gDataTable = M.merge (gDataTable g1) (gDataTable g2),
               gClassTable = M.merge (gClassTable g1) (gClassTable g2),
               gInstInfo = M.mergeWith mergeInstInfo (gInstInfo g1) (gInstInfo g2),
               gFamTable = M.mergeWith mergeFamInfo (gFamTable g1) (gFamTable g2) }

-- Merge family tables from two modules.  Families must agree on flavor
-- and arity; open-family equations accumulate (duplicates are dropped).
-- Overlapping equations from different modules must coincide, otherwise
-- merging would silently pick an import-order-dependent winner and admit
-- unsafeCoerce (e.g. ModA: F Int = Bool, ModB: F Int = Int, ModC imports
-- both and uses F Int at two incompatible types).
mergeFamInfo :: FamInfo -> FamInfo -> FamInfo
mergeFamInfo f1 f2
  | famArity f1 /= famArity f2 || not (sameKinds f1 f2) =
      errorMessage (getSLoc dummyIdent) "conflicting family declarations"
  | otherwise =
      case (baseFamFlavor f1, baseFamFlavor f2) of
        (OpenTypeFam, OpenTypeFam) -> mergeEqns
        (DataFamily, DataFamily) -> mergeEqns
        (ClosedTypeFam, ClosedTypeFam)
          | sameEqns (famEqns f1) (famEqns f2) -> f1
          | null (famEqns f1) -> f2
          | null (famEqns f2) -> f1
          | otherwise -> errorMessage (getSLoc dummyIdent) "conflicting family declarations"
        _ | null (famEqns f1) -> f2
          | null (famEqns f2) -> f1
          | otherwise -> errorMessage (getSLoc dummyIdent) "conflicting family declarations"
  where
    mergeEqns =
      let olds = famEqns f1
          news = filter (not . isDupEqn olds) (famEqns f2)
      in  case [ () | o <- olds, n <- news, overlapPure o n == Conflict ] of
            [] -> f1 { famEqns = olds ++ news }
            _  -> errorMessage (getSLoc dummyIdent) "Conflicting family instance declarations"
    isDupEqn eqs e = any (eqFamEqn e) eqs
    sameEqns as bs = length as == length bs && and (zipWith eqFamEqn as bs)
    sameKinds a b = and (zipWith eqEType (famParamKs a) (famParamKs b))
                    && eqEType (famResK a) (famResK b)
    eqFamEqn (FamEqn vs1 ps1 r1 _) (FamEqn vs2 ps2 r2 _) =
      length vs1 == length vs2 && and (zipWith eqEType ps1 ps2) && eqEType r1 r2

baseFamFlavor :: FamInfo -> FamFlavor
baseFamFlavor fi =
  case famFlavor fi of
    AssociatedFam flavor _ -> flavor
    flavor -> flavor

familyAssoc :: FamInfo -> Maybe FamAssoc
familyAssoc fi =
  case famFlavor fi of
    AssociatedFam _ assoc -> Just assoc
    _ -> Nothing

-- Pure overlap check for merging family tables across modules (no T
-- monad available here).  Freshens deterministically, unifies, and
-- compares right-hand sides under the most general unifier.  Synonym
-- expansion is unavailable, so only syntactically coincident right-hand
-- sides count as coincident; anything else is a conflict (possibly
-- over-conservative, but always sound).
overlapPure :: FamEqn -> FamEqn -> OverlapRes
overlapPure e1 e2 =
  let taken = nub (freeTyVars (famEqnPats e1 ++ [famEqnRhs e1] ++
                                famEqnPats e2 ++ [famEqnRhs e2]))
      freshen (s, tk) v =
        let v' = head [ w | n <- [1..],
                            let w = mkIdentSLoc (getSLoc v) (unIdent v ++ "$" ++ show (n :: Int)),
                            w `notElem` tk ]
        in  ((v, EVar v') : s, v' : tk)
      (sub, _) = foldl freshen ([], taken) (map idKindIdent (famEqnVars e2))
      pats2 = map (subst sub) (famEqnPats e2)
      rhs2 = subst sub (famEqnRhs e2)
      flex = map idKindIdent (famEqnVars e1) ++ [ v' | (_, EVar v') <- sub ]
  in  case unifyFamPats flex (famEqnPats e1) pats2 of
        Nothing -> Apart
        Just s ->
          let r1 = subst s (famEqnRhs e1)
              r2 = subst s rhs2
          in  if eqEType r1 r2 then Coincident else Conflict

-- Per-argument injectivity: data families are injective in every argument;
-- type families only where annotated (and non-empty annotation required).
famInjArg :: FamInfo -> Int -> Bool
famInjArg fi j =
  case baseFamFlavor fi of
    DataFamily -> True
    _ -> j < length (famInj fi) && famInj fi !! j

-- Remove what a module has added to the global tables, e.g., when it is
-- removed from the compilation cache.  The type synonyms, data types, and
-- classes are the ones qualified by the module name.  The instances are the
-- ones whose dictionaries are among the given instance identifiers, i.e.,
-- the instance bindings of the module.
deleteModuleGlobTables :: IdentModule -> [Ident] -> GlobTables -> GlobTables
deleteModuleGlobTables mn insts g =
  GlobTables { gSynTable = delOwn (gSynTable g),
               gDataTable = delOwn (gDataTable g),
               gClassTable = delOwn (gClassTable g),
               gInstInfo = M.fromList (mapMaybe delInsts (M.toList (gInstInfo g))),
               gFamTable = M.fromList (mapMaybe delFam (M.toList (gFamTable g))) }
  where
    delOwn :: forall a . M.Map a -> M.Map a
    delOwn m = foldr M.delete m [ i | i <- M.keys m, qualOf i == mn ]
    instSet = M.fromList [ (i, ()) | i <- insts ]
    isOwn (EVar i) = isJust (M.lookup i instSet)
    isOwn _ = False
    delInsts (c, InstInfo m l fds) =
      let m' = M.fromList [ ie | ie@(_, e) <- M.toList m, not (isOwn e) ]
          l' = [ d | d@(InstDict e _) <- l, not (isOwn e) ]
      in  if M.null m' && null l' then Nothing else Just (c, InstInfo m' l' fds)
    -- Drop families declared by the removed module, and drop its open
    -- equations from families declared elsewhere (P1-13).
    delFam (f, fi)
      | isOwnFamily f = Nothing
      | otherwise =
          case baseFamFlavor fi of
            ClosedTypeFam -> Just (f, fi)
            _ -> Just (f, fi { famEqns = filter ((/= mn) . famEqnDefModule) (famEqns fi) })
    isOwnFamily f =
      case stripPrefix (unIdent mn ++ ".") (unIdent f) of
        Just rest@(c:_) -> not (isUpperX c && '.' `elem` rest)
        _ -> False

type Symbols = (SymTab, SymTab)

data TModule a = TModule {
  tModuleName :: IdentModule,     -- module names
  tFixDefs    :: [FixDef],        -- all fixities, exported or not
  tTypeExps   :: [TypeExport],    -- exported types
  tValueExps  :: [ValueExport],   -- exported values (including from T(..))
  tDefaults   :: Defaults,        -- exported defaults
  tBindingsOf :: a                -- bindings
  }
--  deriving (Show)

instance NFData a => NFData (TModule a) where
  rnf (TModule a b c d e f) = rnf a `seq` rnf b `seq` rnf c `seq` rnf d `seq` rnf e `seq` rnf f

setBindings :: TModule b -> a -> TModule a
setBindings (TModule x y z w v _) a = TModule x y z w v a

type FixDef = (Ident, Fixity)

type Sigma = EType
type Rho   = EType

typeCheck :: Flags -> GlobTables -> ImpType -> [(ImportSpec, TModule a)] -> EModule -> (TModule [EDef], GlobTables, Symbols, TCState)
typeCheck flags globs impt aimps (EModule mn exps defs) =
--  trace (unlines $ map (showTModuleExps . snd) aimps) $
  let
    imps = map (filterImports (gFamTable globs)) aimps
    tc =
      case defs of
        SetTCState tcs : _ -> xTCStateToTCState tcs  -- hack to set the saved TCState
        _ -> mkTCState mn (maybe "main" (fst . splitNameVer) (buildPkg flags)) globs imps
  in case tcRun (tcDefs flags impt defs) tc{ useApplicativeDo = applicativeDo flags } of
       (tds, tcs) ->
         let
           thisMdl = (mn, mkTModule tds tcs)
           impMdls = [(fromMaybe m mm, tm) | (ImportSpec _ _ m mm _, tm) <- imps]
           allMdls = thisMdl : impMdls
           (texps, vexps) =
             let tys = typeTable tcs; vals = valueTable tcs; ast = assocTable tcs in
             unzip $ map (getTVExps impMap tys vals ast families) (gatherAssoc tys vals ast exps)
             where
               families = associatedFamilyExports (famTable tcs) (concatMap (tTypeExps . snd) allMdls)
               impMap = M.fromListWith (++) [(i, [m]) | (i, m) <- allMdls]
           fexps = map (tFixDefs . snd) allMdls
           sexps = synTable tcs
           dexps = dataTable tcs
           iexps = instTable tcs
           ctbl  = classTable tcs
           dflts = M.fromList $ filter ((`elem` ds) . fst) $ M.toList $ defaults tcs
                 where ds = [ tyQIdent $ expLookup ti (typeTable tcs) | ExpDefault ti <- exps ]
         in  ( tModule mn (nubBy ((==) `on` fst) (concat fexps)) (concat texps) (concat vexps) dflts tds
             , GlobTables { gSynTable = sexps, gDataTable = dexps, gClassTable = ctbl, gInstInfo = iexps, gFamTable = famTable tcs }
             , (typeTable tcs, valueTable tcs)
             , tcs
             )

-- A hack to force evaluation of errors.
-- This should be redone to all happen in the T monad.
tModule :: IdentModule -> [FixDef] -> [TypeExport] -> [ValueExport] -> Defaults -> [EDef] ->
           TModule [EDef]
tModule mn fs ts vs ds bs =
--  trace ("tmodule " ++ showIdent mn ++ ":\n" ++ show vs) $
  tseq ts `seq` vseq vs `seq` ds `seq` TModule mn fs ts vs ds bs
  where
    tseq [] = ()
    tseq (TypeExport _ e _:xs) = e `seq` tseq xs
    vseq [] = ()
    vseq (ValueExport _ e:xs) = e `seq` vseq xs

-- Resolve deriving class names through the visible imports, including
-- restricted imports, re-exports, and qualified aliases.
derivesGeneric :: GlobTables -> [(ImportSpec, TModule a)] -> EModule -> Bool
derivesGeneric globs imps (EModule mn _ defs) =
  mn /= genericsMdl && any needsGeneric (concatMap derivingClasses defs)
  where
    genericClass = qualIdent genericsMdl (mkIdent "Generic")
    visible =
      [ name
      | (ImportSpec _ isQual mdl alias _, tm) <- map (filterImports (gFamTable globs)) imps
      , TypeExport i e _ <- tTypeExps tm
      , not (isHiddenIdent i), tyQIdent e == genericClass
      , name <- qualIdent (fromMaybe mdl alias) i : [ i | not isQual ]
      ]
    needsGeneric ct = case getAppM (dropForallContext ct) of
      Just (cls, _) -> unQualIdent cls == mkIdent "Generic" && cls `elem` visible
      Nothing -> False

    derivingClasses (Data _ _ ds) = concatMap clauseClasses ds
    derivingClasses (Newtype _ _ ds) = concatMap clauseClasses ds
    derivingClasses (DataInst _ _ _ _ _ ds) = concatMap clauseClasses ds
    derivingClasses (StandDeriving strat _ ct) = clauseClasses (Deriving strat [(0, ct)])
    derivingClasses (Instance _ ms bs) = concatMap derivingClasses (ms ++ bs)
    derivingClasses _ = []

    clauseClasses (Deriving DerAnyClass _) = []
    clauseClasses (Deriving DerNewtype _) = []
    clauseClasses (Deriving _ cs) = map snd cs

filterImports :: forall a . M.Map FamInfo -> (ImportSpec, TModule a) -> (ImportSpec, TModule a)
filterImports _ it@(ImportSpec _ _ _ _ Nothing, _) = it
filterImports ft (imp@(ImportSpec _ _ _ _ (Just (hide, is))), TModule mn fx ts vs ds a) =
  let
    keep x xs = elem x xs /= hide
    -- A bare uppercase `C` (ImpTypeAbs) names a type/class and/or a data
    -- constructor/pattern synonym, like GHC's IEThingAbs; `C()` and
    -- `type C` (ImpTypeSome) name only the type/class.
    iabs = [ i | ImpTypeAbs i <- is ]
    allVs = map (\ (ValueExport i _) -> i) vs ++
            concatMap (\ (TypeExport _ _ xvs) -> map (\ (ValueExport i _) -> i) xvs) ts
    allTs = map (\ (TypeExport i _ _) -> i) ts
    -- Bare names that actually name a type/class.
    iabst = [ i | i <- iabs, i `elem` allTs ]
    ivs  = [ i | ImpValue i <- is ] ++
           -- When hiding, a bare name also hides data constructors and
           -- pattern synonyms; when importing, only if it is not a type.
           if hide then iabs else iabs \\ iabst
    vs'  = filter (\ (ValueExport i _) -> keep i ivs) vs ++
           if hide then []
           else [ ve | TypeExport _ _ ves <- ts, ve@(ValueExport i _) <- ves, i `elem` ivs ]
    aits = [ i | ImpTypeAll i <- is ]         -- all T(..) imports
    familyChildren = associatedFamilyExports ft ts
    importChildren i select =
      [ f | TypeExport i' e _ <- ts, i == i'
          , TypeExport f _ _ <- fromMaybe [] (M.lookup (tyQIdent e) familyChildren)
          , select f ]
    families = nub (concat [ importChildren i (const True) | i <- aits ] ++
                    concat [ importChildren i (`elem` xs) | ImpTypeSome i xs <- is ])
    its  = [ i | ImpTypeSome i _ <- is ] ++ aits ++ families ++
           if hide then iabs else iabst
    -- A bare `C` in a positive list acts like `C()` when `C` is a type.
    tss  = [ (i, xs) | ImpTypeSome i xs <- is ] ++ [ (i, []) | i <- iabs ]
    -- Hide the type name, but not all it's parts.
    -- Processing the TypeExport to extract the constructors/fields/methods/defaultmethods
    -- is done later in mkTCState, so we can't remove the export.
    -- To hide it we use a hack: make the identifier inaccessible by prepending a ' '.
    mkTypeExport _ _ [] = []  -- no parts left, just throw away.
    mkTypeExport i e ves = [TypeExport (hideIdent i) e ves] -- hide the type name, keep the associated values
    ts' =
      if hide then
        let ok xs (ValueExport i _) = i `notElem` ivs && i `notElem` xs in
        [ TypeExport i e (filter (ok []) ves) | TypeExport i e ves <- ts, i `notElem` its ] ++   -- no hiding of these types, but maybe fields
        [ r | TypeExport i e ves <- ts, i `notElem` aits, (i', xs) <- tss, i == i',
              r <- mkTypeExport i e (filter (ok xs) ves) ]
      else
        let ok xs (ValueExport i _) = i `elem` ivs || i `elem` xs || isDefaultMethodId i in
        [ TypeExport i e                 ves  | TypeExport i e ves <- ts, i `elem` aits ] ++
        [ TypeExport i e (filter (ok []) ves) | TypeExport i e ves <- ts, i `elem` families, i `notElem` aits ] ++
        [ TypeExport i e (filter (ok xs) ves) | TypeExport i e ves <- ts, (i', xs) <- tss, i == i' ]
  in
    (if hide then
       id -- don't complain about missing hidden identifiers; we use it for compatibility
     else
       checkBad (ivs `deleteAlls` allVs) .
       checkBad (its `deleteAlls` allTs))
    (imp, TModule mn fx ts' vs' ds a)

checkBad :: forall a . [Ident] -> a -> a
checkBad [] a = a
checkBad (i:_) _ =
  errorMessage (getSLoc i) $ "not exported: " ++ showIdent i

-- When eporting a data type the associated selectors can be exported
-- with the type or not.  E.g.
--   module M(T, a) where data T = T { a :: Int }
-- behaves the same as
--   module M(T(a)) ...
-- So for each type export item we gather up the associated selectors and add them.
gatherAssoc :: TypeTable -> ValueTable -> AssocTable -> [ExportItem] -> [ExportItem]
gatherAssoc tys vals ast exps =
  let exported = [ (i, e) | ExpValue i <- exps
                           , Right (Entry e _) <- [stLookup "export" i vals] ]
      gather :: ExportItem -> ExportItem
      gather (ExpTypeSome ti is) | is /= [dotDotIdent] =
        let same (ValueExport i (Entry e _)) = maybe False (eqEType e) (lookup i exported)
            xs = [ i | ve@(ValueExport i _) <- getAssocs ast $ tyQIdent $ expLookup ti tys
                     , same ve ] \\ is
        in  ExpTypeSome ti (xs ++ is)
      gather e = e
  in  map gather exps

-- Type and value exports
associatedFamilyExports :: M.Map FamInfo -> [TypeExport] -> M.Map [TypeExport]
associatedFamilyExports ft ts =
  M.fromListWith (unionBy sameType)
    [ (famOwner assoc, [t]) | t@(TypeExport _ e _) <- ts
                            , Just fi <- [M.lookup (tyQIdent e) ft]
                            , Just assoc <- [familyAssoc fi] ]
  where sameType (TypeExport i e _) (TypeExport i' e' _) = i == i' && e == e'

getTVExps :: forall a . M.Map [TModule a] -> TypeTable -> ValueTable -> AssocTable -> M.Map [TypeExport] -> ExportItem ->
             ([TypeExport], [ValueExport])
getTVExps impMap _ _ _ _ (ExpModule m) =
  -- Export all modules with name m
  case M.lookup m impMap of
    Just ms ->
      case unzip [ (te, ve) | TModule _ _ te ve _ _ <- ms ] of
        (tes, ves) -> (concat tes, concat ves)
    _ -> errorMessage (getSLoc m) $ "undefined module: " ++ showIdent m
getTVExps _ tys vals ast families (ExpTypeSome ti is) =
  let e = expLookup ti tys
      assc = getAssocs ast $ tyQIdent e   -- all associated values
      fams = fromMaybe [] (M.lookup (tyQIdent e) families)
      familyNamed i (TypeExport f _ _) = unQualIdent i == f
      selected = if dotDotIdent `elem` is then fams else filter (\ f -> any (`familyNamed` f) is) fams
      ves = concatMap one is
      one i | i == dotDotIdent = assc          -- '..' means all associated values
            | otherwise =
              case filter (\ (ValueExport i' _) -> i == i' || isDefaultMethodOfId i i') assc of
                es@(_:_) -> es                 -- Pick the assocaited value if it exists
                [] | any (familyNamed i) fams -> []
                   | otherwise -> [ValueExport (unQualIdent i) $ expLookup i vals]
                                               -- otherwise, just look up a pattern synonym.
                                               -- This might accidentally pick up a constructor from
                                               -- another type, but it doesn't really matter.
  in (TypeExport (unQualIdent ti) e ves : selected, [])

getTVExps _ _ vals _ _ (ExpValue i) = ([], [ValueExport (unQualIdent i) (expLookup i vals)])
getTVExps _ _ _ _ _ (ExpDefault _) = ([], [])

expLookup :: Ident -> SymTab -> Entry
expLookup i m = either throw id $ stLookup "export" i m

tyQIdent :: Entry -> Ident
tyQIdent (Entry (EVar qi) _) = qi
tyQIdent _ = error "tyQIdent"

eVarI :: SLoc -> String -> Expr
eVarI loc = EVar . mkIdentSLoc loc

-- Promoted data constructors (DataKinds) are identifiers starting with '\''.
isPromotedIdent :: Ident -> Bool
isPromotedIdent i =
  case unIdent (unQualIdent i) of
    ('\'':_) -> True
    _ -> False

-- The promoted counterpart of a data constructor name.
promIdent :: Ident -> Ident
promIdent i = mkIdentSLoc (getSLoc i) ("'" ++ unIdent (unQualIdent i))

-- Promoted lookup key preserving any module qualifier (e.g. M.Pos -> M.'Pos, Pos -> 'Pos).
promLookupIdent :: Ident -> Ident
promLookupIdent i =
  let s = unIdent i
  in case span (/= '.') (reverse s) of
       (rc, '.' : rm) -> mkIdentSLoc (getSLoc i) (reverse rm ++ ".'" ++ reverse rc)
       _              -> promIdent i

-- Canonical promoted identifier from a value-table entry expression,
-- so unqualified and qualified uses elaborate to the defining module's name.
origPromIdent :: Expr -> Ident -> Ident
origPromIdent ce fallback =
  let q = case ce of { ECon c -> conIdent c; EVar v -> v; _ -> fallback }
      s = unIdent q
  in case span (/= '.') (reverse s) of
       (rc, '.' : rm) -> mkIdentSLoc (getSLoc q) (reverse rm ++ ".'" ++ reverse rc)
       _              -> promIdent fallback

-- Kind of a promoted constructor derived from its term-level type:
-- strip foralls and constraints, keep arrows, quantify free type
-- variables at Type, and default leftover unification variables.
promConKind :: EType -> EType
promConKind t = eForall' QExpl (map (`IdKind` sKind) qvs) body
  where body = arrowsToKind (stripForallCtx t)
        qvs = filter (not . isPromotedIdent) (freeTyVars [body])
        stripForallCtx (EForall _ _ t') = stripForallCtx t'
        stripForallCtx t' | Just (_, r) <- getImplies t' = stripForallCtx r
                          | otherwise = t'
        arrowsToKind ty = foldr tArrow res (map cleanArg as)
          where (as, res) = getArrows (cleanKind ty)
        cleanArg a | Just (_, r) <- getImplies a = cleanArg r
                   | otherwise = cleanKind a
        cleanKind t = case t of
          EApp f a -> EApp (cleanKind f) (cleanKind a)
          ETuple ts -> tApps (tupleConstr (getSLoc t) (length ts)) (map cleanKind ts)
          EListish (LList [x]) -> tApp (tList (getSLoc t)) (cleanKind x)
          EListish (LList xs) -> foldr (\ x acc -> EApp (EApp (EVar (mkIdent "':")) (cleanKind x)) acc) (EVar (mkIdent "'[]")) xs
          EParen x -> cleanKind x
          EOper x its -> cleanKind (foldl (\ acc (op, r) -> EApp (EApp (EVar op) acc) r) x its)
          ESign x k -> ESign (cleanKind x) (cleanKind k)
          EForall b iks x -> EForall b (map (\ (IdKind i k) -> IdKind i (cleanKind k)) iks) (cleanKind x)
          EUVar _ -> kType
          _ -> t

-- Construct a dummy TModule for the currently compiled module.
-- It has all the relevant export tables.
-- The value&type export tables will later be filtered through the export list.
mkTModule :: forall a . HasCallStack => [EDef] -> TCState -> TModule a
mkTModule tds tcs =
  let
    mn = moduleName tcs
    tt = typeTable  tcs
    at = assocTable tcs
    vt = valueTable tcs

    -- Find the Entry for a type.
    tentry i =
      case stLookup "" (qualIdent mn i) tt of
        Right e -> e
        _       -> impossible
    ventry i t =
      let qi = qualIdent mn i in
      case stLookup "" qi vt of
        Right e -> e
        _       -> Entry (EVar qi) t  -- XXX A hack for boot modules

    -- Find all value Entry for names associated with a type.
    assoc i = getAssocs at (qualIdent mn i)

    -- All top level values possible to export.
    ves = [ ValueExport i (ventry i t') | Sign is t <- tds, let t' = expandSyn' st t, i <- is ] ++
          [ ValueExport i (ventry i t') | ForImp _ _ _ qi t <- tds, let t' = expandSyn' st t, let i = unQualIdent qi ] ++
          [ ve | (q, fam) <- M.toList instanceTypes, fam `notElem` localFamilies, ve <- getAssocs at q ]
      where st = synTable tcs

    -- All top level types possible to export.
    tes =
      [ TypeExport i (tentry i) (assoc i) | Data    (i, _) _ _ <- tds, not (isInstanceType i) ] ++
      [ TypeExport i (tentry i) (assoc i) | Newtype (i, _) _ _ <- tds, not (isInstanceType i) ] ++
      [ TypeExport i (tentry i) (assoc i) | Class _ (i, _) _ _ <- tds ] ++
      [ TypeExport i (tentry i) []        | Type    (i, _) _   <- tds ] ++
      [ TypeExport i (tentry i) (assoc i) | i <- families ]

    families = concatMap declaredFamilies tds
    localFamilies = map (qualIdent mn) families
    instanceTypes = dataInstanceTypes mn (famTable tcs)
    isInstanceType i = isJust (M.lookup (qualIdent mn i) instanceTypes)

    declaredFamilies (TypeFam (i, _) _ _ _) = [i]
    declaredFamilies (DataFam (i, _) _) = [i]
    declaredFamilies (Class _ _ _ ms) = concatMap declaredFamilies ms
    declaredFamilies _ = []

    -- All fixity declaration.
    fes = [ (qualIdent mn i, fx) | Infix fx is <- tds, i <- is ]

    -- All defaults
    des = defaults tcs

  in  TModule mn fes tes ves des impossible

-- Find all value Entry for names associated with a type.
-- XXX join stLookup code with tentry
getAssocs :: (HasCallStack) => AssocTable -> Ident -> [ValueExport]
getAssocs at ai = fromMaybe [] $ M.lookup ai at

mkTCState :: IdentModule -> String -> GlobTables -> [(ImportSpec, TModule a)] -> TCState
mkTCState mdlName pkg globs mdls =
  let
    allValues :: ValueTable
    allValues =
      let
        usyms (ImportSpec _ qual _ _ _, TModule _ _ tes ves _ _) =
          if qual then [] else
          [ (i, [e]) | ValueExport i e    <- ves, not (isInstId i)  ] ++
          [ (i, [e]) | TypeExport  _ _ cs <- tes, ValueExport i e <- cs, not (isDefaultMethodId i) ]
        qsyms (ImportSpec _ _ _ mas _, TModule mn _ tes ves _ _) =
          let m = fromMaybe mn mas in
          [ (v, [e]) | ValueExport i e    <- ves,                        let { v = qualIdent    m i } ] ++
          [ (v, [e]) | TypeExport  _ _ cs <- tes, ValueExport i e <- cs, let { v = qualIdentD e m i } ] ++
          [ (v, [Entry (EVar v) t]) | (i, ClassInfo _ _ t _ _) <- M.toList (gClassTable globs), let { v = mkClassConstructor i } ]
        -- Default methods are always entered with their qualified original name.
        qualIdentD (Entry e _) m i | not (isDefaultMethodId i) = qualIdent m i
                                   | otherwise =
                                     case e of
                                       EVar qi -> qi
                                       _ -> undefined
      in stFromList (concatMap usyms mdls) (concatMap qsyms mdls)
    allTypes :: TypeTable
    allTypes =
      let
        usyms (ImportSpec _ qual _ _ _, TModule _ _ tes _ _ _) =
          if qual then [] else [ (i, [e]) | TypeExport i e _ <- tes, not (isHiddenIdent i) ]
        qsyms (ImportSpec _ _ _ mas _, TModule mn _ tes _ _ _) =
          let m = fromMaybe mn mas in
          [ (qualIdent m i, [e]) | TypeExport i e _ <- tes, not (isHiddenIdent i) ]
        -- DataKinds: promoted constructors are visible as types.
        -- Constructors whose promotion collides with a primitive
        -- promoted name ('[], ':, tuples) are skipped unqualified: the
        -- primitive entry already covers that spelling, and entering
        -- both makes every use ambiguous.  The qualified M.'C form
        -- below still works.
        promUsyms (ImportSpec _ qual _ _ _, TModule _ _ tes _ _ _) =
          if qual then [] else
          [ (p, [Entry (EVar (origPromIdent ce i)) (promConKind t)])
          | TypeExport _ _ cs <- tes,
            ValueExport i (Entry ce t) <- cs,
            not (isPromotedIdent i), not (isDefaultMethodId i), isConIdent i,
            let p = promIdent i,
            unIdent (unQualIdent p) `notElem` primPromotedNames ]
        promQsyms (ImportSpec _ _ _ mas _, TModule mn _ tes _ _ _) =
          let m = fromMaybe mn mas in
          [ (qualIdent m p, [Entry (EVar (origPromIdent ce i)) (promConKind t)])
          | TypeExport _ _ cs <- tes,
            ValueExport i (Entry ce t) <- cs,
            not (isPromotedIdent i), not (isDefaultMethodId i), isConIdent i,
            let p = promIdent i ]
      in stFromList (concatMap usyms mdls ++ concatMap promUsyms mdls)
                    (concatMap qsyms mdls ++ concatMap promQsyms mdls)

    allFixes :: FixTable
    allFixes = M.fromList (concatMap (tFixDefs . snd) mdls)
    allAssocs :: AssocTable
    allAssocs =
      let assocs (_, TModule _ _ tes _ _ _) = [ (tyQIdent e, cs) | TypeExport _ e cs <- tes ]
          eqVE (ValueExport _ (Entry e1 _)) (ValueExport _ (Entry e2 _)) = eqEType e1 e2
      in  M.fromListWith (unionBy eqVE) $ concatMap assocs mdls

    dflts = foldr (mergeDefaults . tDefaults . snd) M.empty mdls

    -- Every import makes its names available qualified with one of these.
    quals = nub $ mdlName : [ fromMaybe mn mas | (ImportSpec _ _ _ mas _, TModule mn _ _ _ _ _) <- mdls ]

  in TC { useApplicativeDo = False,
          moduleName = mdlName,
          modulePackage = pkg,
          unique = 1,
          fixTable = addPrimFixs allFixes,
          typeTable = foldr (uncurry stInsertGlbA) allTypes (primTypes ++ primPromotedTypes),
          synTable = gSynTable globs,
          dataTable = gDataTable globs,
          valueTable = foldr (uncurry stInsertGlbA) allValues primValues,
          assocTable = allAssocs,
          uvarSubst = IM.empty,
          tcMode = TCExpr,
          classTable = gClassTable globs,
          famTable = gFamTable globs,
          ctxTables = (gInstInfo globs, [], [], [], []),
          constraints = [],
          defaults = dflts,
          importQuals = quals
        }

mergeDefaults :: Defaults -> Defaults -> Defaults
mergeDefaults ds = foldr (uncurry $ M.insertWith mrg) ds . M.toList
  where mrg :: [EType] -> [EType] -> [EType]
        mrg ts ts' | all (\ t -> elemBy eqEType t ts) ts' = ts
                   | any (\ t -> elemBy eqEType t ts') ts = ts'
                   | otherwise = []  -- If neither module's default subsumes the other
                                     -- then use empty defaults, as per spec.

mergeInstInfo :: InstInfo -> InstInfo -> InstInfo
mergeInstInfo (InstInfo m1 l1 fds) (InstInfo m2 l2 _) =
  let
    m = foldr (uncurry $ M.insertWith mrg) m2 (M.toList m1)
    mrg e1@(EVar i1) (EVar i2)
      | i1 == i2  = e1
      | otherwise = errorMessage (getSLoc i1) $ "Multiple instances: " ++ showSLoc (getSLoc i2)
    mrg e1 _e2 = e1 -- XXX improve this
    l = unionBy eqInstDict l1 l2
  -- Evaluate the spine of the list.  Otherwise the unions of all the merges
  -- nest, each with a nubBy over the unevaluated list of the one before,
  -- and evaluating the list in the end needs a very deep stack.
  in  length l `seq` InstInfo m l fds

-- Approximate equality for dictionaries.
-- The important thing is to avoid exact duplicates in the instance table.
eqInstDict :: InstDict -> InstDict -> Bool
eqInstDict (InstDict e _) (InstDict e' _) = eqExpr e e'

-- Identifier should only be seen with it's qualified name.
isInstId :: Ident -> Bool
isInstId i = (instPrefix ++ uniqIdentSep) `isPrefixOf` unIdent i

mkInstId :: SLoc -> EType -> Ident
mkInstId loc ct = mkIdentSLoc loc $ instPrefix ++ uniqIdentSep ++ clsTy
  where clsTy = map (\ c -> if isSpace c then '@' else c) $ showExprRaw ct

--------------------------

-- Use the type table as the value table, and the primKind table as the type table.
withTypeTable :: forall a . T a -> T a
withTypeTable ta = do
  otcm <- gets tcMode
  vt <- gets valueTable
  tt <- gets typeTable
  let
    tcm = succ otcm
    next = case tcm of { TCType -> primKindTable; TCKind -> vt; _ -> stEmpty }
  putValueTable (if tcm == TCSort then primSortTable else tt)
  -- Keep the type names in scope during sort checking for DataKinds.
  putTypeTable next
  putTCMode tcm
  a <- ta
  tt' <- gets valueTable
  putValueTable vt
  putTypeTable (if tcm == TCSort then tt else tt')
  putTCMode otcm
  return a

addAssocTable :: Ident -> [ValueExport] -> T ()
addAssocTable i ids = modify $ \ ts -> ts { assocTable = M.insert i ids (assocTable ts) }

addClassTable :: Ident -> ClassInfo -> T ()
addClassTable i x = modify $ \ ts -> ts { classTable = M.insert i x (classTable ts) }

addInstTable :: [InstDictC] -> T ()
addInstTable ics = do
--  tcTrace $ "addInstTable: " ++ show ics
  let
    -- Change type variable to unique unification variables.
    freshSubst u iks =
      -- XXX
      -- [u ..] is not portable between 64 and 32 bit since it uses
      -- maxBound::Int which will differ between them.
      -- XXX Using a function in InstInfo is not ideal.
      zipWith (\ ik j -> (idKindIdent ik, EUVar j)) iks [u .. 100000000::Int]

    mkInstInfo :: InstDictC -> T (Ident, InstInfo)
    mkInstInfo (e, iks, ctx, ct, fds) = do
      case (iks, ctx, getApp ct) of
        ([], [], (c, [EVar i])) -> return (c, InstInfo (M.singleton i e) [] fds)
        (_,  _,  (c, ts      )) -> return (c, InstInfo M.empty [InstDict e ii] fds)
          where ii u =
                  let ctx' = map (subst s) ctx
                      ts'  = map (subst s) ts
                      s    = freshSubst u iks
                  in  (ctx', ts')
  iis <- mapM mkInstInfo ics
  it <- gets instTable
  putInstTable $ foldr (uncurry $ M.insertWith mergeInstInfo) it iis

-- Generate a dictionary for the constraint.
-- Reuse old dictionaries if possible.
newDict :: SLoc -> EConstraint -> T Expr
newDict loc ctx = do
  ctx' <- derefUVar ctx
  cs <- gets constraints
  -- Check if there's already an identical constraint.
  case find (\ (_, c) -> eqEType c ctx') cs of
    Just (i, _) -> do
--      traceM ("newDict reuse: " ++ show (i, ctx'))
      return (EVar i)
    _ -> do
      i <- newDictIdent loc
--      traceM ("newDict: " ++ show (i, ctx', length cs))
      addConstraint i ctx'
      return (EVar i)

addConstraint :: Ident -> EConstraint -> T ()
addConstraint d ctx = do
--  tcTrace $ "addConstraint: " ++ showIdent d ++ " :: " ++ showEType ctx
  modify $ \ ts -> ts{ constraints = (d, ctx) : constraints ts }

withDicts :: forall a . HasCallStack => [(Ident, EConstraint)] -> T a -> T a
withDicts ds ta = do
--  tcTrace $ "+++ withDicts enter " ++ show ds
  ct <- gets ctxTables
  mapM_ addDict ds
  a <- ta
  putCtxTables ct
--  tcTrace $ "--- withDicts leave " ++ show ds
  return a

withDict :: forall a . HasCallStack => Ident -> EConstraint -> T a -> T a
withDict i c ta = do
--  tcTrace $ "+++ withDict enter " ++ show (i, c)
  ct <- gets ctxTables
  addDict (i, c)
  a <- ta
  putCtxTables ct
--  tcTrace $ "--- withDict leave " ++ show (i, c)
  return a

addDict :: HasCallStack => (Ident, EConstraint) -> T ()
addDict (i, c) = do
  c' <- derefUVar c
  if null (metaTvs [c']) then
    addInstDict i c'
   else
    -- With constraint variables we might get unification variables.
    -- We stash them away in hope that we will learn more later.
    addMetaDict i c'

addInstDict :: HasCallStack => Ident -> EConstraint -> T ()
addInstDict di c = do
  ics <- expandDict (EVar di) c
  -- Type equalities are handled differently.
  let addeq [] = return []
      addeq ((_, _, _, EApp (EApp (EVar eq) t1) t2, _):is) | eq == identTypeEq = do addEqDict t1 t2; addeq is
      addeq (i:is) = (i :) <$> addeq is
  ics' <- addeq ics
  addInstTable ics'
  addArgDict di c

addEqDict :: EType -> EType -> T ()
addEqDict t1 t2 = do
  -- Normalize both sides (synonyms, families, uvars) before decomposing,
  -- so e.g. (b ~ a, F b ~ Int) and (F c ~ b, b ~ Int) both work (P1-1).
  t1n <- expandSynFam t1
  t2n <- expandSynFam t2
  is <- gets typeEqTable
  (is', feqs) <- addTypeEq t1n t2n is
  putTypeEqTable is'
  mapM_ addFamEq feqs
  -- A grown substitution may unlock stuck family givens, so re-normalize
  -- them whenever any family given is in scope.
  fes <- gets famEqTable
  unless (null fes) renormalizeFamEqs

-- Re-normalize stuck family givens against the current substitution.
-- Equations that reduce to plain type equalities are fed back into the
-- type equality table; the rest stay stuck.
renormalizeFamEqs :: T ()
renormalizeFamEqs = do
  fes <- gets famEqTable
  putFamEqTable []
  eqs <- gets typeEqTable
  mapM_ (readd eqs) fes
  where
    readd eqs (a, b) = do
      a' <- expandSynFam (normTypeEq eqs a)
      b' <- expandSynFam (normTypeEq eqs b)
      is <- gets typeEqTable
      (is', feqs) <- addTypeEq a' b' is
      putTypeEqTable is'
      mapM_ addFamEq feqs

-- Rewrite a type with the given equalities: variable equalities apply
-- via normTypeEq everywhere, stuck family givens apply as oriented
-- left-to-right syntactic rules.  A no-op when no family given is in
-- scope, so behavior without givens is unchanged.  The rewrite runs to
-- a fixpoint with an iteration bound (cyclic givens stop instead of
-- hanging); use sites that need symmetry check both orientations
-- separately (see matchFamGiven).
rewriteGivens :: EType -> T EType
rewriteGivens t = do
  fes <- gets famEqTable
  if null fes then return t
  else do
    eqs <- gets typeEqTable
    let norm = normTypeEq eqs
        orient (l, r) = do
          let l' = norm l
              r' = norm r
          fl <- famHeadedT l'
          if fl then return [(l', r')]
          else do
            fr <- famHeadedT r'
            if fr then return [(r', l')]
            else return []
    rawRules <- concat <$> mapM orient fes
    let rules = nubBy (\ (a, b) (c, d) -> eqEType a c && eqEType b d) rawRules
        loop 0 ty = return ty
        loop n ty =
          let ty' = rw ty
          in  if eqEType ty' ty then return ty else loop (n - 1) ty'
        rw ty =
          case norm ty of
            EApp f a -> rule (EApp (rw f) (rw a))
            ETuple es -> rule (ETuple (map rw es))
            EListish (LList es) -> rule (EListish (LList (map rw es)))
            ESign x k -> rule (ESign (rw x) (rw k))
            EParen x -> rule (EParen (rw x))
            EOper e ies -> rule (EOper (rw e) [(op, rw x) | (op, x) <- ies])
            -- Do not descend under binders; the rule sides are compared
            -- syntactically and must not capture bound variables.
            t0 -> rule t0
        rule ty' =
          case [ r | (l, r) <- rules, eqEType l ty' ] of
            (r : _) -> r
            [] -> ty'
    loop (length rules * 2 + 1) t

-- A given family equality discharges a goal in either orientation when
-- both sides agree after normalizing with the known type equalities, so
-- (F a ~ Int) solves F a ~ Int and Int ~ F a, and (b ~ a, F b ~ Int)
-- solves F a ~ Int (normalization rewrites F a to F b first).
matchFamGiven :: EType -> EType -> T Bool
matchFamGiven t1 t2 = do
  fes <- gets famEqTable
  if null fes then return False
  else do
    eqs <- gets typeEqTable
    let norm = normTypeEq eqs
        t1n = norm t1
        t2n = norm t2
        match (l, r) =
          let l' = norm l; r' = norm r
          in  (eqEType l' t1n && eqEType r' t2n) ||
              (eqEType l' t2n && eqEType r' t1n)
    return (any match fes)

-- Extend the type equality table with t1 ~ t2, returning stuck family
-- equalities separately. Both sides must already be normalized.
-- Never decomposes through a family-headed application (P0-2); nested
-- stuck family equalities are returned, never dropped (P1-1).
addTypeEq :: EType -> EType -> TypeEqTable -> T (TypeEqTable, [(EType, EType)])
addTypeEq t1 t2 aeqs = do
  let n1 = normTypeEq aeqs t1
      n2 = normTypeEq aeqs t2
      isVar = not . isConIdent
      addEq i t its = (i, t) : map (second $ subst [(i, t)]) its
  hn1 <- famHeadedT n1
  hn2 <- famHeadedT n2
  if n1 `eqEType` n2 then return (aeqs, [])
  else case (n1, n2) of
    (EVar i1, EVar i2) | isVar i1 && isVar i2 ->
      -- Always point the smaller variable at the bigger one.
      if i1 < i2 then return (addEq i2 n1 aeqs, [])
      else if i1 > i2 then return (addEq i1 n2 aeqs, [])
      else return (aeqs, [])
    (EVar i1, _) | isVar i1 ->
      if i1 `elem` freeTyVars [n2] then
        -- Cyclic: keep stuck when a family is involved (P1-1), else reject.
        if hn2 then return (aeqs, [(n1, n2)])
        else inconsistent n1 n2
      else return (addEq i1 n2 aeqs, [])
    (_, EVar i2) | isVar i2 ->
      if i2 `elem` freeTyVars [n1] then
        if hn1 then return (aeqs, [(n1, n2)])
        else inconsistent n1 n2
      else return (addEq i2 n1 aeqs, [])
    _ | hn1 || hn2 ->
      -- Stuck family application on either side: record, never
      -- decompose (P0-2). Same-headed non-injective families stop here.
      case (getAppM n1, getAppM n2) of
        (Just (h1, as1), Just (h2, as2)) | h1 == h2 -> do
          mfi <- findFam h1
          case mfi of
            -- Data families are injective: decompose. Type families never
            -- decompose here, even annotated-injective ones (P0-2).
            Just (_, fi) | famDecomposable fi ->
              if length as1 == length as2 then
                foldM step (aeqs, []) (zip as1 as2)
              else inconsistent n1 n2
            _ -> return (aeqs, [(n1, n2)])
        _ -> return (aeqs, [(n1, n2)])
      where
        step (eqs, fes) (x, y) = do
          (eqs', fes') <- addTypeEq x y eqs
          return (eqs', fes ++ fes')
    (EApp f1 a1, EApp f2 a2) -> do
      (aeqs1, fe1) <- addTypeEq f1 f2 aeqs
      (aeqs2, fe2) <- addTypeEq a1 a2 aeqs1
      return (aeqs2, fe1 ++ fe2)
    _ | n1 `eqEType` n2 -> return (aeqs, [])
      | otherwise -> inconsistent n1 n2
  where
    inconsistent a b = tcError (getSLoc t1) $
      "inconsistent type equality " ++ showEType a ++ " ~ " ++ showEType b

addMetaDict :: HasCallStack => Ident -> EConstraint -> T ()
addMetaDict i c = do
  ms <- gets metaTable
  putMetaTable ((i,c) : ms)

addArgDict :: HasCallStack => Ident -> EConstraint -> T ()
addArgDict i c = do
  ads <- gets argDicts
  putArgDicts ((i,c) : ads)

addPrimFixs :: FixTable -> FixTable
addPrimFixs =
  M.insert (mkIdent "Primitives.->") (AssocRight, -1) .
  M.insert (mkIdent "Primitives.=>") (AssocRight, -2)

-- r for 'realm', suggested by ChatGPT
rSort :: ESort
rSort = EVar (mkIdent "Primitives.Sort")

sKindKindKind :: EKind
sKindKindKind = sArrow sKind (sArrow sKind sKind)

kTypeTypeS :: EType
kTypeTypeS = kArrow kType kType

kTypeTypeTypeS :: EType
kTypeTypeTypeS = kArrow kType $ kArrow kType kType

-- E.g.
--  Kind :: Sort
primSortTable :: KindTable
primSortTable =
  let
    entry i s = Entry (EVar (mkIdentB i)) s
    qsorts = [
       -- The kinds are wired in (for now)
       (mkIdentB nameKind,       [entry nameKind rSort])
       ]
  in stFromList (map (first unQualIdent) qsorts) qsorts

-- E.g.
--  Type       :: Kind
--  Constraint :: Kind
--  (->)       :: Kind -> Kind -> Kind
primKindTable :: KindTable
primKindTable =
  let
    entry i k = Entry (EVar (mkIdentB i)) k
    qkinds = [
       -- The kinds are wired in (for now)
       (mkIdentB nameType,       [entry nameType sKind]),
       (mkIdentB nameConstraint, [entry nameConstraint sKind]),
       (mkIdentB nameSymbol,     [entry nameSymbol sKind]),
       (mkIdentB nameNat,        [entry nameNat sKind]),
       (identArrow,              [entry nameArrow sKindKindKind])
       ]
  in stFromList (map (first unQualIdent) qkinds) qkinds

-- E.g.
--  Bool  :: Type
--  Int   :: Type
--  (->)  :: Type -> Type -> Type
--  (=>)  :: forall k . Constraint -> k -> k
--  Maybe :: Type -> Type
primTypes :: [(Ident, [Entry])]
primTypes =
  let
    entry i = Entry (EVar i)
    k = mkIdent "k"
    kv = EVar k
    kk = IdKind k sKind
    -- Tuples are polykinded since they need to handle both Type and Constraint
    -- (,) :: forall k . k -> k -> k
    -- etc.
    tuple n =
      let
        i = tupleConstr builtinLoc n
      in  (i, [entry i $ EForall QExpl [kk] $ foldr kArrow kv (replicate n kv)])
    -- (=>) :: forall k . Constraint -> k -> k
    kImplies = EForall QExpl [kk] $ kConstraint `kArrow` (kv `kArrow` kv)
    -- (~) :: forall k . k -> k -> Constraint
    kTypeEqual = EForall QExpl [kk] $ kv `kArrow` (kv `kArrow` kConstraint)
  in
      [
       -- The function arrow et al are bothersome to define in Primitives, so keep them here.
       -- The fixity is set by addPrimFixs
       (mkIdentB "->",           [entry identArrow    kTypeTypeTypeS]),
       (mkIdentB "=>",           [entry identImplies  kImplies]),
       (mkIdentB "~",            [entry identTypeEq   kTypeEqual]),
       -- Primitives.hs uses the type [], and it's annoying to fix that.
       -- XXX should not be needed
       (identList,               [entry identList     kTypeTypeS]),
       (mkIdentB "[]",           [entry identList     kTypeTypeS]),
       (mkIdentB "\x2192",       [entry identArrow    kTypeTypeTypeS]),  -- ->
       (mkIdentB "\x21d2",       [entry identImplies  kImplies])         -- =>
      ] ++
      map tuple (0 : enumFromTo 2 maxTuple)

-- E.g.
--  True :: Bool
--  (&&) :: Bool -> Bool
--  Just :: forall a . a -> Maybe a
--  ,    :: forall a b . a -> b -> (a,b)
primValues :: [(Ident, [Entry])]
primValues =
  let
    idk i = IdKind (mkIdent ("a" ++ show (i::Int))) kType
    tuple n =
      let
        c = tupleConstr builtinLoc n
        vks = [idk i | i <- enumFromTo 1 n]
        ts = map tVarK vks
        r = tApps c ts
      in  (c, [Entry (ECon $ ConData [(c, n)] c []) $ EForall QExpl vks $ EForall QExpl [] $ foldr tArrow r ts ])
    tyCons = EForall QExpl [ka] $ EForall QExpl [] $ a `tArrow` la `tArrow` la
    tyNil = EForall QExpl [ka] $ EForall QExpl [] la
    ka = idk 1
    a = tVarK ka
    la = tApp (EVar identList) a
  in  [(mkIdentB ":",  [Entry conCons tyCons])
      ,(mkIdentB "[]", [Entry conNil  tyNil])] ++
      map tuple (0 : enumFromTo 2 maxTuple)

-- Promoted counterparts of the primitive constructors (e.g. '[], ':, tuples).
primPromotedTypes :: [(Ident, [Entry])]
primPromotedTypes =
  [ (p, [Entry (EVar p) (promConKind t)])
  | (i, es) <- primValues, Entry _ t <- es,
    not (isPromotedIdent i), isConIdent i,
    let p = promIdent i ]

-- Unqualified names covered by primPromotedTypes, so imports do not add
-- colliding unqualified promoted entries (see promUsyms).
primPromotedNames :: [String]
primPromotedNames = [ unIdent (unQualIdent p) | (p, _) <- primPromotedTypes ]

kArrow :: EKind -> EKind -> EKind
kArrow = tArrow

sArrow :: ESort -> ESort -> ESort
sArrow = tArrow

setUVar :: TRef -> EType -> T ()
setUVar r1 (EUVar r2) | r1 <= r2 = error "setUVar"
setUVar i t = modify $ \ ts -> ts{ uvarSubst = IM.insert i t (uvarSubst ts) }

getUVar :: Int -> T (Maybe EType)
getUVar i = gets (IM.lookup i . uvarSubst)

munify :: HasCallStack =>
          SLoc -> Expected -> EType -> T ()
munify loc (Infer r) b = tSetRefType loc r b
munify loc (Check a) b = unify loc b a

-- Expand type synonyms, but keep location info
expandSynLoc :: EType -> T EType
expandSynLoc at = setSLocExpr (getSLoc at) <$> expandSyn at

-- Synonyms are expanded after kind checking.
-- There should be no synonyms in any of the symbol tables (except synTable).
expandSyn :: HasCallStack =>
             EType -> T EType
--expandSyn at | trace ("expandSyn: " ++ show at) False = undefined
expandSyn at = do
  syns <- gets synTable
  let
    rt = expandSyn' syns at
    -- Check that there are no unexpanded synonyms left
    chk (EApp f a) = do chk f; chk a
    chk (EVar i) =
      case M.lookup i syns of
        Nothing -> return ()
        _ -> tcError (getSLoc i) $ "bad synonym use: " ++ showIdent i ++ " in " ++ showEType at
    chk (EUVar _) = return ()
    chk (EForall _ _ t) = chk t
    chk (ELit _ _) = return ()
    chk _ = impossible
  chk rt
  return rt


mapEType :: (EType -> EType) -> EType -> EType
mapEType fn = rec
  where
    rec (EApp f a) = EApp (rec f) (rec a)
    rec (ESign t k) = ESign (rec t) k
    rec (EForall b iks t) = EForall b iks (rec t)
    rec t = fn t

--------------------------------------------------
-- Type and data families: matching and reduction.
-- Families live in a dedicated table with a proper ADT (see FamInfo in
-- MicroHs.TCMonad), never string-encoded inside SynTable.

-- Total budget for one top-level family reduction. The budget is threaded
-- through the whole traversal and never duplicated across branches, so it
-- bounds the total number of reduction steps; exhaustion is a clean error,
-- never a silent half-expanded type (P0-6).
famFuelLimit :: Int
famFuelLimit = 1000

-- The family table is keyed by qualified name (regHead/tcTypeFam/
-- registerTypeInst all insert under qualIdent mn), but uses are written
-- as-written in the defining module (usually unqualified). Resolve
-- as-written, then module-qualified, exactly like lookupFam, so F Int
-- finds the TypeFam.F entry. Pure lookups that only try the as-written
-- key silently miss same-module families and treat F Int as rigid.
famLookup :: HasCallStack => M.Map FamInfo -> Ident -> Ident -> Maybe (Ident, FamInfo)
famLookup ft mn h =
  case M.lookup h ft of
    Just fi -> Just (h, fi)
    Nothing | qualOf h == mkIdent "" -> (,) q <$> M.lookup q ft
            | otherwise -> Nothing
  where q = qualIdent mn h

-- Non-failing family lookup in the current module's naming.
findFam :: HasCallStack => Ident -> T (Maybe (Ident, FamInfo))
findFam h = do
  ft <- gets famTable
  mn <- gets moduleName
  return (famLookup ft mn h)

-- Module-aware family-head test for use sites (cf. lookupFam).
isFamConT :: HasCallStack => Ident -> T Bool
isFamConT h = isJust <$> findFam h

-- Module-aware stuck-family test for use sites.
famHeadedT :: HasCallStack => EType -> T Bool
famHeadedT t =
  case getAppM t of
    Just (h, _) -> isFamConT h
    Nothing -> return False

-- Three-valued equation match. MatchMaybe means "blocked": the argument is
-- not yet refined enough (meta-variable, stuck family application, or
-- higher-kinded variable head), so no equation may be skipped or committed
-- to on the basis of this comparison.
data MatchResult = MatchSubst [(Ident, EType)] | MatchMaybe | MatchApart
  deriving (Show)

-- Merging two substitutions from one equation match.  Apart means two
-- bindings of the same variable can never become equal, so the equation
-- can never match.  Blocked means they still might (a unification
-- variable, a stuck family application, or a rigid variable is involved),
-- so the equation stays stuck instead of being wrongly skipped.
data MergeRes = MergeApart | MergeBlocked | MergeOK [(Ident, EType)]

combineMatch :: (Ident -> Bool) -> MatchResult -> MatchResult -> MatchResult
combineMatch _ MatchApart _ = MatchApart
combineMatch _ _ MatchApart = MatchApart
combineMatch _ MatchMaybe _ = MatchMaybe
combineMatch _ _ MatchMaybe = MatchMaybe
combineMatch isFam (MatchSubst s1) (MatchSubst s2) =
  case mergeSubst isFam s1 s2 of
    MergeApart -> MatchApart
    MergeBlocked -> MatchMaybe
    MergeOK s -> MatchSubst s

mergeSubst :: (Ident -> Bool) -> [(Ident, EType)] -> [(Ident, EType)] -> MergeRes
mergeSubst isFam s1 s2 = go False s1 s2
  where
    go blocked acc [] = if blocked then MergeBlocked else MergeOK acc
    go blocked acc ((v, t) : rest) =
      case lookup v acc of
        Nothing -> go blocked ((v, t) : acc) rest
        Just t'
          | eqEType t t' -> go blocked acc rest
          | apartTypes isFam t t' -> MergeApart
          -- Conflicting but not definitely apart: keep both bindings
          -- (later pairs still compare against them) and block.
          | otherwise -> go True ((v, t) : acc) rest

-- Structural apartness for nonlinear equations: True only when the two
-- types can never become equal.  Anything involving a unification
-- variable, a stuck family application, a rigid variable, or two
-- distinct rigid variables blocks instead: a given equality (applied
-- before matching) or a future refinement may still equate them.
apartTypes :: (Ident -> Bool) -> EType -> EType -> Bool
apartTypes isFam t1 t2 = go (strip t1) (strip t2)
  where
    strip (ESign t _) = strip t
    strip (EParen t) = strip t
    strip t = t
    go a b | eqEType a b = False
    go (EUVar _) _ = False
    go _ (EUVar _) = False
    go (EVar v1) (EVar v2)
      | isFam v1 || isFam v2 = False
      | isConIdent v1 && isConIdent v2 = True
      | otherwise = False
    go (EVar v) t | isFam v || not (isConIdent v) = False
                  | otherwise = conHeadApart t
    go t (EVar v) | isFam v || not (isConIdent v) = False
                  | otherwise = conHeadApart t
    go (EListish (LList as)) (EListish (LList bs))
      | length as == length bs = any (uncurry (apartTypes isFam)) (zip as bs)
      | otherwise = True
    go a b =
      case (appHead a, appHead b) of
        (Just (h1, as1), Just (h2, as2))
          | isFam h1 || isFam h2 -> False
          | h1 == h2 && isConIdent h1 && length as1 == length as2 ->
              any (uncurry (apartTypes isFam)) (zip as1 as2)
          | h1 == h2 -> False
          | isConIdent h1 && isConIdent h2 -> True
          | otherwise -> False
        _ -> False
    -- A nullary constructor (e.g. Int) is apart from anything headed by
    -- a different constructor, a literal, or a tuple/list; a variable,
    -- unification variable, or stuck/forall/operator-headed type blocks.
    conHeadApart t =
      case strip t of
        EUVar _ -> False
        EVar w | isFam w -> False
               | otherwise -> True
        ELit _ _ -> True
        ETuple _ -> True
        EListish _ -> True
        EForall _ _ _ -> False
        EOper _ _ -> False
        ECon _ -> True
        _ | Just (h, _) <- appHead t ->
              isConIdent h && not (isFam h)
          | otherwise -> False
    -- Head of an application chain, with tuple tags as heads so that
    -- same-shape tuples compare pointwise and tuple-vs-application is
    -- apart.  (Type-level lists are compared structurally above.)
    appHead t =
      case getAppM t of
        Just h -> Just h
        Nothing ->
          case strip t of
            ETuple es -> Just (tupleConstr (getSLoc t) (length es), es)
            _ -> Nothing

-- isFam identifies stuck family heads in the current module's naming
-- (see famLookup). A stuck family argument blocks matching: no equation
-- may be skipped or committed to on the basis of comparing against it.
matchList :: (Ident -> Bool) -> [Ident] -> [EType] -> [EType] -> MatchResult
matchList _ _ [] [] = MatchSubst []
matchList isFam pvs (p:ps) (a:as) = combineMatch isFam (matchOne isFam pvs p a) (matchList isFam pvs ps as)
matchList _ _ _ _ = MatchApart

-- One-way match of a single equation pattern against a (reduced) argument.
-- Pattern variables in pvs bind; anything else rigid must agree.
-- When in doubt return MatchMaybe (stuck), never MatchApart, unless the two
-- sides have definitely-incompatible rigid heads.
matchOne :: (Ident -> Bool) -> [Ident] -> EType -> EType -> MatchResult
matchOne isFam pvs pat arg =
  case pat of
    EVar v | v `elem` pvs -> MatchSubst [(v, arg)]
    EVar v | isConIdent v ->
      -- A constructor pattern only matches the same constructor.  A
      -- stuck family head or a rigid variable blocks (it may still
      -- become this constructor); anything else is apart.
      case arg of
        EVar w | w == v -> MatchSubst []
               | isFam w -> MatchMaybe
               | isConIdent w -> MatchApart
               | otherwise -> MatchMaybe
        _ | Just (h, as) <- getAppM arg ->
                if h == v then
                  -- Nullary pattern never matches an applied constructor (P0-7).
                  if null as then MatchSubst [] else MatchApart
                else if isFam h then MatchMaybe
                else if isConIdent h then MatchApart
                else MatchMaybe
          | otherwise ->
              case arg of
                -- A nullary constructor never matches a type literal (P0-7).
                ELit _ _ -> MatchApart
                EUVar _ -> MatchMaybe
                ESign t _ -> matchOne isFam pvs pat t
                EParen t -> matchOne isFam pvs pat t
                _ -> MatchMaybe
    EVar v ->
      -- Rigid non-constructor variable (or kind variable): an equal
      -- variable matches; a stuck family head or another rigid variable
      -- blocks (a given equality may still equate them); a constructor
      -- is apart.
      case arg of
        EVar w | v == w -> MatchSubst []
               | isFam w -> MatchMaybe
               | isConIdent w -> MatchApart
               | otherwise -> MatchMaybe
        EUVar _ -> MatchMaybe
        _ -> MatchMaybe
    EApp _ _ ->
      case arg of
        EApp _ _ ->
          case (getAppM pat, getAppM arg) of
            (Just (ph, pas), Just (ah, aas))
              | ph `elem` pvs ->
                  -- Higher-kinded pattern variable: bind the head to the
                  -- argument head applied to any surplus leading
                  -- arguments, match the rest pointwise.  A stuck family
                  -- head blocks (it may still reduce).
                  if isFam ah then MatchMaybe
                  else if length aas >= length pas then
                    let (leading, trailing) = splitAt (length aas - length pas) aas
                    in  combineMatch isFam (MatchSubst [(ph, eApps (EVar ah) leading)])
                                       (matchList isFam pvs pas trailing)
                  else MatchMaybe
              | isFam ph || isFam ah -> MatchMaybe
              | isConIdent ph && isConIdent ah ->
                  if ph == ah && length pas == length aas then matchList isFam pvs pas aas
                  else MatchApart
              | otherwise -> MatchMaybe
            _ -> MatchMaybe
        EVar ah
          | ah `elem` pvs -> MatchMaybe
          | isFam ah -> MatchMaybe
          | isConIdent ah ->
              -- Applied pattern against a rigid variable: apart only when the
              -- pattern head is itself a rigid constructor (P0-7).
              case getAppM pat of
                Just (ph, _) | isFam ph -> MatchMaybe
                             | isConIdent ph -> MatchApart
                _ -> MatchMaybe
          | otherwise -> MatchMaybe
        EUVar _ -> MatchMaybe
        ESign t _ -> matchOne isFam pvs pat t
        EParen t -> matchOne isFam pvs pat t
        _ -> MatchMaybe
    ELit _ l ->
      case arg of
        ELit _ l' -> if l == l' then MatchSubst [] else MatchApart
        EUVar _ -> MatchMaybe
        EVar w | isFam w -> MatchMaybe
               | isConIdent w -> MatchApart
               | otherwise -> MatchMaybe
        _ | isBlockedArg isFam arg -> MatchMaybe
          | otherwise -> MatchApart
    ETuple ps ->
      case arg of
        ETuple as | length ps == length as -> matchList isFam pvs ps as
                  | otherwise -> MatchApart
        EUVar _ -> MatchMaybe
        _ | isBlockedArg isFam arg -> MatchMaybe
          | otherwise -> MatchApart
    EListish (LList ps) ->
      case arg of
        EListish (LList as) | length ps == length as -> matchList isFam pvs ps as
                            | otherwise -> MatchApart
        EUVar _ -> MatchMaybe
        _ | isBlockedArg isFam arg -> MatchMaybe
          | otherwise -> MatchApart
    ESign t _ -> matchOne isFam pvs t arg
    EParen t -> matchOne isFam pvs t arg
    EForall _ _ _ -> MatchMaybe
    EUVar _ -> MatchMaybe
    EOper _ _ -> MatchMaybe
    ECon _ -> MatchApart
    _ -> MatchMaybe

-- Blocked argument: the head is not a rigid constructor, so a literal,
-- tuple, or list pattern can still match it after refinement (P0-7).
-- Type literals are never blocked; stuck families and variables are.
isBlockedArg :: (Ident -> Bool) -> EType -> Bool
isBlockedArg isFam t =
  case getAppM t of
    Just (h, _) -> isFam h || not (isConIdent h)
    Nothing ->
      case t of
        EUVar _ -> True
        ELit _ _ -> False
        ETuple _ -> False
        EListish _ -> False
        ESign s _ -> isBlockedArg isFam s
        EParen s -> isBlockedArg isFam s
        EForall _ _ _ -> True
        EOper _ _ -> True
        _ -> True

-- Try the equations of one family against an argument list.
-- Returns Just rhs when the application definitely reduces, Nothing when
-- stuck (no match, blocked, or ambiguous/conflicting overlap, which is
-- never guessed).
matchFamEqn :: Ident -> [EType] -> T (Maybe EType)
matchFamEqn fam args = do
  ft <- gets famTable
  mn <- gets moduleName
  args' <- mapM derefUVar args
  case famLookup ft mn fam of
    Nothing -> return Nothing
    Just (_, fi)
      | length args' < famArity fi -> return Nothing
      | length args' > famArity fi -> do
          mhead <- matchFamEqn fam (take (famArity fi) args')
          case mhead of
            Nothing -> return Nothing
            Just h -> return (Just (eApps h (drop (famArity fi) args')))
      | otherwise ->
          let isFam h = isJust (famLookup ft mn h)
          in case baseFamFlavor fi of
            ClosedTypeFam -> matchClosed isFam args' (famEqns fi)
            _ -> matchOpen isFam args' (famEqns fi)
  where
    matchEqn isFam args eqn = do
      -- Freshen the equation variables to globally fresh rigid names and
      -- match the raw patterns directly (one-way matching binds pattern
      -- variables; no substitution into the patterns is needed).
      -- Freshness is required because Ident equality is name-based:
      -- reusing the stored names could capture a same-named rigid
      -- variable in the arguments.  Fresh unification variables must NOT
      -- be used: every pattern variable would hit EUVar and block, which
      -- broke 100% of polymorphic equations.
      sub <- mapM (\ (IdKind v _) -> do
                     v' <- newIdent (getSLoc v) (unIdent v)
                     return (v, EVar v')) (famEqnVars eqn)
      let pvs   = [ v' | (_, EVar v') <- sub ]
          pats' = map (subst sub) (famEqnPats eqn)
          rhs'  = subst sub (famEqnRhs eqn)
      return (rhs', matchList isFam pvs pats' args)
    matchClosed _ _ [] = return Nothing
    matchClosed isFam args (eqn : eqns) = do
      (rhs, r) <- matchEqn isFam args eqn
      case r of
        MatchApart -> matchClosed isFam args eqns
        MatchSubst s -> return (Just (subst s rhs))
        -- Blocked: a later equation might apply after refinement (P0-5).
        MatchMaybe -> return Nothing
    matchOpen isFam args eqns = do
      rs <- mapM (matchEqn isFam args) eqns
      let blocked = any (isMaybe . snd) rs
          hits = [ (rhs, s) | (rhs, MatchSubst s) <- rs ]
      if blocked then return Nothing
        else case hits of
               [] -> return Nothing
               (rhs0, s0) : rest ->
                 let r0 = subst s0 rhs0
                 in  if all (\ (rhs, s) -> eqEType r0 (subst s rhs)) rest
                     then return (Just r0)
                     -- Conflicting overlap: stuck, never guess (P0-4/P0-5).
                     else return Nothing
    isMaybe MatchMaybe = True
    isMaybe _ = False

-- Reduce family applications anywhere in a type, threading one total step
-- budget through the whole traversal (never duplicated across branches).
redFam :: Int -> EType -> T (EType, Int)
redFam fuel ty
  | fuel <= 0 = tcError (getSLoc ty) "type family reduction stack overflow"
  | otherwise =
      case ty of
        EApp f a -> do
          (f', fuel1) <- redFam fuel f
          (a', fuel2) <- redFam fuel1 a
          tryHead fuel2 (EApp f' a')
        EForall b iks t -> do
          (t', fuel') <- redFam fuel t
          return (EForall b iks t', fuel')
        ESign t k -> do
          (t', fuel') <- redFam fuel t
          return (ESign t' k, fuel')
        EParen t -> do
          (t', fuel') <- redFam fuel t
          return (EParen t', fuel')
        ETuple es -> do
          (es', fuel') <- redList fuel es
          return (ETuple es', fuel')
        EListish (LList es) -> do
          (es', fuel') <- redList fuel es
          return (EListish (LList es'), fuel')
        EOper e ies -> do
          (e', fuel1) <- redFam fuel e
          (ies', fuel2) <- redIes fuel1 ies
          return (EOper e' ies', fuel2)
        -- A bare identifier may be a nullary type family (e.g.
        -- type instance Unit = A); give tryHead a chance to reduce it.
        EVar _ -> tryHead fuel ty
        _ -> return (ty, fuel)
  where
    redList fl [] = return ([], fl)
    redList fl (x : xs) = do
      (x', fl1) <- redFam fl x
      (xs', fl2) <- redList fl1 xs
      return (x' : xs', fl2)
    redIes fl [] = return ([], fl)
    redIes fl ((op, e) : ies) = do
      (e', fl1) <- redFam fl e
      (ies', fl2) <- redIes fl1 ies
      return ((op, e') : ies', fl2)
    tryHead fl t =
      case getAppM t of
        Just (h, args) -> do
          mfi <- findFam h
          case mfi of
            Just (_, fi) | length args >= famArity fi -> do
              mred <- matchFamEqn h args
              case mred of
                -- One reduction step consumed; keep reducing the result.
                Just rhs -> redFam (fl - 1) rhs
                Nothing -> return (t, fl)
            _ -> return (t, fl)
        Nothing -> return (t, fl)

-- Fully expand synonyms and reduce families, with a total step budget.
-- Exhaustion raises a clean error, never a silent partial type (P0-6).
-- The fuel budget is threaded through the whole loop: each outer
-- iteration continues with the fuel left over from the previous one, so
-- a synonym/family cycle (e.g. type S a = F a with F A = S A) cannot
-- loop forever by resetting the budget on every iteration.
expandSynFam :: EType -> T EType
expandSynFam t = do
  ft <- gets famTable
  t0 <- expandSyn t
  -- Fast path: no families declared, so no reduction can apply.
  -- Avoids a full redFam traversal (with map lookups) on every type.
  if M.null ft then return t0
  else expandSynFamFuel famFuelLimit t0

expandSynFamFuel :: Int -> EType -> T EType
expandSynFamFuel fuel t = do
  -- redFam consumes at least one fuel per reduction, and returns the
  -- type unchanged when nothing reduces.  Given equalities are rewritten
  -- between rounds because they can reveal new reductions (and vice
  -- versa).  A round with no family reduction but a changed rewrite
  -- consumes one fuel, so cyclic givens terminate instead of hanging.
  (t1, fuel') <- redFam fuel t
  t2 <- rewriteGivens t1
  t3 <- expandSyn t2
  if eqEType t3 t then return t3
  else if fuel' < fuel then expandSynFamFuel fuel' t3
  else if fuel > 0 && not (eqEType t3 t1) then expandSynFamFuel (fuel - 1) t3
  else return t3

derefUVar :: EType -> T EType
derefUVar at =
  case at of
    EApp f a -> do
      fx <- derefUVar f
      ax <- derefUVar a
      return $ EApp fx ax
    EUVar i -> do
      mt <- getUVar i
      case mt of
        Nothing -> return at
        Just t -> do
          t' <- derefUVar t
          setUVar i t'
          return t'
    EVar _ -> return at
    ESign t k -> flip ESign k <$> derefUVar t
    EForall b iks t -> EForall b <$> iks' <*> derefUVar t
      where iks' = mapM (\ (IdKind i k) -> IdKind i <$> derefUVar k) iks
    ELit _ (LStr _) -> return at
    ELit _ (LInteger _) -> return at
    _ -> impossible

tcErrorTK :: HasCallStack =>
             SLoc -> String -> T ()
tcErrorTK loc msg = do
  tcm <- gets tcMode
  tcError loc $ msgTCMode' tcm ++ ": " ++ msg

-- For error messages
msgTCMode :: TCMode -> String
msgTCMode TCExpr = "value"
msgTCMode TCType = "type"
msgTCMode TCKind = "kind"
msgTCMode TCSort = "sort"

msgTCMode' :: TCMode -> String
msgTCMode' TCExpr = "type"
msgTCMode' TCType = "kind"
msgTCMode' TCKind = "sort"
msgTCMode' TCSort = "realm"

-- The convention is  unify loc actual expected.
-- The original pair is carried along so that a mismatch deep inside
-- a type is reported in terms of the whole types.
unify :: HasCallStack =>
         SLoc -> EType -> EType -> T ()
unify loc a b = unifyR loc (a, b) a b

type Orig = (EType, EType)   -- (actual, expected) as given to unify

unifyR :: HasCallStack =>
          SLoc -> Orig -> EType -> EType -> T ()
unifyR _   _ (EVar x1)    (EVar x2)      | x1 == x2  = return ()
unifyR loc o t1@(EApp f1 a1) t2@(EApp f2 a2) = do
  ft <- gets famTable
  -- Fast path: no families declared, so family checks (getAppM traversals
  -- plus map lookups on every EApp) cannot apply. Restore upstream O(1)
  -- structural recursion; keeps Prelude builds from going quadratic.
  if M.null ft then
    do { unifyR loc o f1 f2; unifyR loc o a1 a2 }
  else do
    mfi1 <- case getAppM t1 of
      Just (h1, _) -> findFam h1
      Nothing -> return Nothing
    hh2 <- famHeadedT t2
    case (getAppM t1, getAppM t2) of
      (Just (h1, as1), Just (h2, as2))
        | h1 == h2, Just (_, fi) <- mfi1, not (famDecomposable fi) ->
            if length as1 > famArity fi && length as2 > famArity fi
              then do
                -- A reduced family may erase the extra arguments. Split
                -- the applications only if both saturated heads stay stuck.
                r1 <- derefUVar t1 >>= expandSynFam
                r2 <- derefUVar t2 >>= expandSynFam
                if eqEType r1 t1 && eqEType r2 t2
                  then do { unifyR loc o f1 f2; unifyR loc o a1 a2 }
                  else unifyR loc o r1 r2
              else unifyStuck loc o t1 t2
        | h1 == h2, length as1 == length as2 ->
            mapM_ (\ (x, y) -> unifyR loc o x y) (zip as1 as2)
        | h1 == h2 -> unifyStuck loc o t1 t2
        | otherwise ->
            -- Different heads: defer the whole constraint when a family is
            -- involved (it may still reduce); otherwise split as before.
            if isJust mfi1 || hh2 then unifyStuck loc o t1 t2
            else do { unifyR loc o f1 f2; unifyR loc o a1 a2 }
      _ -> do { unifyR loc o f1 f2; unifyR loc o a1 a2 }
unifyR loc o t1@(EUVar r1) t2@(EUVar r2) | r1 < r2   = unifyVar loc o r2 t1   -- always make higher
                                         | r1 > r2   = unifyVar loc o r1 t2   --   TRefs point to lower
                                         | otherwise = return ()
unifyR loc o (EUVar r1)   t2                         = unifyVar loc o r1 t2
unifyR loc o t1           (EUVar r2)                 = unifyVar loc o r2 t1
unifyR loc o t1           t2                         = do
  tcm <- gets tcMode
  eqs <- gets typeEqTable
  hh1 <- famHeadedT t1
  hh2 <- famHeadedT t2
  case tcm of
    -- Defer to constraint solver, unless this is a definite mismatch
    -- that no given equality could resolve. Anything family-headed may
    -- still reduce, so it always defers (P0-2).
    TCExpr | not (null eqs) || hh1 || hh2 || not (rigidClash t1 t2) -> addEqConstraint loc t1 t2
    TCExpr -> mismatchError loc o
    _ -> do
      -- Kind (and sort) equalities: reduce families before deciding.
      t1' <- expandSynFam t1
      t2' <- expandSynFam t2
      if eqEType t1' t2' then return () else mismatchError loc o

-- Only data families (injective in all parameters) decompose in unifyR.
-- Open and closed type families never decompose here, even when annotated
-- injective: improvement goes through the solver (tryFamInjImprove), which
-- checks apartness properly.
famDecomposable :: FamInfo -> Bool
famDecomposable fi = case baseFamFlavor fi of
  DataFamily -> True
  _ -> False

-- A constraint involving a stuck family application: in TCExpr defer the
-- whole constraint to the solver; elsewhere reduce and decide.
unifyStuck :: HasCallStack => SLoc -> Orig -> EType -> EType -> T ()
unifyStuck loc o t1 t2 = do
  tcm <- gets tcMode
  case tcm of
    TCExpr -> addEqConstraint loc t1 t2
    _ -> do
      t1' <- expandSynFam t1
      t2' <- expandSynFam t2
      if eqEType t1' t2' then return () else mismatchError loc o

-- Two types with different rigid heads (or arities) can never unify.
rigidClash :: EType -> EType -> Bool
rigidClash t1 t2 =
  case (getAppM t1, getAppM t2) of
    (Just (c1, as1), Just (c2, as2)) -> c1 /= c2 || length as1 /= length as2
    _                                -> False

mismatchError :: HasCallStack => SLoc -> Orig -> T a
mismatchError loc (actual, expected) = do
  tcm <- gets tcMode
  (a, e) <- niceTypes2 actual expected
  throw $ MhsTypeError loc (msgTCMode' tcm) (showTypeUser a) (showTypeUser e)

unifyVar :: HasCallStack =>
            SLoc -> Orig -> TRef -> EType -> T ()
unifyVar loc o r t = do
  mt <- getUVar r
--  tcTrace $ "unifyVar: " ++ show (r,t)
  case mt of
    Nothing -> unifyUnboundVar loc o r t
    Just t' -> unifyR loc o t' t

-- Unify an unbount tyvar r1 with the type at2
unifyUnboundVar :: HasCallStack =>
                   SLoc -> Orig -> TRef -> EType -> T ()
unifyUnboundVar loc o r1 at2@(EUVar r2) = do
  -- We know r1 /= r2
  mt2 <- getUVar r2
  case mt2 of
    Nothing ->
      -- Both are tyvars.  Always point later tyvars towards earlier ones.
      -- There generaliation step in tcBindGrp relies on this.
      if r1 > r2 then
        setUVar r1 at2
      else
        setUVar r2 (EUVar r1)
    Just t2 -> unifyR loc o (EUVar r1) t2
unifyUnboundVar loc _ r1 t2 = do
  vs <- getMetaTyVars [t2]
  if r1 `elem` vs then do
    (a, b) <- niceTypes2 (EUVar r1) t2
    tcError loc $ "occurs check: cannot construct the infinite type: " ++ showTypeUser a ++ " ~ " ++ showTypeUser b
   else
    setUVar r1 t2

-----------------------------------------
-- Error message support

-- Show a type for the user, with String instead of [Char].
showTypeUser :: EType -> String
showTypeUser = sub . showEType
  where
    sub ('#' : s) | (_:_, r) <- span isDigit s = sub r    -- drop skolem uniques, a#12 shows as a
    sub (c : s) = c : sub s
    sub [] = []

-- Dereference and give unification variables readable names.
niceTypes :: [EType] -> T [EType]
niceTypes ts = do
  ts' <- mapM derefUVar ts
  let vs = nub (concatMap uvarsOf ts')
      used = concatMap allVarsExpr ts'
      names = [ n | n <- map (:[]) ['a'..'z'] ++ [ 't' : show k | k <- [1::Int ..] ], mkIdent n `notElem` used ]
      sub = zip vs names
      go (EUVar i) | Just n <- lookup i sub = EVar (mkIdent n)
      go (EApp f a) = EApp (go f) (go a)
      go (EForall b iks t) = EForall b iks (go t)
      go (ESign t k) = ESign (go t) k
      go t = t
  return (map go ts')

niceTypes2 :: EType -> EType -> T (EType, EType)
niceTypes2 a b = do
  ts <- niceTypes [a, b]
  case ts of
    [a', b'] -> return (a', b')
    _        -> impossible

uvarsOf :: EType -> [Int]
uvarsOf (EUVar i) = [i]
uvarsOf (EApp f a) = uvarsOf f ++ uvarsOf a
uvarsOf (EForall _ _ t) = uvarsOf t
uvarsOf (ESign t _) = uvarsOf t
uvarsOf _ = []

-- Reset unification map
tcReset :: T ()
tcReset = modify $ \ ts -> ts{ uvarSubst = IM.empty }

newUVar :: T EType
newUVar = EUVar <$> newUniq

tLookup :: HasCallStack =>
           String -> Ident -> T (Expr, EType)
tLookup msg i = do
  env <- gets valueTable
  case stLookup msg i env of
    Right (Entry e s) -> return (setSLocExpr (getSLoc i) e, s)
    Left            e -> throw e

tLookupV :: HasCallStack =>
           Ident -> T (Expr, EType)
tLookupV i = do
  tcm <- gets tcMode
  env <- gets valueTable
  let sloc e = setSLocExpr (getSLoc i) e
  case stLookupST i env of
    STOne (Entry e s) -> return (sloc e, s)
    -- If the identifier is ambiguous we use a pretty gruesome hack:
    -- if there is only one hit that is not a record getter, we use that.
    -- This allows ordinary functions/methods to have the same name as a
    -- field, and they will be preferred.
    STMany es | [Entry e s] <- filter (\ (Entry e' _) -> not (isGetExpr e')) es -> return (sloc e, s)
    -- In type mode an unticked constructor resolves to its promoted
    -- counterpart (DataKinds), e.g. Con -> 'Con.
    STNone | tcm == TCType && not (isPromotedIdent i) && isConIdent i ->
      case stLookupST (promLookupIdent i) env of
        STOne (Entry e s) -> return (sloc e, s)
        STMany es | [Entry e s] <- nub es -> return (sloc e, s)
        _ -> tLookup (msgTCMode tcm) i
    STNone | tcm == TCKind && isConIdent i -> do
      types <- gets typeTable
      case stLookupST i types of
        STOne (Entry e k) -> do
          (ks, r) <- getArrows . dropForall <$> derefUVar k
          if eqEType r kType && all (eqEType kType) ks then
            return (sloc e, foldr (const (sArrow sKind)) sKind ks)
          else tLookup (msgTCMode tcm) i
        _ -> tLookup (msgTCMode tcm) i
    _ -> tLookup (msgTCMode tcm) i       -- generate the error normally

tInst :: HasCallStack => Expr -> EType -> T (Expr, EType)
--tInst ae t | trace ("tInst: " ++ show (ae, t)) False = undefined
tInst ae (EForall _ vks t) = do
  t' <- tInstForall vks t
  tInst ae t'
tInst ae at | Just (ctx, t) <- getImplies at = do
  --tcTrace $ "tInst: addConstraint: " ++ show ae ++ ", " ++ show d ++ " :: " ++ show ctx
{-
  if eqExpr ae eCannotHappen then
    -- XXX Gruesome hack.  This avoids adding constraints in cases like
    --  (C a => a) -> T `subsCheck` b
    undefined
    --tInst ae t
   else do
-}
    d <- newDict (getSLoc ae) ctx
    tInst (EApp ae d) t
tInst ae at = return (ae, at)

tInstForall :: [IdKind] -> EType -> T EType
tInstForall vks t =
  if null vks then
    return t
  else do
    let vs = map idKindIdent vks
    us <- mapM (const newUVar) vks
    return (subst (zip vs us) t)

tInst' :: EType -> T EType
tInst' (EForall _ vks t) = tInstForall vks t
tInst' t = return t

extValE :: HasCallStack =>
           Ident -> EType -> Expr -> T ()
extValE i t e = do
  venv <- gets valueTable
  putValueTable (stInsertLcl i (Entry e t) venv)

-- Extend the global symbol table with i = e :: t
-- Add both qualified and unqualified versions of i.
extValETop :: HasCallStack =>
              Ident -> EType -> Expr -> T ()
extValETop i t e = do
  mn <- gets moduleName
  venv <- gets valueTable
  t' <- expandSyn t                 -- expand type synonyms before entering the symbol table
--  when (show i == "mkTyCon") $ traceM (show "extValETop " ++ show (i, t, t'))
  let qi = qualIdent mn i
      venv'  = stInsertGlbQ qi [Entry e t'] venv
      venv'' = stInsertGlbU  i [Entry e t'] venv'
  putValueTable venv''

-- Extend symbol table with i::t.
-- The translation for i will be the qualified name.
-- Add both qualified and unqualified versions of i.
extValQTop :: HasCallStack =>
              Ident -> EType -> T ()
extValQTop i t = do
  mn <- gets moduleName
  extValETop i t (EVar (qualIdent mn i))

extVal :: HasCallStack =>
          Ident -> EType -> T ()
extVal i t = extValE i t $ EVar i

extVals :: HasCallStack =>
           [(Ident, EType)] -> T ()
extVals = mapM_ (uncurry extVal)

extTyp :: Ident -> EKind -> T ()
extTyp i k = extTypE i k (EVar i)

extTypE :: Ident -> EKind -> EType -> T ()
extTypE i k t = do
  tenv <- gets typeTable
  putTypeTable (stInsertLcl i (Entry t k) tenv)

extTyps :: [(Ident, EType)] -> T ()
extTyps = mapM_ (uncurry extTyp)

extSyn :: Ident -> [IdKind] -> EType -> T ()
extSyn i iks t = do
  -- Eta reduce type synonyms.
  -- E.g. 'type T a = Maybe a' could be 'type T = Maybe'.
  case etaReduce iks t of
    (iks', t') -> do
      senv <- gets synTable
      putSynTable (M.insert i (EForall QExpl iks' t') senv)

extData :: Ident -> EDef -> T ()
extData i d = do
  denv <- gets dataTable
  putDataTable (M.insert i d denv)

extFix :: Ident -> Fixity -> T ()
extFix i fx = modify $ \ ts -> ts{ fixTable = M.insert i fx (fixTable ts) }

withExtVal :: forall a . HasCallStack =>
              Ident -> EType -> T a -> T a
withExtVal i t ta = do
  venv <- gets valueTable
  extVal i t
  a <- ta
  putValueTable venv
  return a

withExtVals :: forall a . HasCallStack =>
               [(Ident, EType)] -> T a -> T a
withExtVals env ta = do
  venv <- gets valueTable
  extVals env
  a <- ta
  putValueTable venv
  return a

withExtTyps :: forall a . [IdKind] -> T a -> T a
withExtTyps iks ta = do
  let env = [ (v, k) | IdKind v k <- iks, not (isDummyIdent v) ]
  venv <- gets typeTable
  extTyps env
  a <- ta
  putTypeTable venv
  return a

tcDefs :: HasCallStack => Flags -> ImpType -> [EDef] -> T [EDef]
tcDefs flags impt ds = do
  case impt of
    ImpNormal -> pure ()
    ImpBoot ->
      case filter (not . bootExportable) ds of
        d : _ -> tcError (getSLoc d) "not allowed in -boot"
        _ -> pure ()

--  tcTrace ("tcDefs 1:\n" ++ showEDefs ds)
  -- First, add infix declarations so the operators can be resolved
  mapM_ tcAddInfix ds                                 -- collect fixity declarations
  dst <- tcDefsType ds                                -- kind check type definitions
--  tcTrace ("tcDefs 2:\n" ++ showEDefs dst)
  mapM_ addTypeAndData dst                            -- add typedefinitions to the symbol table
  dste <- tcExpandClassInst flags impt dst            -- expand class&instance, do deriving
--  tcTrace ("tcDefs 3:\n" ++ showEDefs dste)
  setDefault dste                                     -- set current defaults
  dste' <- tcDefsValue dste                           -- type check all value definitions
  mapM_ addAssocs dste'
  thisModule <- gets moduleName
  instTypes <- dataInstanceTypes thisModule <$> gets famTable
  forM_ (M.toList instTypes) $ \ (con, fam) -> do
    at <- gets assocTable
    addAssocTable fam (getAssocs at fam ++ getAssocs at con)

  case impt of
    ImpNormal -> do
      -- Link-only plain-name aliases for .hs-boot record selectors.
      -- These Fcns (no Signs, no valueTable entries) provide the plain
      -- symbols a .hs-boot file may declare, without entering exports
      -- or the value table (so unqualified imports never go ambiguous).
      mn <- gets moduleName
      return (dste' ++ mkBootSelLinks mn dste')
    ImpBoot ->
      return (filter bootExportable dste')

bootExportable :: EDef -> Bool
bootExportable (Fcn _ _) = False
bootExportable (PatBind _ _) = False
bootExportable (Instance _ ms bs) = null ms && null bs
bootExportable StandDeriving{} = False
bootExportable _ = True

-- A .hs-boot file may declare a record selector as a plain value
-- signature (e.g. `fld :: T -> a`), whereas the real module defines it
-- under the HasField getter name (e.g. `get$.T.fld`). Provide a plain-name
-- link-only alias for every unambiguous record selector, so modules
-- compiled against the .hs-boot file link against the real module.
-- The alias is a bare Fcn with no Sign and no valueTable entry, so it
-- never enters exports or unqualified import resolution (upstream only
-- uses `get$.T.fld`, keeping e.g. Data.Foldable's unqualified `getMax`
-- unambiguous). Under DuplicateRecordFields several selectors can share
-- one field name; those get no alias, and a .hs-boot file needing one
-- fails loudly at link time instead of running the wrong selector.
-- Only the "get$.<tycon>." prefix is split off, so field names
-- containing '.' (e.g. symbolic fields) survive.
mkBootSelLinks :: IdentModule -> [EDef] -> [EDef]
mkBootSelLinks mn ds = concatMap mkAlias (M.toList fldMap)
  where
    fldMap :: M.Map [Ident]
    fldMap = M.fromListWith (++) [ (fld, [sel]) | (sel, fld) <- sels ]
    -- Signs are module-qualified after checking (e.g. M.get$.T.fld);
    -- strip the qualifier for matching, but emit the alias and its body
    -- fully qualified so the linker finds M.fld and M.get$.T.fld.
    sels = [ (qsel, fld) | Sign [sel] _ <- ds, Just fld <- [selField sel]
                         , let qsel = qualIdent mn (unQualIdent sel) ]
    selField sel =
      case splitPrefix (getPrefix ++ ".") (unIdent (unQualIdent sel)) of
        Just rest ->
          case break (== '.') rest of
            (_, '.':fld) | not (null fld) -> Just (mkIdentSLoc (getSLoc sel) fld)
            _ -> Nothing
        Nothing -> Nothing
    splitPrefix pfx s | pfx `isPrefixOf` s = Just (drop (length pfx) s)
                      | otherwise          = Nothing
    mkAlias (fld, [sel])
      | fld `notElem` defined = [Fcn (qualIdent mn fld) (eEqns [] (EVar sel))]
    mkAlias _ = []
    defined = concatMap defName ds
    defName (Fcn i _) = [unQualIdent i]
    defName (PatBind p _) = patVars p
    defName (Sign is _) = is
    defName (Pattern (i, _) _ _) = [i]
    defName _ = []

setDefault :: [EDef] -> T ()
setDefault defs = do
  tys <- gets typeTable
  ds <- sequence [ do { ts' <- mapM expandSyn ts; return (tyQIdent $ expLookup c tys, ts') }
                 | Default (Just c) ts <- defs ]
  dflts <- gets defaults
  let dflts' = foldr (uncurry M.insert) dflts ds
--  traceM $ "Active defaults " ++ show (M.toList dflts')
  putDefaults dflts'

tcAddInfix :: EDef -> T ()
tcAddInfix (Infix fx is) = do
  mn <- gets moduleName
  mapM_ (\ i -> extFix (qualIdent mn i) fx) is
tcAddInfix _ = return ()

-- Kind check type definitions
tcDefsType :: HasCallStack => [EDef] -> T [EDef]
tcDefsType ds = withTypeTable $ do
  -- Local datatypes can occur in kind signatures before their own
  -- declarations are checked. Give their promoted names a provisional
  -- sort from the declaration's arity.
  kinds <- gets typeTable
  mn <- gets moduleName
  let addKind (i, args) tab =
        let qi = qualIdent mn i
            entry = Entry (EVar qi) (foldr (const (sArrow sKind)) sKind args)
        in stInsertGlbU i [entry] (stInsertGlbQ qi [entry] tab)
      kindHeads = [lhs | Data lhs _ _ <- ds] ++ [lhs | Newtype lhs _ _ <- ds]
  putTypeTable (foldr addKind kinds kindHeads)
  kindSigs <- getKindSigns ds
  mapM_ (addTypeKind kindSigs) ds              -- Add the kind of each type to the environment
  mapM_ (addFamHead kindSigs) ds              -- Register family heads (flavor/arity/kinds)
  -- Kind-check type/class declarations first (preserving their exact
  -- source order so class/synonym kinds are resolved before deriving
  -- clauses that reference them) and register each data/newtype's
  -- promoted constructors immediately, so subsequent declarations,
  -- value signatures, and type families in the same module can mention
  -- local 'Cons (e.g. f :: Proxy 'Z -> Nat).
  let indexed = zip [(0 :: Int) ..] ds
      isTypeDecl (_, Data{})    = True
      isTypeDecl (_, Newtype{}) = True
      isTypeDecl (_, Type{})    = True
      isTypeDecl (_, Class{})   = True
      isTypeDecl _              = False
      (tdecls, rest) = partition isTypeDecl indexed
      tcOne (ix, d) = do
        ds' <- tcDefType d
        mapM_ addPromotedCons ds'
        return (ix, ds')
  dstD <- mapM tcOne tdecls
  dstR <- mapM tcOne rest
  let dst = concatMap snd (sortBy (\ (a, _) (b, _) -> compare a b) (dstD ++ dstR))
  zonkFamTable                                 -- Resolve family kinds/equations
--  vars <- gets uvarSubst
--  tcTrace $ show vars
  vt <- gets valueTable
  let ent (Entry i k) = Entry i <$> zonk k
      zonk k = mapEType def <$> (derefUVar k >>= expandSyn)
        where def (EUVar _) = kType    -- default kind variables to Type
              def t = t
      derefClass (Class ctx (n, vks) ct ms) = do
        vks' <- mapM (\ (IdKind i k) -> IdKind i <$> zonk k) vks
--        traceM("derefClass: " ++ show (n, vks, vks'))
        pure (Class ctx (n, vks') ct ms)
      derefClass d = pure d
  vt' <- mapMSymTab ent vt
  putValueTable vt'
  mapM derefClass dst    -- make class definition LHSs have correct kinds
--  tcTrace $ "tcDefType value table:\n" ++ show vt'

-- Get all kind signatures, and do sort checking of them.
getKindSigns :: HasCallStack => [EDef] -> T (M.Map EKind)
getKindSigns ds = do
  let iks = [ (i, k) | KindSign i k <- ds ]
      kind (i, k) = (,) i <$> tcKind (Check sKind) k
  multCheck (map fst iks)
  iks' <- mapM kind iks
  return $ M.fromList iks'

-- Expand class and instance definitions (must be done after type synonym processing).
tcExpandClassInst :: Flags -> ImpType -> [EDef] -> T [EDef]
tcExpandClassInst flags impt dst = do
  dsf <- withTypeTable $ do
    dsc <- concat <$> mapM expandClass dst              -- Expand all class definitions
    concat <$> mapM expandField dsc                     -- Add HasField instances
  mapM_ addValueTypeClass dsf                           -- Add methods, needed while deriving
  dsd <-
    case impt of
      ImpBoot -> do
        mn <- gets moduleName
        addInstTable (concatMap (bootTypeables mn) dsf)
        return dsf
      ImpNormal -> concat <$> mapM deriveAndCheckFams dsf
  dumpIf flags Dderive $
    tcTrace' $ "derived:\n" ++ showEDefs dsd
  res <- concat <$> mapM expandInst dsd                        -- Expand all instance definitions
  dumpIf flags DexpandInst $
    tcTrace' $ "expanded:\n" ++ showEDefs res
  -- Plain-name .hs-boot selector aliases are added link-only in tcDefs
  -- (mkBootSelLinks), so tcExpandClassInst returns the expanded defs
  -- unchanged for both boot and normal imports.
  case impt of
    ImpBoot -> return res
    ImpNormal -> return res
  where
    -- Source instances already installed their equations during kind checking.
    deriveAndCheckFams d@Instance{} = return [d]
    deriveAndCheckFams d = doDeriving d >>= mapM checkGeneratedFams

-- Check&rename the given kinds, also insert the type variables in the symbol table.
withVks :: forall a . HasCallStack => [IdKind] -> ([IdKind] -> T a) -> T a
withVks vks fun = assertTCMode (>=TCType) $ do
  tcm <- gets tcMode
  let
    expect = case tcm of { TCType -> sKind; TCKind -> rSort; _ -> undefined }
    loop r [] = fun (reverse r)
    loop r (IdKind i mk : iks) = do
      -- When we have 'forall k (a :: k) . t' the k is a kind.
      -- Instead we have have to write 'forall (k :: Kind) (a :: k) . t' and then
      -- we have to guess that k needs sort checking.
      -- This doesn't work if there is not exactly 'Kind' (e.g., 'Primitives.Kind')
      -- This sucks.
      if tcm == TCType && guessIsKind mk then do
        s <- withTypeTable $ withTypeTable $ tcExpr (Check rSort) mk
        let ik = IdKind i s
        withExtTyps [ik] $ loop (ik : r) iks
      else do
        k' <- case mk of
                EVar d | d == dummyIdent -> newUVar
                _                        -> withTypeTable $ tcExpr (Check expect) mk   -- bump to next level
        withExtVal i k' $ loop (IdKind i k' : r) iks
  loop [] vks

guessIsKind :: EType -> Bool
guessIsKind (EVar i)                      = i == mkIdent "Kind"
guessIsKind t =
  case getArrow t of
    Just (f, a) -> guessIsKind f || guessIsKind a
    _           -> False

-- Add symbol a table entry (with kind) for each top level typeish definition.
-- If there is a kind signature, use it.  If not, use a kind variable.
addTypeKind :: M.Map EKind -> EDef -> T ()
addTypeKind kdefs adef = do
  let
    addDef (i, _) = do
      k <- maybe newUVar return $ M.lookup i kdefs
      extValQTop i k

  case adef of
    Data    lhs _ _ -> addDef lhs
    Newtype lhs _ _ -> addDef lhs
    Type    lhs _   -> addDef lhs
    Class _ lhs _ _ -> addDef lhs
    -- Family kinds are registered by addFamHead (which also handles
    -- associated families declared in class bodies).
    _               -> return ()

-- Add symbols associated with a type.
addAssocs :: HasCallStack => EDef -> T ()
addAssocs adef = do
  mn <- gets moduleName
  let
    addAssoc ti is = do
      vt <- gets valueTable
      let val (i, lookupName) =
            case stLookup "" lookupName vt of
              Right e -> [ValueExport i e]
              _       -> []  -- fields with existential type have no selector
      addAssocTable (qualIdent mn ti) (concatMap val is)

    assocData _ (Constr _ _ c _ (Left _)) = [(c, c)]
    -- Keep the visible field name, but look up its owner-specific getter.
    assocData ti (Constr _ _ c _ (Right its)) =
      (c, c) : [ (f, mkGetName ti f) | (f, _) <- its ]

  case adef of
    Data    (i, _) cs _ | not (isMatchDataTypeName i)
                        -> addAssoc i (nub $ concatMap (assocData i) cs)
    Newtype (i, _) c  _ -> addAssoc i (assocData i c)
    Class _ (i, _) _ ms -> addAssoc i [ (x, x) | Sign ns _ <- ms, m <- ns, x <- [m, mkDefaultMethodId m] ]
    _                   -> return ()

-- Add type synonyms to the synonym table, and data/newtype to the data table.
addTypeAndData :: EDef -> T ()
addTypeAndData adef = do
  mn <- gets moduleName
  case adef of
    Type    (i, vs) t  -> extSyn  (qualIdent mn i) vs t
    Data    (i, _) _ _ -> extData (qualIdent mn i) adef
    Newtype (i, _) _ _ -> extData (qualIdent mn i) adef
    _                  -> return ()

-- Do kind checking of all typeish definitions.
-- Kind-check one top-level definition.  Returns a list because an
-- instance body can contribute generated data/newtype instance
-- declarations alongside the instance itself.
tcDefType :: HasCallStack => EDef -> T [EDef]
tcDefType def = do
  case def of
    Data    lhs cs ds      -> withLHS lhs $ \ lhs' -> cm kType       <$> ((:[]) <$> (Data    lhs'  <$> mapM tcConstr cs <*> mapM (tcDeriving lhs') ds))
    Newtype lhs c  ds      -> withLHS lhs $ \ lhs' -> cm kType       <$> ((:[]) <$> (Newtype lhs'  <$> tcConstr c       <*> mapM (tcDeriving lhs') ds))
    Type    lhs t          -> withLHS lhs $ \ lhs' -> first              ((:[]) . (Type    lhs')) <$> tInferTypeT t
    Class   ctx lhs fds ms -> withLHS lhs $ \ lhs' -> cm kConstraint <$> ((:[]) <$> (Class         <$> tcCtx ctx <*> return lhs' <*> mapM tcFD fds <*> (tcClassFams lhs' ms >>= mapM tcMethod)))
    Sign      is t         ->                                            ((:[]) . Sign      is)   <$> tCheckTypeTImpl QImpl kType t
    ForImp cc sf ie i t    ->                                            ((:[]) . ForImp cc sf ie i) <$> tCheckTypeTImpl QImpl kType t
    Instance ct m e        -> do
      ct' <- tCheckTypeTImpl QExpl kConstraint ct
      (m', e', ds) <- tcInstanceFams ct' m e
      return (Instance ct' m' e' : ds)
    Default mc ts          ->                                            ((:[]) . Default (Just c)) <$> mapM (tcDefault c) ts
                                                                           where c = fromMaybe num mc
-- We cant't do this now, because the classTable has not been fully populated yet.
-- Instead, we do it in the deriving stage.
--    StandDeriving st _ ct  ->                                            tcStand st ct
    TypeFam (fam, vks) mk inj meqns -> withLHS (fam, vks) $ \ (_, vks') -> do
                                       (famDef, kres) <- tcTypeFam fam vks' inj mk meqns
                                       return ([famDef], kres)
    TypeInst vks i pats rhs -> (:[]) <$> tcTypeInst vks i pats rhs
    DataFam (fam, vks) mk  -> withLHS (fam, vks) $ \ (_, vks') -> do
                                       (famDef, kres) <- tcDataFam fam vks' mk
                                       return ([famDef], kres)
    DataInst isNew vks i pats cs ds -> (:[]) <$> tcDataInst Nothing isNew vks i pats cs ds
    _                      -> return [def]
 where
   cm = flip (,)
   tcMethod (Sign    is t) = Sign    is <$> (tCheckTypeTImpl QImpl kType t >>= expandSyn)
   tcMethod (DfltSign i t) = DfltSign i <$> (tCheckTypeTImpl QImpl kType t >>= expandSyn)
   tcMethod m              = return m
   tcFD (is, os) = (,) <$> mapM tcV is <*> mapM tcV os
     where tcV i = do { _ <- tLookup "fundep" i; return i }
   num = mkBuiltin noSLoc "Num"
   tcDefault c t = do
     EApp _ t' <- tCheckTypeT kConstraint (EApp (EVar c) t)
     return t'

--------------------------------------------------
-- Type families, data families, and their instances.
-- Families live in a dedicated global table with a proper ADT (FamInfo in
-- MicroHs.TCMonad), never string-encoded; given family equalities live in
-- ctxTables (FamEqTable) so local evidence stays scoped (no impEqTable).

-- Pre-pass over a module's declarations: register every family head
-- (flavor, arity, injectivity, parameter/result kinds, type-table kind) so
-- instances, associated declarations, and recursive references resolve
-- regardless of source order. Associated families declared in class bodies
-- are registered as well.
addFamHead :: M.Map EKind -> EDef -> T ()
addFamHead kdefs def =
  case def of
    TypeFam (i, vks) mk inj meqns ->
      regHead i vks mk (if isJust meqns then ClosedTypeFam else OpenTypeFam) inj
    DataFam (i, vks) mk ->
      regHead i vks mk DataFamily []
    Class _ (cls, clvs) _ ms -> do
      mn <- gets moduleName
      let owner = qualIdent mn cls
      mapM_ (classFam owner (map idKindIdent clvs)) ms
    _ -> return ()
  where
    classFam owner clvs d =
      let associated k vks =
            AssociatedFam k (FamAssoc owner (map ((`elemIndex` clvs) . idKindIdent) vks) Nothing)
      in case d of
        TypeFam (i, vks) mk inj _ -> regHead i vks mk (associated OpenTypeFam vks) inj
        DataFam (i, vks) mk -> regHead i vks mk (associated DataFamily vks) []
        _ -> return ()
    regHead i vks mk flav inj = do
      mn <- gets moduleName
      let arity = length vks
          inj' = if null inj then replicate arity False else inj
      (paramKs, resK) <- tcFamHeadKinds vks mk
      -- A standalone kind signature determines the kind (P1-4); its
      -- arity must match the head's.
      kfam <- case M.lookup i kdefs of
        Nothing -> return (foldr kArrow resK paramKs)
        Just dk -> do
          dk' <- derefUVar dk >>= expandSyn >>= tInst'
          case getArrows dk' of
            (kis, kr) | length kis == arity -> do
              sequence_ (zipWith (unify (getSLoc i)) (paramKs ++ [resK]) (kis ++ [kr]))
              return dk
            _ -> tcError (getSLoc i) $
                   "kind signature arity mismatch for family " ++ showIdent i
      extValQTop i kfam
      let fi = FamInfo flav arity inj' paramKs resK []
          q = qualIdent mn i
      ft <- gets famTable
      when (isJust (M.lookup q ft)) $
        tcError (getSLoc q) $ "duplicate family declaration " ++ showIdent q
      putFamTable (M.insert q fi ft)

-- Kind-check a family head: parameter kinds and the result kind.
tcFamHeadKinds :: [IdKind] -> Maybe EKind -> T ([EKind], EKind)
tcFamHeadKinds vks mk = do
  vks' <- mapM tcParamKind vks
  resK <- case mk of
    Nothing -> newUVar
    Just rk -> tcKind (Check sKind) rk
  return (map (\ (IdKind _ k) -> k) vks', resK)
  where
    tcParamKind (IdKind i k) = do
      k' <- case k of
        EVar d | d == dummyIdent -> newUVar
        _ -> withTypeTable $ tcExpr (Check sKind) k
      return (IdKind i k')

-- Resolve a family name to its (qualified key, info).
lookupFam :: Ident -> T (Ident, FamInfo)
lookupFam i = do
  ft <- gets famTable
  mn <- gets moduleName
  case famLookup ft mn i of
    Just found -> return found
    Nothing -> tcError (getSLoc i) $ "unknown type family " ++ showIdent i

-- Resolve instance heads through the type table, including import aliases.
lookupVisibleFam :: Ident -> T (Ident, FamInfo)
lookupVisibleFam i = do
  (t, _) <- tLookupV i
  case t of
    EVar q -> lookupFam q
    _ -> tcError (getSLoc i) $ "unknown type family " ++ showIdent i

-- The declared family kind (standalone signature or default) must agree
-- with the head's parameter/result kinds (P1-4).
unifyFamKind :: Ident -> [EKind] -> EKind -> T ()
unifyFamKind fam paramKs resK = do
  (_, ki) <- tLookupV fam
  ki1 <- derefUVar ki >>= expandSyn
  ki2 <- tInst' ki1
  ki3 <- derefUVar ki2
  let kfam = foldr kArrow resK paramKs
  case getArrows ki3 of
    (kis, kr) | length kis == length paramKs ->
      sequence_ (zipWith (unify (getSLoc fam)) (paramKs ++ [resK]) (kis ++ [kr]))
    _ -> unify (getSLoc fam) kfam ki3

-- Check a 'type family' declaration: equations for closed families.
-- Uses the head info registered by addFamHead (kinds, injectivity); the
-- passed LHS supplies only names.
tcTypeFam :: Ident -> [IdKind] -> [Bool] -> Maybe EKind -> Maybe [TypeEqn] -> T (EDef, EKind)
tcTypeFam fam vksWritten _inj mk meqns = do
  (qfam, fi) <- lookupFam fam
  unless (length vksWritten == famArity fi) $
    tcError (getSLoc fam) $ "family head arity mismatch for " ++ showIdent qfam
  paramKs <- mapM derefUVar (famParamKs fi)
  resK <- case mk of
    Nothing -> derefUVar (famResK fi)
    Just rk -> tcKind (Check sKind) rk
  unifyFamKind fam paramKs resK
  eqns' <- case meqns of
    Nothing -> return Nothing
    Just eqns -> Just <$> mapM (tcClosedEqn qfam paramKs resK) eqns
  ft <- gets famTable
  putFamTable (M.insert qfam (fi { famParamKs = paramKs, famResK = resK,
                                   famEqns = fromMaybe [] eqns' }) ft)
  let vks' = zipWith (\ (IdKind v _) k -> IdKind v k) vksWritten paramKs
  return (TypeFam (fam, vks') mk (famInj fi) meqns, resK)

-- Check one closed-family equation.
tcClosedEqn :: Ident -> [EKind] -> EKind -> TypeEqn -> T FamEqn
tcClosedEqn qfam paramKs resK (TypeEqn vks pats rhs) =
  checkFamEqn qfam paramKs resK vks pats rhs

-- Check a 'type instance': the family must be open (P1-2), the equation
-- kind-checked, and non-coincident overlaps rejected (P0-4).
tcTypeInst :: [IdKind] -> Ident -> [EType] -> EType -> T EDef
tcTypeInst vks i pats rhs = do
  (qfam, fi) <- lookupVisibleFam i
  rejectTopLevelAssoc i qfam fi
  eqn <- tcOpenFamEqn vks qfam fi pats rhs
  registerTypeInst qfam eqn
  return (TypeInst vks qfam (famEqnPats eqn) (famEqnRhs eqn))

tcOpenFamEqn :: [IdKind] -> Ident -> FamInfo -> [EType] -> EType -> T FamEqn
tcOpenFamEqn vks qfam fi pats rhs = do
  case baseFamFlavor fi of
    OpenTypeFam -> return ()
    DataFamily -> tcError (getSLoc qfam) $
      "type instance for data family " ++ showIdent qfam ++ "; use data instance"
    _ -> tcError (getSLoc qfam) $
      "type instance for closed family " ++ showIdent qfam
  checkFamEqn qfam (famParamKs fi) (famResK fi) vks pats rhs

-- Kind-check one family equation (closed equation or open instance).
-- Explicitly quantified variables keep their written kinds; every other
-- free variable (including '_' wildcards, freshened here) is implicitly
-- quantified. Every RHS variable must occur in the patterns (P0-3), and no
-- type family application may appear in the patterns (P2-8).
checkFamEqn :: Ident -> [EKind] -> EKind -> [IdKind] -> [EType] -> EType -> T FamEqn
checkFamEqn qfam paramKs resK vksDecl pats rhs = do
  mn <- gets moduleName
  ft <- gets famTable
  unless (length pats == length paramKs) $
    tcError (getSLoc pats) $ "family equation has " ++ show (length pats) ++
      " patterns but " ++ showIdent qfam ++ " takes " ++ show (length paramKs) ++ " arguments"
  (patsF, wildss) <- mapAndUnzipM freshenPatWild pats
  let declVs = map idKindIdent vksDecl
      -- Only pattern variables are implicitly quantified.  The right-hand
      -- side must not contribute implicits: an RHS variable outside the
      -- patterns is unbound, and accepting it would be live unsafeCoerce
      -- (e.g. type instance Magic Int = b with wrap/unwrap).
      implicits = nub (freeTyVars patsF \\ declVs)
      allDecl = vksDecl ++ [ IdKind v (EVar dummyIdent) | v <- implicits ++ concat wildss,
                                                         v `notElem` declVs ]
  withVks allDecl $ \ allDecl' -> do
    pats' <- sequence [ tCheckTypeT pk p | (pk, p) <- zip paramKs patsF ]
    rhs' <- tCheckTypeT resK rhs
    pats'' <- mapM expandSyn pats'
    let bound = map idKindIdent allDecl'
    when (any (deepFamHeaded ft mn bound) pats'') $
      tcError (getSLoc pats) "type family application in equation left-hand side"
    -- The RHS may only mention variables that survive synonym expansion
    -- in the patterns: a variable dropped by a synonym (e.g. b in
    -- Magic2 (Drop Int b) = b) is unbound even though it is in scope.
    let pvs = nub (freeTyVars pats'')
        rhsVs = freeTyVars [rhs']
    unless (all (`elem` pvs) rhsVs) $
      tcError (getSLoc rhs) $ "unbound variable in family equation right-hand side: " ++
        unwords (map showIdent (rhsVs \\ pvs))
    let unused = [ v | v <- declVs, v `notElem` freeTyVars pats'' ]
    unless (null unused) $
      tcError (getSLoc pats) $ "quantified variable not used in left-hand side: " ++
        unwords (map showIdent unused)
    return FamEqn { famEqnVars = allDecl', famEqnPats = pats'',
                    famEqnRhs = rhs', famEqnDefModule = mn }

-- Replace '_' wildcards in an equation pattern with fresh variables.
freshenPatWild :: EType -> T (EType, [Ident])
freshenPatWild t =
  case t of
    EVar d | d == dummyIdent -> do
      v <- newIdent (getSLoc t) "w"
      return (EVar v, [v])
    EApp f a -> do
      (f', vs1) <- freshenPatWild f
      (a', vs2) <- freshenPatWild a
      return (EApp f' a', vs1 ++ vs2)
    ESign s k -> do
      (s', vs) <- freshenPatWild s
      return (ESign s' k, vs)
    EParen s -> do
      (s', vs) <- freshenPatWild s
      return (EParen s', vs)
    ETuple es -> do
      (es', vss) <- mapAndUnzipM freshenPatWild es
      return (ETuple es', concat vss)
    EListish (LList es) -> do
      (es', vss) <- mapAndUnzipM freshenPatWild es
      return (EListish (LList es'), concat vss)
    EForall b iks s -> do
      (s', vs) <- freshenPatWild s
      return (EForall b iks s', vs)
    EOper e ies -> do
      (e', vs0) <- freshenPatWild e
      (ies', vss) <- mapAndUnzipM (\ (op, x) -> do (x', vs) <- freshenPatWild x; return ((op, x'), vs)) ies
      return (EOper e' ies', vs0 ++ concat vss)
    _ -> return (t, [])

-- Does a type contain a family application (outside the bound variables)?
deepFamHeaded :: HasCallStack => M.Map FamInfo -> Ident -> [Ident] -> EType -> Bool
deepFamHeaded ft mn bound = go []
  where
    go extra t =
      case t of
        EVar i | i `elem` (bound ++ extra) -> False
               | otherwise -> isJust (famLookup ft mn i)
        EApp f a -> go extra f || go extra a
        ESign s _ -> go extra s
        EParen s -> go extra s
        EForall _ iks s -> go (map idKindIdent iks ++ extra) s
        ETuple es -> any (go extra) es
        EListish (LList es) -> any (go extra) es
        EOper e ies -> go extra e || any (go extra . snd) ies
        _ -> False

-- Register an open-family instance after overlap checking (P0-4).
registerTypeInst :: Ident -> FamEqn -> T ()
registerTypeInst qfam eqn = do
  ft <- gets famTable
  case M.lookup qfam ft of
    Nothing -> tcError (getSLoc qfam) "internal error: family head not registered"
    Just fi -> do
      mapM_ (checkOverlapEqn eqn) (famEqns fi)
      putFamTable (M.insert qfam (fi { famEqns = famEqns fi ++ [eqn] }) ft)

-- Two open equations overlap iff their LHS patterns unify; on overlap the
-- RHSs must coincide under the MGU, else the instances conflict (P0-4).
data OverlapRes = Apart | Coincident | Conflict
  deriving (Eq)

checkOverlapEqn :: FamEqn -> FamEqn -> T ()
checkOverlapEqn new old = do
  r <- overlapEqns old new
  case r of
    Conflict -> tcError (getSLoc (famEqnRhs new)) "Conflicting family instance declarations"
    _ -> return ()

overlapEqns :: FamEqn -> FamEqn -> T OverlapRes
overlapEqns e1 e2 = do
  sub <- mapM (\ (IdKind v _) -> do
                  v' <- newIdent (getSLoc v) (unIdent v)
                  return (v, EVar v')) (famEqnVars e2)
  let pats2 = map (subst sub) (famEqnPats e2)
      rhs2 = subst sub (famEqnRhs e2)
      flex = map idKindIdent (famEqnVars e1) ++ [ v | EVar v <- map snd sub ]
  case unifyFamPats flex (famEqnPats e1) pats2 of
    Nothing -> return Apart
    Just s -> do
      r1 <- expandSyn (subst s (famEqnRhs e1))
      r2 <- expandSyn (subst s rhs2)
      return (if eqEType r1 r2 then Coincident else Conflict)

-- First-order unification for overlap checking. Both sides' equation
-- variables (flex) are flexible; rigid mismatches are apart. Blocked or
-- exotic heads assume overlap (the sound direction: coincidence is then
-- required), never apart.
unifyFamPats :: [Ident] -> [EType] -> [EType] -> Maybe [(Ident, EType)]
unifyFamPats flex ps as
  | length ps /= length as = Nothing
  | otherwise = foldM (\ s (p, a) -> uniPat s p a) [] (zip ps as)
  where
    uniPat s p a =
      let p' = subst s p
          a' = subst s a
      in  if eqEType p' a' then Just s
          else case (p', a') of
            (EVar v, t) | v `elem` flex -> bindVar s v t
            (t, EVar v) | v `elem` flex -> bindVar s v t
            (EApp f1 a1, EApp f2 a2) -> do
              s1 <- uniPat s f1 f2
              uniPat s1 a1 a2
            (ESign t _, x) -> uniPat s t x
            (x, ESign t _) -> uniPat s x t
            (EParen t, x) -> uniPat s t x
            (x, EParen t) -> uniPat s x t
            (ETuple xs, ETuple ys) | length xs == length ys ->
              foldM (\ s' (x, y) -> uniPat s' x y) s (zip xs ys)
            (EListish (LList xs), EListish (LList ys)) | length xs == length ys ->
              foldM (\ s' (x, y) -> uniPat s' x y) s (zip xs ys)
            (EForall _ _ _, _) -> Just s
            (_, EForall _ _ _) -> Just s
            (EOper _ _, _) -> Just s
            (_, EOper _ _) -> Just s
            (EUVar _, _) -> Just s
            (_, EUVar _) -> Just s
            _ -> Nothing
    bindVar s v t =
      -- Apply the existing substitution to the new right-hand side first,
      -- then compose the new binding into the existing right-hand sides,
      -- keeping the substitution idempotent.  Without this, valid
      -- coincident instances like F a a = a and F b A = A are falsely
      -- reported as conflicting.
      let t' = subst s t
      in  if v `elem` freeTyVars [t'] then
            -- Occurs check: only a trivial self-mapping unifies
            -- (anything else means no overlap, i.e. Apart).
            if eqEType (EVar v) t' then Just s else Nothing
          else Just ((v, t') : map (second (subst [(v, t')])) s)

-- Check a 'data family' declaration.
tcDataFam :: Ident -> [IdKind] -> Maybe EKind -> T (EDef, EKind)
tcDataFam fam vksWritten mk = do
  (qfam, fi) <- lookupFam fam
  unless (length vksWritten == famArity fi) $
    tcError (getSLoc fam) $ "family head arity mismatch for " ++ showIdent qfam
  paramKs <- mapM derefUVar (famParamKs fi)
  resK <- case mk of
    Nothing -> derefUVar (famResK fi)
    Just rk -> tcKind (Check sKind) rk
  unifyFamKind fam paramKs resK
  ft <- gets famTable
  putFamTable (M.insert qfam (fi { famParamKs = paramKs, famResK = resK }) ft)
  let vks' = zipWith (\ (IdKind v _) k -> IdKind v k) vksWritten paramKs
  return (DataFam (fam, vks') mk, resK)

-- Associate data instance constructors with their source family, while
-- keeping the generated representation type out of source-level exports.
dataInstanceTypes :: IdentModule -> M.Map FamInfo -> M.Map Ident
dataInstanceTypes mn ft = M.fromList
  [ (getAppCon (famEqnRhs eqn), fam) | (fam, fi) <- M.toList ft, famDecomposable fi
                                    , eqn <- famEqns fi, famEqnDefModule eqn == mn ]

-- Check a 'data/newtype instance': elaborate to a hidden synthetic
-- Data/Newtype declaration so construction, pattern matching, and deriving
-- reuse the entire existing pipeline. The family application itself keeps
-- its injectivity metadata in the family table for the solver.
tcDataInst :: Maybe [(Ident, [EType])] -> Bool -> [IdKind] -> Ident -> [EType] -> [Constr] -> [Deriving] -> T EDef
tcDataInst heads isNew vksDecl i pats cs ds = do
  (qfam, fi) <- lookupVisibleFam i
  when (isNothing heads) $ rejectTopLevelAssoc i qfam fi
  case baseFamFlavor fi of
    DataFamily -> return ()
    OpenTypeFam -> tcError (getSLoc i) $
      "data instance for type family " ++ showIdent qfam
    _ -> tcError (getSLoc i) $
      "data instance for closed family " ++ showIdent qfam
  unless (length pats == famArity fi) $
    tcError (getSLoc i) $ "family instance has " ++ show (length pats) ++
      " patterns but " ++ showIdent qfam ++ " takes " ++ show (famArity fi) ++ " arguments"
  (patsF, wildss) <- mapAndUnzipM freshenPatWild pats
  let declVs = map idKindIdent vksDecl
      implicits = nub (freeTyVars (patsF ++ concatMap constrTypes cs) \\ declVs)
      allDecl = vksDecl ++ [ IdKind v (EVar dummyIdent) | v <- implicits ++ concat wildss,
                                                         v `notElem` declVs ]
  (instVks, pats', cs') <- withVks allDecl $ \ allDecl' -> do
    pats' <- sequence [ tCheckTypeT pk p | (pk, p) <- zip (famParamKs fi) patsF ]
    pats'' <- mapM expandSyn pats'
    let bound = map idKindIdent allDecl'
    ft <- gets famTable
    mn <- gets moduleName
    when (any (deepFamHeaded ft mn bound) pats'') $
      tcError (getSLoc pats) "type family application in instance left-hand side"
    cs' <- mapM tcDataInstConstr cs
    let unused = [ v | v <- declVs, v `notElem` freeTyVars (pats'' ++ concatMap constrTypes cs') ]
    unless (null unused) $
      tcError (getSLoc pats) $ "quantified variable not used in left-hand side: " ++
        unwords (map showIdent unused)
    return (allDecl', pats'', cs')
  maybe (pure ()) (\ hs -> checkAssocInst hs qfam fi pats') heads
  syn <- newIdent (getSLoc i) (unIdent (unQualIdent qfam) ++ "$DInst")
  mn <- gets moduleName
  -- Register the family equation D pats ~> D$DInst$N args (with overlap
  -- checking) so the family application reduces to the hidden
  -- representation type, and register the hidden name as a type.
  let eqn = FamEqn { famEqnVars = instVks, famEqnPats = pats',
                     famEqnRhs = tApps (qualIdent mn (unQualIdent syn)) (map tVarK instVks),
                     famEqnDefModule = mn }
  registerTypeInst qfam eqn
  extValQTop (unQualIdent syn) (foldr kArrow kType [ k | IdKind _ k <- instVks ])
  let lhs' = (unQualIdent syn, instVks)
  if isNew then do
    c' <- case cs' of
      [c] -> return c
      _ -> tcError (getSLoc i) "newtype instance must have exactly one constructor"
    return (Newtype lhs' c' ds)
   else
    return (Data lhs' cs' ds)
  where
    constrTypes (Constr _ _ _ _ ets) = either (map snd) (map (snd . snd)) ets
    tcDataInstConstr (Constr evks ectx c inf ets) = do
      withVks evks $ \ evks' -> do
        ectx' <- tcCtx ectx
        ets' <- case ets of
          Left xs -> Left <$> mapM (\ (s, t) -> (,) s <$> tCheckTypeT kType t) xs
          Right fs -> Right <$> mapM (\ (f, (s, t)) -> (,) f . (,) s <$> tCheckTypeT kType t) fs
        return (Constr evks' ectx' c inf ets')

-- Kind-check associated family declarations and check defaults separately:
-- a default is a template, never an open equation by itself.
tcClassFams :: LHS -> [EBind] -> T [EBind]
tcClassFams (cls, clvs) ms = do
  mn <- gets moduleName
  let owner = qualIdent mn cls
  ms' <- mapM checkDecl [ m | m <- ms, not (isTypeInst m) ]
  mapM_ (checkDefault owner) [ (vks, i, pats, rhs) | TypeInst vks i pats rhs <- ms ]
  return ms'
  where
    isTypeInst TypeInst{} = True
    isTypeInst _ = False

    checkDecl (TypeFam (fam, vks) mk inj eqns) = do
      checkParams fam vks
      fst <$> tcTypeFam fam vks inj mk eqns
    checkDecl (DataFam (fam, vks) mk) = do
      checkParams fam vks
      fst <$> tcDataFam fam vks mk
    checkDecl (DataInst _ _ i _ _ _) =
      tcError (getSLoc i) "associated data instances are not supported in a class"
    checkDecl m = return m

    checkParams fam vks = do
      (_, fi) <- lookupFam fam
      multCheck (map idKindIdent vks)
      case familyAssoc fi of
        Just assoc -> sequence_
          [ unify (getSLoc fam) k ck
          | (k, Just n) <- zip (famParamKs fi) (famClassArgs assoc)
          , let IdKind _ ck = clvs !! n ]
        Nothing -> impossible

    checkDefault owner (vks, i, pats, rhs) = do
      (qfam, fi) <- lookupVisibleFam i
      case famFlavor fi of
        AssociatedFam OpenTypeFam assoc | famOwner assoc == owner -> do
          when (isJust (famDefault assoc)) $
            tcError (getSLoc i) $ "duplicate associated type default for " ++ showIdent i
          let vs = [ v | EVar v <- pats, not (isConIdent v) ]
              named = filter (not . isDummyIdent) vs
          unless (length vs == length pats && length named == length (nub named)) $
            tcError (getSLoc i) "associated type default requires distinct variable parameters"
          eqn <- tcOpenFamEqn vks qfam fi pats rhs
          let assoc' = assoc { famDefault = Just eqn }
          modify $ \ ts -> ts { famTable =
            M.insert qfam (fi { famFlavor = AssociatedFam OpenTypeFam assoc' }) (famTable ts) }
        _ -> tcError (getSLoc i) $ "not an associated type of " ++ showIdent owner

-- Explicit instance equations take precedence over defaults. The defaults
-- use the instance's class arguments in the positions shared with the
-- family declaration, and fresh variables in the remaining positions.
tcInstanceFams :: EConstraint -> [EBind] -> [EBind] -> T ([EBind], [EBind], [EDef])
tcInstanceFams ct ms bs = do
  let (vks, _, headTy) = splitContext ct
  heads <- map getApp <$> expandTup headTy
  (ms', mdata, mfams) <- checkBinds heads ms
  (bs', bdata, bfams) <- checkBinds heads bs
  instanceDefaults vks heads (mfams ++ bfams)
  return (ms', bs', mdata ++ bdata)
  where
    checkBinds heads = foldM (one heads) ([], [], []) >=> \ (bs', ds, fs) ->
      return (reverse bs', reverse ds, fs)
    one heads (xs, ds, fs) b =
      case b of
        TypeInst vks i pats rhs -> do
          (qfam, fi) <- lookupVisibleFam i
          eqn <- tcOpenFamEqn vks qfam fi pats rhs
          checkAssocInst heads qfam fi (famEqnPats eqn)
          registerTypeInst qfam eqn
          return (xs, ds, qfam : fs)
        DataInst isNew vks i pats cs dss -> do
          d <- tcDataInst (Just heads) isNew vks i pats cs dss
          return (xs, d : ds, fs)
        TypeFam (fam, _) _ _ _ ->
          tcError (getSLoc fam) "family declaration in instance body"
        DataFam (fam, _) _ ->
          tcError (getSLoc fam) "family declaration in instance body"
        _ -> return (b : xs, ds, fs)

rejectTopLevelAssoc :: Ident -> Ident -> FamInfo -> T ()
rejectTopLevelAssoc i qfam fi =
  case familyAssoc fi of
    Nothing -> return ()
    Just assoc ->
      tcError (getSLoc i) $ "associated family instance for " ++ showIdent qfam ++
        " must appear inside an instance of " ++ showIdent (famOwner assoc)

checkAssocInst :: [(Ident, [EType])] -> Ident -> FamInfo -> [EType] -> T ()
checkAssocInst heads qfam fi pats =
  case familyAssoc fi of
    Nothing -> return ()
    Just assoc ->
      case lookup (famOwner assoc) heads of
        Just args | and [ eqEType p (args !! n) | (p, Just n) <- zip pats (famClassArgs assoc) ] -> return ()
        _ -> tcError (getSLoc qfam) $ "associated family instance does not match its class instance: " ++ showIdent qfam

instanceDefaults :: [IdKind] -> [(Ident, [EType])] -> [Ident] -> T ()
instanceDefaults vks heads already = do
  ft <- gets famTable
  mn <- gets moduleName
  sequence_
    [ do
        let vars = [ v | EVar v <- famEqnPats template ]
            fresh v = EVar <$> newIdent (getSLoc v) (unIdent v)
        pats <- zipWithM (\ v arg -> maybe (fresh v) (return . (args !!)) arg) vars (famClassArgs assoc)
        let rhs = subst (zip vars pats) (famEqnRhs template)
            newVks = [ IdKind v k | (EVar v, Nothing, k) <- zip3 pats (famClassArgs assoc) (famParamKs fi) ]
            fv = freeTyVars pats
            binders = filter ((`elem` fv) . idKindIdent) (vks ++ newVks)
        registerTypeInst qfam (FamEqn binders pats rhs mn)
    | (qfam, fi) <- M.toList ft, Just assoc <- [familyAssoc fi]
    , Just template <- [famDefault assoc], Just args <- [lookup (famOwner assoc) heads]
    , qfam `notElem` already ]

-- Compiler-generated instance heads and family patterns already use
-- canonical type names and have been kind-checked. Only the RHS needs
-- to be checked here, in the scope of the instance's type variables.
checkGeneratedFams :: EDef -> T EDef
checkGeneratedFams (Instance hdr ms bs) = do
  let (vks, _, headTy) = splitContext hdr
      (eqns, ms') = partition isTypeInst ms
  heads <- map getApp <$> expandTup headTy
  mn <- gets moduleName
  withTypeTable $ do
    forM_ eqns $ \ (TypeInst _ qfam pats rhs) -> do
      (_, fi) <- lookupFam qfam
      checkAssocInst heads qfam fi pats
      let pvs = freeTyVars pats
          iks = filter ((`elem` pvs) . idKindIdent) vks
      rhs' <- withExtVals [ (i, k) | IdKind i k <- iks ] $ tCheckTypeT (famResK fi) rhs
      zonkFamEqn qfam (FamEqn iks pats rhs' mn) >>= registerTypeInst qfam
    instanceDefaults vks heads [ qfam | TypeInst _ qfam _ _ <- eqns ]
  return (Instance hdr ms' bs)
  where
    isTypeInst TypeInst{} = True
    isTypeInst _ = False
checkGeneratedFams d = return d

-- Resolve the family table after kind checking: dereference unification
-- variables in parameter kinds, result kinds, and equations. Leftover kind
-- variables default to Type (as for valueTable zonking); leftover type
-- variables in an equation are ambiguous and rejected, never leaked (P0-8).
zonkFamTable :: T ()
zonkFamTable = do
  ft <- gets famTable
  ft' <- mapM zonkFam (M.toList ft)
  putFamTable (M.fromList ft')
  where
    zonkFam (q, fi) = do
      pks <- mapM zonkFamKind (famParamKs fi)
      rk <- zonkFamKind (famResK fi)
      eqns <- mapM (zonkFamEqn q) (famEqns fi)
      flavor <- case famFlavor fi of
        AssociatedFam k assoc -> do
          dflt <- traverse (zonkFamEqn q) (famDefault assoc)
          return $ AssociatedFam k (assoc { famDefault = dflt })
        flavor -> return flavor
      return (q, fi { famFlavor = flavor, famParamKs = pks, famResK = rk, famEqns = eqns })

zonkFamKind :: EKind -> T EKind
zonkFamKind k = mapEType zonkEU <$> (derefUVar k >>= expandSyn)
  where
    zonkEU (EUVar _) = kType
    zonkEU t = t

zonkFamEqn :: Ident -> FamEqn -> T FamEqn
zonkFamEqn q eqn = do
  vs <- mapM (\ (IdKind v k) -> IdKind v <$> zonkFamKind k) (famEqnVars eqn)
  ps <- mapM (\ p -> derefUVar p >>= expandSyn) (famEqnPats eqn)
  r <- derefUVar (famEqnRhs eqn) >>= expandSyn
  let amb = concatMap euvarsOf (r : ps)
  unless (null amb) $
    tcError (getSLoc q) "ambiguous type variable in family equation"
  return eqn { famEqnVars = vs, famEqnPats = ps, famEqnRhs = r }

-- All unification variables in a type (complete traversal, unlike uvarsOf).
euvarsOf :: EType -> [Int]
euvarsOf t =
  case t of
    EUVar i -> [i]
    EVar _ -> []
    EApp f a -> euvarsOf f ++ euvarsOf a
    EOper e ies -> euvarsOf e ++ concatMap (euvarsOf . snd) ies
    ELit _ _ -> []
    EQLit _ _ _ -> []
    ECon _ -> []
    ETuple es -> concatMap euvarsOf es
    EParen s -> euvarsOf s
    EListish (LList es) -> concatMap euvarsOf es
    ESign s k -> euvarsOf s ++ euvarsOf k
    EForall _ iks s -> concatMap (\ (IdKind _ k) -> euvarsOf k) iks ++ euvarsOf s
    EQVar e ty -> euvarsOf e ++ euvarsOf ty
    _ -> []

-- Register promoted constructors 'C for a local Data/Newtype, with kinds
-- computed from the constructor's declared parameter/field types (P0-8):
--   'C :: forall vks. forall evks. ctx => f1 -> ... -> T v1..vn
-- at the kind level. Includes Newtype and GADT constructors (never a
-- blanket forall $pk. $pk, which would accept ill-kinded uses).
addPromotedCons :: EDef -> T ()
addPromotedCons adef = do
  mn <- gets moduleName
  case adef of
    Data (tycon, vks) cs _ -> mapM_ (addPromCon mn tycon vks) cs
    Newtype (tycon, vks) c _ -> addPromCon mn tycon vks c
    _ -> return ()
  where
    addPromCon mn tycon vks (Constr evks ectx c _ ets) = do
      let ts = either (map snd) (map (snd . snd)) ets
          tret = tApps (qualIdent mn tycon) (map tVarK vks)
          ck = EForall QExpl vks $ EForall QExpl evks $
                 addConstraints ectx $ foldr kArrow tret ts
          pc = addTickIdent c
      extValQTop pc ck
    -- A promotion tick on the unqualified part: Con -> 'Con.
    addTickIdent i = mkIdentSLoc (getSLoc i) ('\'' : unIdent (unQualIdent i))

-- A standalone deriving has a regular instance head.
-- If it has a via clause, the via type has to have the same kind
-- as the type in the instance head.
tcStand :: DerStrategy -> EConstraint -> T EDef
tcStand st ct = do
     ct' <- tCheckTypeTImpl QExpl kConstraint ct
     -- We need the kind of the type in the instance head.
     -- It's needed for the number of arguments to "eta reduce",
     -- and also for kind checking the via type.
     -- So find the kind of the last argument to the class
     (vks, kty) <- do
       let (cvks, _ctx, cty) = splitContext ct'
           cls = fst $ getApp cty
       ctbl <- gets classTable
       case M.lookup cls ctbl of
         Just (ClassInfo vks@(_:_) _ _ _ _) -> case last vks of IdKind _ k -> return (cvks, k)
         _ -> tcError (getSLoc ct) $ "not a class " ++ showIdent cls
     let narg = length $ fst $ getArrows kty
     st' <-
       case st of
         DerVia t -> DerVia <$> withExtVals (map (\ (IdKind i k) -> (i, k)) vks)
                       (tCheckTypeT kty t)   -- make sure the via type has the same kind
         _ -> return st
     pure $ StandDeriving st' narg ct'

-- The type variables vks are already in scope when we get here.
-- With
--  tyId :: k1 -> ... -> kn -> Type
-- and
--  cls = C t1 ... tj
--  C :: (kk1 -> ... -> kkj -> kk -> Type) -> Constraint
--        ...............................  this is k below
-- then we need to find a k such that
--  cls (tyId v1 ... vk) is well kinded.
tcDeriving :: LHS -> Deriving -> T Deriving
tcDeriving (tyId, vks) (Deriving strat cs) = do
  let tcDerive (_, cls) = do
        let loc = getSLoc cls
        -- The kind of cls has to be of the form (k1 -> ... kn -> Type) -> Constraint
        -- Check that it is.
        vkk <- newUVar
        --traceM $ "tcDerive 1: " ++ show cls
        cls' <- tCheckTypeTImpl QExpl (vkk `kArrow` kConstraint) cls
        --traceM $ "tcDerive 2: " ++ show cls'
--        do { vkk' <- derefUVar vkk; traceM $ "vkk=" ++ show vkk' }
        (kks, _) <- getArrows <$> derefUVar vkk      -- arrows in kk
        -- The checking that the final kind is Type happens with the tc call below.
        let kkn = length kks                        -- number of arrows in kk
            n = length vks                          -- number of args given to the data type
            k = n - kkn
            ty = tApps tyId (map (EVar . idKindIdent) (take k vks))
--        traceM $ "tcDeriving tyId=" ++ show tyId ++ " vks=" ++ show (map idKindIdent vks) ++ " cls=" ++ show cls ++ " kkn,n,k=" ++ show (kkn,n,k) ++ " ty=" ++ show ty
        when (k < 0) $
          tcError loc "Bad deriving"
        -- The generated instance has the form 'instance ... => cls ty'.
        -- Check that this has kind Constraint.
        -- Also check that any via type also fulfills this.
        let tc t = do _ <- tCheckTypeTImpl QExpl kConstraint (tApp cls t); return ()
        tc ty
        case strat of
          DerVia via -> tc via  -- XXX should this allow implicit quantification?
          _        -> return ()
--        traceM ("tcDerive: return " ++ show (kkn, cls'))
        return (kkn, cls')


  cs' <- mapM tcDerive cs
  -- Ignore the kind here, it's checked for each derived type
  strat' <- case strat of
              DerVia t -> DerVia . fst <$> tInferTypeT t
              _        -> return strat
  return $ Deriving strat' cs'

withLHS :: forall a . HasCallStack => LHS -> (LHS -> T (a, EKind)) -> T a
withLHS (i, vks) ta = do
  (_, ki) <- tLookupV i
  u0 <- gets unique
  -- Capture the environment outside the head's own binders: withVks below
  -- extends the environment with the head's parameters (e.g. a :: ku),
  -- and those must not block generalization of ku itself.
  env0 <- getEnvTypes
  envvs0 <- getMetaTyVars env0
  withVks vks $ \ vks' -> do
    (a, kr) <- ta (i, vks')
    let kapp = foldr (kArrow . (\ (IdKind _ k) -> k)) kr vks'
    _ <- subsCheckRho (getSLoc i) eCannotHappen ki kapp
    -- Generalize unconstrained kind variables to poly-kinds (e.g.
    -- data Proxy a gets forall k. k -> Type instead of Type -> Type).
    -- Without this each use shares one global kind unification variable,
    -- so Proxy 'True fixes the parameter kind to Bool and a later
    -- Proxy ('Just Int) fails with "expected Bool, actual Maybe".
    generalizeDataKind i ki u0 envvs0
    return a

-- Quantify free kind unification variables introduced while kind-checking
-- a top-level head. Already-quantified (explicit forall) kinds are left
-- alone; concrete kinds with no free variables are unchanged.
generalizeDataKind :: HasCallStack => Ident -> EKind -> Int -> [TRef] -> T ()
generalizeDataKind i ki u0 envvs0 =
  case ki of
    EUVar r0 -> do
      kfull <- derefUVar ki >>= expandSyn
      fvs <- getMetaTyVars [kfull]
      let newVs = filter (>= u0) fvs
          qvs = newVs \\ envvs0
      unless (null qvs) $ do
        kgen <- quantifyKind qvs kfull
        setUVar r0 kgen
    _ -> return ()

-- Like quantify but the quantified variables are kind variables, so their
-- sort is Kind (sKind), matching an explicit forall (k :: Kind) signature.
quantifyKind :: HasCallStack => [TRef] -> EType -> T EType
quantifyKind tvs ty = do
  let (newVarsK0, sub) = tyVarSubst tvs ty
      newVarsK = [ IdKind v sKind | IdKind v _ <- newVarsK0 ]
  osubst <- gets uvarSubst
  mapM_ (uncurry setUVar) sub
  ty' <- derefUVar ty
  putUvarSubst osubst
  return (EForall QExpl newVarsK ty')

tcCtx :: HasCallStack => [EConstraint] -> T [EConstraint]
tcCtx = mapM (tCheckTypeT kConstraint)

tcConstr :: HasCallStack => Constr -> T Constr
tcConstr (Constr iks ct c inf ets) =
  assertTCMode (==TCType) $
  withVks iks $ \ iks' ->
    Constr iks' <$> tcCtx ct <*> pure c <*> pure inf <*>
      case ets of
        Left  x -> Left  <$> mapM (\ (s,t)     ->        (,)s <$> tcTypeT (Check kType) t) x
        Right x -> Right <$> mapM (\ (i,(s,t)) -> (,)i . (,)s <$> tcTypeT (Check kType) t) x

-- Expand a class defintion to
--  * a "data" type for the dictionary, with kind Constraint
--  * superclass selectors
--  * method selectors
--  * default methods
-- E.g.
--   class Eq a where
--     (==) :: a -> a -> Bool
--     (/=) :: a -> a -> a
--     x /= y = not (x == y)
-- expands to
--   data Eq a = Eq$ (a -> a -> Bool) (a -> a -> Bool)
--               :: Constraint
--   == :: forall a . Eq a -> (a -> a -> Bool)
--   == (Eq x _) = x
--   /= :: forall a . Eq a -> (a -> a -> Bool)
--   /= (Eq _ x) = x
--   ==$dflt :: forall a . (Eq a) => (a -> a -> Bool)
--   ==$dflt = _noDefault "Eq.=="
--   /=$dflt :: forall a . (Eq a) => (a -> a -> Bool)
--   /=$dflt x y = not (x == y)
--
--   class (Eq a) => Ord a where
--     (<=) :: a -> a -> Bool
-- expands to
--   data Ord a = Ord$ (Eq a) (a -> a -> Bool)
--   Ord$super1 :: forall a . Ord a -> Eq a
--   <= :: forall a . Ord a -> (a -> a -> Bool)
--   <=$dflt = _noDefault "Ord.<="
--
--   instance Eq Int where (==) = primEqInt
-- expands to
--   inst$999 = Eq$ meth$1 meth$2
--     where meth$1 = primEqInt
--           meth$2 = /=$dflt dict$999
--
--   instance Ord Int where (<=) = primLEInt
-- expands to
--   inst$888 = Ord$ dict$ meth$1
--     where meth$1 = primLEInt
-- where dict$ is a special magic identifier that the type checker expands
-- to whatever dictionary is forced by the type.
-- In this case (dict$ :: Eq Int), so it with be inst$999
--
-- The actual definitions for the constructor and methods are added
-- in the desugaring pass.
-- Default methods are added as actual definitions.
-- The constructor and methods are added to the symbol table in addValueType.
expandClass :: EDef -> T [EDef]
expandClass dcls@(Class _ctx (iCls, vks) _fds ms) = do
  mn <- gets moduleName
  let
      meths = [ b | b@(Sign _ _) <- ms ]
      mdflts = [ (i, eqns) | Fcn i eqns <- ms ]
      dflttys = [ (i, t) | DfltSign i t <- ms ]
      tCtx = tApps (qualIdent mn iCls) (map (EVar . idKindIdent) vks)
      mkDflt (Sign is t) = concatMap method is
        where method methId = [ Sign [iDflt] $ EForall QExpl vks $ tCtx `tImplies` ty, def $ lookup methId mdflts ]
                where ty = fromMaybe t $ lookup methId dflttys
                      def Nothing = Fcn iDflt $ etaExp ty noDflt
                      def (Just eqns) = Fcn iDflt eqns
                      iDflt = mkDefaultMethodId methId
                      noDflt = mkExn (getSLoc methId) (unIdent methId) "noMethodError"
      mkDflt _ = impossible
      -- The type checker cannot handle something like
      --   foo :: ((forall a . a -> Int) -> Int) -> Int
      --   foo = undefined
      -- but the eta expanded version is acceptable, so we eta expand
      -- default methods.
      -- XXX This isn't really enough for complicated nested quantifiers.
      etaExp t e =
        let n = countArrows t
            vs = replicate n (EVar dummyIdent)
        in  [Eqn vs $ simpleAlts e]
      dDflts = concatMap mkDflt meths
  case map fst mdflts \\ [ i | Sign is _ <- meths, i <- is ] of  -- defaults without a signature
    i:_ -> tcError (getSLoc i) $ "missing method signature: " ++ showIdent i
    _ -> return ()
  return $ dcls : dDflts
expandClass d = return [d]

-- Ignoring initial quantifiers and context, how many arrows does the type have?
countArrows :: EType -> Int
countArrows (EForall _ _ t) = countArrows t
countArrows t | Just (_, t') <- getImplies t = countArrows t'
              | otherwise = length . fst . getArrows $ t

simpleEqn :: Expr -> [Eqn]
simpleEqn e = [Eqn [] $ simpleAlts e]

simpleAlts :: Expr -> EAlts
simpleAlts e = EAlts [([], e)] []

-- Due to the way fundeps are resolved we need to canonicalize the them.
-- If there are fundeps 'a->b, c->d' we needs to add their combination 'a c -> b d'.
-- Furthermore, we need to take the transitive closure.  So of we have 'a -> b, b -> c'
-- we need to have 'a -> b c, b -> c'.
-- This uses very slow algorithms, but given the size of fundeps that doesn't matter.
mkIFunDeps :: [Ident] -> [FunDep] -> [IFunDep]
mkIFunDeps vs afds =
  let fdss :: [[FunDep]]
      fdss = filter (not . null) $ subsequences $ closure $ map normal afds  -- all possible non-empty combinations
      fds :: [FunDep]
      fds = nub $ filter (not . null . snd) $
            map (\ xs -> let (iss, oss) = unzip xs in red (conc iss) (conc oss)) fdss
      conc :: [[Ident]] -> [Ident]
      conc = nub . sort . concat
      red :: [Ident] -> [Ident] -> ([Ident], [Ident])
      red is os = (is, os \\ is)  -- don't repeat an input in the output
      normal :: FunDep -> FunDep  -- avoid duplications and input variables among the outputs
      normal (is, os) = (is', nub os \\ is') where is' = nub is
      closure :: [FunDep] -> [FunDep]
      closure cfds =
        let cfds' = closeStep cfds
            closeStep = map addTrans
            addTrans (is, os) = (is, (xs \\ is) ++ os)
              where xs = nub $ concatMap trans cfds
                    trans (tis, tos) | null (tis \\ os) = tos \\ os  -- all inputs included in the output, so add these
                                     | otherwise = []
        in  if cfds == cfds' then cfds else closure cfds'
  in  --trace ("mkIFunDeps " ++ show (afds, fds)) $
      map (\ (is, os) -> (map (`elem` is) vs, map (`elem` os) vs)) fds

-- Turn (unqualified) class and method names into a default method name
mkDefaultMethodId :: Ident -> Ident
mkDefaultMethodId meth = addIdentSuffix meth defaultSuffix

isDefaultMethodId :: Ident -> Bool
isDefaultMethodId i = defaultSuffix `isSuffixOf` unIdent i

-- Is the second ident the default method of the first
isDefaultMethodOfId :: Ident -> Ident -> Bool
isDefaultMethodOfId i di =
  maybe False (\ s -> unIdent i == s) $
    stripSuffix defaultSuffix (unIdent di)

defaultSuffix :: String
defaultSuffix = uniqIdentSep ++ "dflt"

-- Split something of the form
--  forall vs . ctx => t
-- into (vs, ctx, t)
splitContext :: EConstraint -> ([IdKind], [EConstraint], EConstraint)
splitContext (EForall _ iks t) =
  case splitContext t of
    (iks', ctx, ct) -> (iks ++ iks', ctx, ct)
splitContext act =
  case getImplies act of
    Just (ctx, ct) ->
      case splitContext ct of
        (iks, ctxs, ct') -> (iks, ctx : ctxs, ct')
    _ -> ([], [], act)

-- Convert a Set of Classes to a list while expanding synonyms
expandTup :: EType -> T [EType]
expandTup t = do
  u <- expandSyn t
  case getExprTuple u of
    Just xs -> concat <$> mapM expandTup xs
    Nothing -> pure [u]

-- expandInst runs when all kind checking has been done, but no value checking.
-- So any generated type expressions must be kind correct and fully qualified,
-- whereas value expressions do not.
expandInst :: EDef -> T [EDef]
expandInst dinst@(Instance act bs extra) = do
  (vks, ctx, uccs) <- splitContext <$> expandSyn act
  ccs <- expandTup uccs
  (instBinds, defs) <- unzip <$> forM ccs (\ cc -> do
    let loc = getSLoc act
        qiCls = getAppCon cc
        iInst = mkInstId loc cc
--    tcTrace ("expandInst " ++ show iInst)
--    (e, _) <- tLookupV iCls
    ct <- gets classTable
--    let qiCls = getAppCon e

    -- Lookup known class: supers => _ | fds where mits
    (ClassInfo _ supers _ mits fds) <-
      case M.lookup qiCls ct of
        Nothing -> tcError loc $ "not a class " ++ showIdent qiCls
        Just x -> return x

    let lbs = filter ((0 /=) . instBind) bs
        signs = [ (i, t) | Sign is t <- lbs, i <- is ]
        addSign i e = maybe e (ESign e) $ lookup i signs
        clsMdl = qualOf qiCls                   -- get class's module name
        ies = [(i, addSign i $ ELam loc qs) | Fcn i qs <- lbs]
        meth (i, t) = fromMaybe (mkDefault i t) $ lookup i ies
        meths = map meth mits
        sups = map (const (EVar $ mkIdentSLoc loc dictPrefixDollar)) supers
        args = sups ++ meths
        lengthMaybe :: Maybe EType -> Int
        lengthMaybe Just{} = 1
        lengthMaybe Nothing = 0
        instBind (Fcn i _) = lengthMaybe $ lookup i mits
        instBind (Sign is _) = sum ((\ i -> lengthMaybe $ lookup i mits) <$> is)
        instBind _ = 0
        -- When the method type has nested quantifiers the type checker cannot handle
        --  m = mDflt
        -- so we eta expand the definition t
        --  m $1 ... = mDflt $1 ...
        mkDefault i t = ELam loc [Eqn vs $ simpleAlts $ eApps (EVar dfltId) vs]
          where dfltId = setSLocIdent loc $ mkDefaultMethodId $ qualIdent clsMdl i
                vs = [EVar $ mkIdentSLoc loc $ "$" ++ show k | k <- [0 .. countArrows t - 1] ]

    let body = eEqns [] $ eLetB extra $ eApps (EVar $ mkClassConstructor qiCls) args
        bind = Fcn iInst body
        sign = Sign [iInst] $ eForall vks $ addConstraints ctx cc
    addInstTable [(EVar iInst, vks, ctx, cc, fds)]
    return (instBind, [sign, bind])
    )

  let instBindSum = foldr (\ f b x -> f x + b x) (const 0) instBinds
  case filter ((1 /=) . instBindSum) bs of
    [] -> return ()
    b:_ -> tcError (getSLoc b) (if instBindSum b < 1
      then "superflous instance binding"
      else "ambiguous instance binding"
      )

{-
  if qiCls == identDataTypeableTypeable then
    trace ("instance Typeable ignored"
    return []
   else
-}
  return (dinst : concat defs)

expandInst d = return [d]

---------------------

tcDefsValue :: HasCallStack => [EDef] -> T [EDef]
tcDefsValue adefs = do
--  tcTrace $ "tcDefsValue: ------------ start"
  -- Gather up all type signatures, and put them in the environment.
  -- Definitions with no type signature will be missing.
  mapM_ addValueType adefs
  mn <- gets moduleName
  let recPats = [(i, fields) | Pattern (i, vks) _ _ <- adefs
                            , let fields = patSynFields vks
                            , not (null fields)]
      -- A selector's type becomes available when its pattern synonym's
      -- type does. Follow that dependency when inferring unsigned bindings.
      owners = M.fromList [(f', i) | (i, fields) <- recPats, f <- fields
                                   , f' <- [f, qualIdent mn f]]
  signedSelectors <- fmap concat $ forM recPats $ \ (i, fields) -> do
    multCheck fields
    vt <- gets valueTable
    case stLookup "pattern synonym" (qualIdent mn i) vt of
      Right (Entry _ t) -> addPatSyn fields t i >> addPatSynSelectors fields t
      Left _            -> pure []
  defs <- concat<$> mapM (dsPatBind <=< dsEFieldsBind) adefs
  let sccs = fst $ sccDefs owners defs
      tcSCC (AcyclicSCC d@Pattern{}) = tcPatSyn d
      tcSCC (AcyclicSCC d) = tInferDefs [d]
      tcSCC (CyclicSCC ds) = tInferDefs ds
  --traceM $ "tcDefsValue: unsigned=" ++ show unsigned
  -- type infer and enter each SCC in the symbol table
  -- return inferred Sign
  signDefs <- mapM tcSCC sccs
  defs' <- concat <$> mapM expandPatSyn defs
--  traceM $ "tcDefsValue: ------------ expandPatSyn"
--  traceM $ showEDefs defs'
--  tcTrace $ "tcDefsValue: ------------ check"
  --  type check all definitions (the inferred ones will be rechecked)
  defs'' <- mapM (\ d -> do { tcReset; tcDefValue d}) defs'
  let defs''' = signedSelectors ++ concat signDefs ++ defs''
--  traceM $ "tcDefsValue: ------------ done"
--  traceM $ showEDefs defs'''
  pure defs'''

-- Find definitions without a type signature and split them
-- into strongly connected components.
-- Also return definitions with signatures.
sccDefs :: M.Map Ident -> [EDef] -> ([SCC EDef], [EDef])
sccDefs selectorOwners defs =
  let smap = M.fromList $ [ (i, ()) | Sign is _ <- defs, i <- is ]
      -- Split Fcn into those without and with type signatures
      (unsigns, signs) = partition noSign defs
        where noSign (Fcn i _) = hasNoSign i
              noSign (Pattern (i, _) _ _) = hasNoSign i
              noSign (PatBind _ _) = impossible
              noSign _ = False
              hasNoSign i = isNothing $ M.lookup i smap
      -- split the unsigned defs into strongly connected components
      sccs = stronglyConnComp $ map node unsigns
      node d@(Fcn i es) = (d, i, eqnDeps es)
      node d@(Pattern (i, _) p me) =
        (d, i, deps (patVars p) (allVarsPat p []) ++ maybe [] eqnDeps me)
      node _ = undefined
      eqnDeps es
        | M.null selectorOwners = allVarsEqns es
        | otherwise = concatMap (\ e@(Eqn ps (EAlts _ bs)) ->
            deps (concatMap patVars ps ++ getBindsVars bs) (allVarsEqns [e])) es
      deps bound = concatMap (\ v ->
        v : [owner | Just owner <- [M.lookup v selectorOwners], v `notElem` bound])
  in  (sccs, signs)

-- Infer a type for a strongly connected component of definitions.
-- Enter the deduced types into the global symbol table and return
-- signatures with the deduced types.
tInferDefs :: [EDef] -> T [EDef]
tInferDefs fcns = do
--  traceM "tInferDefs"
  tcReset
  -- Invent type variables for the definitions
  xts <-
       let f (Fcn i _)            = do t <- newUVar; pure [(i, t)]
           f (Pattern (i, _) _ _) = do t <- newUVar; pure [(i, t)]
           f _                    = impossible
       in  concat <$> mapM f fcns
  --tcTrace $ "tInferDefs: " ++ show (map fst xts)
  -- Temporarily extend the local environment with the type variables
  withExtVals xts $ do
    -- Infer types for all the Fcns, ignore the new bodies.
    -- The bodies will be re-typecked in tcDefsValues.
    let tc (Fcn _ eqns) (_, t)   = do tcEqns False t eqns; return ()
        tc (Pattern (i,_) _ _) _ = tcError (getSLoc i) "Cannot infer recursive pattern synonym types"
        tc _ _ = impossible
    zipWithM_ tc fcns xts
  -- Get the unsolved constraints
  ctx <- getUnsolved
  -- For each definition, quantify over the free meta variables, and include
  -- context mentioning them.
  let genTop :: (Ident, EType) -> T EDef
      genTop (i, t) = do
        t' <- derefUVar t
        let vs = metaTvs [t']
            ctx' = filter (\ c -> not (null (vs `intersect` metaTvs [c]))) ctx
            t'' = addConstraints ctx' t'
            vs' = metaTvs [t'']
        t''' <- quantify vs' t''
        --tcTrace $ "tInferDefs: " ++ showIdent i ++ " :: " ++ showEType t'''
        extValQTop i t'''
        return $ Sign [i] t'''
  mapM genTop xts

getUnsolved :: T [EConstraint]
getUnsolved = do
  _ <- solveConstraints
  ctx <- gets (map snd . constraints)
  ctx' <- mapM derefUVar ctx
  putConstraints []
  return $ nubBy eqEType ctx'

addValueType :: EDef -> T ()
addValueType adef = do
  mn <- gets moduleName
  -- tcTrace ("addValueType: " ++ showEDefs [adef])
  let addConFields _     (Constr _ _ _ _ (Left _)) = return ()
      addConFields tycon (Constr evks _ _ _ (Right fs)) = mapM_ addField fs
        where evs = map idKindIdent evks
              -- Don't add fields with existentials
              addField (fld, (_, ty)) | null (freeTyVars [ty] `intersect` evs) = do
                (fe, fty) <- tLookup "addValueType?" $ mkGetName tycon fld
                extValETop fld fty fe
              addField _ = return ()

  case adef of
    Sign is@(i:_) t | isConIdent i -> do
      -- pattern signature
      t' <- canonPatSynType t
      mapM_ (addPatSyn [] t') is
    Sign is t ->
      -- regular signature
      mapM_ (\ i -> extValQTop i t) is
    Data (tycon, vks) cs _ -> do
      multCheck [ c | Constr _ _ c _ _ <- cs ]
      let
        cti = [ (qualIdent mn c, either length length ets + if null ctx then 0 else 1) | Constr _ ctx c _ ets <- cs ]
        tret = tApps (qualIdent mn tycon) (map tVarK vks)
      -- The runtime encoding of data limits these, see MicroHs.EncodeData.
      when (length cs > maxConstructors) $
        tcError (getSLoc tycon) $ "too many constructors, " ++ show (length cs) ++ ", the maximum is " ++ show maxConstructors
      sequence_ [ tcError (getSLoc c) $ "too many fields, " ++ show n ++ ", the maximum is " ++ show maxFields
                | (c, n) <- cti, n > maxFields ]
      let
        addCon (Constr evks ectx c _ ets) = do
          let ts = either id (map snd) ets
              cty = EForall QExpl vks $ EForall QExpl evks $ addConstraints ectx $ foldr (tArrow . snd) tret ts
              fs = either (const []) (map fst) ets
          extValETop c cty (ECon $ ConData cti (qualIdent mn c) fs)
      mapM_ addCon cs
      mapM_ (addConFields tycon) cs
    Newtype (tycon, vks) con@(Constr _ _ c _ ets) _ -> do
      let
        t = snd $ head $ either id (map snd) ets
        tret = tApps (qualIdent mn tycon) (map tVarK vks)
        fs = either (const []) (map fst) ets
      extValETop c (EForall QExpl vks $ EForall QExpl [] $ tArrow t tret) (ECon $ ConNew (qualIdent mn c) fs)
      addConFields tycon con
    ForImp _ _ _ i t -> extValQTop i t
    Class ctx (i, vks) fds ms -> addValueClass ctx i vks fds ms
    _ -> return ()

-- Add methods to symbol table
addValueTypeClass :: EDef -> T ()
addValueTypeClass (Class ctx (i, vks) fds ms) = addValueClass ctx i vks fds ms
addValueTypeClass _ = return ()

-- The parser tags record binders so positional binders never become selectors.
patSynFields :: [IdKind] -> [FieldName]
patSynFields vks = [f | IdKind f (EVar k) <- vks, k == mkIdent "$recpat"]

-- Existential fields can be matched by name but cannot escape through
-- a selector. Selectors need the required context of the pattern.
patSynSelectorTypes :: [FieldName] -> EType -> [(Int, Ident, EType)]
patSynSelectorTypes [] _ = []
patSynSelectorTypes fields patTy =
  let (reqVs, req, provVs, _, ty) = splitPatSynType patTy
      (args, result) = getArrows ty
      existentials = map idKindIdent provVs
  in  [ (n, f, eForall reqVs $ etImplies req (result `tArrow` arg))
      | (n, (f, arg)) <- zip [0..] (zip fields args)
      , null (freeTyVars [arg] `intersect` existentials) ]

addPatSynSelectors :: [FieldName] -> EType -> T [EDef]
addPatSynSelectors fields ty =
  forM (patSynSelectorTypes fields ty) $ \ (_, f, t) -> do
    extValQTop f t
    return (Sign [f] t)

-- Add a pattern synonym to the symbol table.
addPatSyn :: [FieldName] -> EType -> Ident -> T ()
addPatSyn flds at i = do
  mn <- gets moduleName
  let (_, _, _, _, t) = splitPatSynType at
      n = length $ fst $ getArrows t
      qi = qualIdent mn i
      qip = mkPatSynMatch qi
      mtch = (EVar qip, mkPatSynMatchType qip at)
  extValETop i at $ ECon $ ConSyn qi n flds mtch

-- Add mathods to the value table.
addValueClass :: [EConstraint] -> Ident -> [IdKind] -> [FunDep] -> [EBind] -> T ()
addValueClass ctx iCls vks fds ms = do
  mn <- gets moduleName
  let methIdTys = [ (i, t) | Sign is t <- ms, i <- is ]
      supTys = ctx  -- XXX should do some checking
      targs = supTys ++ map snd methIdTys
      qiCls = qualIdent mn iCls
      tret = tApps qiCls (map tVarK vks)
      cti = [ (qualIdent mn iCon, length targs) ]
      iCon = mkClassConstructor iCls
      iConTy = EForall QExpl vks $ foldr tArrow tret targs
      tvs = map (EVar . idKindIdent) vks
      methIdTys' = map (\ (i, t) -> (i, EForall QExpl vks $ tApps qiCls tvs `tImplies` t)) methIdTys
      addMethod (i, t) = extValETop i t (EVar $ qualIdent mn i)
  extValETop iCon iConTy (ECon $ ConData cti (qualIdent mn iCon) [])
  mapM_ addMethod methIdTys'
  -- Update class table, now with actual constructor type.
--  traceM $ "addValueClass " ++ show (iCls, vks)
  -- expand all type synonyms before entering the table
  info <- ClassInfo vks <$>
                    mapM expandSyn ctx <*>
                    expandSyn iConTy <*>
                    mapM (\ (i, t) -> (,) i <$> expandSyn t) methIdTys' <*>
                    return (mkIFunDeps (map idKindIdent vks) fds)
  addClassTable qiCls info

mkClassConstructor :: Ident -> Ident
mkClassConstructor i = addIdentSuffix i "$C"

tcDefValue :: HasCallStack =>
              EDef -> T EDef
tcDefValue adef =
  assertTCMode (==TCExpr) $
  case adef of
    Fcn i eqns -> do
      (_, t) <- tLookup "type signature" i
--      when (isConIdent i) $ do
--        tcTrace $ "tcDefValue: patsyn\n" ++ show i ++ " :: " ++ show t
--        tcTrace $ "tcDefValue:\n" ++ showEDefs [adef]
--      tcTrace $ "tcDefValue: ------- start " ++ showIdent i
--      tcTrace $ "tcDefValue: " ++ showIdent i ++ " :: " ++ showExpr t
--      tcTrace $ "tcDefValue: " ++ showEDefs [adef]
      teqns <- tcEqns True t eqns
--      tcTrace ("tcDefValue: after\n" ++ showEDefs [adef, Fcn i teqns])
--      cs <- gets constraints
--      tcTrace $ "tcDefValue: constraints: " ++ show cs
      checkConstraints
      mn <- gets moduleName
--      tcTrace $ "tcDefValue: " ++ showIdent i ++ " done"
      return $ Fcn (qualIdent' mn i) teqns
    ForImp cc sf ie i t -> do
      mn <- gets moduleName
      -- Keep the newtypes for C types, see cNewtypes.
      t' <- withSomeNewtypesAsSyns ((`notElem` map fst cNewtypes) . unIdent) (expandSynLoc t)
      pure $ ForImp cc sf ie (qualIdent' mn i) t'
    -- Check that a foreign export match the declaration type.
    -- In most cases the types will be the same, but the declaration can be overloaded
    -- so we need to ensure that it is compatible with the export definition.
    ForExp cc ms e t -> do
      ((e', t'), ds) <- solveAndDefault True $ tInferExpr (ESign e t)
      t'' <- withNewtypeAsSyns (expandSynLoc t')
      let e'' = eLetB (eBinds ds) e'
      pure $ ForExp cc (Just $ fromMaybe (showExpr e) ms) e'' t''
    Pattern{} -> impossible
    _ -> return adef

qualIdent' :: IdentModule -> Ident -> Ident
qualIdent' mn i | isInstId i = i
                | otherwise  = qualIdent mn i

-- This is only used during inference.
-- When doing type checking the actual Pattern definition will have been
-- removed by expandPatSyn.
-- The important thing here is the call to addPatSyn
tcPatSyn :: EDef -> T [EDef]
tcPatSyn (Pattern (ip, vks) p me) = do
--  traceM $ "tcPatSyn: enter " ++ show (ip, vks, p, me)
  let step [] t = tcPat (Check t) =<< dsEFields p
      step (ik:iks) t = do
        (ti, tr) <- unArrow (getSLoc ik) t
        withExtVal (idKindIdent ik) ti $ step iks tr
  pty <- newUVar   -- invent a type
  (sks, dicts, _p) <- step vks pty
  let ctx2 = map snd dicts
--  traceM $ "tcPatSyn: pat " ++ show (sks, ctx2)
  case me of Nothing -> pure (); Just e -> void $ tcEqns False pty e
  ctx1 <- getUnsolved
--  traceM $ "tcPatSyn: ctx " ++ show ctx1
  ty0 <- addConstraints ctx2 <$> derefUVar pty
  let ctx1' = deleteFirstsBy eqEType ctx1 ctx2   -- remove provided from required
      (sks', sub) = tyVarSubst sks ty0           -- turn skolems
      ty1 = subst sub ty0                        --    into rigid tyvars
  ty2 <- quantify (metaTvs [ty1]) (addConstraints ctx1' ty1)
  let (vs, ty3) = unForall ty2
      ty4 = eForall' QImpl (sks' ++ vs) ty3      -- add the skolems tyvars
  ty5 <- canonPatSynType ty4
--  traceM $ "tcPatSyn: tys " ++ show (ty0, ty1, ty2, ty3, ty4, ty5)
  let fields = patSynFields vks
  addPatSyn fields ty5 ip
  selectors <- addPatSynSelectors fields ty5
--  traceM ("tcPatSyn: after " ++ show (ip, ty5))
  return (Sign [ip] ty3 : selectors)
tcPatSyn _ = impossible

-- Add implicit forall
addForall :: QForm -> EType -> T EType
addForall _ t@EForall{} = return t
addForall expl t = do
  bvs <- stKeysU <$> gets valueTable           -- bound outside
  let fvs = freeTyVars [t]                     -- free variables in t
      -- these are free, and need quantification.  eDummy indicates missing kind
      iks = map (\ i -> IdKind i eDummy) (fvs \\ bvs)
  --when (not (null iks)) $ tcTrace ("addForall: " ++ show (t, eForall iks t))
  return $ eForall' expl iks t

-- Add implicit forall and kind check, in type mode
tCheckTypeTImpl :: HasCallStack => QForm -> EType -> EType -> T EType
tCheckTypeTImpl expl tchk t = tCheckTypeT tchk =<< addForall expl t

-- Check type in type mode
tCheckTypeT :: HasCallStack => EType -> EType -> T EType
tCheckTypeT = tCheck tcTypeT

-- Infer type in type mode
tInferTypeT :: HasCallStack => EType -> T (EType, EKind)
tInferTypeT t = tInfer tcTypeT t

-- Kind check a type while already in type checking mode
tcTypeT :: HasCallStack =>
           Expected -> EType -> T EType
tcTypeT mk t = assertTCMode (==TCType) $ tcExpr mk (dsType t)

-- Kind check a type while in value checking mode
tcType :: HasCallStack =>
          Expected -> EType -> T EType
tcType mk = assertTCMode (==TCExpr) . withTypeTable . tcTypeT mk

-- Sort check a kind while already in sort checking mode
tcKindT :: HasCallStack =>
           Expected -> EKind -> T EKind
tcKindT mk t =
--  trace ("tcKindT: " ++ show (mk, t)) $
  assertTCMode (==TCKind) $ tcExpr mk t

-- Sort check a kind while in type checking mode
tcKind :: HasCallStack =>
          Expected -> EKind -> T EKind
tcKind mk = assertTCMode (==TCType) . withTypeTable . tcKindT mk

-- When inferring the type, the resulting type will
-- be assigned to the TRef (using tSetRefType),
-- and can then be read of (using tGetRefType).
-- When checking, the expected type is simply given.
data Expected = Infer TRef | Check EType
--  deriving(Show)

{-
instance Show Expected where
  show (Infer r) = "(Infer " ++ show r ++ ")"
  show (Check t) = "(Check " ++ showExpr t ++ ")"
-}
instance Pretty Expected where
  pPrintPrec l _ (Infer r) = parens $ text "Infer" <+> pPrint0 l r
  pPrintPrec l _ (Check t) = parens $ text "Check" <+> pPrint0 l t


tInfer :: forall a b . HasCallStack =>
          (Expected -> a -> T b) -> a -> T (Typed b)
tInfer tc a = do
  ref <- newUniq
  a' <- tc (Infer ref) a
  t <- tGetRefType ref
  return (a', t)

tCheck :: forall a b . (Expected -> a -> T b) -> EType -> a -> T b
tCheck tc t = tc (Check t)

tInferExpr :: HasCallStack =>
              Expr -> T (Typed Expr)
tInferExpr = tInfer tcExpr

tCheckExpr :: HasCallStack =>
              EType -> Expr -> T Expr
tCheckExpr t e | Just (ctx, t') <- getImplies t = do
--  tcTrace $ "tCheckExpr: " ++ show (e, ctx, t')
  xt <- expandSyn t
  unless (eqEType t xt) undefined
  d <- newADictIdent (getSLoc e)
  e' <- withDict d ctx $ tCheckExprAndSolve t' e
  return $ eLam [EVar d] e'

tCheckExpr t e = tCheck tcExpr t e

tGetRefType :: HasCallStack =>
               TRef -> T EType
tGetRefType ref = do
  m <- gets uvarSubst
  case IM.lookup ref m of
    Nothing -> return (EUVar ref)
    Just t  -> return t

-- Set the type for an Infer
tSetRefType :: HasCallStack =>
               SLoc -> TRef -> EType -> T ()
tSetRefType loc ref t = do
  m <- gets uvarSubst
  case IM.lookup ref m of
    Nothing -> putUvarSubst (IM.insert ref t m)
    Just tt -> unify loc tt t

-- Get the type of an already set Expected
tGetExpType :: Expected -> T EType
tGetExpType (Check t) = return t
tGetExpType (Infer r) = tGetRefType r

tcExpr :: HasCallStack =>
          Expected -> Expr -> T Expr
tcExpr mt ae =
  case ae of
    -- Only literals are needed in the context, for "arising from the literal".
    ELit _ _ -> tcExprR mt ae
    _        -> tcExprR mt ae {-do
  tcTrace ("tcExpr enter: mt=" ++ show mt ++ " ae=" ++ showExpr ae)
  r <- tcExprR mt ae
  tcTrace ("tcExpr exit: " ++ showExpr r)
  return r -}
tcExprR :: HasCallStack =>
           Expected -> Expr -> T Expr
tcExprR mt ae =
  let { loc = getSLoc ae } in
--  trace ("tcExprR " ++ show (ae, mt)) $
  case ae of
    EVar i | isIdent dictPrefixDollar i -> do
             -- Magic variable that just becomes the dictionary
             d <- newIdent (getSLoc i) dictPrefixDollar
             case mt of
               Infer _ -> impossible
               Check t -> addConstraint d t
             return (EVar d)

           | isDummyIdent i -> tcError loc "_ cannot be used as a variable"
           | otherwise -> do
             -- Type checking an expression (or type)
             (e, t) <- tLookupV i
             -- Variables bound in patterns start out with an (EUVar ref) type,
             -- which can be instantiated to a polytype.
             -- Dereference such a ref.
             t' <-
               case t of
                 EUVar r -> fmap (fromMaybe t) (getUVar r)
                 _ -> return t
--             tcTrace $ "EVar: " ++ showIdent i ++ " :: " ++ showExpr t ++ " = " ++ showExpr t' ++ " mt=" ++ show mt
             instSigma loc e t' mt
    EQVar e t ->  -- already resolved, just instantiate
             instSigma loc e t mt

    EApp _ _ -> tcExprAp mt ae []

    EOper e ies -> tcOper e ies >>= tcExpr mt
    ELam _ qs -> tcExprLam mt loc qs
    EQLit lloc mq lit@(LStr _) ->
      -- Turn M."foo" into M.fromString ("foo" :: [Char])
      tcExpr mt $ EApp (EVar $ qualIdent mq $ mkIdentSLoc lloc "fromString") (ESign (ELit lloc lit) eStr)
        where eStr = EListish $ LList [EVar $ mkBuiltin loc "Char"]
    EQLit _ _ _ -> impossible
    ELit _ lit -> do
      tcm <- gets tcMode
      case tcm of
        TCType ->
          case lit of
            LStr _ -> instSigma loc (ELit loc lit) (tConI loc nameSymbol) mt
            LInteger _ -> instSigma loc (ELit loc lit) (tConI loc nameNat) mt
            _      -> impossible
        TCExpr -> do
          let getExpected (Infer _) = pure Nothing
              getExpected (Check t) = Just <$> derefUVar t
          case lit of
            LInteger i -> do
              mex <- getExpected mt
              case mex of
                -- Convert to Int in the compiler, that way (99::Int) will never involve fromInteger
                -- (which is not always in scope).
                Just (EVar v) | v == identInt     -> tcLit  mt loc (LInt    (fromInteger i))
                              | v == identInt64   -> tcLit  mt loc (LInt64  (fromInteger i))
                              | v == identWord    -> tcLit' mt loc (LInt    (fromInteger i)) (tConI loc nameWord)
                              | v == identWord64  -> tcLit' mt loc (LInt64  (fromInteger i)) (tConI loc nameWord64)
                              | v == identDouble  -> tcLit  mt loc (LDouble (fromInteger i))
                              | v == identFloat   -> tcLit  mt loc (LFloat  (fromInteger i))
                              | v == identInteger -> tcLit  mt loc lit
                _ -> do
                  (f, ft) <- tInferExpr (EVar (mkBuiltin loc "fromInteger"))
                  (_at, rt) <- unArrow loc ft
                  -- We don't need to check that _at is Integer, it's part of the fromInteger type.
                  instSigma loc (EApp f ae) rt mt
            LRat r -> do
              mex <- getExpected mt
              case mex of
                Just (EVar v) | v == mkIdent nameDouble -> tcLit mt loc (LDouble (fromRational r))
                              | v == mkIdent nameFloat  -> tcLit mt loc (LFloat (fromRational r))
                _ -> do
                  (f, ft) <- tInferExpr (EVar (mkBuiltin loc "fromRational"))
                  (_at, rt) <- unArrow loc ft
                  -- We don't need to check that _at is Rational, it's part of the fromRational type.
                  instSigma loc (EApp f ae) rt mt
            -- This implements OverloadedStrings.  It causes a small slowdown (2%)
            LStr s -> do
              mex <- getExpected mt
              case mex of
                Just (EApp (EVar lst) (EVar c))
                 | lst == identList && c == identChar -> tcLit mt loc lit
                Just (EVar bs)
                 | bs == identByteString -> tcLit mt loc (LBStr (BS.pack s))
                _ -> do
                  (f, ft) <- tInferExpr (EVar (mkBuiltin loc "fromString"))
                  (_at, rt) <- unArrow loc ft
                  -- We don't need to check that _at is String, it's part of the fromString type.
                  --tcTrace ("LStr " ++ show (loc, r))
                  instSigma loc (EApp f ae) rt mt
            -- Not LInteger, LRat, LStr
            _ -> tcLit mt loc lit
        _ -> impossible
    ECase a arms -> do
      -- XXX should look more like EIf
      -- Solve the scrutinee's constraints before checking the arms.
      -- Solving can refine its type (e.g., HasField for r.f), and a
      -- GADT pattern needs the refined type for its given equalities.
      ((ea, ta), bs) <- solveLocalConstraints $ tInferExpr a
      tt <- tGetExpType mt
      earms <- mapM (tcArm tt ta) arms
      return (ECase (eLetB (eBinds bs) ea) earms)
    ELet bs a -> tcBinds bs $ \ ebs -> do { ea <- tcExpr mt a; return (ELet ebs ea) }
    ETuple es ->
      case unTuple mt of
        Just ts | length ts == length es -> do
          ees <- zipWithM tCheckExpr ts es
          return (ETuple ees)
        _ -> do
          (ees, tes) <- mapAndUnzipM tInferExpr es
          let
            n = length es
            ttup = tApps (tupleConstr loc n) tes
          munify loc mt ttup
          return (ETuple ees)
    EParen e -> tcExpr mt e
    EDo mmn ass -> do
      env <- gets valueTable
      active <- gets useApplicativeDo
      case if active && isNothing mmn then dsApplicativeDo env loc ass else Nothing of
        Just appDo -> tcExpr mt appDo
        Nothing -> do
          case ass of
            [] -> impossible
            [as] ->
              case as of
                SThen a -> tcExpr mt a
                s -> tcError (getSLoc s) "bad final do statement"
            as : ss -> do
              let mkQual name = maybe (mkBuiltin loc name) (\mn -> qualIdent mn (mkIdentSLoc loc name)) mmn
              case as of
                SBind p a -> do
                  nofail <- failureFree p
                  let
                    sbind = mkQual ">>="
                    x = eVarI loc "$b"
                    patAlt = [(p, simpleAlts $ EDo mmn ss)]
                    failMsg s = EApp (EVar (mkQual "fail")) (ELit loc (LStr s))
                    failAlt =
                      if nofail then []
                      else [(eDummy, simpleAlts $ failMsg "bind")]
                  tcExpr mt (EApp (EApp (EVar sbind) a)
                                  (eLam [x] (ECase x (patAlt ++ failAlt))))
                SThen a -> do
                  let sthen = mkQual ">>"
                  tcExpr mt (EApp (EApp (EVar sthen) a) (EDo mmn ss))

                SLet bs ->
                  tcExpr mt (ELet bs (EDo mmn ss))

                SRec xs -> tcExpr mt $ EDo mmn (dsSRec mmn (mkQual "_mfix") (mkQual "return") xs : ss)

    ESectL e i -> tcLSect e i >>= tcExpr mt
    ESectR i e -> tcRSect i e >>= tcExpr mt
    EIf e1 e2 e3 -> do
      e1' <- tCheckExpr (tBool (getSLoc e1)) e1
      case mt of
        Check t -> do
          e2' <- checkSigma e2 t
          e3' <- checkSigma e3 t
          return (EIf e1' e2' e3')
        Infer ref -> do
          (e2', t2) <- tInferExpr e2
          (e3', t3) <- tInferExpr e3
          e2'' <- subsCheck loc e2' t2 t3
          e3'' <- subsCheck loc e3' t3 t2
          tSetRefType loc ref t2
          return (EIf e1' e2'' e3'')

    -- Translate (if | a1; | a2 ...) into
    --           (case [] of _ | a1; | a2 ...)
    EMultiIf a ->
      case a of
        EAlts [([], e)] [] -> tcExpr mt e
        _                  -> tcExpr mt $ ECase (EListish (LList [])) [(EVar (mkIdent "_"), a)]

    EListish (LList es) ->
      case unList mt of
        Just t -> do
          es' <- mapM (tCheckExpr t) es
          return (EListish (LList es'))
        _ -> do
          te <- newUVar
          munify loc mt (tApp (tList loc) te)
          es' <- mapM (tCheckExpr te) es
          return (EListish (LList es'))
    EListish (LCompr eret ass) -> do
      tr <- newUVar
      let
        doStmts :: [EStmt] -> [EStmt] -> T ([EStmt], Typed Expr)
        doStmts rss xs =
          case xs of
            [] -> do
              r <- tInferExpr eret
              return (reverse rss, r)
            as : ss ->
              case as of
                SBind p a -> do
                  v <- newUVar
                  ea <- tCheckExprAndSolve (tApp (tList loc) v) a
                  tCheckPatC tr v p $ \ ep -> doStmts (SBind ep ea : rss) ss
                SThen a -> do
                  ea <- tCheckExprAndSolve (tBool (getSLoc a)) a
                  doStmts (SThen ea : rss) ss
                SLet bs ->
                  tcBinds bs $ \ ebs ->
                    doStmts (SLet ebs : rss) ss
                SRec _ ->
                  tcError (getSLoc as) "rec not allowed"
      (rss, (ea, ta)) <- doStmts [] ass
      unify loc tr (tApp (tList loc) ta)
      munify loc mt tr
      return (EListish (LCompr ea rss))
    EListish (LParCompr eret qss) -> do
      -- Desugar parallel list comprehensions here, after RecordWildCards
      -- expansion (dsEFields): computing bound variables any earlier would
      -- crash on '..' patterns and mis-handle non-linear matches.
      qss' <- mapM (mapM dsEStmtFields) qss
      e <- dsParCompr loc eret qss'
      tcExpr mt e
    EListish (LFrom       e)        -> tcExpr mt (enumCall loc "From" [e])
    EListish (LFromTo     e1 e2)    -> tcExpr mt (enumCall loc "FromTo" [e1, e2])
    EListish (LFromThen   e1 e2)    -> tcExpr mt (enumCall loc "FromThen" [e1,e2])
    EListish (LFromThenTo e1 e2 e3) -> tcExpr mt (enumCall loc "FromThenTo" [e1,e2,e3])
    ESign e t -> do
      tcm <- gets tcMode
      case tcm of
        TCType -> do
          -- A kind signature `t :: k` at the type level (e.g. the empty
          -- constraint `() :: Constraint`): check the kind, then the
          -- type against it.
          k' <- tcKind (Check sKind) t
          e' <- tCheckTypeT k' e
          munify loc mt k'
          return (ESign e' k')
        _ -> do
{-
      -- As a hack, translate 'e :: T' to 'let s$999 :: T; s$999 = e in s$999'
      -- This will ensure that dictinaries are inserted in the right place.
      i <- newIdent (getSLoc e) "s"
      tcExpr mt $ ELet [Sign [i] t, Fcn i $ eEqns [] e] (EVar i)
-}
          t' <- withTypeTable $ tCheckTypeTImpl QImpl kType t >>= expandSyn
          case splitContext t' of
            -- No context, handle this without a 'let' to avoid bloat.
            ([], [], _) -> do
              e' <- instSigma loc e t' mt
              tCheckExpr t' e'
            _ -> do
              -- We have a forall/context.  As a hack, translate 'e :: T' to
              -- let s$999 :: T; s$999 = e in s$999
              -- This will ensure that dictinaries are inserted in the right place.
              -- XXX Maybe it would be better to have this as part of the code above?
              -- Or maybe do this rewrite all the time?
              i <- newIdent (getSLoc e) "s"
              let et = ELet [Sign [i] t, Fcn i $ eEqns [] e] (EVar i)
              tcExpr mt et

    -- Only happens in type&kind checking mode.
    EForall b vks t ->
--      assertTCMode (==TCType) $
      withVks vks $ \ vks' -> do
        tt <- tcExpr mt t
        derefUVar (EForall b vks' tt)
    EUpdate e flds -> do
      ises <- concat <$> mapM (dsEField flds e) flds
      mc <- getExprCon e
      case mc of
        Nothing -> do
          let ies = [ (i, e') | EField [i] e' <- ises ]
          if length ies == length ises then do   -- all updates are non-nested
            useCase <- needDsCase mt (map fst ies) e
            -- traceM ("useCase " ++ show (ae, useCase))
            case useCase of
              Nothing -> tcExpr mt $ foldr eSetFields e ises
              Just qd -> tcExpr mt =<< dsUpdateCase qd e ies
           else
            tcExpr mt $ foldr eSetFields e ises
        Just c  -> tcExpr mt =<< dsRecCon unsetField c e ises

    ESelect is -> do
        let x = eVarI loc "$x"
        tcExpr mt $ eLam [x] $ foldl (\ e i -> EApp (eGetField i) e) x is
    ETypeArg _ ->
        tcError loc "Bad type application"
    _ -> error $ "tcExpr: cannot handle: " ++ prettyShow (getSLoc ae) ++ " " ++ showExpr ae
      -- impossible

-- We need to use a case expression to do record updated if
--  * any field has existential type
--  * any field has universal type
--  * the type is polymorphic (i.e., potentially a polymorphic update)
-- This is partly guesswork.  We try:
--  * expected type known and "bad"
--  * type of scrutinee is "bad"
--  * the updated labels are not unique and all construct a "bad" type
needDsCase :: Expected -> [Ident] -> Expr -> T (Maybe (Ident, EDef))
needDsCase ex lbls ae =
  case ex of
    Infer _ -> need ae
    Check t -> liftA2 (<|>) (needT t) (need ae)
  where
    need :: Expr -> T (Maybe (Ident, EDef))
    need e = liftA2 (<|>)
               ((needT . snd) =<< noEffect (tInferExpr e))   -- try figuring out the type
               (asum <$> mapM needL lbls)
    -- Does the type need a case ?
    needT :: EType -> T (Maybe (Ident, EDef))
    needT at = do
      t <- expandSyn at
      case getAppM t of
        Nothing -> return Nothing
        Just (i, ts) -> do
          dt <- gets dataTable
          case M.lookup i dt of
            Just d@(Data _ cs _)   -> return $ if not (null ts) || any needC cs then Just (i, d)  else Nothing
            Just d@(Newtype _ c _) -> return $ if not (null ts) ||     needC c  then Just (i, d) else Nothing
            _ -> return Nothing        -- we don't know which type it is
    -- Does a constructor need a case?
    -- Large records (see largeRecordFieldLimit in MicroHs.Deriving)
    -- always use case desugaring for updates, since no SetField
    -- instance is generated for them. The threshold has to match the
    -- deriving cutoff.
    needC :: Constr -> Bool
    needC (Constr _ _ _ _ (Left _)) = False
    needC (Constr vs _ _ _ (Right fs)) = not (null vs) || length fs > largeRecordFieldLimit || any (isForall . snd . snd) fs
      where isForall (EForall _ _ _) = True
            isForall _ = False
    needL :: Ident -> T (Maybe (Ident, EDef))
    needL lbl = do
      vt <- gets valueTable
      case stLookupGlbUnqMany lbl vt of
        -- check the return type of an unambiguous label
        Just [Entry _ t] | (t':_, _) <- getArrows (dropForallContext t) -> needT t'
        _ -> return Nothing

-- Do a record update using case.
-- The constructors are emitted fully qualified, together with their
-- types, so updates typecheck even when the constructor itself is not
-- in scope (e.g. the type was imported without its constructors).
dsUpdateCase :: (Ident, EDef) -> Expr -> [(Ident, Expr)] -> T Expr
dsUpdateCase (qi, ddef) e ies = chkUsed . ECase e <$> mapM mkArm cs
  where
    loc = getSLoc e
    defMn = qualOf qi
    (vks, cs, isNew) =
      case ddef of
        Data (_, vks') cs' _   -> (vks', cs', False)
        Newtype (_, vks') c' _ -> (vks', [c'], True)
        _                      -> impossiblePP ddef
    tret = tApps qi (map tVarK vks)
    cti = [ (qualIdent defMn c, either length length ets + if null ctx then 0 else 1) | Constr _ ctx c _ ets <- cs ]
    mkArm (Constr _ _ _ _ (Left _)) = return (x, oneAlt x) where x = EVar $ mkIdentSLoc loc "x"
    mkArm (Constr evks ectx c _ ets) = do
      let qc = qualIdent defMn c
          fs = either (const []) (map fst) ets
          ts = either id (map snd) ets
          con | isNew     = ECon $ ConNew qc fs
              | otherwise = ECon $ ConData cti qc fs
          -- The constructor's polymorphic type, expanded as in extValETop,
          -- so pattern checking needs no valueTable entry for it and any
          -- type synonyms (e.g. String = [Char]) are already expanded.
          cty = EForall QExpl vks $ EForall QExpl evks $ addConstraints ectx $ foldr (tArrow . snd) tret ts
      cty' <- expandSyn cty
      let qcon = EQVar con cty'
          xs = [ EVar $ mkIdentSLoc loc $ "x$" ++ show i | i <- [1..length fs] ]
          fld x i = fromMaybe x $ lookup i ies
      return (eApps qcon xs, oneAlt $ eApps qcon (zipWith fld xs fs))
    chkUsed a = case map fst ies \\ [ f | Constr _ _ _ _ (Right fs) <- cs, (f, _) <- fs ] of
                  [] -> a
                  f:_ -> errorMessage loc $ "Unknown field " ++ show f

dsSRec :: Maybe Ident -> Ident -> Ident -> [EStmt] -> EStmt
dsSRec mmn imfix iret ss =
  let vs = eTuple $ map EVar $ concatMap getStmtBound ss
  in  SBind vs $ eAppI imfix $ eLam [ELazy True vs] $ EDo mmn (ss ++ [SThen $ eAppI iret vs])

-- Use fmap and (<*>) when the actions are independent and the final
-- statement returns a pure value. Preserve the scope of each do binding.
dsApplicativeDo :: ValueTable -> SLoc -> [EStmt] -> Maybe Expr
dsApplicativeDo env loc ass
  | length ass >= 2
  , SThen lastExpr <- last ass
  , Just steps <- mapM toStep (init ass)
  , let binds = [ xe | Right xe <- steps ]
        lets = [ bs | Left bs <- steps ]
        boundVars = [ x | (x, _) <- binds, not (isDummyIdent x) ]
        letVars = concatMap getBindsVars lets
        local = boundVars ++ letVars
        -- Once a let depends on an action result, keep it and following
        -- lets under the fmap lambda so their mutual scope is preserved.
        usesBound bs = any (`elem` boundVars) (concatMap allVarsBind bs)
        (letsOut, letsIn) = break usesBound lets
        floatedVars = getBindsVars (concat letsIn)
        rhsVars = concatMap (allVarsExpr . snd) binds ++ concatMap (concatMap allVarsBind) letsOut
        noCapture _ [] = True
        noCapture seen (Right (x, e) : ss) =
          (isDummyIdent x || x `notElem` seen) && noCapture (allVarsExpr e ++ seen) ss
        noCapture seen (Left bs : ss) =
          all (`notElem` seen) (getBindsVars bs) &&
          noCapture (concatMap allVarsBind bs ++ seen) ss
  , Just body <- unPure local lastExpr
  , ((_, e1) : rest) <- binds
  , resolves [] (mkBuiltin loc "fmap") ["Data.Functor.fmap"]
  , null rest || resolves [] (mkBuiltin loc "<*>") ["Control.Applicative.<*>"]
  , length (nub local) == length local
  , noCapture [] steps
  , all (`notElem` rhsVars) (boundVars ++ floatedVars) =
      let lam = eLam [ EVar x | (x, _) <- binds ] (foldr ELet body letsIn)
          app0 = eAppI2 (mkBuiltin loc "fmap") lam e1
          appAll = foldl (\ acc (_, ei) -> eAppI2 (mkBuiltin loc "<*>") acc ei) app0 rest
      in Just (foldr ELet appAll letsOut)
  | otherwise = Nothing
  where
    resolves local i names =
      i `notElem` local &&
      case stLookup "" i env of
        Right (Entry (EVar q) _) -> unIdent q `elem` names
        _ -> False
    pureNames = ["Control.Applicative.pure", "Control.Monad.return"]
    unPure local (EApp (EVar p) b) | resolves local p pureNames = Just b
    unPure local (EOper (EVar p) [(op, b)])
      | resolves local p pureNames, resolves local op ["Data.Function.$"] = Just b
    unPure _ _ = Nothing
    toStep (SBind (EVar x) e) | not (isConIdent x) = Just (Right (x, e))
    toStep (SThen e) = Just (Right (dummyIdent, e))
    toStep (SLet bs) = Just (Left bs)
    toStep _ = Nothing

-- XXX Maybe allow singleton tuples
eTuple :: [Expr] -> Expr
eTuple [e] = e
eTuple es = ETuple es

-- A heuristic to decide if an identifier is a record label.
-- If the name is in the symbol table and has function type, we say no.
isLabel :: Ident -> T Bool
isLabel i = do
  env <- gets valueTable
  case stLookup "" i env of
    Left _ -> return True  --
    Right (Entry e t) ->
      return $ isGetExpr e || countArrows t == 0

isGetExpr :: Expr -> Bool
isGetExpr (EVar g) = (getPrefix ++ ".") `isInfixOf` unIdent g
isGetExpr _ = False

tcExprAp :: HasCallStack =>
            Expected -> Expr -> [Expr] -> T Expr
--tcExprAp _ ae args | trace ("tcExprAp: " ++ show (ae, args)) False = undefined
tcExprAp mt ae args = do
  let rest = do
        (f, t) <- tInferExpr ae
        tcExprApFn mt f t args
  case ae of
    EApp f a -> tcExprAp mt f (a : args)
    EParen f -> tcExprAp mt f args
    EOper e ies -> tcOper e ies >>= \ eop -> tcExprAp mt eop args
    EVar i | isIdent dictPrefixDollar i -> impossiblePP ae
           | isDummyIdent i -> impossiblePP ae
           | otherwise -> do
             -- Type checking an expression (or type)
             (fn, t) <- tLookupV i
--             traceM ("tcExprAp " ++ show (fn, t))
             -- Variables bound in patterns start out with an (EUVar ref) type,
             -- which can be instantiated to a polytype.
             -- Dereference such a ref.
             t' <-
               case t of
                 EUVar r -> fmap (fromMaybe t) (getUVar r)
                 _ -> return t
--             tcTrace $ "exExprAp: EVar " ++ showIdent i ++ " :: " ++ showExpr t ++ " = " ++ showExpr t' ++ " mt=" ++ show mt
             case fn of
               EVar ii | ii == mkIdent "Data.Function.$", f:as <- args -> tcExprAp mt f as
               _ -> tcExprApFn mt fn t' args
    EQVar f t ->  -- already resolved
      tcExprApFn mt f t args

    ESelect is@(lbl:_) | (e:args') <- args -> do
      -- If we have parsed a e.lbl as a record select,
      -- but it turns out that the lbl is not a label,
      -- then we rejig the expression into function compositions,
      -- i.e., e . lbl.
      -- This is dodgy, since it will already have been parsed with
      -- the wrong fixity.
      b <- isLabel lbl
      if b then
        rest
       else
        let eoper = EOper e $ map (\ i -> (mkIdentSLoc (getSLoc i) ".", EVar i)) is
        in  --trace ("convert " ++ show (EApp ae e) ++ " to " ++ show eoper) $
            tcExprAp mt eoper args'

    _ -> rest

data AnArg = ArgExpr Expr EType | ArgCtx EConstraint
--  deriving Show

-- Instantiate a function, but delay generating the dictionaries.
-- When generating the dictionaries here (like tInst) there
-- is no type information; just a type variable.
-- By delaying the dictionary generation we gain more
-- type information, and can avoid let binding dictionaries by
--  * finding an already bound dictionary for the same constraint
--  * solving the constraint early
tcExprApFn :: HasCallStack =>
              Expected -> Expr -> EType -> [Expr] -> T Expr
--tcExprApFn mt fn fnt args | trace ("tcExprApFn: fn=" ++ show fn ++ ", fnt=" ++ show fnt ++ ", args=" ++ show args ++ ", mt=" ++ show mt) False = undefined
tcExprApFn mt fn atfn aargs = do
--  traceM $ "tcExprApFn: " ++ show (getSLoc aargs, mt, fn, atfn, aargs)
--  xx <- gets ctxTables
--  traceM $ "tcExprApFn: ctxTables=" ++ show xx
  let loc = getSLoc fn
--  (ctxs, tfn') <- tInstDelay atfn
--  traceM $ "tcExprApFn: (fn', tfn') = " ++ show (fn', tfn')
  let -- loop _ats aas ft | trace ("loop: " ++ show (aas, ft)) False = undefined
      loop ats [] ft = final (reverse ats) ft
      loop ats aas@(a:as) aft = do
        case nextArg aft of
          AReqd (IdKind i k) ft -> useType i k a ft
          AForall _ (IdKind i k:iks) ft | ETypeArg t <- a -> do
            -- traceM ("AForall " ++ show (i, t))
            useType i k t (EForall QExpl iks ft)
          AForall _ iks ft -> do
            ft' <- tInstForall iks ft
            loop ats aas ft'
          AConstaint ctx ft ->
            loop (ArgCtx ctx : ats) aas ft
          ARet aft' -> do
            (at, rt) <- unArrow loc aft'
            --traceM ("ARet " ++ show (at, rt))
            loop (ArgExpr a at : ats) as rt
        where useType i k t ft = do
                t' <- if t `eqEType` EVar dummyIdent
                      then newUVar
                      else tcType (Check k) t >>= expandSyn
                -- traceM ("useType: " ++ show (i, t', (subst [(i, t')] ft)))
                loop ats as (subst [(i, t')] ft)

      final :: [AnArg] -> EType -> T Expr
      final aats rt = do
{-
        rt' <- derefUVar rt
        mt' <- case mt of Check ttt -> Check <$> derefUVar ttt
                          _ -> return mt
        traceM $ "final: " ++ show (loc, aats, rt', mt')
-}
        -- We want to do the unification of rt ant mt before checking the argument to
        -- have more type information.  See tests/Eq1.hs.
        -- But instSigma may transform the input expression, so we have to be careful.
        let etmp = EUVar ugly
            ugly = -1::Int
        etmp' <- instSigma loc etmp rt mt

        let arg (ArgExpr e t) = do
--              t' <- derefUVar t
--              traceM ("final: checkSigma: " ++ show (e, t'))
              checkSigma e t
            arg (ArgCtx ctx) = newDict loc ctx
        args <- mapM arg aats
        let res = foldl EApp fn args
--        traceM (show res)

--        cc <- gets constraints
--        traceM $ "tcExprApFn: constraints=" ++ show cc

        case etmp' of
          EUVar _ -> return res   -- instSigma did nothing, this is the common case
          _ -> return $ substEUVar [(ugly, res)] etmp'


  loop [] aargs atfn

-- Is a pattern failure free?
failureFree :: EPat -> T Bool
failureFree p@(EVar _) = failureFreeAp [] p
failureFree p@(EApp _ _) = failureFreeAp [] p
failureFree (ETuple ps) = and <$> mapM failureFree ps
failureFree (ESign p _) = failureFree p
failureFree (EAt _ p) = failureFree p
failureFree (ELazy True _) = return True
failureFree (ELazy False p) = failureFree p
failureFree (EViewPat _ p) = failureFree p
failureFree (EParen p) = failureFree p
failureFree (EUpdate c fs) = do          -- record pattern, e.g. C { f = p, .. }
  b <- failureFreeAp [] c
  bs <- mapM fieldFree fs
  return (b && and bs)
  where fieldFree (EField _ p) = failureFree p
        fieldFree (EFieldPun _) = return True
        fieldFree EFieldWild = return True
failureFree _ = return False

failureFreeAp :: [Bool] -> EPat -> T Bool
failureFreeAp bs (EApp f a) = do
  b <- failureFree a
  failureFreeAp (b:bs) f
failureFreeAp bs (EVar v) | not (isConIdent v) = return True
                          | otherwise = do
                              (con, _) <- tLookupV v
                              return $ case con of
                                ECon (ConNew _ _) -> and bs
                                ECon (ConData [_] _ _) -> and bs  -- single constructor
                                _ -> False
failureFreeAp bs (ESign p _) = failureFreeAp bs p
failureFreeAp _ _ = return False  -- bad pattern, just ignore

eSetFields :: EField -> Expr -> Expr
eSetFields (EField is e) r =
  let loc = getSLoc is
      eCompose = EVar $ mkBuiltin loc "composeSet"
      has = map eHasField $ init is
      set1 = eSetField (last is)
      set = foldr (EApp . EApp eCompose) set1 has
  in  EApp (EApp set r) e
eSetFields _ _ = impossible

eHasField :: Ident -> Expr
eHasField i = EApp (EVar ihas) (eProxy i)
  where ihas = mkBuiltin (getSLoc i) "hasField"

eSetField :: Ident -> Expr
eSetField i = EApp (EVar iset) (eProxy i)
  where iset = mkBuiltin (getSLoc i) "setField"

eGetField :: Ident -> Expr
eGetField i = EApp (EVar iget) (eProxy i)
  where iget = mkBuiltin (getSLoc i) "getField"

eProxy :: Ident -> Expr
eProxy i = ESign proxy (EApp proxy (ELit loc (LStr (unIdent i))))
  where proxy = EVar $ mkBuiltin loc "Proxy"
        loc = getSLoc i

-- Turn
--   p = e
-- into (x1..xn are the variables in p)
--   tmp = e
--   x1 = case tmp of p -> x1
--   ...
--   xn = case tmp of p -> xn
-- Take care with bindings like x@p = e and turn them into
--   x = e
--   x1 = case x of p -> x1
--   ...
-- Extra weird, x@y@p
--   x = y
--   y = e
--   ...
dsPatBind :: EBind -> T [EBind]
dsPatBind (PatBind p e) = do
  let (xs, p') = getAts p
  (v, ys) <- case xs of
               [] -> do v <- newIdent (getSLoc e) patBindPrefix; return (v, [])
               v:vs -> return (v, vs)
  let de = fcn v e
      dy = map (\ y -> fcn y (EVar v)) ys
      ds = [ fcn i (ECase (EVar v) [(p', oneAlt $ EVar i)]) | i <- patVars p' ]
      fcn i b = Fcn i (eEqns [] b)
  return $ de : dy ++ ds
dsPatBind b = return [b]

patBindPrefix :: String
patBindPrefix = "pb"

isPatBindVar :: Ident -> Bool
isPatBindVar = isPrefixOf (patBindPrefix ++ uniqIdentSep) . unIdent

getAts :: EPat -> ([Ident], EPat)
getAts (EAt x p) = (x:xs, p') where (xs, p') = getAts p
getAts p = ([], p)

dsEFieldsBind :: EBind -> T EBind
dsEFieldsBind (PatBind p e) = PatBind <$> dsEFields p <*> return e
dsEFieldsBind b = return b

-- Expand RecordWildCards in comprehension statements before computing
-- the variables a parallel branch binds.
dsEStmtFields :: EStmt -> T EStmt
dsEStmtFields (SBind p e) = SBind <$> dsEFields p <*> pure e
dsEStmtFields (SLet bs) = SLet <$> mapM dsEFieldsBind bs
dsEStmtFields (SRec ss) = SRec <$> mapM dsEStmtFields ss
dsEStmtFields s@(SThen _) = pure s

-- Build a (possibly parallel) list comprehension.
-- A single branch '[e | qs]' is the ordinary comprehension.
-- Multiple branches '[e | qsA | qsB | ...]' zip the branch lists together.
-- Only variables used in the body are tupled (staying clear of the tuple
-- size limit); a variable bound in two branches is rejected with a clean
-- error instead of an illegal non-linear pattern.
-- The desugaring only uses core syntax (ELet, EVar, ETuple, EListish) plus
-- the always-available list constructors ':' and '[]', so it also works
-- when the Prelude is not imported.
dsParCompr :: SLoc -> Expr -> [[EStmt]] -> T Expr
dsParCompr _ eret [qs] = pure (EListish (LCompr eret qs))
dsParCompr loc eret qss = do
  let used = allVarsExpr eret
      vss = map (nub . filter (`elem` used) . concatMap getStmtBound) qss
  case concat vss \\ nub (concat vss) of
    d : _ -> tcError loc $ "variable bound in more than one parallel branch: " ++ unIdent d
    _ -> pure ()
  let lists = zipWith mkList vss qss
      mkList vs qs = EListish (LCompr (tupOf vs) qs)
      -- Right-nested, like pat below: $parZip l1 ($parZip l2 l3)
      -- matches (t1, (t2, t3)). A foldl1 here would build a
      -- left-nested ((t1, t2), t3) the pattern can never match.
      zipped = foldr1 (\ a b -> eApp2 (EVar zipId) a b) lists
      pat = foldr1 (\ a b -> ETuple [a, b]) (map tupOf vss)
      -- A branch's used variables as one tuple pattern/expression:
      -- no variables becomes (), one variable stays bare, the rest nest
      -- in pairs (never hitting the tuple size limit).
      tupOf []  = ETuple []
      tupOf [v] = EVar v
      tupOf vs  = foldr1 (\ a b -> ETuple [a, b]) (map EVar vs)
      -- A tiny local zip; '$' cannot appear in user code, so no clashes.
      zipId = mkIdentSLoc loc "$parZip"
      x  = mkIdentSLoc loc "$px";  xs = mkIdentSLoc loc "$pxs"
      y  = mkIdentSLoc loc "$py";  ys = mkIdentSLoc loc "$pys"
      cons = mkIdent ":"
      pCons a as = EApp (EApp (EVar cons) (EVar a)) (EVar as)
      zipEqns =
        [ Eqn [pCons x xs, pCons y ys]
              (oneAlt (EApp (EApp (EVar cons)
                                   (ETuple [EVar x, EVar y]))
                            (eApp2 (EVar zipId) (EVar xs) (EVar ys))))
        , Eqn [EVar dummyIdent, EVar dummyIdent]
              (oneAlt (EListish (LList [])))
        ]
  pure (EListish (LCompr eret [SBind pat (ELet [Fcn zipId zipEqns] zipped)]))

dsEField :: [EField] -> Expr -> EField -> T [EField]
dsEField _ _ e@(EField _ _) = return [e]
dsEField _ _ (EFieldPun is) = return [EField is $ EVar (last is)]
dsEField flds e EFieldWild = do
  let loc = getSLoc e
      ids = concatMap f flds  -- fields already present
            where f (EField [i] _) = [i]
                  f (EFieldPun [i]) = [i]
                  f _ = []
  mc <- getExprCon e
  case mc of
    Just c -> return [ EField [f'] (EVar f') | f <- conFields c, f `notElem` ids, let f' = setSLocIdent loc f ]
    _ -> tcError (getSLoc e) "record wildcard not allowed"

-- Patterns need to expand EFieldWild before type checking
dsEFields :: EPat -> T EPat
dsEFields apat =
  case apat of
    EVar _ -> return apat
    EApp p1 p2 -> EApp <$> dsEFields p1 <*> dsEFields p2
    EOper p1 ips -> EOper <$> dsEFields p1 <*> mapM (\ (i, p2) -> (,) i <$> dsEFields p2) ips
    ELit _ _ -> return apat
    ETuple ps -> ETuple <$> mapM dsEFields ps
    EListish (LList ps) -> EListish . LList <$> mapM dsEFields ps
    ESign p t -> ESign <$> dsEFields p <*> pure t
    EAt i p -> EAt i <$> dsEFields p
    EViewPat e p -> EViewPat e <$> dsEFields p
    ELazy z p -> ELazy z <$> dsEFields p
    ECon _ -> return apat
    -- Record-update scrutinee patterns from dsUpdateCase carry their
    -- constructor and type explicitly; nothing to expand.
    EQVar _ _ -> return apat
    EUpdate c fs -> EUpdate c . concat <$> mapM (dsEField fs c) fs
    EParen p -> dsEFields p
    ENegApp _ -> return apat
    EOr ps -> EOr <$> mapM dsEFields ps
    _ -> error $ "dsEFields " ++ showExpr apat

unsetField :: Ident -> Expr
unsetField i = mkExn (getSLoc i) (unIdent i) "recConError"

-- Record construction, turn named fields into positional
dsRecCon :: (Ident -> Expr) -> Con -> Expr -> [EField] -> T Expr
dsRecCon unset c e flds = do
  let ises = map unEField flds
      fs = conFields c
      ies = map (first head) ises
      is = map fst ies
      as = map field fs
      field i = fromMaybe (unset i) $ lookup i ies
  case filter ((> 1) . length . fst) ises of
    (i:_, _):_ -> tcError (getSLoc i) "Nested fields not allowed"
    _ -> return ()
  case is \\ fs of
    vs@(v:_) -> tcError (getSLoc v) $ "extra field(s) " ++ unwords (map unIdent vs)
    _ -> return ()
  return $ eApps e as

-- Get the possible ECon from e.
getExprCon :: Expr -> T (Maybe Con)
getExprCon (EVar i) = do
  (e', _) <- tLookupV i
  case e' of
    ECon c -> return (Just c)
    _      -> return Nothing
getExprCon _ = return Nothing

enumCall :: SLoc -> String -> [Expr] -> Expr
enumCall loc f = eApps (EVar (mkBuiltin loc ("enum" ++ f)))

tcLit :: HasCallStack => Expected -> SLoc -> Lit -> T Expr
tcLit mt loc l@(LPrim _) = newUVar >>= tcLit' mt loc l
tcLit mt loc l@(LExn  _) = newUVar >>= tcLit' mt loc l
tcLit mt loc l = do
  let t =
        case l of
          LInt _     -> tConI loc nameInt
          LInt64 _   -> tConI loc nameInt64
          LInteger _ -> tConI loc nameInteger
          LDouble _  -> tConI loc nameDouble
          LFloat _   -> tConI loc nameFloat
          LChar _    -> tConI loc nameChar
          LStr _     -> tApp (tList loc) (tConI loc nameChar)
          LBStr _    -> tConI loc nameByteString
          _          -> impossible
  tcLit' mt loc l t

tcLit' :: Expected -> SLoc -> Lit -> EType -> T Expr
tcLit' mt loc l t = instSigma loc (ELit loc l) t mt

-- tcOper is in T because it has to look up identifiers, and get the fixity table.
-- But there is no type checking happening here.
tcOper :: HasCallStack =>
          Expr -> [(Ident, Expr)] -> T Expr
tcOper ae aies = do
  fixs <- gets fixTable
  let
    opfix :: (Ident, Expr) -> T ((Expr, Fixity), Expr)
    opfix (i, e) | Just 2 <- getTupleConstr i =  -- tcLSect/tcRSect can introduce ',' as an operator
      return ((EVar i, (AssocNone, -1)), e)
    opfix (i, e) = do
      (ei, _) <- tLookupV i
      let fx = getFixity fixs (getAppCon ei)
      return ((EVar i, fx), e)

  ites <- mapM opfix aies
  case resolveFixity ae ites of
    Left (loc, err) -> tcError loc err
    Right e -> return e

tcLSect :: Expr -> Ident -> T Expr
tcLSect (EOper e ies) op = do
  let x = eVarI loc "$x"
      loc = getSLoc op
  e' <- tcOper e (ies ++ [(op, x)])
  case e' of
    EApp f x' | x' `eqExpr` x -> return f
    _                         -> badSectionFixity loc
tcLSect e op | greedyExpr e = badSectionFixity (getSLoc op)
             | otherwise    = return (EApp (EVar op) e)

-- These construct have a greedy parser and cannot be in a left section
greedyExpr :: Expr -> Bool
greedyExpr (ELam _ _) = True
greedyExpr (ECase _ _) = True
greedyExpr (ELet _ _) = True
greedyExpr (EIf _ _ _) = True
greedyExpr (EDo _ _) = True
greedyExpr _ = False

tcRSect :: Ident -> Expr -> T Expr
tcRSect op (EOper e ies) = do
  let x = eVarI loc "$x"
      loc = getSLoc op
  e' <- tcOper x ((op, e):ies)
  case e' of
    EApp (EApp _ x') _ | x `eqExpr` x' -> return (eLam [x] e')
    _                                  -> badSectionFixity loc
tcRSect op e = do
  let x = eVarI (getSLoc op) "$x"
  return (eLam [x] (EApp (EApp (EVar op) x) e))

badSectionFixity :: SLoc -> T a
badSectionFixity loc = tcError loc "Bad section fixity"

unArrow :: HasCallStack =>
           SLoc -> EType -> T (EType, EType)
--unArrow _ t | trace ("unArrow: " ++ show t) False = undefined
unArrow loc (EForall _ iks t) = do
  -- Found forall in a co-variant position.
  -- Make new unique tyvars in case of clashes.
  -- XXX Is this correct?
  (_, t') <- shallowSkolemise iks t
  unArrow loc t'
unArrow loc t = do
  case getArrow t of
    Just ar -> return ar
    Nothing -> do
      a <- newUVar
      r <- newUVar
      unify loc t (tArrow a r)
      return (a, r)

unTuple :: Expected -> Maybe [EType]
unTuple (Infer _) = Nothing
unTuple (Check t) = getExprTuple t

unList :: Expected -> Maybe EType
unList (Check (EApp (EVar i) t)) | i == identList = Just t
unList _ = Nothing

getFixity :: FixTable -> Ident -> Fixity
getFixity fixs i = fromMaybe defaultFixity $ M.lookup i fixs

newADictIdent :: SLoc -> T Ident
newADictIdent loc = newIdent loc adictPrefix

newDictIdent :: SLoc -> T Ident
newDictIdent loc = newIdent loc dictPrefix

data Arg
  = AReqd         IdKind      EType       -- forall ->
  | AForall QForm [IdKind]    EType       -- forall .
  | AConstaint    EConstraint EType       -- =>
  | ARet                      EType       -- none of the above
--  deriving Show

nextArg :: EType -> Arg
nextArg (EForall _ []  t)                  = nextArg t
nextArg (EForall QReqd (ik:iks) t)         = AReqd ik (EForall QReqd iks t)
nextArg (EForall q     iks      t)         = AForall q iks t
nextArg t | Just (ctx, t') <- getImplies t = AConstaint ctx t'
          | otherwise                      = ARet t

tcExprLam :: HasCallStack => Expected -> SLoc -> [Eqn] -> T Expr
tcExprLam mt loc qs = do
  t <- tGetExpType mt
  ELam loc <$> tcEqns False t qs

tcEqns :: HasCallStack => Bool -> EType -> [Eqn] -> T [Eqn]
tcEqns top t eqns = tcEqns' top t eqns

tcEqns' :: HasCallStack => Bool -> EType -> [Eqn] -> T [Eqn]
tcEqns' top at eqns =
  case at of
    EForall QExpl iks t -> withExtTyps iks $ tcEqns' top t eqns
    EForall QImpl   _ t ->                   tcEqns' top t eqns
    _ | Just (ctx, t') <- getImplies at -> do
      let loc = getSLoc eqns
      d <- newADictIdent loc
      f <- newIdent loc "fcnD"
      withDict d ctx $ do
        eqns' <- tcEqns' top t' eqns
        let eqn =
              case eqns' of
                [Eqn [] alts] -> Eqn [EVar d] alts
                _             -> Eqn [EVar d] $ EAlts [([], EVar f)] [Fcn f eqns']
        return [eqn]
    _ -> do
      let loc = getSLoc eqns
      f <- newIdent loc "fcnS"
      (eqns', ds) <- solveAndDefault top $ mapM (tcEqn at) eqns
--  tcTrace $ "tcEqns done: " ++ showEBind (Fcn dummyIdent eqns')
      case ds of
        [] -> return eqns'
        _  -> do
          let
            bs = eBinds ds
            eqn = Eqn [] $ EAlts [([], EVar f)] (bs ++ [Fcn f eqns'])
          return [eqn]

tcEqn :: HasCallStack => EType -> Eqn -> T Eqn
--tcEqn t eqn | trace ("tcEqn: " ++ show eqn ++ " :: " ++ show t) False = undefined
tcEqn t (Eqn ps alts) =
  tcPats t ps $ \ t' ps' -> do
--      tcTrace $ "tcEqn " ++ show ps ++ " ---> " ++ show ps'
    alts' <- tcAlts t' alts
    return (Eqn ps' alts')

-- Only used above
tcPats :: HasCallStack =>
          EType -> [EPat] -> (EType -> [EPat] -> T Eqn) -> T Eqn
--tcPats t [] ta = ta t []
tcPats at pps ta =
  case nextArg at of
--    aa | trace ("tcPats: " ++ show (at, pps, aa)) False -> undefined
    AForall QExpl iks t  -> withExtTyps iks $ tcPats t pps ta
    AForall _     _    _ -> impossible   -- no nested implicit foralls
    AReqd (IdKind a k) t ->
      case pps of
        EVar i : ps -> withExtTyps [IdKind i k] $ do
          unless (isDummyIdent i) $
            addEqDict (EVar a) (EVar i)     -- This bound type variable is actually equal to the one in the signature
          tcPats t ps ta
        _ -> tcError (getSLoc pps) "Bad required type argument"
    AConstaint ctx t -> do
      d <- newADictIdent (getSLoc pps)
      withDict d ctx $ do -- XXX should we solve here?
        (eqn, ds) <- solveLocalConstraints $ tcPats t pps $ \ t' ps' -> ta t' (EVar d : ps')
        case ds of
          [] -> return eqn
          _  -> return $ addSolved ds eqn
    ARet at' ->
      case pps of
        p:ps -> do
          (tp, tr) <- unArrow (getSLoc p) at'
          -- tCheckPatC dicts used in tcAlt solve
          tCheckPatC tr tp p $ \ p' -> tcPats tr ps $ \ t' ps' -> ta t' (p' : ps')
        [] -> ta at' []   -- base case, no more arguments, explicit or implicit


tcAlts :: HasCallStack => EType -> EAlts -> T EAlts
tcAlts t (EAlts alts bs) =
--  trace ("tcAlts: bs in " ++ showEBinds bs) $
  tcBinds bs $ \ bs' -> do
--    tcTrace ("tcAlts: bs out " ++ showEBinds bbs)
    alts' <- mapM (tcAlt t) alts
    return (EAlts alts' bs')

tcAlt :: HasCallStack => EType -> EAlt -> T EAlt
--tcAlt t (_, rhs) | trace ("tcAlt: " ++ showExpr rhs ++ " :: " ++ showEType t) False = undefined
tcAlt t (ss, rhs) = tcGuards t ss $ \ ss' -> do
  rhs' <- tCheckExprAndSolve t rhs
  return (ss', rhs')

tcGuards :: EType -> [EStmt] -> ([EStmt] -> T EAlt) -> T EAlt
tcGuards _ [] ta = ta []
tcGuards t (s:ss) ta = tcGuard t s $ \ rs -> tcGuards t ss $ \ rss -> ta (rs:rss)

-- The EType is the type of the alternative's right hand side.
tcGuard :: EType -> EStmt -> (EStmt -> T EAlt) -> T EAlt
tcGuard t (SBind p e) ta = do
  --traceM ("tcGuard: " ++ show p ++ " <- " ++ show e)
  ((e', tt), bs) <- solveLocalConstraints $ tInferExpr e
  let e'' = eLetB (eBinds bs) e'
  -- tCheckPatC dicts used in solving in tcAlt
  tCheckPatC t tt p $ \ p' -> ta (SBind p' e'')
tcGuard _ (SThen e) ta = do
  e' <- tCheckExprAndSolve (tBool (getSLoc e)) e
  ta (SThen e')
-- XXX do we have solves
tcGuard _ (SLet bs) ta = tcBinds bs $ \ bs' -> ta (SLet bs')
tcGuard _ (SRec ss) _ = tcError (getSLoc ss) "rec not allowed"

tcArm :: EType -> EType -> ECaseArm -> T ECaseArm
tcArm t tpat arm =
  case arm of
    -- The dicts introduced by tCheckPatC are
    -- used in the tCheckExprAndSolve in tcAlt.
    (p, alts) -> tCheckPatC t tpat p $ \ pp -> do
      alts' <- tcAlts t alts
      return (pp, alts')

tCheckExprAndSolve :: HasCallStack => EType -> Expr -> T Expr
tCheckExprAndSolve t e = do
--  traceM $ "tCheckExprAndSolve: " ++ show (e, t)
  (e', bs) <- solveLocalConstraints $ tCheckExpr t e
  if null bs then
    return e'
   else
    return $ ELet (eBinds bs) e'

eBinds :: [(Ident, Expr)] -> [EBind]
eBinds ds = [Fcn i $ simpleEqn e | (i, e) <- ds]

addSolved :: [Solved] -> Eqn -> Eqn
addSolved ies (Eqn ps (EAlts as bs)) = Eqn ps (EAlts as (eBinds ies ++ bs))

instPatSigma :: HasCallStack =>
                 SLoc -> Sigma -> Expected -> T ()
instPatSigma loc pt (Infer r) = tSetRefType loc r pt
instPatSigma loc pt (Check t) = do { _ <- subsCheck loc undefined t pt; return () } -- XXX really?

subsCheck :: HasCallStack =>
              SLoc -> Expr -> Sigma -> Sigma -> T Expr
-- (subsCheck args off exp) checks that
-- 'off' is at least as polymorphic as 'args -> exp'
subsCheck loc exp1 sigma1 sigma2 = do -- Rule DEEP-SKOL
  (skol_tvs, rho2) <- skolemise sigma2
  exp1' <- subsCheckRho loc exp1 sigma1 rho2
  esc_tvs <- getFreeTyVars [sigma1,sigma2]
  let bad_tvs = filter (`elem` esc_tvs) skol_tvs
  unless (null bad_tvs) $
    tcErrorTK loc "Subsumption check failed"
  return exp1'

-- The first EType is the type of the context of the pattern match, e.g., the result type of a case.
-- Existential type variables bound by the pattern must not escape into it,
-- nor into the pattern type, nor into the types of the variables in the environment.
tCheckPatC :: forall a . EType -> EType -> EPat -> (EPat -> T a) -> T a
tCheckPatC _ t p@(EVar v) ta | not (isConIdent v) = do  -- simple special case
  withExtVals [(v, t)] $ ta p
tCheckPatC rt t app ta = do
--  tcTrace $ "tCheckPatC: " ++ show app ++ " :: " ++ show t
  app' <- dsEFields app
  let vs = patVars app'
  multCheck vs
  env <- mapM (\ v -> (,) v <$> newUVar) vs
  (sks, r) <- withExtVals env $ do
    (sks, ds, pp) <- tCheckPat t app'
--    tcTrace ("tCheckPatC: " ++ show pp)
--    xt <- derefUVar t
--    tcTrace ("tCheckPatC ds=" ++ show ds ++ "t=" ++ show xt)
    r <- withDicts ds $
      ta pp
    return (sks, r)
  -- Check for escaping existentials (skolems).
  -- The pattern variables are no longer in the environment.
  unless (null sks) $ do
    env_tys <- getEnvTypes
    esc_tvs <- getFreeTyVars (rt : t : env_tys)
    let bad_tvs = filter (`elem` esc_tvs) sks
    unless (null bad_tvs) $
      tcError (getSLoc app) $ "existential type variable escapes its scope: " ++ unwords (map (showTypeUser . EVar) bad_tvs)
  return r

type EPatRet = ([TyVar], [(Ident, EConstraint)], EPat)  -- skolems, dictionaries, pattern

tCheckPat :: EType -> EPat -> T EPatRet
tCheckPat = tCheck tcPat
tInferPat :: EPat -> T (Typed EPatRet)
tInferPat = tInfer tcPat

-- XXX Has some duplication with tcExpr
tcPat :: Expected -> EPat -> T EPatRet
tcPat mt ae =
  let loc = getSLoc ae
      lit = tcPat mt (EViewPat (EApp (EVar (mkBuiltin loc "==")) ae) (eTrue loc))
      isNeg (EVar i) = i == mkBuiltin loc "negate"
      isNeg _ = False
  in
  case ae of
    EVar i | isDummyIdent i -> do
               -- _ can be anything, so just ignore it
               _ <- tGetExpType mt
               return ([], [], ae)
           | not (isConIdent i) -> do
               -- All pattern variables are in the environment as
               -- type references.  Assign the reference the given type.
               ext <- tGetExpType mt
               (p, t) <- tLookupV i
               unify loc t ext
               return ([], [], p)
           | otherwise -> tcPatAp mt [] ae
    EQVar _ _ -> tcPatAp mt [] ae
    EApp f _
           | isNeg f   -> lit            -- if it's (negate e) it must have been a negative literal
           | otherwise -> tcPatAp mt [] ae

    EOper e ies -> do e' <- tcOper e ies; tcPat mt e'

    ETuple es -> do
      let
        n = length es
      (xs, tes) <- mapAndUnzipM tInferPat es
      let
        (sks, ds, ees) = unzip3 xs
        ttup = tApps (tupleConstr loc n) tes
      munify loc mt ttup
      return (concat sks, concat ds, ETuple ees)

    EParen e -> tcPat mt e

    EListish (LList es) -> do
      te <- newUVar
      munify loc mt (tApp (tList loc) te)
      xs <- mapM (tCheckPat te) es
      case unzip3 xs of
        (sks, ds, es') -> return (concat sks, concat ds, EListish (LList es'))

    ELit _ _ -> lit

    ESign e t -> do
      typs <- gets typeTable
      let vs = freeTyVars [t] \\ getLocals typs
      mapM_ (\ v -> do kv <- newUVar; tv <- newUVar; extTypE v kv tv) vs
      t' <- tcType (Check kType) t >>= expandSyn
      instPatSigma loc t' mt
      tCheckPat t' e

    EAt i p -> do
      (_, ti) <- tLookupV i
      (sk, d, p') <- tcPat mt p
      munify loc mt ti
      return (sk, d, EAt i p')

    EViewPat e p -> do
      (e', ter) <-
        case mt of
          Infer _ -> do
            (e', te) <- tInferExpr e
            (tea, ter) <- unArrow loc te
            munify loc mt tea
            return (e', ter)
          Check tea -> do
            ter <- newUVar
            e' <- tCheckExpr (tea `tArrow` ter) e
            return (e', ter)
      (sk, d, p') <- tcPat (Check ter) p
      return (sk, d, EViewPat e' p')

    ELazy z p -> do
      (sk, d, p') <- tcPat mt p
      return (sk, d, ELazy z p')

    -- Allow C{} syntax even for non-records
    EUpdate p [] -> do
      (p', _) <- noEffect $ tInferExpr p
      let unApp n (EApp f _) = unApp (n+1) f  -- The constructor may have existential type, so strip the dictionaries.
          unApp n e = (n, e)
      case unApp 0 p' of
        (n, ECon c) -> tcPat mt $ eApps p (replicate (conArity c - n) eDummy)
        _      -> impossible
    EUpdate p isps -> do
      c <- fromMaybe impossible <$> getExprCon p
      tcPat mt =<< dsRecCon (const eDummy) c p isps

    EOr ps -> do
      let orFun = ELam noSLoc $ [ eEqn [p] true | p <- ps] ++ [ eEqn [eDummy] (eFalse loc) ]
          true = eTrue loc
      tcPat mt $ EViewPat orFun true

    _ -> error $ "tcPat: not handled " ++ prettyShow (getSLoc ae) ++ " " ++ showExpr ae

-- The expected type is for (eApps afn (reverse args))
tcPatAp :: HasCallStack =>
           Expected -> [EPat] -> EPat -> T EPatRet
--tcPatAp mt args afn | trace ("tcPatAp: " ++ show (mt, args, afn)) False = undefined
tcPatAp mt args afn =
  case afn of
    EVar i | isConIdent i -> do
      (con, xpt) <- tLookupV i
      tcPatApCon mt args con xpt

    EQVar con xpt -> tcPatApCon mt args con xpt

    EApp f a -> tcPatAp mt (a:args) f

    EParen e -> tcPatAp mt args e

    _ -> tcError (getSLoc afn) ("Bad pattern " ++ showExpr afn)

tcPatApCon :: Expected -> [EPat] -> EPat -> EType -> T EPatRet
tcPatApCon mt args con xpt = do
  let loc = getSLoc con
      nargs = length args
      checkArity ary | nargs < ary = tcError loc "too few arguments"
                     | nargs > ary = tcError loc "too many arguments"
                     | otherwise   = return ()
  case con of
    -- Pattern synonym
    ECon (ConSyn qi n _ (e, t)) -> do
      checkArity n
      let (_, yes, _) = mkMatchDataTypeConstr (mkPatSynMatch qi) xpt
          vp = EViewPat (EQVar e t) (eApps yes args)
      --traceM ("patsyn " ++ show vp)
      tcPat mt vp

    -- Regular constructor
    _ -> do
      case xpt of
         -- Sanity check
         EForall _ _ EForall{} -> return ()
         _ -> impossiblePP con
      EForall _ avs apt <- tInst' xpt

      (sks, spt) <- shallowSkolemise avs apt
      (df, pf, pt) <-
        case getImplies spt of
          Nothing -> return ([], con, spt)
          Just (ctx, pt') -> do
            di <- newADictIdent loc
            return ([(di, ctx)], EApp con (EVar di), pt')

      let ary = arity pf
            where arity (ECon c) = conArity c
                  arity (EApp f _) = arity f - 1  -- deal with dictionary added above
                  arity e = impossiblePP e
      checkArity ary

      let step [] t r = return (t, r)
          step (a:as) t (sk, d, f) = do
            (at, rt) <- unArrow loc t
            (ska, da, a') <- tCheckPat at a
            step as rt (ska ++ sk, da ++ d, EApp f a')
      (tt, (skr, dr, pr)) <- step args pt (sks, df, pf)

      pp <- case mt of
              Check ext -> subsCheck loc pr ext tt
              Infer r   -> do { tSetRefType loc r tt; return pr }
      return (skr, dr, pp)

eTrue :: SLoc -> Expr
eTrue l = EVar $ mkBuiltin l "True"

eFalse :: SLoc -> Expr
eFalse l = EVar $ mkBuiltin l "False"

multCheck :: [Ident] -> T ()
multCheck vs =
  when (anySame vs) $ do
    let v = head vs
    tcError (getSLoc v) $ "Multiply defined: " ++ showIdent v

tcBinds :: HasCallStack =>
           [EBind] -> ([EBind] -> T a) -> T a
tcBinds axbs ta =
  withFixes [ (i, fx) | Infix fx is <- axbs, i <- is ] $ do
  xbs <- concat <$> mapM (dsPatBind <=< dsEFieldsBind) axbs
  let
    getSign (Sign is t) = do
      tt <- withTypeTable $ tCheckTypeTImpl QImpl kType t >>= expandSyn
      return [(is, tt)]
    getSign _ = return []
  -- find and check all type signatures
  istss <- mapM getSign xbs
  multCheck $ getBindsVars xbs
  let (sccs, signs) = sccDefs M.empty xbs
  withExtVals [ (i, t) | ists <- istss, (is, t) <- ists, i <- is ] $ do
    nbss <- mapM tcBindGrp sccs  -- Check a group of bindings, and extend symbol table
    nbs <- mapM tcBind signs     -- All types known, so check the bidings with signatures.
    ta (concat (nbs : nbss))

tcBindGrp :: SCC EBind -> T [EBind]
tcBindGrp (AcyclicSCC d) = tcBindGrp' [d]
tcBindGrp (CyclicSCC ds) = tcBindGrp' ds

tcBindGrp' :: [EBind] -> T [EBind]
tcBindGrp' bs = do
--  traceM $ "tcBindGrp start: " ++ show (getSLoc bs, bs)
  let def (Fcn i _) = do t <- newUVar; return (i, t)
      def d = impossiblePP d
  oldState <- get
  xts <- mapM def bs                    -- add temporary types
  extVals xts                           -- Extend the symbol table with the temporary types.
                                        -- These will be removed by the 'withExtVals' in 'tcBinds'
  bs' <- mapM tcBind bs                 -- type check bindings
  -- The contorted nested ifs are for efficiency.
  --   first test for monomorphism restriction (cheap),
  --   next test if there are any new type variables in the return type (a little more expensive),
  --   finally test for type variables in the environment (expensive).
  -- Ensure pattern bindings are not polymorphic
  let isDsPatBind (Fcn i _) = isPatBindVar i
      isDsPatBind _ = False
  if any isDsPatBind bs' then do
     return bs'
   else do
    fvs <- getMetaTyVars (map snd xts)  -- all unification variables used in return type
    let u = unique oldState             -- first of the new type variables
        qvs = filter (>= u) fvs         -- variables introduced for the group that can be quantified
--    traceM $ "tcBindGrp: " ++ show (bs', ts', qvs)
    if null qvs then                    -- no variables to generalize
      return bs'
     else do
      let envts = getEnvTypes' oldState -- types in scope outside the group
      envvs <- getMetaTyVars envts      -- all unification variables in the environment
      let qvs' = qvs \\ envvs
      if null qvs' then                 -- no variables to generalize
        return bs'
       else do
       -- Generalize
       cs <- mapM (derefUVar . snd) =<< gets constraints
       -- find constraints involving the local tyvars
       let ctx = nubBy eqEType $
                 filter (\ c -> not $ null $ intersect qvs' (metaTvs [c])) cs
       let multiParam ct = length (snd (getApp ct)) /= 1
       if any multiParam ctx ||       -- temporary workaround for
          -- Overloaded bind: fallback to monomorphic behavior
          not (null ctx) && not (all isSynFcn bs') then
         return bs'
        else do
--        traceM $ "tcBindGrp: u=" ++ show u ++ " xts=" ++ show xts ++ " ts'=" ++ show ts' ++ " cs=" ++ show cs
--        sub <- gets uvarSubst
--        traceM $ "  subst=" ++ show (IM.toList sub)
        -- Compute actual type signatures.
        -- Pattern bindings are treated specially.  A binding
        --   let (x, y) = foo z
        -- is translated to
        --   let pb$1 = foo z
        --       x = case pb$1 of (x, y) -> x
        --       y = case pb$1 of (x, y) -> y
        -- It's importand that pb$1 is only evaluated once, so
        -- we treat it as a mononorphic binding.
        let one (i, t) = do
              t' <- (generalizeType (getSLoc i) qvs' . addConstraints ctx) =<< derefUVar t
--              traceM $ "tcBindGrp generalize " ++ show (i, t')
              return (i, t')
        rxts <- mapM one xts
--        traceM $ "tcBindGrp done: txts=" ++ show rxts
--        traceM $ "tcBindGrp done: bs'=" ++ show bs'
        if null ctx then do
          -- There are no added constraints, so the results from tcBind are correct
--          traceM $ "tcBindGrp return"
          extVals rxts                        -- add correct types to the symbol table
          return bs'
         else do
          -- There are constraints, so we need to re-typecheck for dictionary insertion.
          -- First reset to state before type checking the group.
--          traceM $ "tcBindGrp redo"
          put oldState                        -- reset state, with old constraints
          extVals rxts                        -- add correct types to the symbol table
          mapM tcBind bs                      -- and type check again

-- Is this syntactically a function?
isSynFcn :: EBind -> Bool
isSynFcn (Fcn _ (Eqn (_:_) _ : _)) = True
isSynFcn _ = False

generalizeType :: SLoc -> [TRef] -> EType -> T EType
generalizeType loc vs t = noEffect $ do           -- ignore the setUVar done in here
  let is = map (\ v -> mkIdentSLoc loc ('a':show v)) (metaTvs [t] `intersect` vs)
  zipWithM_ (\ v i -> setUVar v (EVar i)) vs is   -- make real type variables
  t' <- derefUVar t                               -- and substitute those
  return $ eForall' QImpl (map (`IdKind` EVar dummyIdent) is) t'

-- Temporarily extend the fixity table
withFixes :: [FixDef] -> T a -> T a
withFixes [] ta = ta
withFixes fixs ta = do
  oft <- gets fixTable
  modify $ \ st -> st{ fixTable = foldr (uncurry M.insert) oft fixs }
  a <- ta
  modify $ \ st -> st{ fixTable = oft }
  return a

tcBind :: EBind -> T EBind
tcBind abind =
  case abind of
    Fcn i eqns -> do
      (_, tt) <- tLookupV i
      teqns <- tcEqns False tt eqns
      return $ Fcn i teqns
    _ -> return abind

-- Desugar [T] and (T,T,...)
dsType :: EType -> EType
dsType at =
  case at of
    EVar _ -> at
    EApp f a -> EApp (dsType f) (dsType a)
    EOper t ies -> EOper (dsType t) [(i, dsType e) | (i, e) <- ies]
    EListish (LList [t]) -> tApp (tList (getSLoc at)) (dsType t)
    ETuple ts -> tApps (tupleConstr (getSLoc at) (length ts)) (map dsType ts)
    EParen t -> dsType t
    ESign t k -> ESign (dsType t) k
    EForall b iks t -> EForall b iks (dsType t)
    ELit _ (LStr _) -> at
    ELit _ (LInteger _) -> at
    EQVar _ _ -> at
    _ -> impossiblePP at

tListI :: SLoc -> Ident
tListI loc = mkIdentSLoc loc nameList

tList :: SLoc -> EType
tList = tCon . tListI

tBool :: SLoc -> EType
tBool loc = tConI loc $ boolPrefix ++ "Bool"

showTModule :: forall a . (a -> String) -> TModule a -> String
showTModule sh amdl = "Tmodule " ++ showIdent (tModuleName amdl) ++ "\n" ++ sh (tBindingsOf amdl) ++ "\n"

-----------------------------------------------------

getFreeTyVars :: [EType] -> T [TyVar]
getFreeTyVars tys = do
  tys' <- mapM derefUVar tys
  return (freeTyVars tys')

getMetaTyVars :: [EType] -> T [TRef]
getMetaTyVars tys = do
  tys' <- mapM derefUVar tys
  return (metaTvs tys')

getEnvTypes :: T [EType]
getEnvTypes = gets getEnvTypes'

getEnvTypes' :: TCState -> [EType]
getEnvTypes' = map entryType . stElemsLcl . valueTable

tyVarSubst :: [a] -> EType -> ([IdKind], [(a, EType)])
tyVarSubst tvs ty =
  let usedVars = allVarsExpr ty -- Avoid used type variables
      newVars = take (length tvs) (allBinders \\ usedVars)
      newVarsK = map (\ i -> IdKind i noKind) newVars
      noKind = eDummy
  in  (newVarsK, zipWith (\ tv n -> (tv, EVar n)) tvs newVars)

-- Quantify over the specified type variables.
-- The type should be zonked.
quantify :: [TRef] -> Rho -> T Sigma
quantify [] ty = return ty
quantify tvs ty = do
  let (newVarsK, sub) = tyVarSubst tvs ty
  osubst <- gets uvarSubst
  mapM_ (uncurry setUVar) sub
  ty' <- derefUVar ty
  putUvarSubst osubst  -- reset the setUVar we did above
  return (EForall QImpl newVarsK ty')

-- Skolemize the given variables
shallowSkolemise :: [IdKind] -> EType -> T ([TyVar], EType)
shallowSkolemise tvs ty = do
  sks <- mapM (newSkolemTyVar . idKindIdent) tvs
  return (sks, subst (zip (map idKindIdent tvs) (map EVar sks)) ty)

skolemise :: HasCallStack =>
             Sigma -> T ([TyVar], Rho)
-- Performs deep skolemisation, returning the
-- skolem constants and the skolemised type.
skolemise (EForall _ tvs ty) = do -- Rule PRPOLY
  (sks1, ty') <- shallowSkolemise tvs ty
  (sks2, ty'') <- skolemise ty'
  return (sks1 ++ sks2, ty'')
skolemise t@(EApp _ _) | Just (arg_ty, res_ty) <- getArrow t = do
  (sks, res_ty') <- skolemise res_ty
  return (sks, arg_ty `tArrow` res_ty')
skolemise (EApp f a) = do
  (sks1, f') <- skolemise f
  (sks2, a') <- skolemise a
  return (sks1 ++ sks2, EApp f' a')
skolemise ty =
  return ([], ty)

-- Skolem tyvars are just identifiers that start with a uniq
newSkolemTyVar :: Ident -> T Ident
newSkolemTyVar tv = do
  uniq <- newUniq
  return (mkIdentSLoc (getSLoc tv) (unIdent tv ++ "#" ++ show uniq))

metaTvs :: [EType] -> [TRef]
-- Get the MetaTvs from a type; no duplicates in result
metaTvs tys = foldr go [] tys
  where
    go (EUVar tv) acc
      | tv `elem` acc = acc
      | otherwise = tv : acc
    go (EVar _) acc = acc
    go (EForall _ _ ty) acc = go ty acc
    go (EApp fun arg) acc = go fun (go arg acc)
    go (ELit _ _) acc = acc
    go _ _ = impossible

{-
inferSigma :: Expr -> T (Expr, Sigma)
inferSigma e = do
  (e', exp_ty) <- inferRho e
  env_tys      <- getEnvTypes
  env_tvs      <- getMetaTyVars env_tys
  res_tvs      <- getMetaTyVars [exp_ty]
  let forall_tvs = res_tvs \\ env_tvs
  (e',) <$> quantify forall_tvs exp_ty
-}

checkSigma :: HasCallStack =>
              Expr -> Sigma -> T Expr
checkSigma expr sigma = do
  (skol_tvs, rho) <- skolemise sigma
--  sigma' <- derefUVar sigma
--  tcTrace $ "**** checkSigma: " ++ show expr ++ " :: " ++ show sigma ++ " = " ++ show sigma' ++ " " ++ show skol_tvs
  expr' <- tCheckExpr rho expr
  if null skol_tvs then
    -- Fast special case
    return expr'
   else do
    env_tys <- getEnvTypes
    esc_tvs <- getFreeTyVars (sigma : env_tys)
    let bad_tvs = filter (`elem` esc_tvs) skol_tvs
    unless (null bad_tvs) $
      tcErrorTK (getSLoc expr) $ "not polymorphic enough: " ++ unwords (map showIdent bad_tvs)
    return expr'

subsCheckRho :: HasCallStack =>
                SLoc -> Expr -> Sigma -> Rho -> T Expr
--subsCheckRho _ e1 t1 t2 | trace ("subsCheckRho: " ++ show e1 ++ " :: " ++ show t1 ++ " = " ++ show t2) False = undefined
-- XXX Is this even right?  It's not part of the paper.
subsCheckRho loc exp1 (EForall _ vs1 t1) (EForall _ vs2 t2) | length vs1 == length vs2 = do
  let sub = [(v1, EVar v2) | (IdKind v1 _, IdKind v2 _) <- zip vs1 vs2]
  unify loc (subst sub t1) t2
  return exp1
subsCheckRho loc exp1 sigma1@EForall{} rho2 = do -- Rule SPEC
  (exp1', rho1) <- tInst exp1 sigma1
  subsCheckRho loc exp1' rho1 rho2
subsCheckRho loc exp1 arho1 rho2 | Just _ <- getImplies arho1 = do
  (exp1', rho1) <- tInst exp1 arho1
  subsCheckRho loc exp1' rho1 rho2
subsCheckRho loc exp1 rho1 rho2 | Just (a2, r2) <- getArrow rho2 = do -- Rule FUN
  rho1' <- derefUVar rho1
  case rho1' of
    -- Not an arrow, unify the whole types so a mismatch reports both.
    EVar _   -> unify loc rho1' rho2 >> return exp1
    EApp _ _ | Nothing <- getArrow rho1' -> unify loc rho1' rho2 >> return exp1
    _ -> do
      (a1, r1) <- unArrow loc rho1'
      subsCheckFun loc exp1 a1 r1 a2 r2
subsCheckRho loc exp1 rho1 rho2 | Just (a1, r1) <- getArrow rho1 = do -- Rule FUN
  rho2' <- derefUVar rho2
  case rho2' of
    -- Not an arrow, unify the whole types so a mismatch reports both
    -- (and in the right order, unArrow would treat rho2 as the actual type).
    EVar _   -> unify loc rho1 rho2' >> return exp1
    EApp _ _ | Nothing <- getArrow rho2' -> unify loc rho1 rho2' >> return exp1
    _ -> do
      (a2,r2) <- unArrow loc rho2'
      subsCheckFun loc exp1 a1 r1 a2 r2
subsCheckRho loc exp1 tau1 tau2 = do  -- Rule MONO
--  tcTrace $ "subsCheckRho: MONO " ++ show (tau1, tau2)
  unify loc tau1 tau2 -- Revert to ordinary unification
  return exp1

subsCheckFun :: HasCallStack =>
                SLoc -> Expr -> Sigma -> Rho -> Sigma -> Rho -> T Expr
subsCheckFun loc e1 a1 r1 a2 r2 = do
  _ <- subsCheck loc eCannotHappen a2 a1   -- XXX
  subsCheckRho loc e1 r1 r2

instSigma :: HasCallStack =>
             SLoc -> Expr -> Sigma -> Expected -> T Expr
instSigma loc e1 t1 (Check t2) = do
  --tcTrace ("instSigma: Check e1=" ++ show e1 ++ " t1=" ++ showEType t1 ++ " t2=" ++ showEType t2)
  subsCheckRho loc e1 t1 t2
instSigma loc e1 t1 (Infer r) = do
  --tcTrace ("instSigma: Infer e1=" ++ show e1 ++ " t1=" ++ showEType t1 ++ " r=" ++ show r)
  (e1', t1') <- tInst e1 t1
  --tcTrace ("instSigma: Infer " ++ showEType t1 ++ " ==> " ++ showEType t1')
  tSetRefType loc r t1'
  return e1'

eCannotHappen :: Expr
eCannotHappen = --undefined
                EVar $ mkIdent "cannot-happen"

-----

--
-- Pattern synonyms look like
--   pattern P :: forall a1...an . ctxr => forall b1...bm . ctxp => t1 -> ... -> ti -> t
--   pattern P x1...xi <- p where P = e
-- (this type is the canonicalized type, generated by canonPatSynType).
-- The synonym is translated into a builder, a matcher and a type.
-- Each synonym use is replaced by a simple view pattern.
--
-- The builder is simple.  It gets the same name and type as the pattern synonym,
-- and the definition is the one provided in the definition.
--   P :: forall a1...an . ctxr => forall b1...bm . ctxp => t1 -> ... ti -> t
--   P = e
--
-- The matcher needs to account for possible existentials so we get a data type
-- for the match result that can have existentials.
--   data P%T a1...an = forall b1...bm . ctxp => M t1 ... ti
--                    | N
--
-- The matcher itself has the required part of the synonym type, whereas
-- the provided part is in the data type.  The matcher simply matches on the given pattern.
--   P% :: forall a1...an . ctxr => t -> P%T a1...an
--   P% p = M x1...xi
--   P% _ = N
-- So when the synonym P matches the matcher P% will return the M constructor
-- of the P%T type, and then N constructor when there is no match.
--
-- Each use of the pattern synonym
--   P p1...pi
-- is replaced by
--   (P% -> M p1...pi)
--
-- The data type, P%T, is not entered into any symbol tables.
-- The matcher, P%, is in the symbol table, but is not part of the exported symbols.
-- The transformed expression simply carries enough information about the types
-- (using EQVar).  The exported ECon for P has this information.
--

emptyCtx :: EConstraint
emptyCtx = EVar $ tupleConstr noSLoc 0

isEmptyCtx :: EConstraint -> Bool
isEmptyCtx (EVar i) = i == tupleConstr noSLoc 0
isEmptyCtx _ = False

-- Expand a pattern synonym into the builder and matcher definitions.
-- Removes that actual pattern definition
expandPatSyn :: EDef -> T [EDef]
expandPatSyn (Pattern (i, vks) p me) = do
  (_, t) <- tLookup "type signature" i
  (im, qim) <- addPatSynMatch i t
  let (ddata, yes, no) = mkMatchDataTypeConstr qim t
      mexp = fmap (Fcn i) me
      pat = Fcn im [ eEqn [p] match
                   , eEqn [eDummy] no]
      match = eApps yes (map (EVar . idKindIdent) vks)
      dname = case ddata of Data (n, _) _ _ -> n; _ -> impossible
      select (n, f, _) =
        let loc = getSLoc f
            x = EVar (mkIdentSLoc loc "field$")
            ps = [if j == n then x else eDummy | j <- [0 .. length vks - 1]]
            noField = mkExn loc (unIdent f) "recSelError"
        in  Fcn f [eEqn [eApps (EVar i) ps] x, eEqn [eDummy] noField]
      selectors = map select (patSynSelectorTypes (patSynFields vks) t)
  kvar <- newUVar    -- We don't care about the kind
  withTypeTable $ extValQTop dname kvar
  pure $ maybeToList mexp ++ [pat, ddata] ++ selectors
expandPatSyn d = pure [d]

-- Add the matcher for a pattern synonym to the symbol table.
-- Return the added identifier.
addPatSynMatch :: Ident -> EType -> T (Ident, Ident)
addPatSynMatch i at = do
  mn <- gets moduleName
  let ip = mkPatSynMatch i
      qip = qualIdent mn ip
  extValETop ip (mkPatSynMatchType qip at) (EVar qip)
  return (ip, qip)

mkPatSynMatchType :: Ident -> EType -> EType
mkPatSynMatchType qip at =
  let (vks1, ctx1, _vks2, _ctx2, ty) = splitPatSynType at
      (_ats, rt) = getArrows ty
      pstycon = mkMatchDataTypeName qip
  in  eForall vks1 $ etImplies ctx1 $ rt `tArrow` tApps pstycon (map (EVar . idKindIdent) vks1)

-- Given the (qualified) name of a synonym and its type generate:
-- match-constructor, nomatch-constructor
mkMatchDataTypeConstr :: HasCallStack => Ident -> EType -> (EDef, Expr, Expr)
mkMatchDataTypeConstr qi at =
  let (vks1, _ctx1, vks2, ctx2, ty) = splitPatSynType at
      (ats, _rt) = getArrows ty
      n = length ats
      mi = addIdentSuffix qi "M"
      ni = addIdentSuffix qi "N"
      cti = [ (mi, n + if isEmptyCtx ctx2 then 0 else 1), (ni, 0) ]
      conm = ConData cti mi []
      conn = ConData cti ni []
      tycon = mkMatchDataTypeName qi
      tr = tApps tycon $ map (EVar . idKindIdent) vks1
      tn = EForall QExpl vks1 $ EForall QExpl [] tr
      tm = EForall QExpl vks1 $ EForall QExpl vks2 $ etImplies ctx2 $ foldr tArrow tr ats

      ddata = Data lhs [cm, cn] []
            where lhs = (unQualIdent tycon, vks1)
                  cm = Constr vks2 (if isEmptyCtx ctx2 then [] else [ctx2]) (unQualIdent mi) False (Left $ map ((,) False) ats)
                  cn = Constr []   []                                       (unQualIdent ni) False (Left [])

  in  -- trace ("M :: " ++ show tm ++ ",  N :: " ++ show tn) $
      -- trace (showEDefs [ddata]) $
      (ddata, EQVar (ECon conm) tm, EQVar (ECon conn) tn)

mkPatSynMatch :: Ident -> Ident
mkPatSynMatch i = addIdentSuffix i "%"

mkMatchDataTypeName :: Ident -> Ident
mkMatchDataTypeName i = addIdentSuffix i "T"

isMatchDataTypeName :: Ident -> Bool
isMatchDataTypeName = isSuffixOf "%T" . unIdent

-- A pattern synonym always has a type of the form
--  forall vs1 . ctx1 => forall vs2 . ctx2 => ty
--         required             provided
-- The input has forall inserted, but the implicit forall
-- may be in the wrong place.
canonPatSynType :: EType -> T EType
canonPatSynType at = do
  let mkTyp rVks rCtx pVks pCtx ty =
        EForall QExpl rVks $ tImplies rCtx $
        EForall QExpl pVks $ tImplies pCtx ty
      getImplies' :: EType -> (EConstraint, EType)
      getImplies' ty = fromMaybe (emptyCtx, ty) $ getImplies ty

  case at of
    EForall QImpl vks t0 -> do
      -- Implicit forall, the xs need to be split between required and provided.
      let (reqCtx, t1) = getImplies' t0
          (proCtx, t2) = getImplies' t1
          proVs = freeTyVars [proCtx]
          (proVks, reqVks) = partition ((`elem` proVs) . idKindIdent) vks
--      traceM "%%% implicit"
      pure $ mkTyp reqVks reqCtx proVks proCtx t2

    EForall _ reqVks t0 -> do   -- QExpl/QReqd
      -- Explicit forall
      let (reqCtx, t1) = getImplies' t0
          (proVks, t2) = unForall t1
          (proCtx, t3) = getImplies' t2
--      traceM "%%% explicit"
      pure $ mkTyp reqVks reqCtx proVks proCtx t3

    ty -> do
      -- No forall at all.  XXX doesn't work with nullary classes
--      traceM "%%% none"
      pure $ mkTyp [] emptyCtx [] emptyCtx ty

splitPatSynType :: EType -> ([IdKind], EConstraint, [IdKind], EConstraint, EType)
splitPatSynType (EForall _ vks1 t0)
  | Just  (ctx1, EForall _ vks2 t1) <- getImplies t0
  , Just  (ctx2, ty) <- getImplies t1
  = (vks1, ctx1, vks2, ctx2, ty)
splitPatSynType t = impossiblePP t

-----

-- Given a dictionary of a (constraint type), split it up
--  * components of a tupled constraint
--  * superclasses of a constraint
expandDict :: HasCallStack => Expr -> EConstraint -> T [InstDictC]
expandDict edict ct = expandDict' [] [] edict ct

expandDict' :: HasCallStack => [IdKind] -> [EConstraint] -> Expr -> EConstraint -> T [InstDictC]
expandDict' avks actx edict acc = do
  let
    (bvks, bctx, cc) = splitContext acc
    (iCls, args) = getApp cc
    vks = avks ++ bvks
    ctx = actx ++ bctx
  case getTupleConstr iCls of
    Just _ -> do
      concat <$> mapM (\ (i, a) -> expandDict' vks ctx (mkTupleSel i (length args) `EApp` edict) a) (zip [0..] args)
    Nothing -> do
      ct <- gets classTable
      case M.lookup iCls ct of
        Nothing -> do
          -- if iCls is a variable it's not in the class table, otherwise it's an error
          when (isConIdent iCls) $
            --impossible
            -- XXX it seems we can get here, e.g., Control.Monad.Fail without Applicative import
            impossiblePP (acc, iCls)
          return [(edict, vks, ctx, cc, [])]
        Just (ClassInfo iks sups _ _ fds) -> do
          let
            vs = map idKindIdent iks
            sub = zip vs args
            sups' = map (subst sub) sups
          insts <- concat <$> mapM (\ (i, sup) -> expandDict' vks ctx (EVar (mkSuperSel iCls i) `EApp` edict) sup) (zip [1 ..] sups')
          return $ (edict, vks, ctx, cc, fds) : insts

mkSuperSel :: HasCallStack =>
              Ident -> Int -> Ident
mkSuperSel c i = addIdentSuffix c ("$super" ++ show i)

---------------------------------

type Solved = (Ident, Expr)

-- XXX
-- solveLocalConstraints is wrong; it tries to solve before everything is known.
-- Example:
--  class MArray a m where
--    op1 :: m a
--    op2 :: a -> m ()
--
--  foo :: forall a m . (Monad m, MArray a m) => m a
--  foo = do
--    aa <- op1
--    let f :: forall mm . (MArray a mm) => mm ()
--        f = op2 aa
--    return aa
-- When solving for f we don't know yet aa has type a (it's a unification variable).
-- So it cannot be solved yet.

-- Solve constraints generated locally in 'ta'.
-- Keep any unsolved ones for later.
solveLocalConstraints :: forall a . T a -> T (a, [Solved])
solveLocalConstraints ta = do
  cs <- gets constraints           -- old constraints
  putConstraints []                -- start empty
  a <- ta                          -- compute, generating constraints
  ds <- solveConstraints           -- solve those
  un <- gets constraints           -- get remaining unsolved
--  traceM $ "solveLocalConstraints: " ++ show (cs, ds, un)
  putConstraints (un ++ cs)        -- put back unsolved and old constraints
  return (a, ds)

solveAndDefault :: forall a . Bool -> T a -> T (a, [Solved])
solveAndDefault False ta = solveLocalConstraints ta
solveAndDefault True  ta = do
  a <- ta
  ds <- solveConstraints
  cs <- gets constraints
  vs <- getMetaTyVars (map snd cs)    -- These are the type variables that need defaulting
--  tcTrace $ "solveAndDefault: meta=" ++ show vs
  -- XXX may have to iterate this with fundeps
  ds' <- concat <$> mapM defaultOneTyVar vs
  return (a, ds ++ ds')

defaultOneTyVar :: TRef -> T [Solved]
defaultOneTyVar tv = do
--  traceM $ "defaultOneTyVar: " ++ show tv
  old <- get             -- get entire old state
  let cvs = nub [ c | (_, EApp (EVar c) (EUVar tv')) <- constraints old, tv == tv' ]  -- all C v constraints
--  traceM $ "defaultOneTyVar: cvs = " ++ show cvs
  dvs <- getSuperClasses cvs                            -- add superclasses
--  traceM $ "defaultOneTyVar: dvs = " ++ show dvs
  let oneCls c | Just ts <- M.lookup c (defaults old) =
        take 1 $ filter (\ t -> all (\ cc -> soluble cc t) cvs) ts
               | otherwise = []
      soluble c t = fst $ flip tcRun old $ do
        putConstraints [(dummyIdent, EApp (EVar c) t)]  -- Use current (C T) constraint
        _ <- solveConstraints                           -- and solve.
        cs <- gets constraints
        return $ null cs                                -- No constraints left?
      tys = nubBy eqEType $ concatMap oneCls dvs
--  traceM $ "defaultOneTyVar: " ++ show (tv, tys)
  case tys of
    [ty] -> do            -- There is a single type solving everything
      setUVar tv ty
      solveConstraints
    _ -> return []        -- Nothing solved

-- The transitive closure of super-classes.
-- XXX Somewhat duplicated with expandDict
getSuperClasses :: [Ident] -> T [Ident]
getSuperClasses ais = do
  ct <- gets classTable
  let loop done [] = done
      loop done (i:is) | i `elem` done = loop done is
                       | otherwise = i :
        case M.lookup i ct of
          Nothing -> error $ "getSuperClasses: " ++ show i
          Just (ClassInfo _ supers _ _ _) ->
            loop (i:done) (concatMap flatten supers ++ is)
      flatten a =
        case getApp a of
          (c, ts) ->
            case getTupleConstr c of
              Nothing -> [c]
              Just _ -> concatMap flatten ts
  return $ loop [] ais

{-
showInstInfo :: InstInfo -> String
showInstInfo (InstInfo m ds fds) = "InstInfo " ++ show (M.toList m) ++ " " ++ showListS showInstDict ds ++ show fds

showInstDict :: InstDict -> String
showInstDict (InstDict e ctxts) = showExpr e ++ " :: " ++ prettyShow (addConstraints ctx (tApps (mkIdent "_") ts))
  where (ctx, ts) = ctxts 10000

showInstDef :: (Ident, InstInfo) -> String
showInstDef (cls, InstInfo m ds _) = "instDef " ++ show cls ++ ": "
            ++ show (M.toList m) ++ ", " ++ showListS showInstDict ds

showMatch :: (Expr, [EConstraint], [Improve]) -> String
showMatch (e, ts, _) = show e ++ " " ++ show ts

showConstraint :: (Ident, EConstraint) -> String
showConstraint (i, t) = show i ++ " :: " ++ show t
-}

type Goal = (Ident, EType)     -- What we want to solve
type UGoal = Goal              -- Unsolved goal
type Soln = (Ident, Expr)      -- Solution, i.e., binding of a dictionary
type Improve = (SLoc, EType, EType)  -- Unify to get an improvement substitution

-- Solve as many constraints as possible.
-- Return bindings for the dictionary witnesses.
solveConstraints :: T [Soln]
solveConstraints = do
  cs <- gets constraints
  if null cs then
    return []
   else do
    addMetaDicts
--    tcTrace "------------------------------------------\nsolveConstraints"
    eqs <- gets typeEqTable
    -- Reduce families as well as synonyms before solving, so Eq (F Bool)
    -- becomes Eq Int (F Bool ~> Int) and matches the Eq Int instance.
    -- Without this, integer-literal patterns against F Bool report
    -- "no instance for (Eq (F Bool))" even though F Bool reduces to Int.
    cs' <- mapM (\ (i,t) -> do { t0 <- derefUVar t; t1 <- expandSynFam t0; return (i, normTypeEq eqs t1) }) cs
--    tcTrace ("constraints:\n" ++ unlines (map showConstraint cs'))
    (unsolved, solved, improves) <- solveMany cs' [] [] []
    putConstraints unsolved
--    tcTrace ("solved:\n"   ++ unlines [ showIdent i ++ " = "  ++ showExpr  e | (i, e) <- solved ])
--    tcTrace ("unsolved:\n" ++ unlines [ showIdent i ++ " :: " ++ showEType t | (i, t) <- unsolved ])
    if null improves then
      return solved
     else do
      -- We have improving substitutions.
      -- Do the unifications, and try to solve more.
      mapM_ (\ (l, a, b) -> unify l a b) improves
      (++ solved) <$> solveConstraints

-- A solver get a location, class&types (i.e. (C t1 ... tn)),
-- and, if successful, returns a dictionary expression and new goals.
type SolveOne = SLoc -> Ident -> [EType] -> T (Maybe (Expr, [Goal], [Improve]))

-- Table of constraint solvers.
-- The predicate gets the class name and picks a solver.
-- There must always by at least one solver that matches
solvers :: [(Ident -> Bool, SolveOne)]
solvers =
  [ (isJust . getTupleConstr,      solveTuple)        -- handle tuple constraints, i.e. (C1 t1, C2 t2, ...)
  , ((== mkIdent nameTypeEq),      solveTypeEq)       -- handle equality constraints, i.e. (t1 ~ t2)
  , ((== mkIdent nameKnownNat),    solveKnownNat)     -- KnownNat 123 constraints
  , ((== mkIdent nameKnownSymbol), solveKnownSymbol)  -- KnownSymbol "abc" constraints
  , ((== mkIdent nameCoercible),   solveCoercible)    -- Coercible a b constraints
  , (const True,                   solveInst)         -- handle constraints with instances
  ]

-- Examine each goal, either solve it (possibly producing new goals) or let it remain unsolved.
solveMany :: [Goal] -> [UGoal] -> [(EType, Soln)] -> [Improve] -> T ([UGoal], [Soln], [Improve])
solveMany [] uns sol imp = return (uns, map snd sol, imp)
solveMany ((di, ct) : cnss) uns sol imp | Just (_, (dd, _)) <- find (eqEType ct . fst) sol =
  solveMany cnss uns ((ct, (di, EVar dd)) : sol) imp
-- Need to handle ct of the form C => T, and forall a . T
solveMany (cns@(di, ct) : cnss) uns sol imp = do
--  tcTrace ("solveMany: trying " ++ showEType ct)
  let loc = getSLoc di
  ads <- gets argDicts
  -- Check if we have an exact match among the arguments dictionaries.
  -- This is important to find tupled dictionaries in recursive calls.
  case [ ai | (ai, act) <- ads, ct `eqEType` act ] of
    ai : _ -> do
--      tcTrace $ "solve with arg " ++ show ct
      solveMany cnss uns ((ct, (di, EVar ai)) : sol) imp
    [] ->
      -- A constraint headed by an unsolved unification variable (e.g. a
      -- Constraint-kinded parameter like `c (Identity a)` before fundep
      -- improvement resolves `c`) must stay unsolved until `c` is unified.
      case getAppM ct of
        Nothing -> solveMany cnss (cns : uns) sol imp
        Just (iCls, cts) -> do
          let solver = head [ s | (p, s) <- solvers, p iCls ]
          msol <- solver loc iCls cts
--          tcTrace ("solveMany msol=" ++ show msol)
          case msol of
            Nothing           -> solveMany        cnss  (cns : uns)                  sol         imp
            Just (de, gs, is) -> solveMany (gs ++ cnss)        uns ((ct, (di, de)) : sol) (is ++ imp)

solveInst :: SolveOne
solveInst loc iCls cts = do
--  traceM $ "solveInst " ++ prettyShow cts
  it <- gets instTable
--  tcTrace ("instances:\n" ++ unlines (map showInstDef (M.toList it)))
  -- XXX The solveGen&co functions are not in the T monad.
  -- But we sometimes need to instantiate type variable, so we use the
  -- hack to pass dowwn a starting uniq.
  -- This ought to be fixed, but is will be less efficient.
  uniq <- do ts <- get; let { u = unique ts }; put ts{ unique = u+100 }; return u   -- make room for many UVars
  case M.lookup iCls it of
    Nothing -> return Nothing   -- no instances, so no chance
    Just (InstInfo atomMap insts fds) -> do
--      tcTrace $ "solveInst: " ++ showIdent iCls ++ " atomMap size=" ++ show (M.size atomMap)
      case cts of
        [EVar i] -> do
          case M.lookup i atomMap of
            -- If the goal is just (C T) and there is an instance, the solution is simple
            Just e  -> return $ Just (e, [], [])
            -- Not found, but there might be a generic instance
            Nothing -> solveGen uniq (M.null atomMap) fds insts loc iCls cts
        _           -> solveGen uniq (M.null atomMap) fds insts loc iCls cts

-- When matching constraint (C _a) against an instance of the form
-- instance (C b) then we don't want to match if the
-- _a is later instantiated and it turns out we should
-- have matched a (C T) instead.
solveGen :: TRef -> Bool -> [IFunDep] -> [InstDict] -> SolveOne
solveGen uniq noAtoms fds insts loc iCls cts = do
--  tcTrace ("solveGen: " ++ show (iCls, cts))
--  tcTrace ("solveGen: insts=" ++ show insts)
  let matches = getBestMatches $ findMatches uniq noAtoms loc fds insts cts
--  tcTrace ("solveGen: matches allMatches =" ++ showListS show (findMatches uniq noAtoms loc fds insts cts))
--  tcTrace ("solveGen: matches bestMatches=" ++ showListS showMatch matches)
  case matches of
    []              -> return Nothing
    [(de, ctx, is)] ->
      if null ctx then
        return $ Just (de, [], is)
      else do
        d <- newDictIdent loc
--        tcTrace ("constraint " ++ showIdent di ++ " :: " ++ showEType ct ++ "\n" ++
--                "   turns into " ++ showIdent d ++ " :: " ++ showEType (tupleConstraints ctx) ++ ", " ++
--                showIdent di ++ " = " ++ showExpr (EApp de (EVar d)))
        return $ Just (EApp de (EVar d), [(d, tupleConstraints ctx)], is)
    _ -> tcError loc $ "Multiple constraint solutions for: " ++ showEType (tApps iCls cts)
--                     ++ show (map fst matches)

-- Split a tupled contraint into its parts.
-- XXX should look for a direct (tupled) dictionary
solveTuple :: SolveOne
solveTuple loc _iCls cts = do
--  traceM $ "solveTuple " ++ prettyShow cts
  goals <- mapM (\ c -> do { d <- newDictIdent loc; return (d, c) }) cts
  return $ Just (ETuple (map (EVar . fst) goals), goals, [])

solveTypeEq :: SolveOne
-- If either type is a unification variable, just do the unification.
solveTypeEq loc _iCls [t1, t2] | isEUVar t1 || isEUVar t2 = return $ Just (ETuple [], [], [(loc, t1, t2)])
                               | otherwise = do
--  traceM $ "solveTypeEq " ++ prettyShow [t1, t2]
  -- Reduce type families first (e.g. F Int ~> Bool for closed families).
  -- Without this F Int ~ Bool stays stuck and checkConstraints later
  -- reports "expected Bool, actual F Int" at the pattern site.
  t1r <- expandSynFam t1
  t2r <- expandSynFam t2
  if eqEType t1r t2r then return $ Just (ETuple [], [], [])
  else if isEUVar t1r || isEUVar t2r then return $ Just (ETuple [], [], [(loc, t1r, t2r)])
  else do
    -- A given family equality discharges the goal directly (in either
    -- orientation), e.g. (F a ~ Int) proves Int ~ F a.
    given <- matchFamGiven t1r t2r
    if given then return $ Just (ETuple [], [], [])
    else do
      hh1 <- famHeadedT t1r
      hh2 <- famHeadedT t2r
      -- Stuck family on either side: leave unsolved (may reduce after later
      -- substitution); never decompose through a family head (P0-2).
      if hh1 || hh2 then return Nothing
      else do
        eqs <- gets typeEqTable
        --tcTrace ("solveTypeEq eqs=" ++ show eqs)
        case solveEq eqs t1r t2r of
          Nothing -> return Nothing
          Just tts -> do
            let mkEq (u1, u2) = do
                  i <- newDictIdent loc
                  return (i, mkEqType loc u1 u2)
            ncs <- mapM mkEq tts
            return $ Just (ETuple [], ncs, [])
solveTypeEq _ _ _ = impossible

solveCoercible :: HasCallStack => SolveOne
solveCoercible loc iCls [t1, t2] = do
--  traceM $ "solveCoercible " ++ prettyShow [t1, t2]
  hasRoles <- coercibleHeads iCls
  -- pretend newtypes are type synonyms, if their constructor is in scope
  ntSyn <- getNewtypeSyn
  syns <- gets synTable
  let t1' = expandSynCo hasRoles ntSyn syns t1
      t2' = expandSynCo hasRoles ntSyn syns t2
  -- walk over the types in parallel,
  -- and generate new Coercible constraints when not equal.
--  traceM $ "solveCoercible: " ++ showExprRaw t1' ++ " and " ++ showExprRaw t2'
  case genCoerce hasRoles t1' t2' of
    Nothing -> solveInstCoercible loc iCls t1 t2  -- look for a dict argument
    Just [(u1, u2)] | u1 `eqEType` t1 && u2 `eqEType` t2 -> solveInstCoercible loc iCls t1 t2  -- look for a dict argument
    Just tts -> do
      let mkCo (u1, u2) = do
            i <- newDictIdent loc
            return (i, mkCoercible loc u1 u2)
      ncs <- mapM mkCo tts
      return $ Just (ETuple [], ncs, [])
solveCoercible _ _ _ = impossible

-- Walk over the types in parallel and generate Coercible constraints where they differ.
-- An application of a type constructor that has a Coercible instance (i.e., a role
-- annotation) is not decomposed, instead it is left for the instance to solve.
genCoerce :: ((Ident, Int) -> Bool) -> EType -> EType -> Maybe [(EType, EType)]
genCoerce hasRoles = gen
  where
    gen t1 t2 | eqEType t1 t2 = Just []
    gen t1@(EUVar _) t2 = Just [(t1, t2)]
    gen t1@(EVar _)  t2 = Just [(t1, t2)]
    gen t1 t2@(EUVar _) = Just [(t1, t2)]
    gen t1 t2@(EVar _)  = Just [(t1, t2)]
    gen t1@(EApp f1 a1) t2@(EApp f2 a2)
      | Just h1 <- tyConApp t1, Just h2 <- tyConApp t2, h1 == h2, hasRoles h1 = Just [(t1, t2)]
      | otherwise = (++) <$> gen f1 f2 <*> gen a1 a2
    gen _ _ = Nothing

-- Expand synonyms, but not inside applications of type constructors that have roles,
-- since e.g. a nominal argument must not have its newtypes expanded.
-- Synonym arguments are substituted unexpanded, so that an application with roles
-- in the synonym body gets the original arguments.
expandSynCo :: ((Ident, Int) -> Bool) -> (Ident -> Maybe EType) -> SynTable -> EType -> EType
expandSynCo hasRoles ntSyn syns = esyn
  where
    esyn = syn []
    syn ts t =
      case t of
        EApp f a -> syn (a : ts) f
        EVar i
          | hasRoles (i, length ts) -> eApps t ts
          | Just (EForall _ vks tt) <- M.lookup i syns <|> ntSyn i, length vks <= length ts ->
              let (as, ts') = splitAt (length vks) ts
              in  syn ts' (subst (zip (map idKindIdent vks) as) tt)
          | otherwise -> eApps t (map esyn ts)
        EUVar _ -> eApps t (map esyn ts)
        ESign a _ -> syn ts a
        EForall b iks tt | null ts -> EForall b iks (esyn tt)
        ELit _ _ -> t
        _ -> impossiblePP t

-- Get a function that gives the representation type of a newtype, as a type synonym.
-- It only does so if the newtype constructor is in scope, i.e.,
-- it is visible unqualified or qualified with one of the import qualifiers.
-- Directly recursive newtypes are not expanded.
getNewtypeSyn :: T (Ident -> Maybe EType)
getNewtypeSyn = do
  dt <- gets dataTable
  venv <- gets valueTable
  quals <- gets importQuals
  let ntSyn qi =
        case M.lookup qi dt of
          Just (Newtype (_, vs) (Constr _ _ c _ et) _) ->
            let t = either (snd . head) (snd . snd . head) et
            in  if qi `notElem` allVarsExpr t && visible (qualIdent (qualOf qi) c) c then
                  case etaReduce vs t of (vs', t') -> Just (EForall QExpl vs' t')
                else
                  Nothing
          _ -> Nothing
      -- Check if the constructor qc is in scope, under the name c or q.c.
      visible qc c = any isCon (c : map (`qualIdent` c) quals)
        where isCon i =
                case stLookupST i venv of
                  STOne e   -> isQc e
                  STMany es -> any isQc es
                  STNone    -> False
              isQc (Entry (ECon con) _) = conIdent con == qc
              isQc _ = False
  return ntSyn

-- Get the type constructor and number of arguments of a type application.
tyConApp :: EType -> Maybe (Ident, Int)
tyConApp = go 0
  where go n (EApp f _) = go (n + 1) f
        go n (EVar i) | isConIdent i = Just (i, n)
        go _ _ = Nothing

-- The type constructors (and their arity) that have Coercible instances.
-- These instances come from role annotations.
coercibleHeads :: Ident -> T ((Ident, Int) -> Bool)
coercibleHeads iCls = do
  it <- gets instTable
  case M.lookup iCls it of
    Nothing -> return (const False)
    Just (InstInfo _ insts _) -> do
      let hds = [ h | InstDict _ f <- insts, t : _ <- [snd (f 0)], Just h <- [tyConApp t] ]
      return (`elem` hds)

solveInstCoercible :: SLoc -> Ident -> EType -> EType -> T (Maybe (Expr, [Goal], [Improve]))
solveInstCoercible loc iCls t1 t2 = do
{- XXX Should use the reflexive, symmetric, transitive closure for Coercible.
   XXX It's enough to do the transitive part for anything involving type variable.
   XXX See Data.Type.Coercion.trans for a failing example.
  it <- gets instTable
  case M.lookup iCls it of
    Nothing -> pure ()
    Just (InstInfo _ ds _) -> traceM ("solveInstCoercible: " ++ show [ f 0 | (_, f) <- ds ])
-}

  msol <- solveInst loc iCls [t1, t2]
  case msol of
    Nothing -> solveInst loc iCls [t2, t1]
    Just _ -> pure msol

-- Pretend newtypes are type synonyms.
-- XXX It's rather inefficient to do this over and over.
-- XXX We give up on direct recursive newtypes.  Should do it for mutual recursion too.
withNewtypeAsSyns :: T a -> T a
withNewtypeAsSyns = withSomeNewtypesAsSyns (const True)

-- Treat the newtypes whose names satisfy the predicate as synonyms.
withSomeNewtypesAsSyns :: (Ident -> Bool) -> T a -> T a
withSomeNewtypesAsSyns expand act = do
  st <- gets synTable  -- get old syntable
  -- Copy newtypes to syn table
  dt <- gets dataTable
  let ext (qi, Newtype (_, vs) (Constr _ _ _c _ et) _) | expand qi = do
          -- XXX We should check that the constructor name (_c) is visible.
          -- But this is tricky since we don't know under what qualified name it
          -- it could be visible.
          let t = either (snd . head) (snd . snd . head) et
--          traceM $ "extNewtypeSyns: " ++ showIdent qi ++ show vs ++ " = " ++ showExprRaw t
          unless (qi `elem` allVarsExpr t) $
            -- Not directly recursive
            extSyn qi vs t  -- extend synonym table
      ext _ = return ()
  mapM_ ext $ M.toList dt

  a <- act
  putSynTable st  -- put back old syntable
  pure a

isEUVar :: EType -> Bool
isEUVar (EUVar _) = True
isEUVar _ = False

solveKnownNat :: SolveOne
--solveKnownNat _ _ x | trace ("solveKnownNat: " ++ prettyShow x) False = undefined
solveKnownNat loc iCls [e@(ELit _ (LInteger _))] = mkConstDict loc iCls e
solveKnownNat loc iCls ts = solveInst loc iCls ts  -- look for a dict argument

solveKnownSymbol :: SolveOne
--solveKnownSymbol _ _ x | trace ("solveKnownSymbol: " ++ prettyShow x) False = undefined
solveKnownSymbol loc iCls [e@(ELit _ (LStr _))] = mkConstDict loc iCls e
solveKnownSymbol loc iCls ts = solveInst loc iCls ts  -- look for a dict argument

mkConstDict :: SLoc -> Ident -> Expr -> T (Maybe (Expr, [Goal], [Improve]))
mkConstDict loc iCls e = do
  let res = EApp (EVar $ mkClassConstructor iCls) fcn
      fcn = EApp (ELit loc (LPrim PK)) e                -- constant function
  return $ Just (res, [], [])

type TySubst = [(TRef, EType)]

-- Given some instances and a constraint, find the matching instances.
-- For each matching instance return: (subst-size, (dict-expression, new-constraints))
-- The subst-size is the size of the substitution that made the input instance match.
-- It is a measure of how exact the match is.
findMatches :: TRef -> Bool -> SLoc -> [IFunDep] -> [InstDict] -> [EType] -> [(Int, (Expr, [EConstraint], [Improve]))]
findMatches _ False _ _ _ [EUVar _] = []
findMatches uniq _ loc fds ds its =
 let rrr =
       [ (length s, (de, map (substEUVar s) ctx, imp))
       | (InstDict de ctxts) <- ds
       , let (ctx, ts) = ctxts uniq
       , Just (s, imp) <- [matchTypes loc ts its fds]
       ]
 in --trace ("findMatches: " ++ showListS showInstDict ds ++ "; " ++ show its ++ "; " ++ show fds ++ "; " ++ show rrr)
    rrr

-- Do substitution for EUVar.
-- XXX similar to derefUVar
substEUVar :: TySubst -> EType -> EType
substEUVar [] t = t
substEUVar _ t@(EVar _) = t
substEUVar _ t@(ELit _ _) = t
substEUVar s (EApp f a) = EApp (substEUVar s f) (substEUVar s a)
substEUVar s t@(EUVar i) = fromMaybe t $ lookup i s
substEUVar s (EForall b iks t) = EForall b iks (substEUVar s t)
substEUVar _ _ = impossible

-- Length of lists match, because of kind correctness.
-- fds is a non-empty list.
matchTypes :: SLoc -> [EType] -> [EType] -> [IFunDep] -> Maybe (TySubst, [Improve])
matchTypes _ ats ats' [] = do
  -- Simple special case when there are no fundeps.
--  traceM $ "\nmatchTypes " ++ prettyShow (ats, ats') ++ show ats
  let loop r (t:ts) (t':ts') = matchType r t t' >>= \ r' -> loop r' ts ts'
      loop r _ _ = pure r
  s <- loop [] ats ats'
--  traceM $ "\nmatchTypes " ++ prettyShow (ats, ats', s)
  pure (s, [])
matchTypes loc ts ts' fds = asum $ map (matchTypesFD loc ts ts') fds

matchTypesFD :: SLoc -> [EType] -> [EType] -> IFunDep -> Maybe (TySubst, [Improve])
--matchTypesFD _ ts ts' io | trace ("matchTypesFD: " ++ show (ts, ts', io)) False = undefined
matchTypesFD loc ts ts' (ins, outs) = do
  let matchFD :: Bool -> EType -> EType -> Maybe TySubst
      matchFD True  = \ _ _ -> Just []     -- if it's an output, don't match
      matchFD False = matchType []          -- match types for non-outputs
  tms <- sequence $ zipWith3 matchFD outs ts ts'
  tm  <- combineTySubsts tms               -- combine all substitutions
  is  <- combineTySubsts [ s | (True, s) <- zip ins tms]  -- subst from input FDs
  let imp = [ (loc, substEUVar is t, t') | (True, t, t') <- zip3 outs ts ts' ]  -- improvements
  pure (tm, imp)

-- Match two types, instantiate variables in the first type.
matchType :: TySubst -> EType -> EType -> Maybe TySubst
matchType = match
  where
    match r (EVar i)   (EVar i')   | i == i' = pure r
    match r (ELit _ l) (ELit _ l') | l == l' = pure r
    match r (EApp f a) (EApp f' a') = do
      r' <- match r f f'
      match r' a a'
--    match _ _ (EUVar _) = Nothing
    match r (EUVar i) t' =
      -- For a variable, check that any previous match is the same.
      case lookup i r of
        Just t  -> match r t t'
        Nothing -> pure ((i, t') : r)
    match _ _ _ = Nothing

-- XXX This shouldn't be this complicated.
combineTySubsts :: [TySubst] -> Maybe TySubst
combineTySubsts = combs []
  where
    combs r [] = Just r
    combs r (s:ss) = do { r' <- comb r s; combs r' ss }
    comb :: TySubst -> TySubst -> Maybe TySubst
    comb r [] = Just r
    comb r ((v, t):s) = do { r' <- comb1 v t r; comb r' s }
    comb1 v t r =
      case lookup v r of
        Nothing -> Just ((v, t) : r)
        Just t' -> matchType r t' t

-- Get the best matches.  These are the matches with the smallest substitution.
-- Always prefer arguments rather than global instances.
-- If there are multiple alternatives with the args, just pick one.
-- This can arise from diamonds in the superclass chain.
getBestMatches :: [(Int, (Expr, [EConstraint], [Improve]))] -> [(Expr, [EConstraint], [Improve])]
getBestMatches [] = []
getBestMatches ams =
  let isDictArg (EVar i) = (adictPrefix ++ uniqIdentSep) `isPrefixOf` unIdent i
      isDictArg _ = True
      (args, insts) = partition (\ (_, (ei, _, _)) -> isDictArg ei) ams
      pick ms =
        let b = minimum (map fst ms)         -- minimum substitution size
        in  [ ec | (s, ec) <- ms, s == b ]   -- pick out the smallest
  in  if null args then pick insts else take 1 (pick args)

-- Check that there are no unsolved constraints.
checkConstraints :: HasCallStack => T ()
checkConstraints = do
  cs <- gets constraints
  case cs of
    [] -> return ()
    (i, t) : _ -> do
      t' <- derefUVar t
      case t' of
        EApp (EApp (EVar eq) a) e | eq == identTypeEq -> mismatchError (getSLoc i) (a, e)
        _ -> do
          c <- head <$> niceTypes [t']
          tcError (getSLoc i) $ "no instance for (" ++ showTypeUser c ++ ")"
{-
      is <- gets instTable
      traceM $ "Cannot satisfy constraint: " ++ unlines (map (\ (xi, ii) -> show xi ++ ":\n  " ++ showInstInfo ii) (M.toList is))
      let EApp (EVar xi) _ = t'
          Just ii = M.lookup xi is
      traceM ("lookup " ++ showInstInfo ii)
      solveConstraints
      cs' <- gets constraints
      traceM (show (length cs, length cs'))
-}

-- Add a type equality constraint.
addEqConstraint :: SLoc -> EType -> EType -> T ()
addEqConstraint loc t1 t2 = do
  d <- newDictIdent loc
  addConstraint d (mkEqType loc t1 t2)

-- Possibly solve a type equality.
-- Just normalize both types and compare.
solveEq :: TypeEqTable -> EType -> EType -> Maybe [(EType, EType)]
--solveEq eqs t1 t2 | trace ("solveEq: " ++ show (t1,t2) ++ show eqs) False = undefined
solveEq eqs t1 t2 | normTypeEq eqs t1 `eqEType` normTypeEq eqs t2 = Just []
                  | otherwise =
  case (t1, t2) of
    (EApp f1 a1, EApp f2 a2) -> Just [(f1, f2), (a1, a2)]
    _                        -> Nothing

-- Add the equality t1~t2.
-- Type equalities are saved as a rewrite system where all the rules
-- have the form
--   v -> rhs
-- where v is a type variable (rigid or skolem), and the rhs contains
-- only type constructors and type variables that are not the LHS of any rule.
-- To find out if two types are equal according to the known equalites,
-- we just normalize both type using the rewrite rules (which is just a substitution).
-- When we get TypeFamilies the LHS has to be a type expression as well.
-- And then rewrite rules can probably be obtained with Knuth-Bendix completion
-- of the equalities.
-- Note: there should be no meta variables in t1 and t2.
-- XXX This guaranteed by how it's called, but I'm not sure it always works properly.
-- Normalize a type with the known type equalties.
-- For now, it's just substitution.
normTypeEq :: TypeEqTable -> EType -> EType
normTypeEq = subst

---------------------

-- Try adding all dictionaries that used to have meta variables.
addMetaDicts :: T ()
addMetaDicts = do
  ms <- gets metaTable
  putMetaTable []
  mapM_ addDict ms  -- Try adding them

-----------------------------

showValueExport :: ValueExport -> String
showValueExport (ValueExport i (Entry qi t)) =
  showIdent i ++ " = " ++ showExprRaw qi ++ " :: " ++ showEType t

showTypeExport :: TypeExport -> String
showTypeExport (TypeExport i (Entry qi t) _) =
  showIdent i ++ " = " ++ showExprRaw qi ++ " :: " ++ showEType t
    -- ++ " assoc=" ++ showListS showValueExport vs

showTypeExportAssocs :: TypeExport -> [String]
showTypeExportAssocs (TypeExport _ _ vs) = map showValueExport vs

{-
showSymTab :: SymTab -> String
showSymTab (SymTab im ies) = showListS showIdent (map fst (M.toList im) ++ map fst ies)

showTModuleExps :: TModule a -> String
showTModuleExps (TModule mn _fxs tys _syns _clss _insts vals _defs) =
  showIdent mn ++ ":\n" ++
    unlines (map (("  " ++) . showValueExport) vals) ++
    unlines (map (("  " ++) . showTypeExport)  tys)

showIdentClassInfo :: (Ident, ClassInfo) -> String
showIdentClassInfo (i, (_vks, _ctx, cc, ms)) =
  showIdent i ++ " :: " ++ showEType cc ++
    " has " ++ showListS showIdent ms
-}

doDeriving :: EDef -> T [EDef]
doDeriving def@(Data    lhs cs ds)    = do
  mn <- gets moduleName
  ds' <- concat <$> mapM (deriveDer False lhs  cs) (addTypeable (getSLoc lhs) ds)
  return (def : promTypeables ds mn cs ++ ds')
doDeriving def@(Newtype lhs  c ds)    = do
  mn <- gets moduleName
  ds' <- concat <$> mapM (deriveDer True  lhs [c]) (addTypeable (getSLoc lhs) ds)
  return (def : promTypeables ds mn [c] ++ ds')

doDeriving (StandDeriving as _ act)   = do
  -- The StandDeriving has not been typechecked yet, so do it now.
  def@(StandDeriving s n ct) <- withTypeTable $ tcStand as act
  (def:) <$> standaloneDeriving s n ct
doDeriving def@(Class _ (n, _) _ _) | unIdent n /= "~" && deriveClassTypeable = do  -- "~" is a special class, don't touch it
  -- classes need to be Typeable
  mn <- gets moduleName
  return [def, mkTypeableInst mn n]
doDeriving def                        = return [def]

-- Every data/newtype constructor can be used as a promoted type
-- constructor (DataKinds); give each an automatic Typeable instance,
-- just like GHC does.  Respect an explicit `deriving ()` opt-out.
promTypeables :: [Deriving] -> IdentModule -> [Constr] -> [EDef]
promTypeables ds mn cs
  | doNotDerive ds = []
  | otherwise      = [ mkTypeableInst mn (promIdent c) | Constr _ _ c _ _ <- cs ]
-- Boot modules need the same automatic instance headers as their real
-- modules. Their implementations are linked from the real module.
bootTypeables :: IdentModule -> EDef -> [InstDictC]
bootTypeables mn def =
  [ (EVar (mkInstId loc hdr), [], [], hdr, [])
  | i <- names def
  , let loc = getSLoc i
        hdr = tApps (mkIdentSLoc loc nameDataTypeableTypeable) [EVar (qualIdent mn i)] ]
  where
    names (Data (t, _) cs ds)
      | not (doNotDerive ds) = t : promoted cs
    names (Newtype (t, _) c ds)
      | not (doNotDerive ds) = t : promoted [c]
    names (Class _ (n, _) _ _)
      | unIdent n /= "~" && deriveClassTypeable = [n]
    names _ = []
    promoted cs = [ promIdent c | Constr _ _ c _ _ <- cs ]

-- Add Data.Typeable to the derivings.
-- Also skip all derivings (including Typeable) if it is says 'deriving ()'
addTypeable :: SLoc -> [Deriving] -> [Deriving]
addTypeable _ dss | doNotDerive dss = []
addTypeable loc dss = Deriving DerNone [(0, EVar $ mkIdentSLoc loc nameDataTypeableTypeable)] : map (\ (Deriving strat ds) -> Deriving strat (filter (not . isDT) ds)) dss
  where isDT (_, EVar dt) = dt == identDataTypeableTypeable
        isDT _ = False

deriveDer :: Bool -> LHS -> [Constr] -> Deriving -> T [EDef]
deriveDer newt lhs cs (Deriving strat ds) = concat <$> mapM (deriveStrat Nothing newt lhs cs strat) ds

standaloneDeriving :: DerStrategy -> Int -> EConstraint -> T [EDef]
standaloneDeriving str narg act = do
  let (_vks, _ctx, cc) = splitContext act
--  traceM ("standaloneDeriving 1 " ++ show (_vks, _ctx, cc))
  (cls, ts, tname) <-
    case getAppM cc of
      Just (c, ts@(_:_)) | Just (n, _) <- getAppM (last ts) -> return (c, init ts, n)
      _ -> tcError (getSLoc act) "malformed standalone deriving"
--  traceM ("standaloneDeriving 2 " ++ show (act, cls, tname))
  dtable <- gets dataTable
  (lhs, newt, cs) <-
    case M.lookup tname dtable of
      Just (Newtype l  c _) -> return (l, True,  [c])
      Just (Data    l xs _) -> return (l, False, xs)
      _ -> tcError (getSLoc act) ("not data/newtype " ++ showIdent tname)
  -- We want 'instance ctx => cls ty'
  deriveStrat (Just (act, tname)) newt lhs cs str (narg, tApps cls ts)
