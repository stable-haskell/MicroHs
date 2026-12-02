{-# OPTIONS_GHC -Wno-orphans -Wno-dodgy-imports -Wno-unused-imports #-}
module MicroHs.TCMonad(
  module MicroHs.TCMonad,
  get, put, gets, modify,
  ) where
import qualified Prelude(); import MHSPrelude
import Data.Functor.Identity
import Control.Applicative
import Control.Monad.Fail
import Data.Functor
import Data.List(nub, splitAt)
import MicroHs.Expr
import MicroHs.Ident
import qualified MicroHs.IdentMap as M
import qualified Mhs.IntMap as IM
import MicroHs.Names
import MicroHs.State
import MicroHs.SymTab
import System.IO.Unsafe(unsafePerformIO)
import Mhs.Text.PrettyPrint.HughesPJLiteClass
import Unsafe.Coerce
import Debug.Trace

-----------------------------------------------
-- TC

type TC s a = State s a

tcRun :: forall s a . TC s a -> s -> (a, s)
tcRun = runState

tcError :: forall s a .
           HasCallStack =>
           SLoc -> String -> TC s a
tcError = errorMessage

instance MonadFail Identity where fail = error

tcTrace :: String -> TC s ()
--tcTrace _ = return ()
tcTrace msg = do
  s <- get
  let s' = trace msg s
  seq s' (put s')

-- trace to stdout
tcTrace' :: String -> TC s ()
--tcTrace _ = return ()
tcTrace' msg = do
  s <- get
  let s' = unsafePerformIO $ do putStrLn msg; return s
  seq s' (put s')

-- Run the action, but don't update the state
noEffect :: TC s a -> TC s a
noEffect tca = do
  s <- get
  a <- tca
  put s
  return a

-----------------------------------------------

data TypeExport = TypeExport
  Ident           -- unqualified name
  Entry           -- symbol table entry
  [ValueExport]   -- associated values, i.e., constructors, selectors, methods
  deriving (Show)

instance NFData TypeExport where
  rnf (TypeExport a b c) = rnf a `seq` rnf b `seq` rnf c

data ValueExport = ValueExport
  Ident           -- unqualified name
  Entry           -- symbol table entry
  deriving (Show)

instance NFData ValueExport where
  rnf (ValueExport a b) = rnf a `seq` rnf b

instance Pretty ValueExport where
  pPrintPrec l _ (ValueExport i (Entry e t)) = pPrintPrec l 0 i <+> text "=" <+> pPrintPrec l 0 e <+> text "::" <+> pPrintPrec l 0 t

instance Pretty TypeExport where
  pPrintPrec l _ (TypeExport i (Entry e t) vs) =
    pPrintPrec l 0 i <+> text "=" <+> pPrintPrec l 0 e <+> text "::" <+> pPrintPrec l 0 t <+> pPrintPrec l 0 vs

-----------------------------------------------
-- Tables

type ValueTable = SymTab           -- type of value identifiers, used during type checking values
type TypeTable  = SymTab           -- kind of type  identifiers, used during kind checking types
type KindTable  = SymTab           -- sort of kind  identifiers, used during sort checking kinds
type SynTable   = M.Map EType      -- body of type synonyms
type DataTable  = M.Map EDef       -- data/newtype definitions (only used for standalone deriving)
type FixTable   = M.Map Fixity     -- precedence and associativity of operators
type AssocTable = M.Map [ValueExport] -- maps a type identifier to its associated constructors/selectors/methods
type ClassTable = M.Map ClassInfo  -- maps a class identifier to its associated information
type InstTable  = M.Map InstInfo   -- indexed by class name
type MetaTable  = [(Ident, EConstraint)]  -- instances with unification variables
type Constraints= [(Ident, EConstraint)]
type ArgDicts   = [(Ident, EConstraint)]  -- dictionary arguments
type Defaults   = M.Map [EType]    -- defaults, maps from class name to types

-- To make type checking fast it is essential to solve constraints fast.
-- The naive implementation of InstInfo would be [InstDict], but
-- that is slow.
-- Instead, the data structure is specialized
--  * For single parameter type classes for atomic types, e.g., Eq Int
--    we use the type name (i.e., Int) to index into a map that gives
--    the dictionary directly.  This map is also used for dictionary arguments
--    of type, e.g., Eq a.
--  * NOT IMPLEMENTED: look up by type name of the left-most type
--  * As a last resort, just look through dictionaries.
data InstInfo = InstInfo
       (M.Map Expr)               -- map for direct lookup of atomic types
       [InstDict]                 -- slow path
       [IFunDep]
  deriving (Show)

instance NFData InstInfo where
  rnf (InstInfo a b c) = rnf a `seq` rnf b `seq` rnf c

-- This is the dictionary expression, instance variables, instance context,
-- and instance.
type InstDictC  = (Expr, [IdKind], [EConstraint], EConstraint, [IFunDep])
-- This is the dictionary expression, instance context, and types.
-- An instance (C T1 ... Tn) has the type list [T1,...,Tn]
-- The types and constraint can be instantiated by providing a starting TRef
data InstDict   = InstDict Expr (TRef -> ([EConstraint], [EType]))

instance NFData InstDict where
  rnf (InstDict e f) = rnf e `seq` rnf (f 0)

instance Show InstDict where
  showsPrec p (InstDict e f) =
    showParen (p > 10) $ showsPrec 11 e . showChar ' ' . showParen True (showString "\\999->" . shows (f 999))

-- All known type equalities, normalized into a substitution.
type TypeEqTable = [(Ident, EType)]
-- Given equalities whose sides have a stuck type family application head.
-- Kept inside ctxTables so withDict/withDicts scope them like all other
-- local constraint evidence.
type FamEqTable = [(EType, EType)]

data ClassInfo = ClassInfo
  [IdKind]         -- class tyvars
  [EConstraint]    -- superclasses
  EType            -- class constructor type
  [(Ident,EType)]  -- methods with their types
  [IFunDep]        -- fundeps
  deriving (Show)
type IFunDep = ([Bool], [Bool])           -- invariant: the length of the lists is the number of class tyvars

instance NFData ClassInfo where
  rnf (ClassInfo a b c d e) = rnf a `seq` rnf b `seq` rnf c `seq` rnf d `seq` rnf e

-----------------------------------------------
-- Type and data families.
-- Stored in a dedicated table with a proper algebraic data type,
-- never string-encoded inside SynTable.
data FamFlavor
  = OpenTypeFam    -- open type family; instances may be added by any module
  | ClosedTypeFam  -- closed type family; fixed ordered equation list
  | DataFamily     -- data family; injective in all parameters
  | AssociatedFam FamFlavor FamAssoc
  deriving (Show)

instance NFData FamFlavor where
  rnf OpenTypeFam = ()
  rnf ClosedTypeFam = ()
  rnf DataFamily = ()
  rnf (AssociatedFam flavor assoc) = rnf flavor `seq` rnf assoc

data FamAssoc = FamAssoc
  { famOwner :: Ident                -- qualified class name
  , famClassArgs :: [Maybe Int]       -- class argument for each family parameter
  , famDefault :: Maybe FamEqn        -- template, instantiated for each class instance
  } deriving (Show)

instance NFData FamAssoc where
  rnf (FamAssoc a b c) = rnf a `seq` rnf b `seq` rnf c

-- One family equation: forall famEqnVars. famEqnPats ~ famEqnRhs.
-- For open families each instance is one equation; for closed families
-- the list order is significant (first match wins).
data FamEqn = FamEqn
  { famEqnVars :: [IdKind]      -- quantified variables, in canonical order
  , famEqnPats :: [EType]       -- LHS patterns, length = family arity
  , famEqnRhs  :: EType         -- RHS
  , famEqnDefModule :: IdentModule  -- module defining this equation
  } deriving (Show)

instance NFData FamEqn where
  rnf (FamEqn a b c d) = rnf a `seq` rnf b `seq` rnf c `seq` rnf d

data FamInfo = FamInfo
  { famFlavor :: FamFlavor
  , famArity  :: Int
  , famInj    :: [Bool]      -- per-argument injectivity (type families only)
  , famParamKs :: [EKind]    -- parameter kinds (zonked at end of tcDefsType)
  , famResK :: EKind         -- result kind (zonked at end of tcDefsType)
  , famEqns   :: [FamEqn]
  } deriving (Show)

instance NFData FamInfo where
  rnf (FamInfo a b c d e f) = rnf a `seq` rnf b `seq` rnf c `seq` rnf d `seq` rnf e `seq` rnf f

-----------------------------------------------
-- TCState
-- Where we are while type checking, for error messages.
data Ctx
  = CtxExpr Expr             -- checking this literal
  | CtxBind Ident            -- in the definition of this identifier
  deriving (Show)

data TCState = TC {
  useApplicativeDo :: Bool,
  moduleName  :: IdentModule,           -- current module name
  modulePackage :: String,              -- package being built, or main
  unique      :: Int,                   -- unique number
  fixTable    :: FixTable,              -- fixities, indexed by QIdent
  typeTable   :: TypeTable,             -- type symbol table
  synTable    :: SynTable,              -- synonyms, indexed by QIdent
  dataTable   :: DataTable,             -- data/newtype definitions
  valueTable  :: ValueTable,            -- value symbol table
  assocTable  :: AssocTable,            -- values associated with a type, indexed by QIdent
  uvarSubst   :: IM.IntMap EType,       -- mapping from unique id to type
  tcMode      :: TCMode,                -- pattern, value, or type
  classTable  :: ClassTable,            -- class info, indexed by QIdent
  famTable    :: M.Map FamInfo,          -- type/data families, indexed by QIdent
  ctxTables   :: (InstTable,            -- instances
                  MetaTable,            -- instances with unification variables
                  TypeEqTable,          -- type equalities
                  FamEqTable,           -- stuck family given equalities
                  ArgDicts              -- dictionary arguments
                 ),
  constraints :: Constraints,           -- constraints that have to be solved
  defaults    :: Defaults,              -- current defaults
  importQuals :: [IdentModule]          -- qualifiers of imported names, and the current module
  }
  deriving (Show)

-- Hack to avoid cricular module reference.
-- See comment for SetTCState in Expr
tcStateToXTCState :: TCState -> XTCState
tcStateToXTCState = unsafeCoerce
xTCStateToTCState :: XTCState -> TCState
xTCStateToTCState = unsafeCoerce

instTable :: TCState -> InstTable
instTable tc = case ctxTables tc of (x,_,_,_,_) -> x

metaTable :: TCState -> MetaTable
metaTable tc = case ctxTables tc of (_,x,_,_,_) -> x

typeEqTable :: TCState -> TypeEqTable
typeEqTable tc = case ctxTables tc of (_,_,x,_,_) -> x

famEqTable :: TCState -> FamEqTable
famEqTable tc = case ctxTables tc of (_,_,_,x,_) -> x

argDicts :: TCState -> ArgDicts
argDicts tc = case ctxTables tc of (_,_,_,_,x) -> x


putValueTable :: ValueTable -> T ()
putValueTable venv = modify $ \ ts -> ts{ valueTable = venv }

putTypeTable :: TypeTable -> T ()
putTypeTable tenv = modify $ \ ts -> ts{ typeTable = tenv }

putSynTable :: SynTable -> T ()
putSynTable senv = modify $ \ ts -> ts{ synTable = senv }

putDataTable :: DataTable -> T ()
putDataTable denv = modify $ \ ts -> ts{ dataTable = denv }

putUvarSubst :: IM.IntMap EType -> T ()
putUvarSubst sub = modify $ \ ts -> ts{ uvarSubst = sub }

putTCMode :: TCMode -> T ()
putTCMode m = modify $ \ ts -> ts{ tcMode = m }

putInstTable :: InstTable -> T ()
putInstTable is = do
  (_,ms,eqs,fes,ads) <- gets ctxTables
  modify $ \ ts -> ts{ ctxTables = (is,ms,eqs,fes,ads) }

putMetaTable :: MetaTable -> T ()
putMetaTable ms = do
  (is,_,eqs,fes,ads) <- gets ctxTables
  modify $ \ ts -> ts{ ctxTables = (is,ms,eqs,fes,ads) }

putTypeEqTable :: TypeEqTable -> T ()
putTypeEqTable eqs = do
  (is,ms,_,fes,ads) <- gets ctxTables
  modify $ \ ts -> ts{ ctxTables = (is,ms,eqs,fes,ads) }

putFamEqTable :: FamEqTable -> T ()
putFamEqTable fes = do
  (is,ms,eqs,_,ads) <- gets ctxTables
  modify $ \ ts -> ts{ ctxTables = (is,ms,eqs,fes,ads) }

addFamEq :: (EType, EType) -> T ()
addFamEq e = do
  fes <- gets famEqTable
  putFamEqTable (e : fes)

putArgDicts :: ArgDicts -> T ()
putArgDicts ads = do
  (is,ms,eqs,fes,_) <- gets ctxTables
  modify $ \ ts -> ts{ ctxTables = (is,ms,eqs,fes,ads) }

putCtxTables :: (InstTable, MetaTable, TypeEqTable, FamEqTable, ArgDicts) -> T ()
putCtxTables ct = modify $ \ ts -> ts{ ctxTables = ct }

putFamTable :: M.Map FamInfo -> T ()
putFamTable fenv = modify $ \ ts -> ts{ famTable = fenv }

putConstraints :: Constraints -> T ()
putConstraints es = modify $ \ ts -> ts{ constraints = es }

putDefaults :: Defaults -> T ()
putDefaults ds = modify $ \ ts -> ts{ defaults = ds }


type TRef = Int

newUniq :: T TRef
newUniq = do
  ts <- get
  let n' = n + 1
      n = unique ts
  put $ seq n' $ ts{ unique = n' }
  return n

-----------------------------------------------
-- TCMode

-- What are we checking
data TCMode
  = TCExpr          -- doing type checking
  | TCType          -- doing kind checking
  | TCKind          -- doing sort checking
  | TCSort          -- doing tier checking
  deriving (Show, Eq, Ord)

instance Enum TCMode where
  succ TCExpr = TCType
  succ TCType = TCKind
  succ TCKind = TCSort
  succ TCSort = error "succ TCSort"
  toEnum = undefined
  fromEnum = undefined

assertTCMode :: forall a . HasCallStack => (TCMode -> Bool) -> T a -> T a
--assertTCMode _ ta | usingMhs = ta
assertTCMode p ta = do
  tcm <- gets tcMode
  if p tcm then ta else error $ "assertTCMode: expected=" ++ show (filter p [TCExpr,TCType,TCKind]) ++ ", got=" ++ show tcm

-----------------------------------------------

type T a = TC TCState a

type Typed a = (a, EType)

newIdent :: SLoc -> String -> T Ident
newIdent loc s = do
  u <- newUniq
  return $ mkIdentSLoc loc $ s ++ uniqIdentSep ++ show u

getAppCon :: HasCallStack => EType -> Ident
getAppCon (EVar i) = i
getAppCon (ECon i) = conIdent i
getAppCon (EApp f _) = getAppCon f
getAppCon e = error $ "getAppCon: " ++ showExpr e

-----------------------------------------------

addConstraints :: [EConstraint] -> EType -> EType
addConstraints []  t = t
addConstraints cs  t = tupleConstraints cs `tImplies` t

-- Tuples bigger than this are nested (see tupleConstraints).
maxTuple :: Int
maxTuple = 62

tupleConstraints :: [EConstraint] -> EConstraint
tupleConstraints [c] = c
tupleConstraints cs =
  case splitAt maxTuple cs of
    (cs', []) -> tApps (tupleConstr noSLoc (length cs')) cs'
    -- Constraint tuples bigger than maxTuple are nested; the solver
    -- flattens nested tuples again (see getSuperClasses).
    (a, b)    -> tupleConstraints [tupleConstraints a, tupleConstraints b]

-- Expand with the given synonym table.
expandSyn' :: HasCallStack =>
              SynTable -> EType -> EType
expandSyn' syns = esyn
  where
    esyn = syn []
    -- Expand synonyms that have enough arguments
    syn ts t =
      case t of
        EApp f a -> syn (esyn a : ts) f
        EVar i ->
          case M.lookup i syns of
            Nothing -> eApps t ts
            Just (EForall _ vks tt) ->
              let is = map idKindIdent vks
                  s = zip is ts
                  lis = length is
                  lts = length ts
              in  if lis > lts then
                    eApps t ts
                  else
                    -- Too few arguments, just leave it alone
                    syn (drop lis ts) (subst s tt)
            Just _ -> impossible
        EUVar _ -> eApps t ts
        ESign a _ -> syn ts a   -- Throw away signatures, they don't affect unification
        EForall b iks tt | null ts -> EForall b iks (esyn tt)
        ELit _ (LStr _) -> t
        ELit _ (LInteger _) -> t
        _ -> impossiblePP t


-----------------------------------------------

tConI :: SLoc -> String -> EType
tConI loc = tCon . mkIdentSLoc loc

tCon :: Ident -> EType
tCon = EVar

tVarK :: IdKind -> EType
tVarK = EVar . idKindIdent

tApp :: EType -> EType -> EType
tApp = EApp

tApps :: Ident -> [EType] -> EType
tApps i ts = eApps (tCon i) ts

infixr `tArrow`
tArrow :: EType -> EType -> EType
tArrow a r = tApp (tApp (tConI builtinLoc nameArrow) a) r

tImplies :: EType -> EType -> EType
tImplies a r = tApp (tApp (tConI builtinLoc nameImplies) a) r

etImplies :: EType -> EType -> EType
etImplies (EVar i) t | i == tupleConstr noSLoc 0 = t
etImplies a t = tImplies a t

mkEqType :: SLoc -> EType -> EType -> EConstraint
mkEqType loc t1 t2 = eAppI2 (mkIdentSLoc loc nameTypeEq) t1 t2

mkCoercible :: SLoc -> EType -> EType -> EConstraint
mkCoercible loc t1 t2 = eAppI2 (mkIdentSLoc loc nameCoercible) t1 t2
