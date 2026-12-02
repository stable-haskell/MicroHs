module GenericRep(main) where

import GHC.Generics (Generic(..), Generically(..), V1, U1(..), K1(..), M1(..), (:+:)(..), (:*:)(..),
                     D1, C1, S1, Meta(..), Datatype(..), Constructor(..), Selector(..))
import GenericRepTypes

class Describe (f :: Type -> Type) where
  describe :: f p -> String

instance Describe U1 where
  describe U1 = "U1"

instance Show a => Describe (K1 i a) where
  describe (K1 a) = show a

instance (Describe f, Describe g) => Describe (f :+: g) where
  describe (L1 f) = "L" ++ describe f
  describe (R1 g) = "R" ++ describe g

instance (Describe f, Describe g) => Describe (f :*: g) where
  describe (f :*: g) = "(" ++ describe f ++ "," ++ describe g ++ ")"

instance (Datatype m, Describe f) => Describe (D1 m f) where
  describe d@(M1 f) =
    show (datatypeName d, moduleName d, packageName d, isNewtype d) ++ " " ++ describe f

instance (Constructor m, Describe f) => Describe (C1 m f) where
  describe c@(M1 f) =
    show (conName c, conFixity c, conIsRecord c) ++ " " ++ describe f

instance (Selector m, Describe f) => Describe (S1 m f) where
  describe s@(M1 f) =
    show (selName s, selSourceUnpackedness s, selSourceStrictness s, selDecidedStrictness s)
      ++ ":" ++ describe f

describeGeneric :: (Generic a, Describe (Rep a)) => a -> String
describeGeneric x = describe (from x)

roundtrip :: (Eq a, Generic a) => a -> Bool
roundtrip x = to (from x) == x

emptyRep :: D1 ('MetaData "Never" "GenericRepTypes" "main" False) V1 () -> Never
emptyRep = to

nodes :: [Node Bool]
nodes = [Empty, Fields 2 True [False], 7 :@: False, Other, One True]

main :: IO ()
main = do
  let Generically box = Generically (Box [7]) <> Generically (Box [8])
  print (all roundtrip nodes, roundtrip box)
  mapM_ (putStrLn . describeGeneric) nodes
  putStrLn (describeGeneric box)
