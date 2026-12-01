module TypeFam(main) where

-- Closed type family: first match wins.
type family F a where
  F Int = Bool
  F Bool = Int
  F a = a

-- Open type family with instances.
type family G a
type instance G Int = String
type instance G Bool = [Int]

f :: F Int -> String
f True = "true"
f False = "false"

g :: F Bool -> Int
g 0 = 0
g _ = 1

h :: G Int -> String
h s = s

k :: G Bool -> Int
k [] = 0
k (_ : _) = 1

-- GADT deriving with concrete index refinement (regression for conFieldTys).
data GadtT a where
  GadtInt :: Int -> GadtT Int
  deriving (Eq, Show)

-- Reversed family given orientation must not rewrite concrete Int to F a.
useRev :: (Int ~ F a) => a -> F a -> Int
useRev _ x = x + (3 + 4)

main :: IO ()
main = do
  print (f True)
  print (f False)
  print (g 5)
  print (h "hi")
  print (k [1, 2])
  print (GadtInt 42 == GadtInt 42)
  print (GadtInt 42)
  print (useRev True (10 :: F Bool))
