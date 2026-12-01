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

main :: IO ()
main = do
  print (f True)
  print (f False)
  print (g 5)
  print (h "hi")
  print (k [1, 2])
