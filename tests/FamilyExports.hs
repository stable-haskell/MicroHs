module FamilyExports (main) where

import FamilyExportsAux (Closed, Open, Box(..), Node(Key, Payload, Details, key))
import FamilyExportsInst

closed :: Closed Int
closed = True

open :: Open Bool
open = "open"

fromBoolBox :: Box Bool -> Bool
fromBoolBox (BoolBox b) = b

fromIntBox :: Box Int -> Int
fromIntBox (IntBox n) = n

defaultKey :: Key Int
defaultKey = key (42 :: Int)

overriddenKey :: Key Bool
overriddenKey = key True

payload :: Payload Int String
payload = ("payload", 7)

details :: Details Int
details = mkDetails 5

main :: IO ()
main = do
  print (closed, open)
  print (fromBoolBox (BoolBox True), fromIntBox (IntBox 3))
  print (defaultKey, overriddenKey)
  print (payload, unDetails details)
