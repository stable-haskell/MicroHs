module DeriveEnumData(main) where

import Data.Data
import Data.Int (Int64)

data Colour = Red | Green | Blue | White
  deriving (Eq, Ord, Enum, Show, Data)

newtype Timestamp = Timestamp Int64
  deriving (Eq, Show, Enum)

main :: IO ()
main = do
  print [compare x y | x <- [Red .. White], y <- [Red .. White]]
  print [(show c, constrIndex c, fromConstr c == x) | x <- [Red .. White], let c = toConstr x]
  print (succ (Timestamp 4294967296), take 3 [Timestamp 4294967296 ..])
