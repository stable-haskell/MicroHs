{-# LANGUAGE ApplicativeDo #-}
-- ApplicativeDo over a type with no Monad instance (ZipList).
module AppDoZip(main) where

import Prelude (IO, Int, (+), print, return, take)
import Data.ZipList (ZipList(..))

f :: ZipList Int -> ZipList Int -> ZipList Int
f xs ys = do
  x <- xs
  y <- ys
  return (x + y)

main :: IO ()
main = print (take 3 (getZipList (f (ZipList [1, 2]) (ZipList [10, 20, 30]))))
