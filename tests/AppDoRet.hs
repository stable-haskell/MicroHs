-- ApplicativeDo with `return` and a `let` mentioning a bound variable.
module AppDoRet(main) where

import Prelude (IO, Int, Maybe(..), (+), (*), print, return)

f :: Maybe Int -> Maybe Int
f m = do
  x <- m
  let y = x + 1
  return (y * 2)

shadowed :: Maybe Int
shadowed =
  let x = 100 in do
    let y = x
    x <- Just 3
    return y

main :: IO ()
main = print (f (Just 21), f Nothing, shadowed)
