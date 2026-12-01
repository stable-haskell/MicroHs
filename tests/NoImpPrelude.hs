{-# LANGUAGE NoImplicitPrelude #-}
module NoImpPrelude(main) where

import Prelude (IO, Int, (+), print)

one :: Int
one = 1

two :: Int
two = one + one

main :: IO ()
main = print two
