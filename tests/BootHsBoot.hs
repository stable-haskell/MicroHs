module BootHsBoot(main) where

import {-# SOURCE #-} BootTB (T)
import Data.Proxy (Proxy(..))
import Data.Typeable (typeRep)

main :: IO ()
main = print (typeRep (Proxy :: Proxy T))
