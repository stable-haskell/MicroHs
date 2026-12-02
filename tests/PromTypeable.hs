-- Promoted data constructors get automatic Typeable instances.
module PromTypeable(main) where

import Prelude (IO, String, Show(..), print)
import Data.Proxy (Proxy(..))
import Data.Typeable (Typeable, typeRep)

data Rel = OnlyRelative | AllowAbsolute deriving (Show)

use :: Proxy 'OnlyRelative -> String
use _ = show (typeRep (Proxy :: Proxy 'OnlyRelative))

main :: IO ()
main = print (use Proxy)
