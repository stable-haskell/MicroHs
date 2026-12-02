module GenericRepTypes(Node(..), Box(..), Never) where

import qualified GenericRepClass as G (Generic)

infixr 6 :@:

data Node a
  = Empty
  | Fields { count :: !Int, value :: a, children :: [a] }
  | Int :@: a
  | Other
  | One a
  deriving (Eq, G.Generic)

newtype Box = Box { unBox :: [Int] } deriving (Eq, G.Generic)

data Never
deriving stock instance G.Generic Never
