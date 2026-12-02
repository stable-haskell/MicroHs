module GenericRepTypes(Node(..), Box(..), Never) where

import GHC.Generics (Generic)

infixr 6 :@:

data Node a
  = Empty
  | Fields { count :: !Int, value :: a, children :: [a] }
  | Int :@: a
  | Other
  | One a
  deriving (Eq, Generic)

newtype Box = Box { unBox :: [Int] } deriving (Eq, Generic)

data Never deriving Generic
