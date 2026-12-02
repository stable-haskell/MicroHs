module FamilyExportsAux (Closed, Open, Box(..), Node(..)) where

type family Closed a where
  Closed Int = Bool

type family Open a

data family Box a
data instance Box Bool = BoolBox Bool

class Ord (Key a) => Node a where
  type Key a
  type Key a = Maybe a
  type Payload a b
  type Payload x y = (y, x)
  data Details a
  key :: a -> Key a
