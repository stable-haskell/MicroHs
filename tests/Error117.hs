module Error117 where

class C a where
  type F a

type instance F Int = Bool
