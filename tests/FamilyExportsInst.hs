module FamilyExportsInst (pattern IntBox, mkDetails, unDetails) where

import qualified FamilyExportsAux as Family
import FamilyExportsAux (Node(..))

type instance Family.Open Bool = String
data instance Family.Box Int = IntBox Int

instance Node Int where
  data Details Int = IntDetails Int
  key = Just

instance Node Bool where
  type Key Bool = String
  key = show

mkDetails :: Int -> Details Int
mkDetails = IntDetails

unDetails :: Details Int -> Int
unDetails (IntDetails i) = i
