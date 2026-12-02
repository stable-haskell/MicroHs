module RecordPatSynDef
  ( Choice(Pair, first, second, Neither)
  , pattern Nested, flag, count
  , Wrapper(..), Flags(..)
  , pattern Packed, exposed, showHidden
  ) where

data Choice a = Both a Int | Neither

pattern Pair :: a -> Int -> Choice a
pattern Pair { first, second } = Both first second

data Flags = Flags { flagValue :: Bool, countValue :: Int }
data Wrapper = Wrapper { flags :: Flags }

viewFlags count = flags count

pattern Nested { flag, count } <-
  (viewFlags -> Flags { flagValue = flag, countValue = count })

data Hidden = forall a . Show a => Hidden a Int

pattern Packed :: () => Show a => a -> Int -> Hidden
pattern Packed { hiddenValue, exposed } = Hidden hiddenValue exposed

showHidden :: Hidden -> String
showHidden Packed { hiddenValue = x } = show x
