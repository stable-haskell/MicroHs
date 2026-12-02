module RecordPatSyn(main) where

import RecordPatSynDef (Choice(Pair, first, second, Neither), pattern Packed, exposed, showHidden)
import qualified RecordPatSynDef as R

readSecond :: Choice a -> Int
readSecond Pair { second = n } = n
readSecond Neither = 0

nested = R.count (R.Wrapper (R.Flags True 7))

main :: IO ()
main = do
  let p = Pair { second = 9, first = True }
      w = R.Wrapper (R.Flags False 6)
      R.Nested { R.count = n, R.flag = b } = w
      Pair { second } = p
  print (first p, readSecond p, second, readSecond (Neither :: Choice Bool))
  print (R.flag w, b, n, nested)
  let pck = Packed True 11
  print (showHidden pck, exposed pck)
