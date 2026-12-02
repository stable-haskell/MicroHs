module AppDoDisabled(main) where

newtype M a = M a

instance Functor M where
  fmap f m = do { x <- m; return (f x) }

instance Applicative M where
  pure = M
  M f <*> M x = M (f x)

instance Monad M where
  M x >>= k = k x

main :: IO ()
main = case fmap (+ 1) (M (41 :: Int)) of
  M x -> print x
