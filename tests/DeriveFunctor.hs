module DeriveFunctor(main) where

-- This is a keyed functor with the same parameter shape as containers' Map.
data Assoc k a = Assoc k a deriving Show
instance Functor (Assoc k) where
  fmap f (Assoc k a) = Assoc k (f a)

type Nested k a = Assoc k [Maybe a]
data Wrapped k a = Wrapped (Nested k a) deriving (Functor, Show)

type Erased a = Int
newtype Phantom a = Phantom (Erased a) deriving (Functor, Show)

data Higher a = Higher (forall r. r -> Maybe a)
  deriving Functor

runHigher :: Higher a -> Maybe a
runHigher (Higher f) = f ()

main :: IO ()
main = do
  print (fmap (+ 1) (Wrapped (Assoc 'y' [Nothing, Just (1 :: Int)])))
  print (fmap not (Phantom 42))
  print (runHigher (fmap (+ 1) (Higher (\_ -> Just (1 :: Int)))))
