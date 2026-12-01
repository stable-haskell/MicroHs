module DataKinds(main) where

data Proxy a = Proxy

f :: Proxy 'True -> String
f _ = "true"

g :: Proxy 'False -> String
g _ = "false"

h :: Proxy ('Just Int) -> String
h _ = "just"

n :: Proxy 'Nothing -> String
n _ = "nothing"

main :: IO ()
main = do
  print (f Proxy)
  print (g Proxy)
  print (h Proxy)
  print (n Proxy)
