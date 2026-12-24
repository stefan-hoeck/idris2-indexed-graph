module Main

import Data.Bits
import Data.Graph.Indexed as I
import Data.Graph.Indexed.Query.Util
import Data.Graph.Indexed.Query.Visited
import Profile

%default total

--------------------------------------------------------------------------------
--          Utilities
--------------------------------------------------------------------------------

gen : Nat -> (Nat -> a) -> List a
gen 0     f = [f 0]
gen (S k) f = f (S k) :: gen k f

genMay : Nat -> (Nat -> Maybe a) -> List a
genMay 0     f = toList (f 0)
genMay (S k) f = maybe (genMay k f) (:: genMay k f) (f k)

--------------------------------------------------------------------------------
--          Indexed Graph Generation
--------------------------------------------------------------------------------

0 ArrGr : (e,n : Type) -> Type
ArrGr = Data.Graph.Indexed.Types.Graph

record GraphData where
  constructor GD
  nodes : List Nat
  edges : List (Edge (length nodes) ())

tryEdge : (k,n : Nat) -> Maybe (Edge k ())
tryEdge k 0 = Nothing
tryEdge k (S n) = do
  f1 <- tryNatToFin {k} (S n)
  f2 <- tryNatToFin {k} (n)
  mkEdge f2 f1 ()

genEs : (n, k : Nat) -> List (Edge k ())
genEs n k = genMay n $ tryEdge k

graphData : Nat -> GraphData
graphData n =
  let ns := gen n id
      es := genEs n (length ns)
   in GD ns es

arrGraph : GraphData -> ArrGr () Nat
arrGraph (GD ns es) = G _ $ mkGraphL ns es

arrGraphN : Nat -> ArrGr () Nat
arrGraphN = arrGraph . graphData

labM : Nat -> ArrGr () Nat -> Maybe Nat
labM n (G k g) = case tryNatToFin {k} n of
  Just x => Just $ lab g x
  Nothing => Nothing

insM : Nat -> ArrGr () Nat -> ArrGr () Nat
insM n (G k g) = G _ $ insNodes g [n]

--------------------------------------------------------------------------------
--          Visited
--------------------------------------------------------------------------------

testMVisited : {k : _} -> List (Fin k) -> Bool
testMVisited xs = visiting k (go xs)
  where
    go : List (Fin k) -> MVis t k Bool
    go []        r t = True # t
    go (x :: xs) r t =
      let False # t := mvisited r x t | True # t => go xs r t
          _ # t     := mvisit r x t
       in go xs r t

testVisited : {k : _} -> List (Fin k) -> Bool
testVisited xs = go xs ini
  where
    go : List (Fin k) -> Visited k -> Bool
    go []        v = True
    go (x :: xs) v =
      if visited x v then go xs v else go xs (visit x v)

--------------------------------------------------------------------------------
--          Benchmarks
--------------------------------------------------------------------------------

bench : Benchmark Void
bench = Group "graph_ops"
  [ Group "Visited"
      [ Single "1"     (basic testVisited $ allFinsFast 1)
      , Single "32"    (basic testVisited $ allFinsFast 32)
      , Single "64"    (basic testVisited $ allFinsFast 64)
      , Single "128"   (basic testVisited $ allFinsFast 128)
      , Single "1024"  (basic testVisited $ allFinsFast 1024)
      , Single "65536" (basic testVisited $ allFinsFast 65536)
      ]
  , Group "MVisited"
      [ Single "1"     (basic testMVisited $ allFinsFast 1)
      , Single "32"    (basic testMVisited $ allFinsFast 32)
      , Single "64"    (basic testMVisited $ allFinsFast 64)
      , Single "128"   (basic testMVisited $ allFinsFast 128)
      , Single "1024"  (basic testMVisited $ allFinsFast 1024)
      , Single "65536" (basic testMVisited $ allFinsFast 65536)
      ]
  , Group "mkGraph array-based"
      [ Single "1"     (basic arrGraph $ graphData 1)
      , Single "10"    (basic arrGraph $ graphData 10)
      , Single "100"   (basic arrGraph $ graphData 100)
      , Single "1000"  (basic arrGraph $ graphData 1000)
      , Single "10000" (basic arrGraph $ graphData 10000)
      ]
  , Group "lab array-based"
      [ Single "1"     (basic (labM 0)    $ arrGraphN 1)
      , Single "10"    (basic (labM 5)    $ arrGraphN 10)
      , Single "100"   (basic (labM 50)   $ arrGraphN 100)
      , Single "1000"  (basic (labM 500)  $ arrGraphN 1000)
      , Single "10000" (basic (labM 5000) $ arrGraphN 10000)
      ]
  , Group "insert array-based"
      [ Single "1"     (basic (insM 1) $ arrGraphN 1)
      , Single "10"    (basic (insM 1) $ arrGraphN 10)
      , Single "100"   (basic (insM 1) $ arrGraphN 100)
      , Single "1000"  (basic (insM 1) $ arrGraphN 1000)
      , Single "10000" (basic (insM 1) $ arrGraphN 10000)
      ]
  ]

main : IO ()
main = runDefault (const True) Table show bench
