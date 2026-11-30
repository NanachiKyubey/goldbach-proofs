import GBLinnikDir6PairMemory

namespace GBLinnikDir6

def pairedScan (w1 w2 w3 : List Nat) (count : Nat) (u : List Nat) : List Nat :=
  match count with
  | 0 => []
  | n+1 => pairedFinish w1 w2 u :: pairedScan w1 w2 w3 n (pairedAdvance w3 u)

def pairedCheck (B : Nat) (w1 w2 w3 : List Nat) (u caps : List Nat) : Bool :=
  ((pairedScan w1 w2 w3 caps.length u).zipWith
    (fun raw cap => decide (raw ≤ cap*scale*2^(B+1))) caps).all id

end GBLinnikDir6
