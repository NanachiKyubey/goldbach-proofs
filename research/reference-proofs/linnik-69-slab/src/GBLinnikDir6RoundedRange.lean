import GBLinnikDir6Rounded

namespace GBLinnikDir6

def body (w u : List Nat) : Nat → List Nat
  | 0 => u
  | n+1 => roundedStep w (body w u n)

def startState (B : Nat) (w1 w2 : List Nat) : List Nat :=
  roundedStep w2 (roundedStep w1 (List.replicate (2^(B+1)) scale))

def momentRange (B start count : Nat) (w1 w2 w3 : List Nat) : List Nat :=
  traceRows w1 w2 w3 count (body w3 (startState B w1 w2) start)

def rangeCheck (B start : Nat) (caps w1 w2 w3 : List Nat) : Bool :=
  ((momentRange B start caps.length w1 w2 w3).zipWith
    (fun raw cap => decide (raw ≤ cap*scale*2^(B+1))) caps).all id

end GBLinnikDir6
