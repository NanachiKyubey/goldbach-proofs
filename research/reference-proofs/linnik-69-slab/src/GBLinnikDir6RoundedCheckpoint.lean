import GBLinnikDir6RoundedRange

namespace GBLinnikDir6

def vecCheck (u v : List Nat) : Bool :=
  decide (u.length=v.length) && (u.zipWith (fun a b => decide (a≤b)) v).all id

def stepCheck (w : List Nat) (u v : List Nat) (steps : Nat) : Bool :=
  vecCheck (body w u steps) v

def windowCheck (B : Nat) (w1 w2 w3 : List Nat) (u caps : List Nat) : Bool :=
  ((traceRows w1 w2 w3 caps.length u).zipWith
    (fun raw cap => decide (raw ≤ cap*scale*2^(B+1))) caps).all id

def decodeBlock (r : Nat×List Nat) : List Nat :=
  r.2.map (fun n => n <<< r.1)

def decode (v : List (Nat×List Nat)) : List Nat :=
  v.flatMap decodeBlock

end GBLinnikDir6
