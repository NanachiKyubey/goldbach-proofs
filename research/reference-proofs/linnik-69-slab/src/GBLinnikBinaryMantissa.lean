import Init

namespace GBLinnikBinaryMantissa

def expandShifts (runs : List (Nat×Nat)) : List Nat :=
  runs.flatMap (fun r => List.replicate r.2 r.1)

def unpack (ms : List Nat) (runs : List (Nat×Nat)) : List Nat :=
  List.zipWith (fun m s => m*(2^s)) ms (expandShifts runs)

def symmetric (ms : List Nat) (runs : List (Nat×Nat)) : List Nat :=
  let a := unpack ms runs
  a ++ a.reverse

end GBLinnikBinaryMantissa
