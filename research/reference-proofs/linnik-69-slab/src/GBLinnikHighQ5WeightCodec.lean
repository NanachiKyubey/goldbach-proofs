namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def restore (s r : List Int) : List Nat :=
  (s.foldr (fun z t => t.scanl (·+·) z) r).map Int.toNat
def decodeWeights (p : List (List Int × List Int)) : List Nat :=
  p.flatMap (fun x => restore x.1 x.2)

end GBLinnikHighQ5
