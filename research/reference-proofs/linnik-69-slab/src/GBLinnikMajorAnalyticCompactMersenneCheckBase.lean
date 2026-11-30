import GBLinnikMajorAnalyticCompactMersenneValues
import GBLinnikMajorAnalyticCompactPrimorialValue
import GBLinnikMajorAnalyticCompactPrefixMemo

open Finset Nat
namespace GBLinnikMajorAnalyticCompactGeometryPull


def lagCheck (i : LagItem) : Prop :=
  i.2.1.Nodup ∧ i.2.1.all (fun p => decide p.Prime)=true ∧
  i.2.1.prod = Nat.gcd (2^i.1-1) primeProduct2048 ∧
  replayCapMemo 255 i.1 i.2.1 ≤ (i.2.2.1:ℚ)/10^9 ∧ replayCapMemo 500 i.1 i.2.1 ≤ (i.2.2.2:ℚ)/10^9

instance (i : LagItem) : Decidable (lagCheck i) := by unfold lagCheck; infer_instance

set_option maxRecDepth 90000
set_option maxHeartbeats 0
end GBLinnikMajorAnalyticCompactGeometryPull
