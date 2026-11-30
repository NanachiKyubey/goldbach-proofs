import GBLinnikMajorAnalyticCompactCertifiedEndpoints

namespace GBLinnikMajorAnalyticCompactEndpointCaps

/-- Additional rational side conditions for placing the actual arcs and
choosing the lower β-tail radius. Computation remains in the Lean kernel. -/
def geometryCheck (i : Item) : Prop :=
  let r := i.2.1
  let c := i.2.2.1
  16*r.delta*(r.Q:ℚ)^2 < (r.lo:ℚ) ∧
  (96 ≤ i.1 → c.deltaLo^12≤(150:ℚ)^12*r.lo) ∧
  (i.1<96 → c.deltaLo=r.delta)

private instance (i : Item) : Decidable (geometryCheck i) := by unfold geometryCheck; infer_instance

set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem geomBlock0 :
  ((certifiedItems.drop 0).take 8).all (fun i => decide (geometryCheck i)) = true := by decide +kernel

theorem geomBlock1 :
  ((certifiedItems.drop 8).take 8).all (fun i => decide (geometryCheck i)) = true := by decide +kernel

theorem geomBlock2 :
  ((certifiedItems.drop 16).take 8).all (fun i => decide (geometryCheck i)) = true := by decide +kernel

theorem geomBlock3 :
  ((certifiedItems.drop 24).take 8).all (fun i => decide (geometryCheck i)) = true := by decide +kernel

theorem geomBlock4 :
  ((certifiedItems.drop 32).take 8).all (fun i => decide (geometryCheck i)) = true := by decide +kernel

theorem geomBlock5 :
  ((certifiedItems.drop 40).take 8).all (fun i => decide (geometryCheck i)) = true := by decide +kernel

theorem geomBlock6 :
  ((certifiedItems.drop 48).take 8).all (fun i => decide (geometryCheck i)) = true := by decide +kernel

theorem geomBlock7 :
  ((certifiedItems.drop 56).take 8).all (fun i => decide (geometryCheck i)) = true := by decide +kernel

theorem geomBlock8 :
  ((certifiedItems.drop 64).take 8).all (fun i => decide (geometryCheck i)) = true := by decide +kernel

theorem geomBlock9 :
  ((certifiedItems.drop 72).take 8).all (fun i => decide (geometryCheck i)) = true := by decide +kernel

theorem geomBlock10 :
  ((certifiedItems.drop 80).take 8).all (fun i => decide (geometryCheck i)) = true := by decide +kernel

theorem geomBlock11 :
  ((certifiedItems.drop 88).take 8).all (fun i => decide (geometryCheck i)) = true := by decide +kernel

theorem geomBlock12 :
  ((certifiedItems.drop 96).take 8).all (fun i => decide (geometryCheck i)) = true := by decide +kernel

theorem geometry_caps (i : Item) (hi : i ∈ certifiedItems) : geometryCheck i := by
  have he : certifiedItems.all (fun i => decide (geometryCheck i))=true := by
    have hs : certifiedItems = ((certifiedItems.drop 0).take 8) ++ ((certifiedItems.drop 8).take 8) ++ ((certifiedItems.drop 16).take 8) ++ ((certifiedItems.drop 24).take 8) ++ ((certifiedItems.drop 32).take 8) ++ ((certifiedItems.drop 40).take 8) ++ ((certifiedItems.drop 48).take 8) ++ ((certifiedItems.drop 56).take 8) ++ ((certifiedItems.drop 64).take 8) ++ ((certifiedItems.drop 72).take 8) ++ ((certifiedItems.drop 80).take 8) ++ ((certifiedItems.drop 88).take 8) ++ ((certifiedItems.drop 96).take 8) := by rfl
    nth_rw 1 [hs]
    simp only [List.all_append, geomBlock0, geomBlock1, geomBlock2, geomBlock3, geomBlock4, geomBlock5, geomBlock6, geomBlock7, geomBlock8, geomBlock9, geomBlock10, geomBlock11, geomBlock12, Bool.and_true]
  exact of_decide_eq_true (List.all_eq_true.mp he i hi)
end GBLinnikMajorAnalyticCompactEndpointCaps
#print axioms GBLinnikMajorAnalyticCompactEndpointCaps.geometry_caps
