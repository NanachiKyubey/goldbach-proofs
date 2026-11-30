import GBLinnikDir6HighLink

open Set MeasureTheory Finset
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def casePilotU : ℕ := 424649923976570555170984653295060742392895772854
def casePilotA : ℕ := 334027223950

theorem casePilot_cmp : cmp casePilotU casePilotA
    ((49/20:ℚ)*(84:ℚ)*((certified86_0.layers[0]!).hs direction).c) certified86_0.eps[0]! := by
  decide +kernel

theorem casePilot_phase :
    GBLinnikShortDirection.coeffs (49/20) 82 =
      List.ofFn (fun i : Fin 86 => (49/20:ℚ)*GBLinnikShortDirection.wfQ 86 (i.val+1)) := by
  decide +kernel

theorem casePilot_probability (N : ℕ) (R : ℝ) (M : Set ℝ)
    (hL : slab N=86)
    (hM : moment p q (49/20) 82 ≤ (casePilotU:ℝ)) :
    (volume ((Ioc (-R) (1-R) \ M) ∩ directionBad N (certified86_0.layers[0]!) direction)).toReal ≤
      (certified86_0.eps[0]!:ℝ)*probabilityWeight direction := by
  exact high_probability _ R M (by decide) hL (by norm_num) (by decide +kernel)
    casePilot_phase hM casePilot_cmp

end GBLinnikDir6
#print axioms GBLinnikDir6.casePilot_probability
