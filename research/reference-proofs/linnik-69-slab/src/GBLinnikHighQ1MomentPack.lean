import GBLinnikHighQ1ScalarBridge
namespace GBLinnikHighQ1
open GBLinnikHighQ1Actual GBLinnikGateFree
def MomentCaps : Prop :=
  ∀ (L : ℕ), 86≤L → L≤139 → ∀ k : Fin 2, (k.val=0 ∨ L≤110) →
    moment p q (highTilt k) (L-4) ≤ (highCap L k:ℝ)

end GBLinnikHighQ1
