import GBLinnikAngularMomentPureBounds
import GBLinnikAngularMomentQ31Moduli500
import GBLinnikAngularMomentQ31Moduli255
open Finset
namespace GBLinnikAngularMomentHistogram
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem boundZero500 : ∑ q ∈ q31Set500, (1:ℚ)/(q.totient:ℚ) ≤ 1408648070299/10^12 := by
  decide +kernel
theorem q31_zero500 (A : ℕ) : anchorMomentR q31Set500 A 0 ≤ ((1408648070299/10^12:ℚ):ℝ) :=
  pureAnchor0_le _ A (fun q hq => (q31_pos_le500 q hq).1) _ boundZero500
private theorem boundZero255 : ∑ q ∈ q31Set255, (1:ℚ)/(q.totient:ℚ) ≤ 1075442516208/10^12 := by
  decide +kernel
theorem q31_zero255 (A : ℕ) : anchorMomentR q31Set255 A 0 ≤ ((1075442516208/10^12:ℚ):ℝ) :=
  pureAnchor0_le _ A (fun q hq => (q31_pos_le255 q hq).1) _ boundZero255
end GBLinnikAngularMomentHistogram
