import GBLinnikWeilLastRowShort
import GBLinnikWeilLastBound
import GBLinnikWeilLastWidth
namespace GBLinnikWeilLastComplete
open GBLinnikWeilCentralGrid GBLinnikSmallPhysicalParameters
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticHadamardInputs

theorem last_denominator_cell {N : ℕ}
    (hN : (2^13-2)*2^61+4*10^18<N) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hp : χ.IsPrimitive)
    (hGRH : rightNonvanishing) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hY : 1 < Yof N) (hQY : (q:ℝ)≤u*2.3*Real.sqrt (Yof N)) :
    Summable (fun z : zeros χ => (analyticOrderNatAt χ.LFunction z.val : ℝ)*G (5/4) z.val.im) ∧
    (Real.sqrt (u*2.3)*Real.sqrt (2*Real.pi)/(2*Real.log (Yof N))) *
      (∑' z : zeros χ, (analyticOrderNatAt χ.LFunction z.val : ℝ)*G (5/4) z.val.im)
      < (0.758:ℝ) := by
  apply GBLinnikWeilLastBound.actual_bound hN χ hχ hp hGRH hu hu' hY hQY
  intro t
  simpa only [GBLinnikWeilLastTrial.U, Rat.cast_div,Rat.cast_ofNat,
    show (517/500:ℝ) = 1.034 by norm_num,
    show (14/100:ℝ) = 0.14 by norm_num] using GBLinnikWeilLastRowNat.majorant t

#print axioms last_denominator_cell
end GBLinnikWeilLastComplete
