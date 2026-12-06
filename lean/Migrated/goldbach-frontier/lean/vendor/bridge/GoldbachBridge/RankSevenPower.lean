import GoldbachBridge.RankSevenRoughUpper

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

/-- The one-sided crossing sector extended to a fixed power of the actual
cofactor. In the final inequality xy/z is at most m to the power δ. -/
def InRankSevenPowerCrossing (δ : ℝ) (m : ℕ) : Prop :=
  ∃ a b c w x y z : ℕ, (∀ p ∈ [a,b,c,w,x,y,z], Nat.Prime p) ∧
    [a,b,c,w,x,y,z].Nodup ∧ a ≤ b ∧ b ≤ c ∧ c ≤ w ∧ w ≤ x ∧ x ≤ y ∧ y ≤ z ∧
    a*b*c*(w*x*y*z) = m ∧ (a*b*c*w)*y ≤ x*z ∧
    Real.log x + Real.log y - Real.log z ≤ δ * Real.log m

/-- The signed test of an individual row in the power crossing sector is at most
`32 * δ`, for any wheel and target. -/
theorem square_root_test_le_of_power_crossing {Y W m : ℕ} {δ : ℝ}
    (hm : 0 < Real.log (m : ℝ)) (hδ : 0 ≤ δ) (hx : InRankSevenPowerCrossing δ m) :
    squareRootCompositeTest Y W m ≤ 32*δ := by
  obtain ⟨a,b,c,w,x,y,z,hp,hd,hab,hbc,hcw,hwx,hxy,hyz,hprod,hsep,hgap⟩ := hx
  have h := rank_seven_arithmetic_crossing_bound hp hd hab hbc hcw hwx hxy hyz hsep
  dsimp only at h
  rw [hprod] at h
  have hg := max_le hgap (mul_nonneg hδ hm.le)
  have hraw : divisorFunctional m (fun t => rootWeight 2 (t/Real.log m)) ≤ 32*δ :=
    h.trans ((div_le_iff₀ hm).mpr (by
      linarith only [mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 32)]))
  unfold squareRootCompositeTest
  dsimp only
  split
  · exact hraw
  · positivity

/-- A bound linear in the fixed exponent. There is no logarithmic loss or
moving dyadic boundary in this comparison. -/
theorem rank_seven_power_upper {Y : ℕ} {δ : ℝ}
    (hL : 4*(10^8:ℝ) ≤ Real.log Y) (he : Even Y) (hδ : 0 ≤ δ) :
    rankSevenMassOn Y {m | InRankSevenPowerCrossing δ m} ≤
      (32*δ*doubleRoughConstant (10^8))*goldbachCentralScale Y := by
  apply rank_seven_rough_envelope hL he (by positivity : 0 ≤ 32*δ)
  intro m hm hcross _ _
  have hY := twelve_le_of_log_large (by norm_num : (32:ℝ) ≤ 10^8) hL
  have hLm : 0 < Real.log (m:ℝ) := by linarith only [central_log_le_twice hY hm,hL]
  have hrow := square_root_test_le_of_power_crossing (Y := Y) (W :=
    primorial ⌊Real.log Y/(Real.log (Real.log Y))^2⌋₊) hLm hδ hcross
  unfold rankSevenPositiveWeight
  split
  · exact max_le hrow (by positivity)
  · positivity

/-- A single strictly positive exponent separates a fixed fraction of positive
mass from the crossing sector on some even target in every large scale interval. -/
theorem rank_seven_mass_outside_fixed_power :
    let δ := adverseScaleFraction / (64 * doubleRoughConstant (10^8))
    0 < δ ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∃ Y : ℕ,
      X < Y ∧ Y ≤ 49152*X ∧ Even Y ∧ 0 < goldbachCentralScale Y ∧
      (adverseScaleFraction/2)*goldbachCentralScale Y ≤
        rankSevenMassOn Y {m | ¬ InRankSevenPowerCrossing δ m} := by
  intro δ
  obtain ⟨hc,T,hT⟩ := adverse_mass_at_goldbach_scale
  have hC : 0 < doubleRoughConstant (10^8) := by norm_num [doubleRoughConstant]
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨hδ,max T ⌈Real.exp (4*(10^8:ℝ))⌉₊,?_⟩
  intro X hX
  obtain ⟨Y,hl,hu,he,hH,hm⟩ := hT X ((le_max_left _ _).trans hX)
  have hLY : 4*(10^8:ℝ) ≤ Real.log Y := by
    have hye := (Nat.le_ceil (Real.exp (4*(10^8:ℝ)))).trans
      (Nat.cast_le.mpr (((le_max_right _ _).trans hX).trans hl.le))
    exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hye)).mpr hye
  have small := rank_seven_power_upper hLY he hδ.le
  rw [show 32*δ*doubleRoughConstant (10^8) = adverseScaleFraction/2 by
    dsimp [δ]; field_simp; ring] at small
  have part := rank_seven_mass_partition Y {m | InRankSevenPowerCrossing δ m}
  change rankSevenMassOn Y {m | InRankSevenPowerCrossing δ m} +
      rankSevenMassOn Y {m | ¬ InRankSevenPowerCrossing δ m} = _ at part
  exact ⟨Y,hl,hu,he,hH,by linarith only [small,hm,part]⟩

end GoldbachBridge.RoughReflection
