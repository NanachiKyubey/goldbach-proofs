import GoldbachBridge.OddMultiplierMoment
import Mathlib.Algebra.Order.Chebyshev

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

/-- A positive mean on any collection of targets, with a pointwise upper bound
relative to each target's multiplier, gives a positive proportion above a fixed
fraction of that multiplier. -/
theorem target_density_from_mean {X M : ℕ} {A B η : ℝ} (S : Finset ℕ) (F : ℕ → ℝ)
    (hX : 0 < X) (hA : 0 < A) (hB : 0 < B) (hη : 0 < η)
    (hS : S ⊆ Icc 1 M) (hM : (M : ℝ) ≤ A*X)
    (hbound : ∀ Y ∈ S, F Y ≤ B*oddPrimeMultiplier Y)
    (hmean : η*X ≤ ∑ Y ∈ S, F Y)
    (hsecond : (∑ Y ∈ Icc 1 M, (oddPrimeMultiplier Y)^2) ≤ 8*(M : ℝ) :=
      oddPrimeMultiplier_sq_sum_le M) :
    η^2*X/(32*A*B^2) ≤
      ((S.filter fun Y => η/(4*A)*oddPrimeMultiplier Y ≤ F Y ∧ 0 < F Y).card : ℝ) := by
  let θ := η/(4*A)
  let G := S.filter fun Y => θ*oddPrimeMultiplier Y ≤ F Y ∧ 0 < F Y
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hp (Y : ℕ) : 0 < oddPrimeMultiplier Y := zero_lt_one.trans_le (one_le_oddPrimeMultiplier Y)
  have hG : G ⊆ S := filter_subset _ _
  have bad (Y : ℕ) (hY : Y ∈ S \ G) : F Y ≤ θ*oddPrimeMultiplier Y := by
    by_contra! hh
    obtain ⟨hYS,hYG⟩ := mem_sdiff.mp hY
    exact hYG (mem_filter.mpr ⟨hYS,hh.le,(mul_pos hθ (hp Y)).trans hh⟩)
  have badMultiplier : ∑ Y ∈ S \ G, oddPrimeMultiplier Y ≤ 2*(M : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans hS)
      (fun Y _ _ => (hp Y).le)).trans (oddPrimeMultiplier_sum_le M)
  have badMass : (∑ Y ∈ S \ G, F Y) ≤ η*X/2 := calc
    _ ≤ ∑ Y ∈ S \ G, θ*oddPrimeMultiplier Y := sum_le_sum bad
    _ = θ*(∑ Y ∈ S \ G, oddPrimeMultiplier Y) := (mul_sum ..).symm
    _ ≤ θ*(2*(M : ℝ)) := mul_le_mul_of_nonneg_left badMultiplier hθ.le
    _ ≤ θ*(2*(A*X)) := mul_le_mul_of_nonneg_left (by linarith only [hM]) hθ.le
    _ = _ := by dsimp [θ]; field_simp [hA.ne']; ring
  have goodMass : η*X/2 ≤ B*(∑ Y ∈ G, oddPrimeMultiplier Y) := by
    have hsplit := sum_sdiff (f := F) hG
    have hupper : (∑ Y ∈ G, F Y) ≤ B*(∑ Y ∈ G, oddPrimeMultiplier Y) := by
      rw [mul_sum]
      exact sum_le_sum fun Y hY => hbound Y (hG hY)
    linarith only [hsplit, hmean, badMass, hupper]
  have goodSecond : (∑ Y ∈ G, (oddPrimeMultiplier Y)^2) ≤ 8*(A*X) :=
    (sum_le_sum_of_subset_of_nonneg (hG.trans hS) (fun Y _ _ => sq_nonneg _)).trans
      (hsecond.trans (by linarith only [hM]))
  have goodSquare : (∑ Y ∈ G, oddPrimeMultiplier Y)^2 ≤ (G.card : ℝ)*(8*(A*X)) :=
    sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left goodSecond (Nat.cast_nonneg _))
  have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ η*(X : ℝ)/2) goodMass 2
  rw [mul_pow] at hsquare
  have h := hsquare.trans (mul_le_mul_of_nonneg_left goodSquare (sq_nonneg B))
  change η^2*(X : ℝ)/(32*A*B^2) ≤ (G.card : ℝ)
  apply (div_le_iff₀ (by positivity : 0 < 32*A*B^2)).mpr
  apply (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hX : (0 : ℝ) < X)).mp
  nlinarith only [h]

/-- Interval form using the proved multiplier second moment. A weight supported on
even targets counts only those targets in the conclusion. -/
theorem target_interval_density_from_mean {X M : ℕ} {A B η : ℝ} (F : ℕ → ℝ)
    (hX : 0 < X) (hA : 0 < A) (hB : 0 < B) (hη : 0 < η) (hM : (M : ℝ) ≤ A*X)
    (hbound : ∀ Y ∈ Ioc X M, F Y ≤ B*oddPrimeMultiplier Y)
    (hmean : η*X ≤ ∑ Y ∈ Ioc X M, F Y) :
    η^2*X/(32*A*B^2) ≤
      (((Ioc X M).filter fun Y => η/(4*A)*oddPrimeMultiplier Y ≤ F Y ∧ 0 < F Y).card : ℝ) := by
  apply target_density_from_mean _ F hX hA hB hη _ hM hbound hmean
  intro Y hY
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hY
  exact mem_Icc.mpr ⟨by omega,hhi⟩

end GoldbachBridge.RoughReflection
