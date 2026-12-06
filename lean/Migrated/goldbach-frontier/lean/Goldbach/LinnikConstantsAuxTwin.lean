import Goldbach.LinnikConstantsAuxCompute
import Goldbach.LinnikConstantsAuxEstimates
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! The twin-prime Euler product and its finite lower and upper bounds. -/

namespace Goldbach.Linnik

open Finset Filter
open scoped Classical Topology
noncomputable section

lemma prod_odds_eq (B : ℕ) (f : ℕ → ℝ) (hf : ∀ p, ¬Odd p → f p = 1) :
    (∏ i ∈ range B, f (2 * i + 1)) = ∏ p ∈ range (2 * B + 1), f p := by
  have hsub : (range B).image (fun i => 2 * i + 1) ⊆ range (2 * B + 1) := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact mem_range.mpr (by have := mem_range.mp hi; omega)
  rw [← prod_subset hsub]
  · rw [prod_image]
    intro i _ j _ h
    change 2 * i + 1 = 2 * j + 1 at h
    omega
  · intro p hp hnot
    apply hf
    intro ho
    obtain ⟨i, rfl⟩ := ho.exists_bit1
    exact hnot (mem_image.mpr ⟨i, mem_range.mpr (by have := mem_range.mp hp; omega), rfl⟩)

lemma foldOdds_correct {α : Type} (step : α → ℕ → α) (f : ℕ → ℝ) (R : α → ℝ → Prop)
    (hstep : ∀ a p z, R a z → R (step a p) (z * f p))
    (d i : ℕ) (a : α) (z : ℝ) (h : R a z) :
    R (foldOdds step d i a) (z * ∏ j ∈ Ico i (i + 2 ^ d), f (2 * j + 1)) := by
  induction d generalizing i a z with
  | zero => simpa [foldOdds] using hstep a (2 * i + 1) z h
  | succ d ih =>
    rw [foldOdds, pow_succ]
    have he : i + 2 ^ d * 2 = i + 2 ^ d + 2 ^ d := by omega
    rw [he, ← prod_Ico_consecutive _ (Nat.le_add_right i _) (Nat.le_add_right (i + 2 ^ d) _),
      ← mul_assoc]
    exact ih _ _ _ (ih _ _ _ h)

private lemma twinFactor_nonneg (p : ℕ) : 0 ≤ twinFactor p := by
  unfold twinFactor
  split_ifs with h
  · have hp : (2 : ℝ) < p := by exact_mod_cast h.2
    apply sub_nonneg.mpr
    apply div_le_one (pow_pos (by linarith) _) |>.mpr
    nlinarith
  · norm_num

private lemma twinFactor_le_one (p : ℕ) : twinFactor p ≤ 1 := by
  unfold twinFactor
  split_ifs
  · exact sub_le_self _ (by positivity)
  · rfl

private lemma twinStep_bounds (u p : ℕ) :
    (twinStep false u p : ℝ) ≤ (u : ℝ) * twinFactor p ∧
      (u : ℝ) * twinFactor p ≤ (twinStep true u p : ℝ) := by
  by_cases hp : p.Prime ∧ 2 < p
  · have htest : 2 < p ∧ primeTest p = true := ⟨hp.2, (primeTest_eq p).mpr hp.1⟩
    simp only [twinStep, twinFactor, if_pos htest, if_pos hp,
      Bool.false_eq_true, if_false, if_true]
    set b := (p - 1) ^ 2 with hbdef
    have hb : 0 < b := by rw [hbdef]; exact pow_pos (by omega) _
    have hp' : 1 ≤ p := by omega
    have hbcast : (b : ℝ) = ((p : ℝ) - 1) ^ 2 := by
      rw [hbdef, Nat.cast_pow, Nat.cast_sub hp']; norm_num
    have hreal : ((u * (b - 1) : ℕ) : ℝ) / (b : ℝ) =
        (u : ℝ) * (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
      push_cast [Nat.cast_sub (Nat.succ_le_of_lt hb), ← hbcast]
      field_simp [Nat.cast_ne_zero.mpr hb.ne']
    rw [← hreal]
    exact ⟨(le_div_iff₀ (Nat.cast_pos.mpr hb)).mpr (by exact_mod_cast Nat.div_mul_le_self _ _),
      (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr (by exact_mod_cast le_roundUp_mul _ _ hb)⟩
  · have htest : ¬(2 < p ∧ primeTest p = true) :=
      fun h => hp ⟨(primeTest_eq p).mp h.2, h.1⟩
    simp [twinStep, twinFactor, htest, hp]

private lemma twin_prefix :
    (660169406 : ℝ) / productGrid ≤ ∏ p ∈ range 8193, twinFactor p ∧
    (∏ p ∈ range 8193, twinFactor p) ≤ (660170430 : ℝ) / productGrid := by
  have hodd : ∀ p, ¬Odd p → twinFactor p = 1 := by
    intro p h
    exact if_neg fun hp => h (hp.1.odd_iff.mpr hp.2)
  have he := prod_odds_eq 4096 twinFactor hodd
  have hstepLo (a p : ℕ) (z : ℝ) (h : (a : ℝ) ≤ z) :
      (twinStep false a p : ℝ) ≤ z * twinFactor p :=
    (twinStep_bounds a p).1.trans (mul_le_mul_of_nonneg_right h (twinFactor_nonneg p))
  have hstepHi (a p : ℕ) (z : ℝ) (h : z ≤ (a : ℝ)) :
      z * twinFactor p ≤ (twinStep true a p : ℝ) :=
    (mul_le_mul_of_nonneg_right h (twinFactor_nonneg p)).trans (twinStep_bounds a p).2
  have hlo := foldOdds_correct (twinStep false) twinFactor (fun (a : ℕ) z => (a : ℝ) ≤ z)
    hstepLo 12 0 productGrid productGrid le_rfl
  have hhi := foldOdds_correct (twinStep true) twinFactor (fun (a : ℕ) z => z ≤ (a : ℝ))
    hstepHi 12 0 productGrid productGrid le_rfl
  change (twinGridValue false : ℝ) ≤ (productGrid : ℝ) *
    (∏ j ∈ Ico 0 4096, twinFactor (2 * j + 1)) at hlo
  change (productGrid : ℝ) * (∏ j ∈ Ico 0 4096, twinFactor (2 * j + 1)) ≤
    (twinGridValue true : ℝ) at hhi
  rw [Nat.Ico_zero_eq_range, he, twinGridValues.1] at hlo
  rw [Nat.Ico_zero_eq_range, he, twinGridValues.2] at hhi
  exact ⟨(div_le_iff₀ (by norm_num [productGrid])).mpr (by simpa [mul_comm] using hlo),
    (le_div_iff₀ (by norm_num [productGrid])).mpr (by simpa [mul_comm] using hhi)⟩

private def twinLoss (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0

private lemma twinFactor_eq (p : ℕ) : twinFactor p = 1 - twinLoss p := by
  unfold twinFactor twinLoss
  split_ifs <;> simp

private lemma twinLoss_nonneg (p : ℕ) : 0 ≤ twinLoss p := by
  unfold twinLoss
  split_ifs <;> positivity

private lemma twinLoss_summable : Summable twinLoss := by
  have h : Summable (fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ (2 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  refine Summable.of_nonneg_of_le twinLoss_nonneg (fun p => ?_) (h.mul_left 4)
  unfold twinLoss
  split_ifs with h
  · have hp : (2 : ℝ) < p := by exact_mod_cast h.2
    have h₁ : 0 < ((p : ℝ) - 1) ^ 2 := pow_pos (by linarith) _
    have h₂ : 0 < (p : ℝ) ^ 2 := pow_pos (by linarith) _
    rw [show 4 * (1 / (p : ℝ)^2) = 4 / (p : ℝ)^2 by ring, div_le_div_iff₀ h₁ h₂]
    nlinarith
  · positivity

private lemma twin_tail_sum {s : Finset ℕ} (hs : ∀ p ∈ s, 8193 ≤ p) :
    (∑ p ∈ s, twinLoss p) ≤ 1 / 16380 := by
  unfold twinLoss
  rw [← sum_filter]
  let g : ℕ → ℝ := fun j => 1 / (4 * ((j : ℝ) - 1))
  have h := sum_over_odd_le (a := 4096) (g := g)
    (s := s.filter (fun p => p.Prime ∧ 2 < p))
    (f := fun p => 1 / ((p : ℝ) - 1)^2)
    (fun p hp => ⟨(mem_filter.mp hp).2.1.odd_iff.mpr (mem_filter.mp hp).2.2,
      hs p (mem_filter.mp hp).1⟩) ?_ ?_ ?_
  · convert h using 1 <;> norm_num [g]
  · intro j hj
    have hj' : (4096 : ℝ) ≤ j := by exact_mod_cast hj
    have h0 : 0 < (j : ℝ) := by linarith
    have h1 : 0 < (j : ℝ) - 1 := by linarith
    have h2 : 0 < 2 * (j : ℝ) := by positivity
    dsimp [g]
    push_cast
    rw [show (j : ℝ) + 1 - 1 = j by ring, show 2 * (j : ℝ) + 1 - 1 = 2 * j by ring]
    field_simp [h0.ne', h1.ne', h2.ne']
    nlinarith
  · intro j hj
    have hj' : (4096 : ℝ) ≤ j := by exact_mod_cast hj
    exact div_nonneg zero_le_one (by linarith)
  · intro j hj
    have hj' : (4096 : ℝ) ≤ j := by exact_mod_cast hj
    dsimp [g]
    push_cast
    exact one_div_le_one_div_of_le (by linarith) (by linarith)

private lemma twin_tail_lower {s : Finset ℕ} (hs : ∀ p ∈ s, 8193 ≤ p) :
    (1 : ℝ) - 1 / 16380 ≤ ∏ p ∈ s, twinFactor p := by
  simp_rw [twinFactor_eq]
  rw [prod_one_sub_ordered]
  apply sub_le_sub_left
  calc
    _ ≤ ∑ p ∈ s, twinLoss p := by
      apply sum_le_sum fun p hp => ?_
      apply mul_le_of_le_one_right (twinLoss_nonneg p)
      simp_rw [← twinFactor_eq]
      exact prod_le_one (fun j _ => twinFactor_nonneg j) (fun j _ => twinFactor_le_one j)
    _ ≤ _ := twin_tail_sum hs

theorem twin_bounds : lk_twin := by
  have hmul : Multipliable twinFactor := by
    rw [show twinFactor = fun p => 1 + -twinLoss p from
      funext fun p => by rw [twinFactor_eq, sub_eq_add_neg]]
    exact
      Real.multipliable_one_add_of_summable twinLoss_summable.neg
  have hlim : Tendsto (fun n => ∏ p ∈ range n, twinFactor p) atTop (𝓝 C₂) :=
    hmul.tendsto_prod_tprod_nat
  have hsplit (n : ℕ) (hn : 8193 ≤ n) :
      (∏ p ∈ range n, twinFactor p) =
        (∏ p ∈ range 8193, twinFactor p) * ∏ p ∈ Ico 8193 n, twinFactor p :=
    (prod_range_mul_prod_Ico _ hn).symm
  have hlo : (660169406 : ℝ) / productGrid * (1 - 1 / 16380) ≤ C₂ := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 8193] with n hn
    rw [hsplit n hn]
    apply mul_le_mul twin_prefix.1 (twin_tail_lower (fun p hp => (mem_Ico.mp hp).1))
    · norm_num
    · exact prod_nonneg fun p _ => twinFactor_nonneg p
  have hhi : C₂ ≤ (660170430 : ℝ) / productGrid := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 8193] with n hn
    rw [hsplit n hn]
    refine (mul_le_of_le_one_right (prod_nonneg fun p _ => twinFactor_nonneg p) ?_).trans twin_prefix.2
    exact prod_le_one (fun p _ => twinFactor_nonneg p) (fun p _ => twinFactor_le_one p)
  exact ⟨hmul, (by norm_num [productGrid] : (6601 : ℝ) / 10000 < _).trans_le hlo,
    hhi.trans_lt (by norm_num [productGrid]), log_two_upper⟩

end
end Goldbach.Linnik
