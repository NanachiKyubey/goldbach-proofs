import Goldbach.PowerSavingDefs

/-! Box counts, vanishing Möbius coordinates and the normalized shell estimate. -/

namespace Goldbach.Boxes
open Finset
open scoped Classical
noncomputable section

theorem count_budget {X : ℕ} (p : PSExponents) (hX : 3 ≤ X)
    (hc : (boxes X).card ≤ 4*(1+Nat.log 2 (Y X))^8)
    (hlog : 65536 * L X^8 ≤ x X ^ ξ p) : 64 * ((boxes X).card : ℝ) ≤ x X ^ ξ p := by
  have hx : (3:ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hly : (0:ℝ) ≤ Real.log (2*x X) := Real.log_nonneg (by linarith)
  have hl2 := Real.log_two_gt_d9
  have hd := Real.natLog_le_logb (Y X) 2
  have hly' : ((Nat.log 2 (Y X) : ℕ) : ℝ) ≤ 2 * Real.log (2*x X) := by
    apply hd.trans
    rw [Real.logb, div_le_iff₀ (by norm_num; linarith)]
    simp only [Y, Nat.cast_mul, Nat.cast_ofNat, x]
    change Real.log (2*x X) ≤ 2*Real.log (2*x X)*Real.log 2
    nlinarith [mul_nonneg hly (show 0 ≤ Real.log 2 - 1/2 by linarith)]
  have hlv : 1 + ((Nat.log 2 (Y X) : ℕ) : ℝ) ≤ 2 * L X := by unfold L; linarith
  have hcr : ((boxes X).card : ℝ) ≤ 4*(1+((Nat.log 2 (Y X):ℕ):ℝ))^8 := by exact_mod_cast hc
  calc
    _ ≤ 64*(4*(2*L X)^8) := by gcongr; exact hcr.trans (by gcongr)
    _ = 65536 * L X^8 := by ring
    _ ≤ _ := hlog

theorem z_bound {X : ℕ} (p : PSExponents) (hx : 0 < x X)
    (hs : 2 ≤ x X ^ (b p - 1/4)) : (z X : ℝ) ≤ x X ^ b p := by
  have h2 : (2:ℝ)^(1/4:ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ))
      (by norm_num : (1/4:ℝ) ≤ 1)
  calc
    _ ≤ (2*x X)^(1/4:ℝ) := Nat.floor_le (Real.rpow_nonneg (by positivity) _)
    _ = (2:ℝ)^(1/4:ℝ)*x X^(1/4:ℝ) := Real.mul_rpow (by norm_num) hx.le
    _ ≤ x X ^ (b p - 1/4) * x X ^ (1/4:ℝ) :=
      mul_le_mul_of_nonneg_right (h2.trans hs) (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring

theorem val_zero_of_mobius {X : ℕ} (B : Box X) (i : Fin (B.j+B.j))
    (hi : i.val < B.j) (hz : z X < B.D i) (α : ℝ) : B.val α = 0 := by
  let a : Fin B.j := ⟨i.val, hi⟩
  have he : Fin.castAdd B.j a = i := Fin.ext rfl
  have hempty (q : ℕ) : B.tuples q = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht, hs⟩ := mem_filter.mp ht
    have hlo := (mem_Ico.mp (hs (Fin.castAdd B.j a))).1
    rw [Fin.append_left, he] at hlo
    exact hz.not_ge (hlo.trans ((mem_heathBrownFactorizations.mp ht).2.2 a))
  simp [Box.val, hempty]

theorem model_le_V (p : PSExponents) {X : ℕ} (hx : 1 ≤ x X) :
    x X ^ (1 - a p + p.s + ξ p) ≤ V X p := by
  apply Real.rpow_le_rpow_of_exponent_le hx
  have h := p.margin
  unfold rangeGap at h
  unfold dStar w a c ξ s
  linarith [p.s_pos]

theorem centered_eq (X : ℕ) (α : ℝ) : F X α = S X α - Sg X α := by
  simp only [F, S, Sg, expSum, f, sub_mul, sum_sub_distrib]

private lemma shell_fraction {X : ℕ} {A : Finset ℕ} (p : PSExponents) (hx : 0 < x X)
    (hA : x X ^ a p ≤ m A)
    (hspec : ((Spec X A p).card : ℝ) / P X ≤ 1 / (η X p ^ 2 * m A)) :
    ((ℋ X A p).card : ℝ) / P X ≤ x X ^ (2*ξ p - a p) := by
  have hη : 0 < η X p := Real.rpow_pos_of_pos hx _
  have ha := Real.rpow_pos_of_pos hx (a p)
  calc
    _ ≤ ((Spec X A p).card : ℝ) / P X := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast card_filter_le _ _
    _ ≤ _ := hspec
    _ ≤ 1 / (η X p ^ 2 * x X ^ a p) := by
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
    _ = _ := by
      unfold η
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, one_div, ← Real.rpow_neg hx.le]
      congr 1
      push_cast
      ring

private lemma finite_norm_bound (P : ℕ) (E : Finset ℕ) (Z : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ k ∈ E, ‖Z (gridPoint P k)‖ ≤ C) :
    gridNorm P E Z ≤ Real.sqrt ((E.card : ℝ)/P) * C := by
  unfold gridNorm gridMean
  calc
    _ ≤ Real.sqrt ((∑ _k ∈ E, C^2)/(P:ℝ)) := by
      apply Real.sqrt_le_sqrt
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (h i hi) _
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, mul_div_right_comm, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hC]

theorem residual_bound {X : ℕ} {A : Finset ℕ} (p : PSExponents) (hx : 0 < x X)
    (hA : x X ^ a p ≤ m A) (hspec : ((Spec X A p).card : ℝ) / P X ≤ 1 / (η X p ^ 2 * m A))
    (hs : 32 ≤ x X ^ (p.s - 2*ξ p)) (Z : ℝ → ℂ)
    (hz : ∀ k ∈ ℋ X A p, ‖Z (α_k X k)‖ ≤ 2*x X^ξ p*V X p) :
    gridNorm (P X) (ℋ X A p) Z ≤ Real.sqrt (x X) / 16 := by
  have hC : 0 ≤ 2*x X ^ ξ p * V X p := by unfold V; positivity
  calc
    _ ≤ _ := finite_norm_bound (P X) (ℋ X A p) Z _ hC hz
    _ ≤ Real.sqrt (x X ^ (2*ξ p-a p)) * (2*x X^ξ p*V X p) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (shell_fraction p hx hA hspec)) hC
    _ = 2 * x X ^ (1/2 - p.s + 2*ξ p) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
      unfold V
      calc
        _ = 2*((x X ^ ((2*ξ p-a p)*(1/2:ℝ)) * x X^ξ p) * x X^dStar p) := by ring
        _ = _ := by
          rw [← Real.rpow_add hx, ← Real.rpow_add hx]
          unfold dStar w
          congr 2
          ring
    _ ≤ _ := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 16), Real.sqrt_eq_rpow]
      calc
        _ = 32*x X ^ (1/2 - p.s + 2*ξ p) := by ring
        _ ≤ x X ^ (p.s-2*ξ p) * x X ^ (1/2 - p.s + 2*ξ p) :=
          mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hx.le _)
        _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring

end
end Goldbach.Boxes
