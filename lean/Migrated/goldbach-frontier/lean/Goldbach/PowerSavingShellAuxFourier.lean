import Goldbach.PowerSavingDefs
import Goldbach.Fourier

/-! Exact Fourier identities and the spectral test on the finite grid. -/

namespace Goldbach.PowerSavingShell

open Finset
open scoped Classical

lemma twice_Y_lt_P (X : ℕ) : 2 * Y X < P X := by
  have h := Nat.le_self_pow (by decide : 2 ≠ 0) X
  unfold Y P
  omega

private lemma P_pos (X : ℕ) : 0 < (P X : ℝ) :=
  Nat.cast_pos.mpr ((Nat.zero_le (2 * Y X)).trans_lt (twice_Y_lt_P X))

lemma full_grid_mean (X : ℕ) :
    gridMean (P X) (grid (P X)) (F X) = ∑ n ∈ Icc 1 (Y X), ‖f X n‖ ^ 2 := by
  have hY : Y X < P X := by have := twice_Y_lt_P X; omega
  unfold gridMean grid gridPoint F
  rw [Fourier.parseval_expSum _ _ _ hY, mul_div_cancel_left₀ _ (P_pos X).ne']

lemma gridMean_filter_add (M : ℕ) (E : Finset ℕ) (Z : ℝ → ℂ) (pred : ℕ → Prop)
    [DecidablePred pred] :
    gridMean M (E.filter pred) Z + gridMean M (E.filter (fun k => ¬pred k)) Z =
      gridMean M E Z := by
  unfold gridMean
  rw [← add_div, sum_filter_add_sum_filter_not]

private lemma target_lt_grid {X n : ℕ} {A : Finset ℕ} (hA : A ⊆ sumFailures X) (hn : n ∈ A) :
    n < P X := by
  have h := (Exc.mem_sumFailures.mp (hA hn)).1.2
  have hP := twice_Y_lt_P X
  unfold Y at hP
  omega

private lemma target_fourier_eq (X : ℕ) (A : Finset ℕ) (k : ℕ) :
    gridFourier (Aℤ A) (P X) k = ∑ n ∈ A, e ((n : ℝ) * α_k X k) := by
  simp only [gridFourier, Aℤ, sum_map, Function.Embedding.coeFn_mk,
    α_k, gridPoint, mul_div_assoc]
  refine sum_congr rfl fun n _ => ?_
  change e (((n : ℤ) : ℝ) * _) = _
  rw [Int.cast_natCast]

private lemma target_fourier_le (X : ℕ) (A : Finset ℕ) (k : ℕ) :
    ‖gridFourier (Aℤ A) (P X) k‖ ≤ m A := by
  rw [target_fourier_eq]
  exact (norm_sum_le _ _).trans_eq (by simp [Exc.norm_e, m, nsmul_eq_mul])

private lemma target_parseval {X : ℕ} {A : Finset ℕ} (hA : A ⊆ sumFailures X) :
    ∑ k ∈ grid (P X), ‖gridFourier (Aℤ A) (P X) k‖ ^ 2 = (P X : ℝ) * m A := by
  have hPv := Fourier.parseval_gen (P X) (Nat.cast_pos.mp (P_pos X)) A
    (fun _ => 1) (fun n => (n : ℤ)) (by
      intro n hn t ht hdvd
      have hn' := target_lt_grid hA hn
      have ht' := target_lt_grid hA ht
      have hzero : (n : ℤ) - (t : ℤ) = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd hdvd
        rw [abs_lt]
        constructor <;> omega
      omega)
  simpa only [target_fourier_eq, α_k, gridPoint, grid, m, one_mul, Int.cast_natCast,
    mul_div_assoc, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one] using hPv

lemma spec_card_le {X : ℕ} {A : Finset ℕ} {p : PSExponents}
    (hA : A ⊆ sumFailures X) (hx : 0 < x X) (hm : 0 < m A) :
    ((Spec X A p).card : ℝ) / P X ≤ 1 / (η X p ^ 2 * m A) := by
  have hη : 0 < η X p := Real.rpow_pos_of_pos hx _
  have hs : ((Spec X A p).card : ℝ) * (η X p * m A) ^ 2 ≤ (P X : ℝ) * m A := calc
    _ = ∑ k ∈ Spec X A p, (η X p * m A) ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Spec X A p, ‖gridFourier (Aℤ A) (P X) k‖ ^ 2 :=
      sum_le_sum fun k hk =>
        pow_le_pow_left₀ (by positivity) (mem_filter.mp hk).2 2
    _ ≤ ∑ k ∈ grid (P X), ‖gridFourier (Aℤ A) (P X) k‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := target_parseval hA
  rw [div_le_div_iff₀ (P_pos X) (by positivity : 0 < η X p ^ 2 * m A), one_mul]
  apply (mul_le_mul_iff_right₀ hm).mp
  calc
    _ = ((Spec X A p).card : ℝ) * (η X p * m A) ^ 2 := by ring
    _ ≤ (P X : ℝ) * m A := hs
    _ = _ := mul_comm _ _

/-- The test of the centered square against the target Fourier transform uses the
common negative sign of its coefficients on the targets. -/
lemma spec_test_mass {X : ℕ} {A : Finset ℕ} {p : PSExponents}
    (hA : A ⊆ sumFailures X) (hx : 0 < x X) (hm : 0 < m A)
    (hgap : ∀ n ∈ A, (addCount (f X) (f X) (Y X) n).re ≤ -x X / 2) :
    x X / 2 ≤ gridMean (P X) (Spec X A p) (F X) +
      η X p * gridMean (P X) (grid (P X)) (F X) := by
  let energy (k : ℕ) := ‖F X (α_k X k)‖ ^ 2
  let test (k : ℕ) := energy k * ‖gridFourier (Aℤ A) (P X) k‖
  let Z (k : ℕ) := F X (α_k X k) ^ 2 * (starRingEnd ℂ) (gridFourier (Aℤ A) (P X) k)
  have hZ : ∑ k ∈ grid (P X), Z k = (P X : ℂ) * ∑ n ∈ A, addCount (f X) (f X) (Y X) n := by
    calc
      _ = ∑ k ∈ grid (P X), ∑ n ∈ A, F X (α_k X k) ^ 2 * e (-((n : ℝ) * α_k X k)) := by
        refine sum_congr rfl fun k _ => ?_
        simp only [Z, target_fourier_eq, map_sum, Fourier.conj_e, mul_sum]
      _ = ∑ n ∈ A, ∑ k ∈ grid (P X), F X (α_k X k) ^ 2 * e (-((n : ℝ) * α_k X k)) :=
        sum_comm
      _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun n hn =>
          Fourier.addCount_inversion (f X) (Y X) (P X) n (twice_Y_lt_P X) (target_lt_grid hA hn)
  have hCoeffs : (∑ n ∈ A, addCount (f X) (f X) (Y X) n).re ≤ m A * (-x X / 2) := by
    rw [Complex.re_sum]
    exact (sum_le_sum hgap).trans_eq (by simp [m, nsmul_eq_mul])
  have hLower : (P X : ℝ) * m A * (x X / 2) ≤ ∑ k ∈ grid (P X), test k := calc
    _ ≤ -(∑ k ∈ grid (P X), Z k).re := by
      rw [hZ, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      nlinarith only [mul_le_mul_of_nonneg_left hCoeffs (P_pos X).le]
    _ = ∑ k ∈ grid (P X), -(Z k).re := by rw [Complex.re_sum, sum_neg_distrib]
    _ ≤ _ := by
      refine sum_le_sum fun k _ => ?_
      simpa only [test, energy, Z, norm_mul, norm_pow, Complex.norm_conj] using
        (neg_le_abs (Z k).re).trans (Complex.abs_re_le_norm (Z k))
  have hWeighted (E : Finset ℕ) (C : ℝ)
      (h : ∀ k ∈ E, ‖gridFourier (Aℤ A) (P X) k‖ ≤ C) :
      ∑ k ∈ E, test k ≤ C * ∑ k ∈ E, energy k := by
    rw [mul_sum]
    exact sum_le_sum fun k hk => by
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (h k hk) (sq_nonneg _)
  let outside := (grid (P X)).filter fun k => ¬η X p * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖
  have hOutside : ∑ k ∈ outside, test k ≤ (η X p * m A) * ∑ k ∈ grid (P X), energy k := by
    refine (hWeighted outside _ (fun k hk => (lt_of_not_ge (mem_filter.mp hk).2).le)).trans ?_
    apply mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
    exact mul_nonneg (Real.rpow_nonneg hx.le _) hm.le
  have hUpper : ∑ k ∈ grid (P X), test k ≤
      m A * (∑ k ∈ Spec X A p, energy k) +
        η X p * m A * (∑ k ∈ grid (P X), energy k) := calc
    _ = (∑ k ∈ Spec X A p, test k) + ∑ k ∈ outside, test k :=
      (sum_filter_add_sum_filter_not (grid (P X))
        (fun k => η X p * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖) test).symm
    _ ≤ _ := add_le_add (hWeighted _ _ fun k _ => target_fourier_le X A k) hOutside
  apply (mul_le_mul_iff_right₀ (mul_pos (P_pos X) hm)).mp
  calc
    _ = (P X : ℝ) * m A * (x X / 2) := by ring
    _ ≤ _ := hLower.trans hUpper
    _ = _ := by
      simp only [energy, α_k, gridMean]
      field_simp [(P_pos X).ne']

end Goldbach.PowerSavingShell
