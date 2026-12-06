import Goldbach.SieveRangeDefs
import Goldbach.PowerSavingShellAuxFourier

/-! The two-input Fourier identity and the signed spectral test. -/

namespace Goldbach

open Finset
open scoped Classical

namespace SieveRangeShell

lemma grid_pos (X : ℕ) : 0 < (P X : ℝ) :=
  Nat.cast_pos.mpr ((Nat.zero_le (2 * Y X)).trans_lt (PowerSavingShell.twice_Y_lt_P X))

lemma full_grid_parseval (X : ℕ) (u : ℕ → ℂ) :
    gridMean (P X) (grid (P X)) (expSum u (Y X)) = ∑ n ∈ Icc 1 (Y X), ‖u n‖ ^ 2 := by
  have hY : Y X < P X := by have := PowerSavingShell.twice_Y_lt_P X; omega
  unfold gridMean grid gridPoint
  rw [Fourier.parseval_expSum _ _ _ hY, mul_div_cancel_left₀ _ (grid_pos X).ne']

lemma target_fourier_eq (X : ℕ) (A : Finset ℕ) (k : ℕ) :
    gridFourier (Aℤ A) (P X) k = srAhat A (α_k X k) := by
  simp [gridFourier, Aℤ, srAhat, α_k, gridPoint, sum_map, mul_div_assoc]

lemma target_fourier_le (X : ℕ) (A : Finset ℕ) (k : ℕ) :
    ‖gridFourier (Aℤ A) (P X) k‖ ≤ m A := by
  rw [target_fourier_eq, srAhat]
  exact (norm_sum_le _ _).trans_eq (by simp [Exc.norm_e, m, nsmul_eq_mul])

lemma targets_support {X : ℕ} {p : SRParams} {A : Finset ℕ} (hA : srTargets X p A) :
    A ⊆ Icc X (Y X) := by
  intro n hn
  exact mem_Icc.mpr ((Exc.mem_sumFailures.mp (hA.1 hn)).1)

end SieveRangeShell

open SieveRangeShell

theorem sr_mixed_inversion_of : sr_mixed_inversion := by
  intro f' g' N M n hNM hn
  have hM : 0 < M := by omega
  have hphase := Fourier.kernel_sum M hM (Icc 1 N) (Icc 1 N) f' g'
    (fun i k => e ((i : ℝ) * gridPoint M k)) (fun j k => e ((j : ℝ) * gridPoint M k))
    (fun k => e (-(n : ℝ) * gridPoint M k)) (fun i j => (i : ℤ) + (j : ℤ) - (n : ℤ)) (by
      intro i j k
      rw [← Fourier.e_add, ← Fourier.e_add]
      congr 1
      unfold gridPoint
      push_cast
      ring)
  have halias {i j : ℕ} (hi : i ∈ Icc 1 N) (hj : j ∈ Icc 1 N)
      (hd : (M : ℤ) ∣ (i : ℤ) + (j : ℤ) - (n : ℤ)) : i + j = n := by
    have hzero := Int.eq_zero_of_abs_lt_dvd hd (by
      rw [abs_lt]
      rw [mem_Icc] at hi hj
      omega)
    omega
  change (∑ k ∈ range M, _ * _ * _) = _
  unfold expSum
  rw [hphase, addCount, mul_sum, sum_filter]
  refine sum_congr rfl fun i hi => ?_
  by_cases h : i < n ∧ n - i ≤ N
  · have hj : n - i ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, h.2⟩
    rw [if_pos h, sum_eq_single_of_mem (n - i) hj]
    · rw [show (i : ℤ) + ((n - i : ℕ) : ℤ) - (n : ℤ) = 0 by omega, if_pos (dvd_zero _)]
      ring
    · intro j hj' hne
      rw [if_neg (fun hd => hne (by have := halias hi hj' hd; omega)), mul_zero]
  · rw [if_neg h]
    refine sum_eq_zero fun j hj => ?_
    rw [if_neg (fun hd => h (by
      have := halias hi hj hd
      rw [mem_Icc] at hj
      omega)), mul_zero]

theorem sr_mixed_test_of (hGap : sr_failure_gap) : sr_mixed_test := by
  intro H p
  obtain ⟨X₁, hX₁, hGapAt⟩ := hGap H p
  refine ⟨X₁, hX₁, ?_⟩
  intro X hX A hA
  let coeff (n : ℕ) := addCount (srWC X p) (srf₀ X p) (Y X) n
  let test (k : ℕ) := srWhat X p (α_k X k) * srF₀ X p (α_k X k) *
    (starRingEnd ℂ) (gridFourier (Aℤ A) (P X) k)
  have hFourier : ∑ k ∈ grid (P X), test k = (P X : ℂ) * ∑ n ∈ A, coeff n := by
    calc
      _ = ∑ k ∈ grid (P X), ∑ n ∈ A, srWhat X p (α_k X k) * srF₀ X p (α_k X k) *
          e (-(n : ℝ) * α_k X k) := by
        refine sum_congr rfl fun k _ => ?_
        simp only [test, target_fourier_eq, srAhat, map_sum, Fourier.conj_e, neg_mul, mul_sum]
      _ = ∑ n ∈ A, ∑ k ∈ grid (P X), srWhat X p (α_k X k) * srF₀ X p (α_k X k) *
          e (-(n : ℝ) * α_k X k) := sum_comm
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun n hn => ?_
        have hnY := (mem_Icc.mp (targets_support hA hn)).2
        have hP := PowerSavingShell.twice_Y_lt_P X
        exact sr_mixed_inversion_of (srWC X p) (srf₀ X p) (Y X) (P X) n hP (by omega)
  have hCoeff : (∑ n ∈ A, coeff n).re ≤ m A * (-(x X / 128)) := by
    rw [Complex.re_sum]
    exact (sum_le_sum (fun n hn => hGapAt X hX n (hA.1 hn))).trans_eq
      (by simp [m, nsmul_eq_mul])
  unfold srAvg
  apply (le_div_iff₀ (grid_pos X)).mpr
  calc
    _ ≤ -(∑ k ∈ grid (P X), test k).re := by
      rw [hFourier, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      nlinarith only [mul_le_mul_of_nonneg_left hCoeff (grid_pos X).le]
    _ = ∑ k ∈ grid (P X), -(test k).re := by rw [Complex.re_sum, sum_neg_distrib]
    _ ≤ _ := by
      refine sum_le_sum fun k _ => ?_
      simpa only [test, srMixed, norm_mul, Complex.norm_conj,
        mul_comm ‖srWhat X p (α_k X k)‖ ‖srF₀ X p (α_k X k)‖] using
        (neg_le_abs (test k).re).trans (Complex.abs_re_le_norm (test k))

end Goldbach
