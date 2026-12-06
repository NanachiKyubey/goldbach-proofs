import Goldbach.DoubleSieve5Defs
import Goldbach.DoubleSieve3Gap

/-! The three-branch comparison and the spectral test for abstract weights. -/

namespace Goldbach

open Finset DS5Plan
open scoped Classical

noncomputable section

/-- The compensations dominate the physical difference on exceptional
pairs, with the contribution of proper prime powers bounded in aggregate. -/
theorem ds5_three_branch_comparison : DS5Plan.physicalComparison := by
  intro M Wp Qp R₁ R₂ hInputs hBound
  obtain ⟨Xi, hXi, hInputs⟩ := hInputs
  obtain ⟨C, hC, Xb, _, hBound⟩ := hBound
  refine ⟨4 * C, by positivity, max Xi Xb, hXi.trans (le_max_left _ _), ?_⟩
  intro X hX n hn
  obtain ⟨_, _, hfail, _, hnhi⟩ := DoubleSieve3Gap.target_mem hn
  obtain ⟨hMsupp, hR, hMR, hPpos, hPneg, hPprime⟩ :=
    hInputs X ((le_max_left _ _).trans hX)
  have hM := hBound X ((le_max_right _ _).trans hX)
  have hL : 1 ≤ L X := PowerSavingGap.one_le_L X
  have hCL : 0 ≤ C * L X := mul_nonneg hC.le (zero_le_one.trans hL)
  let S := (Icc 1 (Y X)).filter fun j => j < n ∧ n - j ≤ Y X
  have hterm : ∀ j ∈ S, M X j * ArithmeticFunction.vonMangoldt (n - j) -
      R₁ X j * Wp X (n - j) - Qp X j * R₂ X (n - j) ≤ C * L X * Exc.npL (n - j) := by
    intro j hj
    obtain ⟨hjY, hjn, _⟩ := mem_filter.mp hj
    have hR₁ := (hR j).1
    have hR₂ := (hR (n - j)).2.1
    have hRQ := (hR j).2.2
    have hQ := hR₁.trans hRQ
    have hnonprime := Exc.npL_nonneg (n - j)
    have hQR := mul_nonneg hQ hR₂
    by_cases hkp : (n - j).Prime
    · by_cases hMpos : 0 < M X j
      · have hjcore := hMsupp j hMpos.ne'
        have hjlo := (mem_Ioc.mp (by simpa only [dsIv, dsLo, dsHi, Bool.false_eq_true,
          if_false] using hjcore : j ∈ Ioc (X / 4) (X / 2))).1
        have hjk : j + (n - j) = n := Nat.add_sub_of_le hjn.le
        have hjcomp : ¬ j.Prime := fun hjp => hfail ⟨j, n - j, hjp, hkp, hjk⟩
        have hkX : n - j ≤ X := by omega
        have hlog : Real.log (n - j : ℕ) ≤ Real.log (x X) :=
          Real.log_le_log (Nat.cast_pos.mpr hkp.pos) (by unfold x; exact_mod_cast hkX)
        rw [ArithmeticFunction.vonMangoldt_apply_prime hkp,
          hPprime j (n - j) hjcore (by simpa only [hjk] using hn) hkp]
        have hprod : M X j * Real.log (n - j : ℕ) ≤ R₁ X j * Real.log (x X) :=
          (mul_le_mul_of_nonneg_left hlog hMpos.le).trans
            (mul_le_mul_of_nonneg_right (hMR j hjcore hjcomp) (Real.log_natCast_nonneg X))
        linarith only [hprod, hQR, mul_nonneg hCL hnonprime]
      · have hleft := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hMpos)
          (ArithmeticFunction.vonMangoldt_nonneg (n := n - j))
        linarith only [hleft, mul_nonneg hR₁ (hPpos (n - j) hkp), hQR, mul_nonneg hCL hnonprime]
    · rw [← Exc.npL_of_not_prime hkp]
      have hleft := mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (hM j (mem_Icc.mp hjY).2)) hnonprime
      have hmin := mul_le_mul_of_nonneg_left (hPneg (n - j) hkp) hR₁
      have hmax := mul_le_mul_of_nonneg_right hRQ hR₂
      rw [mul_neg] at hmin
      linarith only [hleft, hmin, hmax]
  have hpower : (∑ j ∈ S, Exc.npL (n - j)) ≤ ∑ k ∈ Ioc 0 (Y X), Exc.npL k := by
    have hinj : Set.InjOn (fun j => n - j) (S : Set ℕ) := by
      intro j hj k hk he
      have hjn := (mem_filter.mp (mem_coe.mp hj)).2.1
      have hkn := (mem_filter.mp (mem_coe.mp hk)).2.1
      dsimp only at he
      omega
    rw [← sum_image (f := Exc.npL) hinj]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => Exc.npL_nonneg k)
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    obtain ⟨hjn, htop⟩ := (mem_filter.mp hj).2
    exact mem_Ioc.mpr ⟨by omega, htop⟩
  have hYlog : Real.log (Y X : ℝ) ≤ L X := by
    rw [PowerSavingGap.cast_Y, L]
    linarith
  have hre :
      (addCount (dsWC M X) vM (Y X) n - addCount (dsWC R₁ X) (dsWC Wp X) (Y X) n -
        addCount (dsWC Qp X) (dsWC R₂ X) (Y X) n).re =
      ∑ j ∈ S, (M X j * ArithmeticFunction.vonMangoldt (n - j) -
        R₁ X j * Wp X (n - j) - Qp X j * R₂ X (n - j)) := by
    unfold addCount
    rw [← sum_sub_distrib, ← sum_sub_distrib, Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [dsWC, vM, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re]
  rw [hre]
  calc
    _ ≤ ∑ j ∈ S, C * L X * Exc.npL (n - j) := sum_le_sum hterm
    _ = C * L X * ∑ j ∈ S, Exc.npL (n - j) := by rw [mul_sum]
    _ ≤ C * L X * (2 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ)) :=
      mul_le_mul_of_nonneg_left (hpower.trans (Exc.sum_npL_le (by unfold Y; omega))) hCL
    _ ≤ C * L X * (2 * (2 * Real.sqrt (x X)) * L X) := by
      apply mul_le_mul_of_nonneg_left _ hCL
      exact mul_le_mul (mul_le_mul_of_nonneg_left (PowerSavingGap.sqrt_Y_le X) (by norm_num))
        hYlog (Real.log_natCast_nonneg _) (by positivity)
    _ = 4 * C * Real.sqrt (x X) * L X ^ 2 := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [pow_succ (L X) 2]
      exact le_mul_of_one_le_right (sq_nonneg _) hL

private lemma sum_addCount_re_bound (f g : ℕ → ℂ) (X : ℕ) (A : Finset ℕ)
    (hA : ∀ n ∈ A, n ≤ Y X) :
    |(∑ n ∈ A, addCount f g (Y X) n).re| ≤
      srAvg X (grid (P X)) (fun k => ‖expSum f (Y X) (α_k X k)‖ *
        ‖expSum g (Y X) (α_k X k)‖ * ‖gridFourier (Aℤ A) (P X) k‖) := by
  let t (k : ℕ) := expSum f (Y X) (α_k X k) * expSum g (Y X) (α_k X k) *
    starRingEnd ℂ (gridFourier (Aℤ A) (P X) k)
  have hinv : (∑ k ∈ grid (P X), t k) = (P X : ℂ) * ∑ n ∈ A, addCount f g (Y X) n :=
    DoubleSieve3Gap.test_inversion f g X A hA
  have hre : (∑ k ∈ grid (P X), t k).re = (P X : ℝ) * (∑ n ∈ A, addCount f g (Y X) n).re := by
    rw [hinv, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  have hP := SieveRangeShell.grid_pos X
  unfold srAvg
  apply (le_div_iff₀ hP).mpr
  calc
    _ = |(∑ k ∈ grid (P X), t k).re| := by rw [hre, abs_mul, abs_of_pos hP, mul_comm]
    _ ≤ ∑ k ∈ grid (P X), |(t k).re| := by
      rw [Complex.re_sum]
      exact abs_sum_le_sum_abs _ _
    _ ≤ _ := sum_le_sum fun k _ => (Complex.abs_re_le_norm _).trans_eq (by
      simp only [t, norm_mul, Complex.norm_conj])

/-- A centered gap forces mass in the sum of the three mixed tests. -/
theorem ds5_three_branch_mixed_test : DS5Plan.mixedTest := by
  intro M Wp Qp R₁ R₂ ρ₁ ρ₂ c hGap p
  obtain ⟨X₀, hX₀, hGap⟩ := hGap p
  refine ⟨X₀, hX₀, ?_⟩
  intro X hX A hA
  have hSupp : ∀ n ∈ A, n ≤ Y X := fun n hn => (DoubleSieve3Gap.target_mem (hA.1 hn)).1.2
  let S₁ := (∑ n ∈ A, addCount (dsWC M X) (srf₀ X p.primeSide) (Y X) n).re
  let S₂ := (∑ n ∈ A, addCount (center R₁ ρ₁ X p) (dsWC Wp X) (Y X) n).re
  let S₃ := (∑ n ∈ A, addCount (dsWC Qp X) (center R₂ ρ₂ X p) (Y X) n).re
  have hsum : S₁ - S₂ - S₃ ≤ -(c * x X * m A) := by
    dsimp only [S₁, S₂, S₃]
    simp only [Complex.re_sum, ← sum_sub_distrib]
    calc
      _ ≤ ∑ _n ∈ A, -(c * x X) := sum_le_sum fun n hn => by
        simpa only [Complex.sub_re] using hGap X hX n (hA.1 hn)
      _ = _ := by simp [m, nsmul_eq_mul]; ring
  have hb₁ : |S₁| ≤ Mixed (fun X p => srF₀ X p.primeSide) M X p A := by
    simpa only [S₁, Mixed, dsMixed, dsWhat, srF₀, mul_comm] using
      sum_addCount_re_bound (dsWC M X) (srf₀ X p.primeSide) X A hSupp
  have hb₂ : |S₂| ≤ Mixed (whole R₁ ρ₁) Wp X p A := by
    simpa only [S₂, Mixed, dsMixed, dsWhat, whole] using
      sum_addCount_re_bound (center R₁ ρ₁ X p) (dsWC Wp X) X A hSupp
  have hb₃ : |S₃| ≤ Mixed (whole R₂ ρ₂) Qp X p A := by
    simpa only [S₃, Mixed, dsMixed, dsWhat, whole, mul_comm] using
      sum_addCount_re_bound (dsWC Qp X) (center R₂ ρ₂ X p) X A hSupp
  linarith only [hsum, (neg_le_abs S₁).trans hb₁, (le_abs_self S₂).trans hb₂, (le_abs_self S₃).trans hb₃]

end
end Goldbach
