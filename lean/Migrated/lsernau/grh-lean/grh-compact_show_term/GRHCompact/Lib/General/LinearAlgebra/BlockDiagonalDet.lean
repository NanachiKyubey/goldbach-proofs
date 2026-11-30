import GRHCompact.Lib.DiscreteSeries.FlenstedJensen.PsiBasic

/-! General lemmas of linear algebra and matrices (textbook or folklore).

This file: |det| of the block diagonal part of g in U(p,q) is at least (‖g‖/2)². -/


open Matrix Norms.L2Operator MatrixOrder CStarAlgebra Finset Real Unitary Complex U CStarRing Sgn
variable {n} [Fintype.{0} n] {ε} (σ) (g : @USign n _ ε)

lemma norm_det_blockDiagPart : ‖(blockDiagPart ε g).det‖ = ‖principalMinor g (ε · =
  σ)‖ ^ 2 := by rw [twoBlockTriangular_det₀ _ (ε · =
  σ), (_ : _ * _ = principalMinor g (ε · = σ) * principalMinor g (ε · ≠ σ)),
  principalMinor_compl] <;> congr 2 <;> aesop (add simp [blockDiagPart, toSquareBlockProp, sq])

@[simp] lemma U.principalMinor_sign_ne_zero : principalMinor g (ε · = σ) ≠ 0 :=
  (by simpa [·] using norm_det_blockDiagPart σ g)

lemma sq_le_norm_det_blockDiagPart [Nonempty n] :
  (‖g.1.1‖ / 2) ^ 2 ≤ ‖(blockDiagPart ε g).det‖ := by
  have ⟨k, z, hz, _⟩ := exists_polar g
  have hcosh := (cosh_log <| hz.eigenvalues_pos ·)
  simp_all [-prod_mul_distrib, ← mem_maxCompactU, star, show blockDiagPart ε z =
    hz.1.cfc fun x ↦ 2⁻¹ * (x + x⁻¹) by
    rw [← hz.1.cfc_eq, cfc_const_mul .., cfc_add .., cfc_id' .., cfc_inv_id _]
    simp [blockDiagPart_eq, inv_mat, hz.1.eq, ← ext_iff], norm_mem_unitary_mul, mem_iff,
    ← maxCompactU.coe_inv, IsHermitian.cfc, -conjStarAlgAut_apply, -ofReal_mul]
  have ⟨⟨i, hi⟩, j, hj⟩ := hz.1.spectrum_real_eq_range_eigenvalues ▸ And.intro
    (norm_mem_spectrum_of_nonneg z.1.1) (spectrum.inv₀_mem (norm_inv z ▸
    norm_mem_spectrum_of_nonneg _ (CFC.inv_nonneg_of_nonneg _)))
  let f (x : n) : ℝ := 2⁻¹ * |hz.1.eigenvalues x + (hz.1.eigenvalues x)⁻¹|
  change (‖z.1.1‖ / 2) ^ 2 ≤ ∏ x, f x
  have hweight x : 1 ≤ f x := by
    have hx := (hz.eigenvalues_pos x).le
    dsimp only [f]
    rw [abs_of_nonneg (add_nonneg hx (inv_nonneg.mpr hx)), ← div_eq_inv_mul, ← hcosh x]
    exact one_le_cosh _
  have hnorm := norm_nonneg z.1.1
  have hsum := add_nonneg hnorm (inv_nonneg.mpr hnorm)
  have hhalf : ‖z.1.1‖ / 2 ≤ 2⁻¹ * (‖z.1.1‖ + ‖z.1.1‖⁻¹) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (inv_nonneg.mpr hnorm)) (by norm_num)
  by_cases hij : i = j
  · subst j
    rcases inv_eq_self₀.mp (hj.symm.trans hi) with hneg | hzero | hone
    · linarith
    · exact ((hi ▸ hz.eigenvalues_pos i).ne' hzero).elim
    · rw [hone]
      exact (by norm_num : (1 / 2 : ℝ) ^ 2 ≤ 1).trans (Finset.one_le_prod₀ fun x _ ↦ hweight x)
  · have hi' : ‖z.1.1‖ / 2 ≤ f i := by simpa only [f, hi, abs_of_nonneg hsum] using hhalf
    have hj' : ‖z.1.1‖ / 2 ≤ f j := by
      simpa only [f, hj, inv_inv, add_comm ‖z.1.1‖⁻¹, abs_of_nonneg hsum] using hhalf
    have hprod := Finset.prod_le_prod_of_subset_of_one_le₀
      (f := f) (Finset.subset_univ ({i, j} : Finset n))
      (fun x _ ↦ zero_le_one.trans (hweight x)) (fun x _ _ ↦ hweight x)
    rw [Finset.prod_pair hij] at hprod
    rw [pow_two]
    exact (mul_le_mul hi' hj' (by positivity) (zero_le_one.trans (hweight i))).trans hprod
