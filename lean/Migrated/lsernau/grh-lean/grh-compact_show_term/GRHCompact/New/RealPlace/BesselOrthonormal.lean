import GRHCompact.Lib.DiscreteSeries.Bessel.RealMeasures
import GRHCompact.New.RealPlace.CellNeighbourhood

/-! This file: the coordinates of the full function of a Bessel system are orthonormal. -/

open Matrix MeasureTheory Complex Subgroup ComplexConjugate

/-- The coordinates W_i of the full function of a Bessel system are orthonormal in L²(𝖴∖G₁): the
integral of W_i times the conjugate of W_j is δ_ij. -/
lemma BesselSystem.orthonormal {𝔰 b f} (B : BesselSystem 𝔰 b f) i j :
    ∫ y, B.W .full y i * conj (B.W .full y j) ∂besselQuotMeasure = ite (i = j) 1 0 := by
  let μ : Measure 𝔰.G₁ := besselQuotMeasure
  let F : 𝔰.G₁ → EuclideanSpace ℂ B.I := B.W .full
  let entry (i j : B.I) (y : 𝔰.G₁) : ℂ := F y i * conj (F y j)
  let M : Matrix B.I B.I ℂ := of fun i j ↦ ∫ y, entry i j y ∂μ
  have hB : IsBesselFunction B.rep F := B.tail.isBesselFunction .full
  have hF : Integrable F μ := B.tail.integrable
  have hI (i j : B.I) : Integrable (entry i j) μ := by
    simpa only [entry, Pi.mul_def, Pi.star_apply, starRingEnd_apply] using
      (hF.eval_piLp i).mul_of_top_left (hB.memLp_top.eval_piLp j).star
  have hConj (s : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
      (B.rep s).1 * M * star (B.rep s).1 = M := by
    ext i j
    let R : Matrix B.I B.I ℂ := (B.rep s).1
    let term (k l : B.I) (y : 𝔰.G₁) := R i k * entry k l y * conj (R j l)
    have hterm (k l : B.I) : Integrable (term k l) μ :=
      ((hI k l).const_mul _).mul_const _
    have hSum (l : B.I) : Integrable (fun y ↦ ∑ k, term k l y) μ :=
      integrable_finsetSum _ fun k _ ↦ hterm k l
    have hPres :=
      identDistrib_orbitMeasure_comp (F := entry i j) (measurePreserving_conj_bessel (μ := 𝔰.besselHaar)
        mem_besselU besselS_le_normalizer_besselU
        (mem_unitriGroup_of_mem_floorGroup (toBesselH_mem s)))
        (measurePreserving_mul_left (volume : Measure 𝔰.G₁) (embedH s)) (by
          intro h x
          change embedH s * (h.1 * x) = (embedH s * h.1 * (embedH s)⁻¹) * (embedH s * x)
          group) (by
          intro h y
          change F (h.1 * y) i * conj (F (h.1 * y) j) = entry i j y
          rw [show F (h.1 * y) = wave (simpleRootSum h.1) • F y from hB.map_U _ h.2 y]
          change (wave (simpleRootSum h.1) * F y i) * conj (wave (simpleRootSum h.1) * F y j) =
            F y i * conj (F y j)
          rw [map_mul, mul_mul_mul_comm, mul_conj', norm_wave]
          simp)
        (by dsimp [entry, F]; fun_prop)
    calc
      (R * M * star R) i j = ∑ l, ∑ k, R i k * (∫ y, entry k l y ∂μ) * conj (R j l) := by
        simp only [M, Matrix.mul_apply, Matrix.of_apply, Matrix.star_apply, starRingEnd_apply, Finset.sum_mul]
      _ = ∫ y, ∑ l, ∑ k, term k l y ∂μ := by
        rw [integral_finsetSum _ (fun l _ ↦ hSum l)]
        apply Finset.sum_congr rfl
        intro l _
        rw [integral_finsetSum _ (fun k _ ↦ hterm k l)]
        simp only [term, integral_const_mul, integral_mul_const]
      _ = ∫ y, entry i j (embedH s * y) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with y
        unfold entry
        rw [hB.map_H]
        change ∑ l, ∑ k, R i k * (F y k * conj (F y l)) * conj (R j l) =
          (∑ k, R i k * F y k) * conj (∑ l, R j l * F y l)
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_mul, map_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ac_rfl
      _ = M i j := hPres.integral_eq
  obtain ⟨c, hc⟩ := B.irreducible M fun s ↦
    ((commute_unitary_iff_star_right_conjugate (B.rep s).2).2 (hConj s)).symm
  have hNorm : (∫ y, ‖F y‖ ^ 2 ∂μ) = (Fintype.card B.I : ℝ) := by
    have h := B.tail.lintegral_sq_full_eq
    rw [lintegral_enorm_sq hF hB.memLp_top] at h
    have hNonneg : 0 ≤ ∫ y, ‖F y‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    simpa [ENNReal.toReal_ofReal hNonneg] using congrArg ENNReal.toReal h
  have hTrace : trace M = (Fintype.card B.I : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, M, Matrix.of_apply]
    rw [← integral_finsetSum _ (fun i _ ↦ hI i i)]
    calc
      _ = ∫ y, ((‖F y‖ ^ 2 : ℝ) : ℂ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with y
        simp only [entry, mul_conj', PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum,
          Complex.ofReal_pow]
      _ = _ := by rw [integral_complex_ofReal, hNorm, Complex.ofReal_natCast]
  have hc1 : c = 1 := by
    rw [← hc] at hTrace
    simp only [Matrix.scalar_apply, Matrix.trace_diagonal, Finset.sum_const,
      Finset.card_univ] at hTrace
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card B.I : ℂ) ≠ 0)
    simpa only [mul_one, nsmul_eq_mul] using hTrace
  change M i j = _
  rw [← hc, hc1]
  simp [Matrix.scalar_apply, Matrix.diagonal_apply]
