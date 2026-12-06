import Goldbach.LinnikWindowsAuxProduct

/-! Thickening by the central lobes and the product Wiener estimate. -/

namespace Goldbach.Linnik.Windows

open Finset MeasureTheory
open scoped Classical

noncomputable section

local instance : IsProbabilityMeasure haar₂ := haar₂Probability

private lemma block_shift_le (m : ℕ) (y t : ℝ) (ht : t ∈ centralInterval (2^m)) :
    ‖block m y - block m (y - t)‖ ≤ Real.pi := by
  have hgeom : ∑ k ∈ range m, (2 : ℝ)^k ≤ (2 : ℝ)^m := by
    clear ht
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, pow_succ]
      linarith
  have hwidth : |t| ≤ 1 / (2 * (2 : ℝ)^m) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using abs_le_of_mem_central (2^m) ht
  have hmul : (2 : ℝ)^m * |t| ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (2 : ℝ)^m)).mp hwidth
    linarith only [show 2 * ((2 : ℝ)^m * |t|) ≤ 1 by simpa [mul_assoc, mul_comm, mul_left_comm] using h]
  unfold block
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ range m, 2 * Real.pi * ((2 : ℝ)^k * |t|) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
      have h := norm_e_sub_le ((2 : ℝ)^k * y) ((2 : ℝ)^k * (y - t))
      rwa [show (2 : ℝ)^k * y - (2 : ℝ)^k * (y - t) = (2 : ℝ)^k * t by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^k)] at h
    _ = 2 * Real.pi * ((∑ k ∈ range m, (2 : ℝ)^k) * |t|) := by rw [sum_mul, mul_sum]
    _ ≤ 2 * Real.pi * ((2 : ℝ)^m * |t|) := by gcongr
    _ ≤ Real.pi := by
      linarith only [mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 * Real.pi)]

private lemma blocks_shift_le (i j : ℕ) (y t : ℝ × ℝ)
    (hi : t.1 ∈ centralInterval (2^i)) (hj : t.2 ∈ centralInterval (2^j)) :
    dist (blocks i j y) (blocks i j (y - t)) ≤ 2 * Real.pi / ((i + j : ℕ) : ℝ) := by
  simp only [dist_eq_norm, blocks, ← sub_div, norm_div, Complex.norm_natCast,
    Prod.fst_sub, Prod.snd_sub]
  rw [show block i y.1 + block j y.2 - (block i (y.1 - t.1) + block j (y.2 - t.2)) =
    (block i y.1 - block i (y.1 - t.1)) + (block j y.2 - block j (y.2 - t.2)) by abel]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ‖block i y.1 - block i (y.1 - t.1)‖ + ‖block j y.2 - block j (y.2 - t.2)‖ := norm_add_le _ _
    _ ≤ Real.pi + Real.pi := add_le_add (block_shift_le i y.1 t.1 hi) (block_shift_le j y.2 t.2 hj)
    _ = 2 * Real.pi := by ring

private lemma convolutionIntegrand_periodic_fst (i j : ℕ) (y : ℝ × ℝ) (z : ℝ) :
    Function.Periodic (fun t => convolutionIntegrand i j y (t, z)) 1 := by
  intro t
  have hB : badIndicator i j ((y.1 - t) - 1, y.2 - z) =
      badIndicator i j (y.1 - t, y.2 - z) :=
    (badIndicator_periodic_fst i j (y.2 - z)).sub_eq (y.1 - t)
  have hK : fejerKernel (2^i) (t + 1) = fejerKernel (2^i) t := fejer_periodic _ t
  change badIndicator i j (y.1 - (t + 1), y.2 - z) *
    (fejerKernel (2^i) (t + 1) * fejerKernel (2^j) z) =
      badIndicator i j (y.1 - t, y.2 - z) * (fejerKernel (2^i) t * fejerKernel (2^j) z)
  rw [show y.1 - (t + 1) = (y.1 - t) - 1 by ring, hB, hK]

private lemma convolutionIntegrand_periodic_snd (i j : ℕ) (y : ℝ × ℝ) (z : ℝ) :
    Function.Periodic (fun t => convolutionIntegrand i j y (z, t)) 1 := by
  intro t
  have hB : badIndicator i j (y.1 - z, (y.2 - t) - 1) =
      badIndicator i j (y.1 - z, y.2 - t) :=
    (badIndicator_periodic_snd i j (y.1 - z)).sub_eq (y.2 - t)
  have hK : fejerKernel (2^j) (t + 1) = fejerKernel (2^j) t := fejer_periodic _ t
  change badIndicator i j (y.1 - z, y.2 - (t + 1)) *
    (fejerKernel (2^i) z * fejerKernel (2^j) (t + 1)) =
      badIndicator i j (y.1 - z, y.2 - t) * (fejerKernel (2^i) z * fejerKernel (2^j) t)
  rw [show y.2 - (t + 1) = (y.2 - t) - 1 by ring, hB, hK]

private lemma central_integral (i : ℕ) :
    (∫ t in centralInterval (2^i), fejerKernel (2^i) t ∂centeredHaar) =
      ∫ t in centralInterval (2^i), fejerKernel (2^i) t := by
  unfold centeredHaar
  rw [Measure.restrict_restrict_of_subset (centralInterval_subset (2^i) (by positivity))]

private lemma psi_ge_one_of_central (i j : ℕ) (y : ℝ × ℝ)
    (hbad : ∀ t : ℝ × ℝ, t.1 ∈ centralInterval (2^i) → t.2 ∈ centralInterval (2^j) →
      y - t ∈ productBad i j γ₀) : 1 ≤ psi i j y := by
  let rect := centralInterval (2^i) ×ˢ centralInterval (2^j)
  have hrect : MeasurableSet rect := measurableSet_Ico.prod measurableSet_Ico
  have hf := convolutionIntegrand_integrable i j y centeredHaar₂
  have hcenter := integral_haar₂_center (convolutionIntegrand_periodic_fst i j y)
    (convolutionIntegrand_periodic_snd i j y)
    (convolutionIntegrand_integrable i j y haar₂) hf
  have hK : (∫ t in rect, kernelProduct i j t ∂centeredHaar₂) =
      (∫ t in centralInterval (2^i), fejerKernel (2^i) t) *
        ∫ t in centralInterval (2^j), fejerKernel (2^j) t := by
    unfold rect kernelProduct centeredHaar₂
    rw [setIntegral_prod_mul (fejerKernel (2^i)) (fejerKernel (2^j)), central_integral, central_integral]
  have hbound : (4 / Real.pi^2)^2 ≤ ∫ t, convolutionIntegrand i j y t ∂centeredHaar₂ := by
    calc
      _ ≤ ∫ t in rect, kernelProduct i j t ∂centeredHaar₂ := by
        rw [hK, pow_two]
        exact mul_le_mul (central_fejer_mass _ (by positivity)) (central_fejer_mass _ (by positivity))
          (by positivity) (integral_nonneg fun _ => fejerKernel_nonneg _ _)
      _ = ∫ t in rect, convolutionIntegrand i j y t ∂centeredHaar₂ := by
        apply setIntegral_congr_fun hrect
        intro t ht
        have hb := hbad t ht.1 ht.2
        simp [convolutionIntegrand, badIndicator, hb]
      _ ≤ _ := setIntegral_le_integral hf (Filter.Eventually.of_forall fun t =>
        (convolutionIntegrand_bounds i j y t).1)
  rw [psi_eq_integral, hcenter]
  calc
    1 = convolutionWeight * (4 / Real.pi^2)^2 := by
      unfold convolutionWeight
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound convolutionWeight_pos.le

theorem psi_majorization (hRegion : lk_region) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ i j : ℕ, m₀ ≤ i+j →
      ∀ y ∈ productBad i j lam, 1 ≤ psi i j y := by
  have hg : 0 < γ₀ := by norm_num [γ₀]
  have hgl : γ₀ < lam := by norm_num [γ₀, lam]
  have hl : lam < 1 := by norm_num [lam]
  obtain ⟨δ, hδ, hthick⟩ :=
    (hRegion.1 γ₀ hg (hgl.trans hl)).1.exists_thickening_subset_open isOpen_interior
      (hRegion.2 γ₀ lam hg hgl hl)
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 * Real.pi / δ)
  have hm₀pos : 0 < m₀ := Nat.cast_pos.mp ((by positivity : 0 < 2 * Real.pi / δ).trans hm₀)
  refine ⟨m₀, hm₀pos, fun i j hm y hy => psi_ge_one_of_central i j y ?_⟩
  intro t hi hj
  change blocks i j (y - t) ∉ region γ₀
  intro hb
  have hpos : 0 < ((i + j : ℕ) : ℝ) := Nat.cast_pos.mpr (hm₀pos.trans_le hm)
  have hdist : dist (blocks i j y) (blocks i j (y - t)) < δ := by
    apply (blocks_shift_le i j y t hi hj).trans_lt
    rw [div_lt_iff₀ hpos]
    simpa only [mul_comm δ _] using (div_lt_iff₀ hδ).mp (hm₀.trans_le (Nat.cast_le.mpr hm))
  exact hy (interior_subset (hthick (Metric.mem_thickening_iff.mpr ⟨_, hb, hdist⟩)))

private lemma band_card_le (m : ℕ) : ((band m).card : ℝ) ≤ 2 * (2 : ℝ)^m := by
  have hp : 0 < (2 : ℤ)^m := by positivity
  have h : ((band m).card : ℤ) ≤ 2 * (2 : ℤ)^m := by
    rw [band, Int.card_Ioo_of_lt _ _ (by omega : -((2 : ℤ)^m) < (2 : ℤ)^m)]
    omega
  exact_mod_cast h

private lemma psi_l2_le (i j : ℕ) :
    (∫ y, psi i j y ^ 2 ∂haar₂) ≤ convolutionWeight * (psiCoeff i j 0 0).re := by
  rw [← psi_integral, ← integral_const_mul]
  have hInt : Integrable (psi i j) haar₂ := by
    apply integrable_bounded (continuous_psi i j).aestronglyMeasurable
    intro t
    simpa only [Real.norm_of_nonneg (psi_bounds i j t).1] using (psi_bounds i j t).2
  have hSq : Integrable (fun y => psi i j y ^ 2) haar₂ := by
    apply integrable_bounded ((continuous_psi i j).pow 2).aestronglyMeasurable (C := convolutionWeight^2)
    intro y
    change ‖psi i j y ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (psi_bounds i j y).1 (psi_bounds i j y).2 2
  apply integral_mono hSq (hInt.const_mul convolutionWeight)
  intro y
  simpa [pow_two] using mul_le_mul_of_nonneg_right (psi_bounds i j y).2 (psi_bounds i j y).1

theorem psi_wiener_le (C : ℝ) (hC : 0 ≤ C) (i j : ℕ)
    (hdev : haar₂.real (productBad i j γ₀) ≤ C * (2 : ℝ)^(-rate*(i+j : ℕ))) :
    (∑ k ∈ band i, ∑ n ∈ band j, ‖psiCoeff i j k n‖) ≤
      2 * Real.sqrt (convolutionWeight^2 * C) * (2 : ℝ)^((1-rate)*(i+j : ℕ)/2) := by
  let S := band i ×ˢ band j
  let v (p : ℤ × ℤ) := ‖psiCoeff i j p.1 p.2‖
  let R : ℝ := (2 : ℝ)^(-rate*(i+j : ℕ))
  let T : ℝ := (2 : ℝ)^((1-rate)*(i+j : ℕ)/2)
  let W : ℝ := convolutionWeight^2 * C
  have hW : 0 ≤ W := mul_nonneg (sq_nonneg _) hC
  have hCard : (S.card : ℝ) ≤ 4 * (2 : ℝ)^(i+j) := by
    dsimp only [S]
    rw [card_product, Nat.cast_mul, pow_add]
    calc
      _ ≤ (2 * (2 : ℝ)^i) * (2 * (2 : ℝ)^j) :=
        mul_le_mul (band_card_le i) (band_card_le j) (by positivity) (by positivity)
      _ = _ := by ring
  have hL2 : ∑ p ∈ S, v p ^ 2 ≤ W * R := by
    change (∑ p ∈ band i ×ˢ band j, ‖psiCoeff i j p.1 p.2‖ ^ 2) ≤ W * R
    rw [← psi_parseval]
    refine (psi_l2_le i j).trans ?_
    rw [psiCoeff_zero]
    unfold W R
    calc
      _ ≤ convolutionWeight * (convolutionWeight * (C * (2 : ℝ)^(-rate*(i+j : ℕ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdev convolutionWeight_pos.le) convolutionWeight_pos.le
      _ = _ := by ring
  have hCS : (∑ p ∈ S, v p)^2 ≤ (4 * (2 : ℝ)^(i+j)) * (W * R) :=
    (sq_sum_le_card_mul_sum_sq (s := S) (f := v)).trans
      (mul_le_mul hCard hL2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have hT : T^2 = (2 : ℝ)^(i+j) * R := by
    unfold T R
    rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ)) _ 2, ← Real.rpow_natCast,
      ← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
    push_cast
    congr 1
    ring
  change (∑ k ∈ band i, ∑ n ∈ band j, v (k, n)) ≤ _
  rw [← sum_product]
  change (∑ p ∈ S, v p) ≤ 2 * Real.sqrt W * T
  apply (sq_le_sq₀ (sum_nonneg fun _ _ => norm_nonneg _) (by positivity [Real.sqrt_nonneg W])).mp
  calc
    _ ≤ _ := hCS
    _ = (2 * Real.sqrt W * T)^2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hW, hT]
      ring

end

end Goldbach.Linnik.Windows

namespace Goldbach

open Linnik Linnik.Windows

theorem lk_product_window_of (hRegion : lk_region) (hDeviation : lk_block_deviation) :
    lk_product_window := by
  obtain ⟨C, hC, hdev⟩ := hDeviation
  obtain ⟨m₀, hm₀, hmajor⟩ := psi_majorization hRegion
  let A := convolutionWeight + convolutionWeight * C + 2 * Real.sqrt (convolutionWeight^2 * C)
  have h₁ : convolutionWeight ≤ A := by
    dsimp [A]
    linarith [mul_nonneg convolutionWeight_pos.le hC.le, Real.sqrt_nonneg (convolutionWeight^2 * C)]
  have h₂ : convolutionWeight * C ≤ A := by dsimp [A]; linarith [convolutionWeight_pos, Real.sqrt_nonneg (convolutionWeight^2 * C)]
  have h₃ : 2 * Real.sqrt (convolutionWeight^2 * C) ≤ A := by
    dsimp [A]
    linarith [convolutionWeight_pos, mul_nonneg convolutionWeight_pos.le hC.le]
  refine ⟨A, convolutionWeight_pos.trans_le h₁, m₀, fun i j hm => ?_⟩
  have hi := hdev i j (hm₀.trans_le hm)
  refine ⟨fun y => ⟨(psi_bounds i j y).1, (psi_bounds i j y).2.trans h₁, hmajor i j hm y⟩,
    ?_, psi_fourier i j, ?_⟩
  · rw [psiCoeff_zero]
    exact (mul_le_mul_of_nonneg_left hi convolutionWeight_pos.le).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₂ (by positivity))
  · exact (psi_wiener_le C hC.le i j hi).trans (mul_le_mul_of_nonneg_right h₃ (by positivity))

end Goldbach
