import Goldbach.LinnikWindowsAuxFejer

/-! Fourier expansion and Parseval for the smoothed indicator on the product torus. -/

namespace Goldbach.Linnik.Windows

open Finset MeasureTheory
open scoped Classical

noncomputable section

local instance : IsProbabilityMeasure haar := haarProbability
local instance : IsProbabilityMeasure haar₂ := haar₂Probability

theorem continuous_block (i : ℕ) : Continuous (block i) := by
  unfold block
  exact continuous_finsetSum _ fun k _ =>
    continuous_e.comp (continuous_const.mul continuous_id)

theorem block_periodic (i : ℕ) : Function.Periodic (block i) 1 := by
  intro t
  unfold block
  refine sum_congr rfl fun k _ => ?_
  have h : e ((((2 : ℤ)^k : ℤ) : ℝ) * (t + 1)) =
      e ((((2 : ℤ)^k : ℤ) : ℝ) * t) := e_int_mul_periodic ((2 : ℤ)^k) t
  exact_mod_cast h

private lemma continuous_blocks (i j : ℕ) : Continuous (blocks i j) :=
  (((continuous_block i).comp continuous_fst).add
    ((continuous_block j).comp continuous_snd)).div_const _

private lemma isClosed_region (γ : ℝ) : IsClosed (region γ) := by
  have h : region γ = {z : ℂ | ‖z‖ ≤ 1} ∩
      ⋂ w : {w : ℂ // ‖w‖ = 1}, {z : ℂ | projection w z ^ 2 ≤ γ^2 * moment w z} := by
    ext z
    simp only [region, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
  rw [h]
  refine (isClosed_le continuous_norm continuous_const).inter (isClosed_iInter fun w => ?_)
  exact isClosed_le (by unfold projection; fun_prop) (by unfold moment; fun_prop)

theorem measurable_productBad (i j : ℕ) (γ : ℝ) : MeasurableSet (productBad i j γ) :=
  ((isClosed_region γ).preimage (continuous_blocks i j)).measurableSet.compl

def badIndicator (i j : ℕ) (y : ℝ × ℝ) : ℝ :=
  if y ∈ productBad i j γ₀ then 1 else 0

theorem badIndicator_measurable (i j : ℕ) : Measurable (badIndicator i j) :=
  measurable_const.ite (measurable_productBad i j γ₀) measurable_const

theorem badIndicator_bounds (i j : ℕ) (y : ℝ × ℝ) :
    0 ≤ badIndicator i j y ∧ badIndicator i j y ≤ 1 := by
  unfold badIndicator
  split <;> norm_num

theorem badIndicator_periodic_fst (i j : ℕ) (z : ℝ) :
    Function.Periodic (fun t => badIndicator i j (t, z)) 1 := by
  intro t
  have h : block i (t + 1) = block i t := block_periodic i t
  simp [badIndicator, productBad, Set.mem_ofPred_eq, blocks, h]

theorem badIndicator_periodic_snd (i j : ℕ) (z : ℝ) :
    Function.Periodic (fun t => badIndicator i j (z, t)) 1 := by
  intro t
  have h : block j (t + 1) = block j t := block_periodic j t
  simp [badIndicator, productBad, Set.mem_ofPred_eq, blocks, h]

def kernelProduct (i j : ℕ) (t : ℝ × ℝ) : ℝ :=
  fejerKernel (2^i) t.1 * fejerKernel (2^j) t.2

theorem continuous_kernelProduct (i j : ℕ) : Continuous (kernelProduct i j) :=
  ((continuous_fejer _).comp continuous_fst).mul ((continuous_fejer _).comp continuous_snd)

theorem kernelProduct_bounds (i j : ℕ) (t : ℝ × ℝ) :
    0 ≤ kernelProduct i j t ∧ kernelProduct i j t ≤ (2 : ℝ)^i * (2 : ℝ)^j := by
  unfold kernelProduct
  have h₁ := fejerKernel_nonneg (2^i) t.1
  have h₂ := fejerKernel_nonneg (2^j) t.2
  have hi := fejer_le (2^i) (by positivity) t.1
  have hj := fejer_le (2^j) (by positivity) t.2
  exact ⟨mul_nonneg h₁ h₂, by push_cast at hi hj; gcongr⟩

def convolutionWeight : ℝ := (Real.pi^2 / 4)^2

theorem convolutionWeight_pos : 0 < convolutionWeight := by
  unfold convolutionWeight
  positivity

def convolutionIntegrand (i j : ℕ) (y t : ℝ × ℝ) : ℝ :=
  badIndicator i j (y - t) * kernelProduct i j t

theorem psi_eq_integral (i j : ℕ) (y : ℝ × ℝ) :
    psi i j y = convolutionWeight * ∫ t, convolutionIntegrand i j y t ∂haar₂ := by
  simp only [psi, convolutionWeight, convolutionIntegrand, badIndicator, kernelProduct, mul_assoc]
  rfl

theorem convolutionIntegrand_bounds (i j : ℕ) (y t : ℝ × ℝ) :
    0 ≤ convolutionIntegrand i j y t ∧ convolutionIntegrand i j y t ≤ kernelProduct i j t := by
  have h := badIndicator_bounds i j (y - t)
  have hk := (kernelProduct_bounds i j t).1
  exact ⟨mul_nonneg h.1 hk, (mul_le_mul_of_nonneg_right h.2 hk).trans_eq (one_mul _)⟩

theorem convolutionIntegrand_integrable (i j : ℕ) (y : ℝ × ℝ)
    (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    Integrable (convolutionIntegrand i j y) μ := by
  have hm : Measurable (convolutionIntegrand i j y) :=
    ((badIndicator_measurable i j).comp (measurable_const.sub measurable_id)).mul
      (continuous_kernelProduct i j).measurable
  apply integrable_bounded hm.aestronglyMeasurable
  intro t
  rw [Real.norm_of_nonneg (convolutionIntegrand_bounds i j y t).1]
  exact (convolutionIntegrand_bounds i j y t).2.trans (kernelProduct_bounds i j t).2

theorem psi_bounds (i j : ℕ) (y : ℝ × ℝ) : 0 ≤ psi i j y ∧ psi i j y ≤ convolutionWeight := by
  rw [psi_eq_integral]
  constructor
  · exact mul_nonneg convolutionWeight_pos.le
      (integral_nonneg fun t => (convolutionIntegrand_bounds i j y t).1)
  · have hK : Integrable (kernelProduct i j) haar₂ := by
      apply integrable_bounded (continuous_kernelProduct i j).aestronglyMeasurable
      intro t
      rw [Real.norm_of_nonneg (kernelProduct_bounds i j t).1]
      exact (kernelProduct_bounds i j t).2
    have hmass : ∫ t, kernelProduct i j t ∂haar₂ = 1 := by
      simp [haar₂, kernelProduct, integral_prod_mul, integral_fejer_haar]
    have h := integral_mono (convolutionIntegrand_integrable i j y haar₂) hK
      (fun t => (convolutionIntegrand_bounds i j y t).2)
    rw [hmass] at h
    simpa using mul_le_mul_of_nonneg_left h convolutionWeight_pos.le

private lemma psi_reflect (i j : ℕ) (y : ℝ × ℝ) :
    psi i j y = convolutionWeight *
      ∫ t, badIndicator i j t * kernelProduct i j (y - t) ∂haar₂ := by
  let f (t : ℝ × ℝ) : ℝ := badIndicator i j t * kernelProduct i j (y - t)
  have h₁ (z : ℝ) : Function.Periodic (fun t => f (t, z)) 1 := by
    intro t
    change badIndicator i j (t + 1, z) *
      (fejerKernel (2^i) (y.1 - (t + 1)) * fejerKernel (2^j) (y.2 - z)) = f (t, z)
    have h := badIndicator_periodic_fst i j z t
    change badIndicator i j (t + 1, z) = badIndicator i j (t, z) at h
    rw [h, show y.1 - (t + 1) = (y.1 - t) - 1 by ring, (fejer_periodic _).sub_eq]
    rfl
  have h₂ (z : ℝ) : Function.Periodic (fun t => f (z, t)) 1 := by
    intro t
    change badIndicator i j (z, t + 1) *
      (fejerKernel (2^i) (y.1 - z) * fejerKernel (2^j) (y.2 - (t + 1))) = f (z, t)
    have h := badIndicator_periodic_snd i j z t
    change badIndicator i j (z, t + 1) = badIndicator i j (z, t) at h
    rw [h, show y.2 - (t + 1) = (y.2 - t) - 1 by ring, (fejer_periodic _).sub_eq]
    rfl
  have hf : Integrable f haar₂ := by
    have hm : Measurable f :=
      (badIndicator_measurable i j).mul ((continuous_kernelProduct i j).measurable.comp
        (measurable_const.sub measurable_id))
    apply integrable_bounded hm.aestronglyMeasurable
    intro t
    simp only [f, norm_mul, Real.norm_of_nonneg (badIndicator_bounds i j t).1,
      Real.norm_of_nonneg (kernelProduct_bounds i j (y - t)).1]
    exact (mul_le_mul_of_nonneg_right (badIndicator_bounds i j t).2
      (kernelProduct_bounds i j (y - t)).1).trans (by simpa using (kernelProduct_bounds i j (y - t)).2)
  have heq : (fun t : ℝ × ℝ => f (y.1 - t.1, y.2 - t.2)) = convolutionIntegrand i j y := by
    funext t
    change f (y - t) = convolutionIntegrand i j y t
    simp [f, convolutionIntegrand, sub_sub_cancel]
  have hg : Integrable (fun t : ℝ × ℝ => f (y.1 - t.1, y.2 - t.2)) haar₂ :=
    heq.symm ▸ convolutionIntegrand_integrable i j y haar₂
  have hint := integral_haar₂_reflect y h₁ h₂ hf hg
  rw [heq] at hint
  rw [psi_eq_integral, hint]

def character (p : ℤ × ℤ) (y : ℝ × ℝ) : ℂ :=
  e ((p.1 : ℝ) * y.1 + (p.2 : ℝ) * y.2)

private lemma continuous_character (p : ℤ × ℤ) : Continuous (character p) :=
  continuous_e.comp ((continuous_const.mul continuous_fst).add
    (continuous_const.mul continuous_snd))

private lemma norm_character (p : ℤ × ℤ) (y : ℝ × ℝ) : ‖character p y‖ = 1 :=
  Exc.norm_e _

private lemma character_sub (p : ℤ × ℤ) (y t : ℝ × ℝ) :
    character p (y - t) = character p y * (starRingEnd ℂ) (character p t) := by
  rw [character, character, character, Fourier.conj_e, ← Fourier.e_add]
  congr 1
  change (p.1 : ℝ) * (y.1 - t.1) + (p.2 : ℝ) * (y.2 - t.2) = _
  ring

private lemma integral_character (p : ℤ × ℤ) :
    (∫ y, character p y ∂haar₂) = if p = (0, 0) then 1 else 0 := by
  rcases p with ⟨k, n⟩
  simp only [character, Fourier.e_add, haar₂, Prod.mk.injEq]
  rw [integral_prod_mul (fun t : ℝ => e ((k : ℝ) * t)) (fun t : ℝ => e ((n : ℝ) * t)),
    integral_e_haar, integral_e_haar]
  by_cases hk : k = 0 <;> by_cases hn : n = 0 <;> simp [hk, hn]

private lemma character_orthogonal (p q : ℤ × ℤ) :
    (∫ y, character p y * (starRingEnd ℂ) (character q y) ∂haar₂) =
      if p = q then 1 else 0 := by
  have h (y : ℝ × ℝ) : character p y * (starRingEnd ℂ) (character q y) =
      character (p.1 - q.1, p.2 - q.2) y := by
    simp only [character, Fourier.conj_e, ← Fourier.e_add, Int.cast_sub]
    congr 1
    ring
  simp [h, integral_character, sub_eq_zero, Prod.ext_iff]

private def kernelWeight (i j : ℕ) (p : ℤ × ℤ) : ℝ :=
  fejerW (2^i) p.1 * fejerW (2^j) p.2

private lemma kernelProduct_fourier (i j : ℕ) (t : ℝ × ℝ) :
    (kernelProduct i j t : ℂ) =
      ∑ p ∈ band i ×ˢ band j, (kernelWeight i j p : ℂ) * character p t := by
  rw [kernelProduct, Complex.ofReal_mul, fejer_fourier, fejer_fourier, sum_mul_sum, sum_product]
  refine sum_congr rfl fun k _ => sum_congr rfl fun n _ => ?_
  simp only [kernelWeight, character, Fourier.e_add, Complex.ofReal_mul]
  ring

private def indicatorCoeff (i j : ℕ) (p : ℤ × ℤ) : ℂ :=
  ∫ t, (badIndicator i j t : ℂ) * (starRingEnd ℂ) (character p t) ∂haar₂

private lemma indicatorCoeff_integrable (i j : ℕ) (p : ℤ × ℤ) :
    Integrable (fun t => (badIndicator i j t : ℂ) * (starRingEnd ℂ) (character p t)) haar₂ := by
  have hm : Measurable (fun t => (badIndicator i j t : ℂ) * (starRingEnd ℂ) (character p t)) :=
    (Complex.continuous_ofReal.measurable.comp (badIndicator_measurable i j)).mul
      (Complex.continuous_conj.comp (continuous_character p)).measurable
  apply integrable_bounded hm.aestronglyMeasurable (C := 1)
  intro t
  simpa [norm_mul, norm_character, Real.norm_of_nonneg (badIndicator_bounds i j t).1]
    using (badIndicator_bounds i j t).2

private def weightedCoeff (i j : ℕ) (p : ℤ × ℤ) : ℂ :=
  ((convolutionWeight * kernelWeight i j p : ℝ) : ℂ) * indicatorCoeff i j p

private lemma psi_eq_weighted_sum (i j : ℕ) (y : ℝ × ℝ) :
    (psi i j y : ℂ) = ∑ p ∈ band i ×ˢ band j, weightedCoeff i j p * character p y := by
  rw [psi_reflect, Complex.ofReal_mul, ← integral_complex_ofReal]
  let c (p : ℤ × ℤ) : ℂ := (kernelWeight i j p : ℂ) * character p y
  have h (t : ℝ × ℝ) : ((badIndicator i j t * kernelProduct i j (y - t) : ℝ) : ℂ) =
      ∑ p ∈ band i ×ˢ band j, c p * ((badIndicator i j t : ℂ) * (starRingEnd ℂ) (character p t)) := by
    rw [Complex.ofReal_mul, kernelProduct_fourier, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [character_sub]
    unfold c
    ring
  simp only [h, integral_finsetSum (band i ×ˢ band j)
    (fun p _ => (indicatorCoeff_integrable i j p).const_mul (c p)), integral_const_mul, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [c, weightedCoeff, indicatorCoeff, Complex.ofReal_mul]
  ring

private lemma psiCoeff_character (i j : ℕ) (p : ℤ × ℤ) :
    psiCoeff i j p.1 p.2 =
      ∫ y, (psi i j y : ℂ) * (starRingEnd ℂ) (character p y) ∂haar₂ := by
  unfold psiCoeff
  apply integral_congr_ae
  filter_upwards [] with y
  rw [character, Fourier.conj_e]
  congr 2
  ring

private lemma psiCoeff_eq_weighted (i j : ℕ) (p : ℤ × ℤ) (hp : p ∈ band i ×ˢ band j) :
    psiCoeff i j p.1 p.2 = weightedCoeff i j p := by
  rw [psiCoeff_character]
  simp only [psi_eq_weighted_sum, sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, character_orthogonal]
    rw [sum_eq_single_of_mem p hp]
    · simp
    · intro q _ hqp
      simp [hqp]
  · intro q _
    have hc : Continuous (fun y => weightedCoeff i j q *
        (character q y * (starRingEnd ℂ) (character p y))) :=
      continuous_const.mul ((continuous_character q).mul
        (Complex.continuous_conj.comp (continuous_character p)))
    apply integrable_bounded hc.aestronglyMeasurable (C := ‖weightedCoeff i j q‖)
    intro y
    simp [norm_character]

private lemma psi_fourier_product (i j : ℕ) (y : ℝ × ℝ) :
    (psi i j y : ℂ) =
      ∑ p ∈ band i ×ˢ band j, psiCoeff i j p.1 p.2 * character p y := by
  rw [psi_eq_weighted_sum]
  exact sum_congr rfl fun p hp => by rw [psiCoeff_eq_weighted i j p hp]

theorem psi_fourier (i j : ℕ) (y : ℝ × ℝ) :
    (psi i j y : ℂ) = ∑ k ∈ band i, ∑ n ∈ band j,
      psiCoeff i j k n * e ((k : ℝ)*y.1 + (n : ℝ)*y.2) := by
  simpa only [sum_product, character] using psi_fourier_product i j y

theorem psi_integral (i j : ℕ) : (∫ y, psi i j y ∂haar₂) = (psiCoeff i j 0 0).re := by
  simp [psiCoeff, e_zero, integral_complex_ofReal]

theorem psiCoeff_zero (i j : ℕ) :
    (psiCoeff i j 0 0).re = convolutionWeight * haar₂.real (productBad i j γ₀) := by
  have hp : ((0, 0) : ℤ × ℤ) ∈ band i ×ˢ band j := mem_product.mpr ⟨band_zero i, band_zero j⟩
  have h := psiCoeff_eq_weighted i j (0, 0) hp
  change psiCoeff i j 0 0 = weightedCoeff i j (0, 0) at h
  have hI : (∫ t, badIndicator i j t ∂haar₂) = haar₂.real (productBad i j γ₀) :=
    integral_indicator_one (measurable_productBad i j γ₀)
  rw [h]
  simp [weightedCoeff, kernelWeight, fejerW, indicatorCoeff, character, e_zero,
    integral_complex_ofReal, hI, ← Complex.ofReal_mul]

theorem continuous_psi (i j : ℕ) : Continuous (psi i j) := by
  have h (t : ℝ × ℝ) : psi i j t =
      (∑ p ∈ band i ×ˢ band j, psiCoeff i j p.1 p.2 * character p t).re := by
    rw [← psi_fourier_product, Complex.ofReal_re]
  rw [funext h]
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun p _ =>
    continuous_const.mul (continuous_character p))

theorem psi_parseval (i j : ℕ) :
    (∫ y, psi i j y ^ 2 ∂haar₂) = ∑ p ∈ band i ×ˢ band j, ‖psiCoeff i j p.1 p.2‖ ^ 2 := by
  let a (p : ℤ × ℤ) := psiCoeff i j p.1 p.2
  let f (y : ℝ × ℝ) : ℂ := psi i j y
  have hc : Continuous f := Complex.continuous_ofReal.comp (continuous_psi i j)
  have hcoeff (p : ℤ × ℤ) :
      (∫ y, f y * character p y ∂haar₂) = (starRingEnd ℂ) (a p) := by
    change _ = (starRingEnd ℂ) (psiCoeff i j p.1 p.2)
    rw [psiCoeff_character]
    simpa [f, map_mul] using
      (integral_conj (f := fun y => f y * (starRingEnd ℂ) (character p y)))
  have hf (y : ℝ × ℝ) : f y * f y =
      ∑ p ∈ band i ×ˢ band j, a p * (f y * character p y) := by
    have hy : f y = ∑ p ∈ band i ×ˢ band j, a p * character p y := psi_fourier_product i j y
    conv_lhs => arg 2; rw [hy]
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by dsimp [a]; ring
  have hint (p : ℤ × ℤ) : Integrable (fun y => a p * (f y * character p y)) haar₂ := by
    have hp : Continuous (fun y => a p * (f y * character p y)) :=
      continuous_const.mul (hc.mul (continuous_character p))
    apply integrable_bounded hp.aestronglyMeasurable (C := ‖a p‖ * convolutionWeight)
    intro y
    simp only [norm_mul, norm_character, mul_one, f, Complex.norm_real,
      Real.norm_of_nonneg (psi_bounds i j y).1]
    exact mul_le_mul_of_nonneg_left (psi_bounds i j y).2 (norm_nonneg _)
  have hsq (y : ℝ × ℝ) : ((psi i j y ^ 2 : ℝ) : ℂ) = f y * f y := by
    simp [f, pow_two]
  calc
    (∫ y, psi i j y ^ 2 ∂haar₂) = (∫ y, f y * f y ∂haar₂).re := by
      simp_rw [← hsq, integral_complex_ofReal, Complex.ofReal_re]
    _ = (∑ p ∈ band i ×ˢ band j, a p * (starRingEnd ℂ) (a p)).re := by
      simp_rw [hf, integral_finsetSum (band i ×ˢ band j) (fun p _ => hint p), integral_const_mul, hcoeff]
    _ = _ := by simp [a, Complex.re_sum, Complex.mul_conj', ← Complex.ofReal_pow]

end

end Goldbach.Linnik.Windows
