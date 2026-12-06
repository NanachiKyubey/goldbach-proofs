import Goldbach.LinnikWindowsAuxProduct

/-!
# Module 4W (auxiliary): the smoothed indicator of a periodic set on the product torus

Generic port of `LinnikWindowsAuxProduct` and of the product part of `LinnikWindowsAuxMajor`:
the set `productBad i j γ₀` is replaced by an arbitrary measurable set `B ⊆ ℝ × ℝ` that is
1-periodic in each variable (`TSet B`), and the Fourier expansion, Parseval identity and Wiener
bound of the smoothed indicator are proved once for all such sets. The two kernels and the
constant `convolutionWeight = (π²/4)²` of the K = 4 module are reused (public declarations of
`LinnikWindowsAuxProduct`); the K = 4 `psi` is the case `B = productBad i j γ₀`.
-/

namespace Goldbach.Linnik4.Win

open Finset MeasureTheory Goldbach.Linnik Goldbach.Linnik.Windows
open scoped Classical

noncomputable section

local instance : IsProbabilityMeasure haar := haarProbability
local instance : IsProbabilityMeasure haar₂ := haar₂Probability

/-- A measurable subset of the torus, periodic in each variable. -/
structure TSet (B : Set (ℝ × ℝ)) : Prop where
  meas : MeasurableSet B
  perFst : ∀ z t : ℝ, (t + 1, z) ∈ B ↔ (t, z) ∈ B
  perSnd : ∀ z t : ℝ, (z, t + 1) ∈ B ↔ (z, t) ∈ B

def ind (B : Set (ℝ × ℝ)) (y : ℝ × ℝ) : ℝ := if y ∈ B then 1 else 0

theorem ind_measurable {B : Set (ℝ × ℝ)} (hB : TSet B) : Measurable (ind B) :=
  measurable_const.ite hB.meas measurable_const

theorem ind_bounds (B : Set (ℝ × ℝ)) (y : ℝ × ℝ) : 0 ≤ ind B y ∧ ind B y ≤ 1 := by
  unfold ind
  split <;> norm_num

theorem ind_periodic_fst {B : Set (ℝ × ℝ)} (hB : TSet B) (z : ℝ) :
    Function.Periodic (fun t => ind B (t, z)) 1 := by
  intro t
  simp only [ind, hB.perFst z t]

theorem ind_periodic_snd {B : Set (ℝ × ℝ)} (hB : TSet B) (z : ℝ) :
    Function.Periodic (fun t => ind B (z, t)) 1 := by
  intro t
  simp only [ind, hB.perSnd z t]

/-- The integrand of the smoothing: indicator of `y - t` times the product Fejér kernel. -/
def cint (B : Set (ℝ × ℝ)) (i j : ℕ) (y t : ℝ × ℝ) : ℝ := ind B (y - t) * kernelProduct i j t

/-- The smoothed indicator of `B`, `(π²/4)² (1_B * K_i ⊗ K_j)`. -/
def smooth (B : Set (ℝ × ℝ)) (i j : ℕ) (y : ℝ × ℝ) : ℝ :=
  convolutionWeight * ∫ t, cint B i j y t ∂haar₂

/-- Its Fourier coefficients. -/
def smoothCoeff (B : Set (ℝ × ℝ)) (i j : ℕ) (k l : ℤ) : ℂ :=
  ∫ y, (smooth B i j y : ℂ) * e (-(k : ℝ)*y.1 - (l : ℝ)*y.2) ∂haar₂

theorem cint_bounds (B : Set (ℝ × ℝ)) (i j : ℕ) (y t : ℝ × ℝ) :
    0 ≤ cint B i j y t ∧ cint B i j y t ≤ kernelProduct i j t := by
  have h := ind_bounds B (y - t)
  have hk := (kernelProduct_bounds i j t).1
  exact ⟨mul_nonneg h.1 hk, (mul_le_mul_of_nonneg_right h.2 hk).trans_eq (one_mul _)⟩

theorem cint_integrable {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) (y : ℝ × ℝ)
    (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    Integrable (cint B i j y) μ := by
  have hm : Measurable (cint B i j y) :=
    ((ind_measurable hB).comp (measurable_const.sub measurable_id)).mul
      (continuous_kernelProduct i j).measurable
  apply integrable_bounded hm.aestronglyMeasurable
  intro t
  rw [Real.norm_of_nonneg (cint_bounds B i j y t).1]
  exact (cint_bounds B i j y t).2.trans (kernelProduct_bounds i j t).2

theorem smooth_bounds {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) (y : ℝ × ℝ) :
    0 ≤ smooth B i j y ∧ smooth B i j y ≤ convolutionWeight := by
  unfold smooth
  constructor
  · exact mul_nonneg convolutionWeight_pos.le
      (integral_nonneg fun t => (cint_bounds B i j y t).1)
  · have hK : Integrable (kernelProduct i j) haar₂ := by
      apply integrable_bounded (continuous_kernelProduct i j).aestronglyMeasurable
      intro t
      rw [Real.norm_of_nonneg (kernelProduct_bounds i j t).1]
      exact (kernelProduct_bounds i j t).2
    have hmass : ∫ t, kernelProduct i j t ∂haar₂ = 1 := by
      simp [haar₂, kernelProduct, integral_prod_mul, integral_fejer_haar]
    have h := integral_mono (cint_integrable hB i j y haar₂) hK
      (fun t => (cint_bounds B i j y t).2)
    rw [hmass] at h
    simpa using mul_le_mul_of_nonneg_left h convolutionWeight_pos.le

private lemma smooth_reflect {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) (y : ℝ × ℝ) :
    smooth B i j y = convolutionWeight *
      ∫ t, ind B t * kernelProduct i j (y - t) ∂haar₂ := by
  let f (t : ℝ × ℝ) : ℝ := ind B t * kernelProduct i j (y - t)
  have h₁ (z : ℝ) : Function.Periodic (fun t => f (t, z)) 1 := by
    intro t
    change ind B (t + 1, z) *
      (fejerKernel (2^i) (y.1 - (t + 1)) * fejerKernel (2^j) (y.2 - z)) = f (t, z)
    have h := ind_periodic_fst hB z t
    change ind B (t + 1, z) = ind B (t, z) at h
    rw [h, show y.1 - (t + 1) = (y.1 - t) - 1 by ring, (fejer_periodic _).sub_eq]
    rfl
  have h₂ (z : ℝ) : Function.Periodic (fun t => f (z, t)) 1 := by
    intro t
    change ind B (z, t + 1) *
      (fejerKernel (2^i) (y.1 - z) * fejerKernel (2^j) (y.2 - (t + 1))) = f (z, t)
    have h := ind_periodic_snd hB z t
    change ind B (z, t + 1) = ind B (z, t) at h
    rw [h, show y.2 - (t + 1) = (y.2 - t) - 1 by ring, (fejer_periodic _).sub_eq]
    rfl
  have hf : Integrable f haar₂ := by
    have hm : Measurable f :=
      (ind_measurable hB).mul ((continuous_kernelProduct i j).measurable.comp
        (measurable_const.sub measurable_id))
    apply integrable_bounded hm.aestronglyMeasurable
    intro t
    simp only [f, norm_mul, Real.norm_of_nonneg (ind_bounds B t).1,
      Real.norm_of_nonneg (kernelProduct_bounds i j (y - t)).1]
    exact (mul_le_mul_of_nonneg_right (ind_bounds B t).2
      (kernelProduct_bounds i j (y - t)).1).trans (by simpa using (kernelProduct_bounds i j (y - t)).2)
  have heq : (fun t : ℝ × ℝ => f (y.1 - t.1, y.2 - t.2)) = cint B i j y := by
    funext t
    change f (y - t) = cint B i j y t
    simp [f, cint, sub_sub_cancel]
  have hg : Integrable (fun t : ℝ × ℝ => f (y.1 - t.1, y.2 - t.2)) haar₂ :=
    heq.symm ▸ cint_integrable hB i j y haar₂
  have hint := integral_haar₂_reflect y h₁ h₂ hf hg
  rw [heq] at hint
  unfold smooth
  rw [hint]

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

private def indicatorCoeff (B : Set (ℝ × ℝ)) (p : ℤ × ℤ) : ℂ :=
  ∫ t, (ind B t : ℂ) * (starRingEnd ℂ) (character p t) ∂haar₂

private lemma indicatorCoeff_integrable {B : Set (ℝ × ℝ)} (hB : TSet B) (p : ℤ × ℤ) :
    Integrable (fun t => (ind B t : ℂ) * (starRingEnd ℂ) (character p t)) haar₂ := by
  have hm : Measurable (fun t => (ind B t : ℂ) * (starRingEnd ℂ) (character p t)) :=
    (Complex.continuous_ofReal.measurable.comp (ind_measurable hB)).mul
      (Complex.continuous_conj.comp (continuous_character p)).measurable
  apply integrable_bounded hm.aestronglyMeasurable (C := 1)
  intro t
  simpa [norm_mul, norm_character, Real.norm_of_nonneg (ind_bounds B t).1]
    using (ind_bounds B t).2

private def weightedCoeff (B : Set (ℝ × ℝ)) (i j : ℕ) (p : ℤ × ℤ) : ℂ :=
  ((convolutionWeight * kernelWeight i j p : ℝ) : ℂ) * indicatorCoeff B p

private lemma smooth_eq_weighted_sum {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) (y : ℝ × ℝ) :
    (smooth B i j y : ℂ) = ∑ p ∈ band i ×ˢ band j, weightedCoeff B i j p * character p y := by
  rw [smooth_reflect hB, Complex.ofReal_mul, ← integral_complex_ofReal]
  let c (p : ℤ × ℤ) : ℂ := (kernelWeight i j p : ℂ) * character p y
  have h (t : ℝ × ℝ) : ((ind B t * kernelProduct i j (y - t) : ℝ) : ℂ) =
      ∑ p ∈ band i ×ˢ band j, c p * ((ind B t : ℂ) * (starRingEnd ℂ) (character p t)) := by
    rw [Complex.ofReal_mul, kernelProduct_fourier, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [character_sub]
    unfold c
    ring
  simp only [h, integral_finsetSum (band i ×ˢ band j)
    (fun p _ => (indicatorCoeff_integrable hB p).const_mul (c p)), integral_const_mul, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [c, weightedCoeff, indicatorCoeff, Complex.ofReal_mul]
  ring

private lemma smoothCoeff_character (B : Set (ℝ × ℝ)) (i j : ℕ) (p : ℤ × ℤ) :
    smoothCoeff B i j p.1 p.2 =
      ∫ y, (smooth B i j y : ℂ) * (starRingEnd ℂ) (character p y) ∂haar₂ := by
  unfold smoothCoeff
  apply integral_congr_ae
  filter_upwards [] with y
  rw [character, Fourier.conj_e]
  congr 2
  ring

private lemma smoothCoeff_eq_weighted {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) (p : ℤ × ℤ)
    (hp : p ∈ band i ×ˢ band j) :
    smoothCoeff B i j p.1 p.2 = weightedCoeff B i j p := by
  rw [smoothCoeff_character]
  simp only [smooth_eq_weighted_sum hB, sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, character_orthogonal]
    rw [sum_eq_single_of_mem p hp]
    · simp
    · intro q _ hqp
      simp [hqp]
  · intro q _
    have hc : Continuous (fun y => weightedCoeff B i j q *
        (character q y * (starRingEnd ℂ) (character p y))) :=
      continuous_const.mul ((continuous_character q).mul
        (Complex.continuous_conj.comp (continuous_character p)))
    apply integrable_bounded hc.aestronglyMeasurable (C := ‖weightedCoeff B i j q‖)
    intro y
    simp [norm_character]

private lemma smooth_fourier_product {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) (y : ℝ × ℝ) :
    (smooth B i j y : ℂ) =
      ∑ p ∈ band i ×ˢ band j, smoothCoeff B i j p.1 p.2 * character p y := by
  rw [smooth_eq_weighted_sum hB]
  exact sum_congr rfl fun p hp => by rw [smoothCoeff_eq_weighted hB i j p hp]

/-- The Fourier expansion of the smoothed indicator (the shape of `lk_product_window`). -/
theorem smooth_fourier {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) (y : ℝ × ℝ) :
    (smooth B i j y : ℂ) = ∑ k ∈ band i, ∑ n ∈ band j,
      smoothCoeff B i j k n * e ((k : ℝ)*y.1 + (n : ℝ)*y.2) := by
  simpa only [sum_product, character] using smooth_fourier_product hB i j y

theorem smooth_integral (B : Set (ℝ × ℝ)) (i j : ℕ) :
    (∫ y, smooth B i j y ∂haar₂) = (smoothCoeff B i j 0 0).re := by
  simp [smoothCoeff, e_zero, integral_complex_ofReal]

theorem smoothCoeff_zero {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) :
    (smoothCoeff B i j 0 0).re = convolutionWeight * haar₂.real B := by
  have hp : ((0, 0) : ℤ × ℤ) ∈ band i ×ˢ band j := mem_product.mpr ⟨band_zero i, band_zero j⟩
  have h := smoothCoeff_eq_weighted hB i j (0, 0) hp
  change smoothCoeff B i j 0 0 = weightedCoeff B i j (0, 0) at h
  have hI : (∫ t, ind B t ∂haar₂) = haar₂.real B :=
    integral_indicator_one hB.meas
  rw [h]
  simp [weightedCoeff, kernelWeight, fejerW, indicatorCoeff, character, e_zero,
    integral_complex_ofReal, hI, ← Complex.ofReal_mul]

theorem continuous_smooth {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) :
    Continuous (smooth B i j) := by
  have h (t : ℝ × ℝ) : smooth B i j t =
      (∑ p ∈ band i ×ˢ band j, smoothCoeff B i j p.1 p.2 * character p t).re := by
    rw [← smooth_fourier_product hB, Complex.ofReal_re]
  rw [funext h]
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun p _ =>
    continuous_const.mul (continuous_character p))

theorem smooth_parseval {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) :
    (∫ y, smooth B i j y ^ 2 ∂haar₂) = ∑ p ∈ band i ×ˢ band j, ‖smoothCoeff B i j p.1 p.2‖ ^ 2 := by
  let a (p : ℤ × ℤ) := smoothCoeff B i j p.1 p.2
  let f (y : ℝ × ℝ) : ℂ := smooth B i j y
  have hc : Continuous f := Complex.continuous_ofReal.comp (continuous_smooth hB i j)
  have hcoeff (p : ℤ × ℤ) :
      (∫ y, f y * character p y ∂haar₂) = (starRingEnd ℂ) (a p) := by
    change _ = (starRingEnd ℂ) (smoothCoeff B i j p.1 p.2)
    rw [smoothCoeff_character]
    simpa [f, map_mul] using
      (integral_conj (f := fun y => f y * (starRingEnd ℂ) (character p y)))
  have hf (y : ℝ × ℝ) : f y * f y =
      ∑ p ∈ band i ×ˢ band j, a p * (f y * character p y) := by
    have hy : f y = ∑ p ∈ band i ×ˢ band j, a p * character p y := smooth_fourier_product hB i j y
    conv_lhs => arg 2; rw [hy]
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by dsimp [a]; ring
  have hint (p : ℤ × ℤ) : Integrable (fun y => a p * (f y * character p y)) haar₂ := by
    have hp : Continuous (fun y => a p * (f y * character p y)) :=
      continuous_const.mul (hc.mul (continuous_character p))
    apply integrable_bounded hp.aestronglyMeasurable (C := ‖a p‖ * convolutionWeight)
    intro y
    simp only [norm_mul, norm_character, mul_one, f, Complex.norm_real,
      Real.norm_of_nonneg (smooth_bounds hB i j y).1]
    exact mul_le_mul_of_nonneg_left (smooth_bounds hB i j y).2 (norm_nonneg _)
  have hsq (y : ℝ × ℝ) : ((smooth B i j y ^ 2 : ℝ) : ℂ) = f y * f y := by
    simp [f, pow_two]
  calc
    (∫ y, smooth B i j y ^ 2 ∂haar₂) = (∫ y, f y * f y ∂haar₂).re := by
      simp_rw [← hsq, integral_complex_ofReal, Complex.ofReal_re]
    _ = (∑ p ∈ band i ×ˢ band j, a p * (starRingEnd ℂ) (a p)).re := by
      simp_rw [hf, integral_finsetSum (band i ×ˢ band j) (fun p _ => hint p), integral_const_mul,
        hcoeff]
    _ = _ := by simp [a, Complex.re_sum, Complex.mul_conj', ← Complex.ofReal_pow]

/-! ### Thickening by the central lobes and the product Wiener estimate -/

private lemma cint_periodic_fst {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) (y : ℝ × ℝ) (z : ℝ) :
    Function.Periodic (fun t => cint B i j y (t, z)) 1 := by
  intro t
  have hB' : ind B ((y.1 - t) - 1, y.2 - z) = ind B (y.1 - t, y.2 - z) :=
    (ind_periodic_fst hB (y.2 - z)).sub_eq (y.1 - t)
  have hK : fejerKernel (2^i) (t + 1) = fejerKernel (2^i) t := fejer_periodic _ t
  change ind B (y.1 - (t + 1), y.2 - z) *
    (fejerKernel (2^i) (t + 1) * fejerKernel (2^j) z) =
      ind B (y.1 - t, y.2 - z) * (fejerKernel (2^i) t * fejerKernel (2^j) z)
  rw [show y.1 - (t + 1) = (y.1 - t) - 1 by ring, hB', hK]

private lemma cint_periodic_snd {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) (y : ℝ × ℝ) (z : ℝ) :
    Function.Periodic (fun t => cint B i j y (z, t)) 1 := by
  intro t
  have hB' : ind B (y.1 - z, (y.2 - t) - 1) = ind B (y.1 - z, y.2 - t) :=
    (ind_periodic_snd hB (y.1 - z)).sub_eq (y.2 - t)
  have hK : fejerKernel (2^j) (t + 1) = fejerKernel (2^j) t := fejer_periodic _ t
  change ind B (y.1 - z, y.2 - (t + 1)) *
    (fejerKernel (2^i) z * fejerKernel (2^j) (t + 1)) =
      ind B (y.1 - z, y.2 - t) * (fejerKernel (2^i) z * fejerKernel (2^j) t)
  rw [show y.2 - (t + 1) = (y.2 - t) - 1 by ring, hB', hK]

private lemma central_integral (i : ℕ) :
    (∫ t in centralInterval (2^i), fejerKernel (2^i) t ∂centeredHaar) =
      ∫ t in centralInterval (2^i), fejerKernel (2^i) t := by
  unfold centeredHaar
  rw [Measure.restrict_restrict_of_subset (centralInterval_subset (2^i) (by positivity))]

/-- If the whole central rectangle of `y` is in `B`, the smoothing at `y` is at least one. -/
theorem smooth_ge_one_of_central {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) (y : ℝ × ℝ)
    (hbad : ∀ t : ℝ × ℝ, t.1 ∈ centralInterval (2^i) → t.2 ∈ centralInterval (2^j) →
      y - t ∈ B) : 1 ≤ smooth B i j y := by
  let rect := centralInterval (2^i) ×ˢ centralInterval (2^j)
  have hrect : MeasurableSet rect := measurableSet_Ico.prod measurableSet_Ico
  have hf := cint_integrable hB i j y centeredHaar₂
  have hcenter := integral_haar₂_center (cint_periodic_fst hB i j y) (cint_periodic_snd hB i j y)
    (cint_integrable hB i j y haar₂) hf
  have hK : (∫ t in rect, kernelProduct i j t ∂centeredHaar₂) =
      (∫ t in centralInterval (2^i), fejerKernel (2^i) t) *
        ∫ t in centralInterval (2^j), fejerKernel (2^j) t := by
    unfold rect kernelProduct centeredHaar₂
    rw [setIntegral_prod_mul (fejerKernel (2^i)) (fejerKernel (2^j)), central_integral,
      central_integral]
  have hbound : (4 / Real.pi^2)^2 ≤ ∫ t, cint B i j y t ∂centeredHaar₂ := by
    calc
      _ ≤ ∫ t in rect, kernelProduct i j t ∂centeredHaar₂ := by
        rw [hK, pow_two]
        exact mul_le_mul (central_fejer_mass _ (by positivity)) (central_fejer_mass _ (by positivity))
          (by positivity) (integral_nonneg fun _ => fejerKernel_nonneg _ _)
      _ = ∫ t in rect, cint B i j y t ∂centeredHaar₂ := by
        apply setIntegral_congr_fun hrect
        intro t ht
        have hb := hbad t ht.1 ht.2
        simp [cint, ind, hb]
      _ ≤ _ := setIntegral_le_integral hf (Filter.Eventually.of_forall fun t =>
        (cint_bounds B i j y t).1)
  unfold smooth
  rw [hcenter]
  calc
    1 = convolutionWeight * (4 / Real.pi^2)^2 := by
      unfold convolutionWeight
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound convolutionWeight_pos.le

private lemma band_card_le (m : ℕ) : ((band m).card : ℝ) ≤ 2 * (2 : ℝ)^m := by
  have hp : 0 < (2 : ℤ)^m := by positivity
  have h : ((band m).card : ℤ) ≤ 2 * (2 : ℤ)^m := by
    rw [band, Int.card_Ioo_of_lt _ _ (by omega : -((2 : ℤ)^m) < (2 : ℤ)^m)]
    omega
  exact_mod_cast h

private lemma smooth_l2_le {B : Set (ℝ × ℝ)} (hB : TSet B) (i j : ℕ) :
    (∫ y, smooth B i j y ^ 2 ∂haar₂) ≤ convolutionWeight * (smoothCoeff B i j 0 0).re := by
  rw [← smooth_integral, ← integral_const_mul]
  have hInt : Integrable (smooth B i j) haar₂ := by
    apply integrable_bounded (continuous_smooth hB i j).aestronglyMeasurable
    intro t
    simpa only [Real.norm_of_nonneg (smooth_bounds hB i j t).1] using (smooth_bounds hB i j t).2
  have hSq : Integrable (fun y => smooth B i j y ^ 2) haar₂ := by
    apply integrable_bounded ((continuous_smooth hB i j).pow 2).aestronglyMeasurable
      (C := convolutionWeight^2)
    intro y
    change ‖smooth B i j y ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (smooth_bounds hB i j y).1 (smooth_bounds hB i j y).2 2
  apply integral_mono hSq (hInt.const_mul convolutionWeight)
  intro y
  simpa [pow_two] using mul_le_mul_of_nonneg_right (smooth_bounds hB i j y).2
    (smooth_bounds hB i j y).1

/-- The Wiener norm of the smoothed indicator from the measure of the set. -/
theorem smooth_wiener_le {B : Set (ℝ × ℝ)} (hB : TSet B) (C : ℝ) (hC : 0 ≤ C) (i j : ℕ)
    (hdev : haar₂.real B ≤ C * (2 : ℝ)^(-rate*(i+j : ℕ))) :
    (∑ k ∈ band i, ∑ n ∈ band j, ‖smoothCoeff B i j k n‖) ≤
      2 * Real.sqrt (convolutionWeight^2 * C) * (2 : ℝ)^((1-rate)*(i+j : ℕ)/2) := by
  let S := band i ×ˢ band j
  let v (p : ℤ × ℤ) := ‖smoothCoeff B i j p.1 p.2‖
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
    change (∑ p ∈ band i ×ˢ band j, ‖smoothCoeff B i j p.1 p.2‖ ^ 2) ≤ W * R
    rw [← smooth_parseval hB]
    refine (smooth_l2_le hB i j).trans ?_
    rw [smoothCoeff_zero hB]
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

end Goldbach.Linnik4.Win
