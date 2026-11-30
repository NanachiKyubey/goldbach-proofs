import GBLinnikPolygonRational

namespace GBLinnikPolygon.Shell
open Enclosure Rational GBLinnikFourier GBLinnikSlabs GBLinnikMinor GBLinnikCircle GBLinnikWeights GBLinnikBudget

/-- Translate the numerical certificate to the `excess` quantity expected by
`GBLinnikMinor.layer_cake_pointwise`. The measure of the complement is separate. -/
theorem shell_of_certificate {ι : Type*} [Fintype ι] (hs : ι → RH) (zs : ι → Cert ι)
    (N d n : ℕ) (hd : d ≤ 10) (hn : 0 < n) (H B : ℚ) (H₀ t : ℝ)
    (hH : 0 ≤ H) (hlo : ∃ i, (hs i).b < 0) (hhi : ∃ i, 0 < (hs i).b)
    (hrow : ∀ i, RowChecks hs i (zs i) (10-d) d n (H^2) B)
    (hv : let z := shiftSpectrum (slab N) t
      inside (fun i => (hs i).real) ⟨z.re,z.im⟩)
    (hz₁ : ‖shiftSpectrum (slab N) t‖ ≤ 1)
    (hz₂ : ‖shiftSpectrum (slab N) t-(1/5:ℂ)‖ ≤ (4/5:ℝ)) :
    excess N d H₀ t ≤ (B:ℝ) * max 0 ((H:ℝ)-H₀) := by
  let z := shiftSpectrum (slab N) t
  have hh := checking hs zs (10-d) d n hn (H^2) B z.re z.im hlo hhi hv hrow
  have hHr : (0:ℝ) ≤ H := by exact_mod_cast hH
  have h := complex_of_clipped (10-d) d z H B hHr hz₁ hz₂ (by simpa using hh)
  have hpoly : ‖shiftedPolynomial d z‖ ≤ ‖z‖^2 * (H:ℝ) := by
    unfold shiftedPolynomial
    have hn : 12-d = 2+(10-d) := by omega
    rw [hn,pow_add,mul_assoc,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left h.1 (by positivity)
  have hB : (0:ℝ) ≤ B := (sq_nonneg _).trans h.2
  have hK : 0 ≤ max 0 ((H:ℝ)-H₀) := le_max_left _ _
  unfold excess
  apply max_le (mul_nonneg hB hK)
  change ‖shiftedPolynomial d z‖ - H₀ * ‖z‖^2 ≤ _
  calc
    _ ≤ ‖z‖^2 * ((H:ℝ)-H₀) := by linarith
    _ ≤ ‖z‖^2 * max 0 ((H:ℝ)-H₀) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right h.2 hK

end GBLinnikPolygon.Shell
#print axioms GBLinnikPolygon.Shell.shell_of_certificate

namespace GBLinnikPolygon.Shell
open Enclosure Rational GBLinnikFourier GBLinnikSlabs GBLinnikMinor GBLinnikCircle GBLinnikWeights GBLinnikBudget
open Finset MeasureTheory

def bad (N n j : ℕ) {ι : Type*} (hs : ℕ → ι → RH) : Set ℝ :=
  if j < n then {t | let z := shiftSpectrum (slab N) t
    ¬ inside (fun i => (hs j i).real) ⟨z.re,z.im⟩} else ∅

theorem bad_measurable (N n j : ℕ) {ι : Type*} (hs : ℕ → ι → RH) :
    MeasurableSet (bad N n j hs) := by
  unfold bad
  split_ifs
  · have h : ∀ i : ι, IsClosed {t : ℝ |
        eval (hs j i).real ⟨(shiftSpectrum (slab N) t).re,(shiftSpectrum (slab N) t).im⟩ ≤
        (hs j i).real.c} := by
      intro i
      have hc := shiftSpectrum_cont (slab N)
      apply isClosed_le
      · unfold eval
        simp only
        fun_prop
      · exact continuous_const
    have he : {t : ℝ | let z := shiftSpectrum (slab N) t
        ¬ inside (fun i => (hs j i).real) ⟨z.re,z.im⟩} =
        (⋂ i : ι, {t : ℝ |
          eval (hs j i).real ⟨(shiftSpectrum (slab N) t).re,(shiftSpectrum (slab N) t).im⟩ ≤
          (hs j i).real.c})ᶜ := by ext t; simp [inside]
    exact he ▸ (isClosed_iInter h).measurableSet.compl
  · exact MeasurableSet.empty

theorem from_polygons (N d n m : ℕ) (hL : 4 ≤ slab N) (hd : d ≤ 10) (hm : 0 < m)
    {ι : Type*} [Fintype ι] (hs : ℕ → ι → RH) (zs : ℕ → ι → Cert ι)
    (H B : ℕ → ℚ) (H₀ : ℝ) (E eps : ℕ → ℝ) {s : Set ℝ} (hS : MeasurableSet s)
    (hH : ∀ j < n, 0 ≤ H j)
    (hlo : ∀ j < n, ∃ i, (hs j i).b < 0) (hhi : ∀ j < n, ∃ i, 0 < (hs j i).b)
    (hrow : ∀ j < n, ∀ i, RowChecks (hs j) i (zs j i) (10-d) d m ((H j)^2) (B j))
    (hstart : E 0 = 0) (hmono : Monotone E)
    (henv : ∀ j < n, (B j:ℝ) * max 0 ((H j:ℝ)-H₀) ≤ E j)
    (htop : max 0 (1-H₀) ≤ E n)
    {S₂ : ℝ} (hS₂ : 0 ≤ S₂)
    (hsup : ∀ t ∈ s, ‖primeSpectrum N ArithmeticFunction.vonMangoldt t‖^2 ≤ S₂)
    (hmeasure : ∀ j < n, ((unitMeasure.restrict s) (bad N n j hs)).toReal ≤ eps j) :
    -(H₀ * energy N s + S₂ * ∑ i ∈ range n, (E (i+1)-E i)*eps i) ≤ side N d s := by
  apply minor_lower_from_layers N d H₀ hS n (fun j => bad N n j hs) E eps
    hS₂ hstart hmono (fun j _ => bad_measurable N n j hs) ?_ ?_ hsup hmeasure
  · intro t _
    simp [bad]
  · intro t _ j hj ht
    let z := shiftSpectrum (slab N) t
    have hz₁ : ‖z‖ ≤ 1 := norm_shift _ hL _
    have hz₂' : ‖(z-(1/5:ℂ))/(4/5:ℂ)‖ ≤ 1 := shift_disk _ hL _
    have hnorm : ‖(4/5:ℂ)‖ = (4/5:ℝ) := by norm_num [norm_div]
    have hz₂ : ‖z-(1/5:ℂ)‖ ≤ (4/5:ℝ) := by
      simpa [norm_div, hnorm, div_le_iff₀ (show (0:ℝ)<4/5 by norm_num)] using hz₂'
    by_cases hj' : j < n
    · have hv : inside (fun i => (hs j i).real) ⟨z.re,z.im⟩ := by
        simpa [bad,hj',z] using ht
      exact (shell_of_certificate (hs j) (zs j) N d m hd hm (H j) (B j) H₀ t
        (hH j hj') (hlo j hj') (hhi j hj') (hrow j hj') hv hz₁ hz₂).trans (henv j hj')
    have hje : j = n := by omega
    subst j
    have hp := poly_bound hd hz₁ hz₂'
    have hzsq : ‖z‖^2 ≤ 1 := by nlinarith [norm_nonneg z]
    have hm0 : 0 ≤ max 0 (1-H₀) := le_max_left _ _
    apply le_trans ?_ htop
    unfold excess
    apply max_le hm0
    change ‖shiftedPolynomial d z‖ - H₀*‖z‖^2 ≤ _
    calc
      _ ≤ ‖z‖^2 * (1-H₀) := by linarith
      _ ≤ ‖z‖^2 * max 0 (1-H₀) := mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hzsq hm0

end GBLinnikPolygon.Shell
#print axioms GBLinnikPolygon.Shell.from_polygons
