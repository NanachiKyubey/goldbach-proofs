import GBLinnikPolygonShell
import GBLinnikOddCirclePeriod

open MeasureTheory Finset
namespace GBLinnikPolygon.OddPeriod
open Enclosure Rational GBLinnikPolygon.Shell GBLinnikMinor
open GBLinnikWeights GBLinnikSlabs GBLinnikFourier GBLinnikCircle
open GBLinnikMajorAnalyticCompactPrimePower GBLinnikMajorAnalyticCompactOddFrozen

noncomputable def F (S : ℝ → ℂ) (N d : ℕ) (t : ℝ) : ℂ :=
  S t^2 * shiftedPolynomial d (shiftSpectrum (slab N) t) * wave (-(N:ℤ)) t

noncomputable def A (S : ℝ → ℂ) (N : ℕ) (t : ℝ) : ℝ :=
  ‖S t‖^2 * ‖shiftSpectrum (slab N) t‖^2

noncomputable def X (S : ℝ → ℂ) (N d : ℕ) (H : ℝ) (t : ℝ) : ℝ :=
  ‖S t‖^2 * excess N d H t

/-- The minor-arc inequality for an arbitrary spectrum and finite restricted measure. -/
theorem minor_generic (S : ℝ → ℂ) (N d n : ℕ) (H : ℝ) {μ : Measure ℝ}
    (hμ : IsFiniteMeasure μ) {I : Set ℝ} (hI : MeasurableSet I)
    (hF : IntegrableOn (F S N d) I μ) (hA : IntegrableOn (A S N) I μ)
    (hX : IntegrableOn (X S N d H) I μ)
    (J : ℕ → Set ℝ) (E ε : ℕ → ℝ) (hE0 : E 0 = 0) (hE : Monotone E)
    (hJ : ∀ j < n, MeasurableSet (J j)) (hTop : ∀ t ∈ I, t ∉ J n)
    (hShell : ∀ t ∈ I, ∀ j ≤ n, t ∉ J j → excess N d H t ≤ E j)
    (B : ℝ) (hB : 0 ≤ B) (hS : ∀ t ∈ I, ‖S t‖^2 ≤ B)
    (hMass : ∀ j < n, ((μ.restrict I) (J j)).toReal ≤ ε j) :
    -(H * ∫ t in I, A S N t ∂μ) -
      B * ∑ j ∈ range n, (E (j+1)-E j)*ε j ≤ (∫ t in I, F S N d t ∂μ).re := by
  let ν := μ.restrict I
  let g := fun j => (J j).indicator (fun _ : ℝ => E (j+1) - E j)
  have gi : ∀ j ∈ range n, Integrable (g j) ν :=
    fun j hj => (integrable_const _).indicator (hJ j (mem_range.mp hj))
  have hg : ∀ t ∈ I, X S N d H t ≤ B * ∑ j ∈ range n, g j t := by
    intro t ht
    apply mul_le_mul (hS t ht)
    · exact layer_cake_pointwise J E n hE0 hE (hTop t ht) (hShell t ht)
    · exact le_max_left _ _
    · exact hB
  have hInt : (∫ t, X S N d H t ∂ν) ≤ ∫ t, B * (∑ j ∈ range n, g j t) ∂ν :=
    integral_mono_ae hX ((integrable_finsetSum _ gi).const_mul B)
      ((ae_restrict_iff' hI).mpr (ae_of_all _ hg))
  rw [integral_const_mul, integral_finsetSum _ gi] at hInt
  have hSum : (∑ j ∈ range n, ∫ t, g j t ∂ν) ≤ ∑ j ∈ range n, (E (j+1)-E j)*ε j := by
    apply sum_le_sum
    intro j hj
    dsimp only [g]
    rw [integral_indicator (hJ j (mem_range.mp hj)),setIntegral_const,smul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (hMass j (mem_range.mp hj)) (sub_nonneg.mpr (hE (Nat.le_succ j)))
  have hNorm : ∀ t : ℝ, ‖F S N d t‖ ≤ H * A S N t + X S N d H t := by
    intro t
    unfold F A X
    rw [norm_mul,norm_mul,norm_pow,norm_wave,mul_one]
    have h₁ := le_max_right (0:ℝ) (‖shiftedPolynomial d (shiftSpectrum (slab N) t)‖ -
      H * ‖shiftSpectrum (slab N) t‖^2)
    change _ ≤ _ + ‖S t‖^2 * max 0 (‖shiftedPolynomial d (shiftSpectrum (slab N) t)‖ -
      H * ‖shiftSpectrum (slab N) t‖^2)
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg ‖S t‖)]
  have hh := integral_mono hF.norm ((hA.const_mul H).add hX) hNorm
  simp only [Pi.add_apply] at hh
  rw [integral_add (hA.const_mul H) hX,integral_const_mul] at hh
  have hc := abs_le.mp ((Complex.abs_re_le_norm (∫ t in I, F S N d t ∂μ)).trans
    ((norm_integral_le_integral_norm (μ := ν) (F S N d)).trans hh))
  linarith [hInt.trans (mul_le_mul_of_nonneg_left hSum hB)]

end GBLinnikPolygon.OddPeriod

namespace GBLinnikPolygon.OddPeriod
open Enclosure Rational GBLinnikPolygon.Shell GBLinnikMinor
open GBLinnikWeights GBLinnikSlabs GBLinnikFourier GBLinnikCircle
open GBLinnikMajorAnalyticCompactPrimePower GBLinnikMajorAnalyticCompactOddFrozen
open Set

noncomputable def measure (L : ℝ) : Measure ℝ :=
  volume.restrict (Ioc (-L) (1-L))

instance (L : ℝ) : IsFiniteMeasure (measure L) := by
  unfold measure
  infer_instance

theorem from_polygons_period (S : ℝ → ℂ) (hScont : Continuous S)
    (N d n m : ℕ) (hL : 4 ≤ slab N) (hd : d ≤ 10) (hm : 0 < m) (L : ℝ)
    {ι : Type*} [Fintype ι] (hs : ℕ → ι → RH) (zs : ℕ → ι → Cert ι)
    (H B : ℕ → ℚ) (H₀ : ℝ) (E ε : ℕ → ℝ) {I : Set ℝ} (hI : MeasurableSet I)
    (hH : ∀ j < n, 0 ≤ H j)
    (hlo : ∀ j < n, ∃ i, (hs j i).b < 0) (hhi : ∀ j < n, ∃ i, 0 < (hs j i).b)
    (hrow : ∀ j < n, ∀ i, RowChecks (hs j) i (zs j i) (10-d) d m ((H j)^2) (B j))
    (hE0 : E 0 = 0) (hE : Monotone E)
    (henv : ∀ j < n, (B j:ℝ) * max 0 ((H j:ℝ)-H₀) ≤ E j)
    (htop : max 0 (1-H₀) ≤ E n)
    {S₂ : ℝ} (hS₂ : 0 ≤ S₂)
    (hsup : ∀ t ∈ I, ‖S t‖^2 ≤ S₂)
    (hMass : ∀ j < n, (((measure L).restrict I) (bad N n j hs)).toReal ≤ ε j) :
    -(H₀ * ∫ t in I, A S N t ∂measure L) -
      S₂ * ∑ j ∈ range n, (E (j+1)-E j)*ε j ≤
      (∫ t in I, F S N d t ∂measure L).re := by
  have hg := shiftSpectrum_cont (slab N)
  have hF : Continuous (F S N d) := by unfold F shiftedPolynomial wave; fun_prop
  have hA : Continuous (A S N) := by unfold A; fun_prop
  have hX : Continuous (X S N d H₀) := by unfold X excess shiftedPolynomial; fun_prop
  have intOn {α : Type} [NormedAddCommGroup α] (f : ℝ → α) (hf : Continuous f) :
      IntegrableOn f I (measure L) :=
    (show Integrable f (measure L) from (hf.intervalIntegrable (-L) (1-L)).1).integrableOn
  apply minor_generic S N d n H₀ (μ := measure L) inferInstance hI
    (intOn _ hF) (intOn _ hA) (intOn _ hX) (fun j => bad N n j hs) E ε
    hE0 hE (fun j _ => bad_measurable N n j hs) ?_ ?_ S₂ hS₂ hsup hMass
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

theorem odd_continuous (N : ℕ) : Continuous (oddPrime N) := by
  rw [show oddPrime N = primeSpectrum N oddPrimeLog from funext (oddPrime_spectrum N)]
  exact primeSpectrum_cont _ _

theorem F_odd (N d : ℕ) : F (oddPrime N) N d = GBLinnikOddCirclePeriod.f N d := by
  ext t
  unfold F GBLinnikOddCirclePeriod.f GBLinnikOddCirclePeriod.weight
  rw [mul_assoc]

end GBLinnikPolygon.OddPeriod

#print axioms GBLinnikPolygon.OddPeriod.minor_generic
#print axioms GBLinnikPolygon.OddPeriod.from_polygons_period

namespace GBLinnikPolygon.OddPeriod
open Rational GBLinnikPolygon.Shell GBLinnikSlabs Set
open GBLinnikMajorAnalyticCompactPrimePower
open GBLinnikOddCirclePeriod (f f_continuous)

/-- Actual odd-prime minor contribution on the shifted period, after removing
any specified measurable set of major arcs. Tail probabilities remain premises. -/
theorem odd_from_polygons (N d n m : ℕ) (hL : 4 ≤ slab N) (hd : d ≤ 10) (hm : 0 < m)
    (L : ℝ) (M : Set ℝ) (hM : MeasurableSet M)
    {ι : Type*} [Fintype ι] (hs : ℕ → ι → RH) (zs : ℕ → ι → Cert ι)
    (H B : ℕ → ℚ) (H₀ : ℝ) (E ε : ℕ → ℝ)
    (hH : ∀ j < n, 0 ≤ H j)
    (hlo : ∀ j < n, ∃ i, (hs j i).b < 0) (hhi : ∀ j < n, ∃ i, 0 < (hs j i).b)
    (hrow : ∀ j < n, ∀ i, RowChecks (hs j) i (zs j i) (10-d) d m ((H j)^2) (B j))
    (hE0 : E 0 = 0) (hE : Monotone E)
    (henv : ∀ j < n, (B j:ℝ) * max 0 ((H j:ℝ)-H₀) ≤ E j)
    (htop : max 0 (1-H₀) ≤ E n)
    {S₂ : ℝ} (hS₂ : 0 ≤ S₂)
    (hsup : ∀ t ∈ Ioc (-L) (1-L) \ M, ‖oddPrime N t‖^2 ≤ S₂)
    (hMass : ∀ j < n, (volume ((Ioc (-L) (1-L) \ M) ∩ bad N n j hs)).toReal ≤ ε j) :
    -(H₀ * ∫ t in Ioc (-L) (1-L) \ M, A (oddPrime N) N t) -
      S₂ * ∑ j ∈ range n, (E (j+1)-E j)*ε j ≤
      ∫ t in Ioc (-L) (1-L) \ M, (f N d t).re := by
  let I := Ioc (-L) (1-L) \ M
  have hsub : I ⊆ Ioc (-L) (1-L) := sdiff_subset
  have hr : (measure L).restrict I = volume.restrict I :=
    Measure.restrict_restrict_of_subset hsub
  have hi₀ : Integrable (f N d) (volume.restrict (Ioc (-L) (1-L))) :=
    ((f_continuous N d).intervalIntegrable (-L) (1-L)).1
  have hi := hi₀.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hr' : (∫ t in I, f N d t).re = ∫ t in I, (f N d t).re :=
    (Complex.reCLM.integral_comp_comm hi).symm
  have hm' (j : ℕ) (hj : j < n) :
      (((measure L).restrict I) (bad N n j hs)).toReal ≤ ε j := by
    rw [hr, Measure.restrict_apply (bad_measurable N n j hs), Set.inter_comm]
    exact hMass j hj
  have h := from_polygons_period (oddPrime N) (odd_continuous N) N d n m hL hd hm L
    hs zs H B H₀ E ε (measurableSet_Ioc.diff hM) hH hlo hhi hrow hE0 hE henv htop hS₂ hsup hm'
  simp only [F_odd] at h
  change -(H₀ * ∫ t, A (oddPrime N) N t ∂(measure L).restrict I) -
      S₂ * ∑ j ∈ range n, (E (j+1)-E j)*ε j ≤
      (∫ t, f N d t ∂(measure L).restrict I).re at h
  rw [hr] at h
  exact h.trans_eq hr'

end GBLinnikPolygon.OddPeriod
#print axioms GBLinnikPolygon.OddPeriod.odd_from_polygons
