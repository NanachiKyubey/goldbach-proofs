import GBLinnikCircle

open Finset MeasureTheory
namespace GBLinnikBudget
open GBLinnikCircle GBLinnikSlabs GBLinnikFourier GBLinnikFrozenAssembly

noncomputable def integrand (N d : ℕ) (t : ℝ) : ℂ :=
  (primeSpectrum N ArithmeticFunction.vonMangoldt t)^2 *
    shiftedPolynomial d (shiftSpectrum (slab N) t) * wave (-(N:ℤ)) t

noncomputable def unitMeasure : Measure ℝ := volume.restrict (Set.Ioc 0 1)

noncomputable def side (N d : ℕ) (s : Set ℝ) : ℝ :=
  (∫ t in s, integrand N d t ∂unitMeasure).re

theorem integrand_cont (N d : ℕ) : Continuous (integrand N d) := by
  have hp := primeSpectrum_cont N ArithmeticFunction.vonMangoldt
  have hg := shiftSpectrum_cont (slab N)
  unfold integrand shiftedPolynomial wave
  fun_prop

theorem integral_split (N d : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ t in (0:ℝ)..1, integrand N d t).re = side N d s + side N d sᶜ := by
  have hi : Integrable (integrand N d) unitMeasure :=
    ((integrand_cont N d).intervalIntegrable 0 1).1
  have h := integral_add_compl hs hi
  unfold side
  rw [← Complex.add_re,h,intervalIntegral.integral_of_le (by norm_num)]
  rfl

theorem frozen_from_budgets
    {arc : ℕ → Set ℝ} (hArc : ∀ N, MeasurableSet (arc N))
    {main tail : ℕ → ℕ → ℝ}
    (hMaj : printedGRH → ∀ N, baseN < N → Even N → slab N ∈ Icc 71 139 →
      ∀ d, 7 ≤ d → d ≤ 10 → N * main (slab N) d ≤ side N d (arc N))
    (hMin : printedGRH → ∀ N, baseN < N → Even N → slab N ∈ Icc 71 139 →
      ∀ d, 7 ≤ d → d ≤ 10 → -(N * tail (slab N) d) ≤ side N d (arc N)ᶜ)
    (hTable : ∀ L ∈ Icc (71:ℕ) 139,
      ∃ d, 7 ≤ d ∧ d ≤ 10 ∧ 1/9000 < main L d - tail L d) :
    frozen := by
  apply frozen_from_integral
  intro hG N hN hEven hsl
  obtain ⟨d,hd,hD,hT⟩ := hTable (slab N) hsl
  refine ⟨d,hd,hD,?_⟩
  change (N:ℝ)/9000 < (∫ t in (0:ℝ)..1, integrand N d t).re
  rw [integral_split N d (hArc N)]
  have ha : 0 < (N : ℝ) := by exact_mod_cast (show 0<N by omega)
  have h1 := hMaj hG N hN hEven hsl d hd hD
  have h2 := hMin hG N hN hEven hsl d hd hD
  have h3 := mul_lt_mul_of_pos_left hT ha
  linarith only [h1,h2,h3]

theorem frozen_from_chosen_subslabs
    {J : Type*} (valid : Finset J) (index : ℕ → J)
    (cover : ∀ N, baseN < N → slab N ∈ Icc 71 139 → index N ∈ valid)
    {arc : ℕ → Set ℝ} (hArc : ∀ N, MeasurableSet (arc N))
    (d : J → ℕ) (main tail : J → ℝ)
    (hMaj : printedGRH → ∀ N, baseN < N → Even N → slab N ∈ Icc 71 139 →
      N * main (index N) ≤ side N (d (index N)) (arc N))
    (hMin : printedGRH → ∀ N, baseN < N → Even N → slab N ∈ Icc 71 139 →
      -(N * tail (index N)) ≤ side N (d (index N)) (arc N)ᶜ)
    (hTable : ∀ k ∈ valid, 7 ≤ d k ∧ d k ≤ 10 ∧ 1/9000 < main k - tail k) :
    frozen := by
  apply frozen_from_integral
  intro hG N hN hEven hsl
  obtain ⟨hd,hD,hT⟩ := hTable (index N) (cover N hN hsl)
  refine ⟨d (index N),hd,hD,?_⟩
  change (N:ℝ)/9000 < (∫ t in (0:ℝ)..1, integrand N (d (index N)) t).re
  rw [integral_split N (d (index N)) (hArc N)]
  have ha : 0 < (N : ℝ) := by exact_mod_cast (show 0<N by omega)
  have h1 := hMaj hG N hN hEven hsl
  have h2 := hMin hG N hN hEven hsl
  have h3 := mul_lt_mul_of_pos_left hT ha
  linarith only [h1,h2,h3]

end GBLinnikBudget
#print axioms GBLinnikBudget.frozen_from_budgets
#print axioms GBLinnikBudget.frozen_from_chosen_subslabs
