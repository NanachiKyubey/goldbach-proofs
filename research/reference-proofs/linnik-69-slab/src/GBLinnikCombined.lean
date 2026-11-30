import GBLinnikMainModel
import GBLinnikStrictBudget

open Finset MeasureTheory
namespace GBLinnikCombined
open GBLinnikBudget GBLinnikCircle GBLinnikFrozenAssembly GBLinnikMainModel
open GBLinnikMinor GBLinnikPaperInterface GBLinnikFourier GBLinnikSlabs

noncomputable def phase (N d : ℕ) (β : ℝ) : ℂ :=
  shiftedPolynomial d (shiftSpectrum (slab N) β) * wave (-(N:ℤ)) β

noncomputable def modelCharge (N : ℕ) (arc : Set ℝ) (M : ℝ → ℂ) (t : ℝ) : ℝ :=
  let μ := unitMeasure.restrict arc
  (1+t)*(∫ β, ‖primeSpectrum N ArithmeticFunction.vonMangoldt β-M β‖^2 ∂μ) +
    (∫ β, ‖M β‖^2 ∂μ)/t

noncomputable def modelMain (N d : ℕ) (arc : Set ℝ) (M : ℝ → ℂ) : ℝ :=
  (∫ β in arc, (M β)^2*phase N d β ∂unitMeasure).re

noncomputable def clippedCharge (N d : ℕ) (arc : Set ℝ) (H : ℝ) : ℝ :=
  H*energy N arc + excessEnergy N d H arc

theorem frozen_from_lanes {J : Type*}
    (valid : Finset J) (index : ℕ → J) (cover : ∀ N, baseN < N → slab N ∈ Icc 71 139 → index N ∈ valid)
    (arc : ℕ → Set ℝ) (hArc : ∀ N, MeasurableSet (arc N))
    (M : ℕ → ℝ → ℂ) (hM : ∀ N, Continuous (M N))
    (d : J → ℕ) (t H maj mainErr minorErr : J → ℝ)
    (hTable : ∀ k ∈ valid, 7 ≤ d k ∧ d k ≤ 10 ∧ 0 < t k ∧
      (1/6750:ℝ) < maj k - mainErr k - minorErr k)
    (hMain : printedGRH → ∀ N, baseN < N → Even N → slab N ∈ Icc 71 139 →
       maj (index N) ≤ modelMain N (d (index N)) (arc N) (M N) / (2*E2 N))
    (hMainErr : printedGRH → ∀ N, baseN < N → Even N → slab N ∈ Icc 71 139 →
       modelCharge N (arc N) (M N) (t (index N)) / (2*E2 N) ≤ mainErr (index N))
    (hMinor : printedGRH → ∀ N, baseN < N → Even N → slab N ∈ Icc 71 139 →
       clippedCharge N (d (index N)) (arc N)ᶜ (H (index N)) / (2*E2 N) ≤ minorErr (index N)) :
    frozen := by
  apply frozen_from_normalized_subslabs valid index cover hArc d
    (fun j => maj j-mainErr j) minorErr
  · intro hG N hn he hsl
    obtain ⟨hd,hD,ht,_⟩ := hTable (index N) (cover N hn hsl)
    have h := side_lower_from_model N (d (index N)) hn hD (arc N) (M N) (hM N) ht
    change modelMain N (d (index N)) (arc N) (M N) - modelCharge N (arc N) (M N) (t (index N))
      ≤ side N (d (index N)) (arc N) at h
    have h' := div_le_div_of_nonneg_right h (positive_twoE2 hn).le
    rw [sub_div] at h'
    have h1 := hMain hG N hn he hsl
    have h2 := hMainErr hG N hn he hsl
    linarith only [h',h1,h2]
  · intro hG N hn he hsl
    have h := minor_lower_with_excess N (d (index N)) (s:=(arc N)ᶜ) (H (index N))
    change -clippedCharge N (d (index N)) (arc N)ᶜ (H (index N)) ≤
      side N (d (index N)) (arc N)ᶜ at h
    have h' := div_le_div_of_nonneg_right h (positive_twoE2 hn).le
    rw [neg_div] at h'
    have h0 := hMinor hG N hn he hsl
    linarith only [h',h0]
  · intro j hj
    obtain ⟨hd,hD,_,hh⟩ := hTable j hj
    exact ⟨hd,hD,hh⟩

end GBLinnikCombined
#print axioms GBLinnikCombined.frozen_from_lanes
