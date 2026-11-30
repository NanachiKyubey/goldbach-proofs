import GBLinnikSineEnergy
open MeasureTheory Finset
namespace GBLinnikPaperInterface
open GBLinnikSlabs GBLinnikBudget GBLinnikFrozenAssembly

noncomputable def E2 (N : ℕ) : ℝ :=
  ∑ n ∈ Ico 1 (N+1), (Real.sin (Real.pi*(n:ℝ)/N)^2)^2

theorem twoE2_eq {N : ℕ} (hn : baseN < N) : 2 * E2 N = (3 : ℝ) * N/4 := by
  have h2 : 2 < N := (by decide : 2 < baseN).trans hn
  rw [E2, GBLinnikSineEnergy.normalization_on_exact_support h2]
  ring

theorem positive_twoE2 {N : ℕ} (hn : baseN < N) : 0 < 2 * E2 N := by
  rw [twoE2_eq hn]
  have H : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  positivity

theorem normalized_margin_implies_raw {N : ℕ} (hn : baseN < N) {J : ℝ}
    (h : (1/6750 : ℝ) < J/(2*E2 N)) : (N:ℝ)/9000 < J := by
  have h' := (lt_div_iff₀ (positive_twoE2 hn)).mp h
  rw [twoE2_eq hn] at h'
  linarith only [h']

theorem frozen_from_normalized_integral
    (h : printedGRH → ∀ N : ℕ, baseN < N → Even N →
      slab N ∈ Icc 71 139 → ∃ d, 7 ≤ d ∧ d ≤ 10 ∧
      (1/6750 : ℝ) < (∫ t in (0:ℝ)..1, integrand N d t).re/(2*E2 N)) :
    frozen := by
  apply GBLinnikCircle.frozen_from_integral
  intro hG N hn he hsl
  obtain ⟨d,hd,hD,hweak⟩ := h hG N hn he hsl
  exact ⟨d,hd,hD,normalized_margin_implies_raw hn hweak⟩

theorem frozen_from_normalized_subslabs
    {J : Type*} (valid : Finset J) (index : ℕ → J)
    (cover : ∀ N, baseN < N → slab N ∈ Icc 71 139 → index N ∈ valid)
    {arc : ℕ → Set ℝ} (hArc : ∀ N, MeasurableSet (arc N))
    (d : J → ℕ) (main tail : J → ℝ)
    (hMaj : printedGRH → ∀ N, baseN < N → Even N → slab N ∈ Icc 71 139 →
      main (index N) ≤ side N (d (index N)) (arc N) / (2*E2 N))
    (hMin : printedGRH → ∀ N, baseN < N → Even N → slab N ∈ Icc 71 139 →
      - tail (index N) ≤ side N (d (index N)) (arc N)ᶜ / (2*E2 N))
    (hTable : ∀ k ∈ valid, 7 ≤ d k ∧ d k ≤ 10 ∧ 1/6750 < main k - tail k) :
    frozen := by
  apply frozen_from_normalized_integral
  intro hG N hn he hsl
  obtain ⟨hd,hD,hTable'⟩ := hTable (index N) (cover N hn hsl)
  refine ⟨d (index N),hd,hD,?_⟩
  rw [integral_split N (d (index N)) (hArc N), add_div]
  linarith only [hTable',hMaj hG N hn he hsl,hMin hG N hn he hsl]

end GBLinnikPaperInterface
#print axioms GBLinnikPaperInterface.frozen_from_normalized_subslabs
