import GBLinnikTable
import GBLinnikPaperInterface
import GBLinnikStrictBudget

open Finset
namespace GBLinnikTableInterface
open GBLinnikSlabs GBLinnikTable GBLinnikFrozenAssembly GBLinnikBudget GBLinnikPaperInterface

def admissibleCell (N : ℕ) (c : Cell) : Prop :=
  c ∈ valid ∧ c.L = slab N ∧ c.lo ≤ N ∧ N < c.hi

noncomputable def index (N : ℕ) : Cell := by
  classical
  exact if h : ∃ c, admissibleCell N c then Classical.choose h else default

theorem index_spec (N : ℕ) (hN : baseN < N)
    (hL : slab N ∈ Icc (71:ℕ) 139) : admissibleCell N (index N) := by
  have h : ∃ c, admissibleCell N c := valid_cover N hN hL
  unfold index
  exact (dif_pos h).symm ▸ Classical.choose_spec h

theorem frozen_from_cells
    {arc : ℕ → Set ℝ} (hArc : ∀ N, MeasurableSet (arc N))
    (d : Cell → ℕ) (main tail : Cell → ℝ)
    (hMaj : printedGRH → ∀ N c, baseN < N → Even N → slab N ∈ Icc 71 139 →
      admissibleCell N c → main c ≤ side N (d c) (arc N) / (2*E2 N))
    (hMin : printedGRH → ∀ N c, baseN < N → Even N → slab N ∈ Icc 71 139 →
      admissibleCell N c → - tail c ≤ side N (d c) (arc N)ᶜ / (2*E2 N))
    (hTable : ∀ k ∈ valid, 7 ≤ d k ∧ d k ≤ 10 ∧ 1/6750 < main k - tail k) : frozen := by
  refine frozen_from_normalized_subslabs valid index
    (fun N hn hsl => (index_spec N hn hsl).1) hArc d main tail ?_ ?_ hTable
  · exact fun hG N hN hEven hL => hMaj hG N (index N) hN hEven hL (index_spec N hN hL)
  · exact fun hG N hN hEven hL => hMin hG N (index N) hN hEven hL (index_spec N hN hL)

open GBLinnikStrictBudget

theorem frozen_from_strict_cells
    (d : Cell → ℕ) (b : Cell → Budget)
    (hTable : ∀ c ∈ valid, 7 ≤ d c ∧ d c ≤ 10 ∧ 0 ≤ (b c).cutoff ∧
      0 ≤ (b c).unsplittable ∧ (b c).charge ≤ 9745/10000)
    (hAnalysis : printedGRH → ∀ N c, baseN < N → Even N →
      slab N ∈ Icc 71 139 → admissibleCell N c →
      ∃ energyDifference : ℝ, energyDifference ≤ (b c).energy ∧
        1-(b c).analyticLoss energyDifference ≤
          (∫ t in (0:ℝ)..1, integrand N (d c) t).re / (2*E2 N)) :
    frozen := by
  apply frozen_from_strict_group
  intro hG N hN hEven hL
  let c := index N
  have hc : admissibleCell N c := index_spec N hN hL
  obtain ⟨h₇,h₁₀,h₀,hU,hcharge⟩ := hTable c hc.1
  obtain ⟨e,he,hSemantics⟩ := hAnalysis hG N c hN hEven hL hc
  exact ⟨d c,b c,e,h₇,h₁₀,h₀,hU,he,hSemantics,hcharge⟩

end GBLinnikTableInterface
#print axioms GBLinnikTableInterface.frozen_from_cells
#print axioms GBLinnikTableInterface.frozen_from_strict_cells
