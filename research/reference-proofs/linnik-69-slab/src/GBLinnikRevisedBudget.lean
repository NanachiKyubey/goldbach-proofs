import GBLinnikMajorAnalyticCompactCertifiedEndpoints
import GBLinnikTableSlack

namespace GBLinnikRevisedBudget
open GBLinnikMajorAnalyticCompactEndpointCaps GBLinnikTable GBLinnikTableArithmetic
open GBLinnikTableSlack GBLinnikStrictBudget GBLinnikTableInterface
open GBLinnikFrozenAssembly GBLinnikPaperInterface GBLinnikSlabs GBLinnikBudget

def pairs : List (Record × Item) := manuscriptTable.zip certifiedItems

def align (p : Record × Item) : Prop :=
  let x := p.1.cell
  let i := p.2
  x.L = i.1 ∧ x.lo = i.2.1.lo ∧ x.hi = i.2.1.hi

instance (p : Record × Item) : Decidable (align p) := by unfold align; infer_instance

def revise (p : Record × Item) : Record :=
  let r := p.1
  let i := p.2
  { r with
     shiftLoss := r.shiftLoss + 1/10^12
     majorAll := i.2.2.2.1
     majorOne := i.2.2.2.2
     exceptionalMinor := (0.80/0.7576:ℚ)^2*r.exceptionalMinor }

def revisedTable : List Record := pairs.map revise

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem aligned : pairs.all (fun p => decide (align p)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem revised_checked : checked (99/100) revisedTable := by decide +kernel

theorem pair_of_cell (c : Cell) (hc : c ∈ valid) :
    ∃ p ∈ pairs, p.1.cell = c ∧ entry revisedTable c = revise p ∧ align p := by
  have hh := revised_checked c hc
  cases he : lookup revisedTable c with
  | none => simp [he] at hh
  | some r =>
    have hf := he
    change revisedTable.find? (fun r => decide (r.cell=c)) = some r at hf
    have hCell : r.cell = c := of_decide_eq_true (List.find?_some (p:=fun r : Record => decide (r.cell=c)) hf)
    have hmem : r ∈ revisedTable := List.mem_of_find?_eq_some hf
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hmem
    exact ⟨p,hp,hCell,by simp only [entry,he,Option.getD_some],
      of_decide_eq_true ((List.all_eq_true.mp aligned) _ hp)⟩


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem clipping_checked : pairs.all (fun p => decide (p.1.cutoff ≤ (1:ℚ))) = true := by
  decide +kernel

theorem entry_analytic_key {N : ℕ} {c : Cell} (hc : admissibleCell N c) :
    ∃ p : Record × Item,
      p.1 ∈ manuscriptTable ∧ p.2 ∈ certifiedItems ∧
      p.1.cell.L = slab N ∧ p.1.cell.lo ≤ N ∧ p.2.2.1.lo ≤ N ∧ N ≤ p.2.2.1.hi ∧
      entry revisedTable c = revise p ∧ (revise p).cutoff ≤ 1 := by
  obtain ⟨p,hP,hc',hR,ha⟩ := pair_of_cell c hc.1
  have hm := List.of_mem_zip hP
  obtain ⟨hL,hlo,hhi⟩ := ha
  refine ⟨p,hm.1,hm.2,?_,?_,?_,?_,hR,?_⟩
  · rw [hc']
    exact hc.2.1
  · rw [hc']
    exact hc.2.2.1
  · rw [← hlo,hc']
    exact hc.2.2.1
  · rw [← hhi,hc']
    exact hc.2.2.2.le
  · exact of_decide_eq_true (List.all_eq_true.mp clipping_checked _ hP)

theorem frozen_of_revised_analysis
    (hAnalysis : printedGRH → ∀ N c, baseN < N → Even N →
      slab N ∈ Finset.Icc 71 139 → admissibleCell N c →
      let r := entry revisedTable c
      ∃ e : ℝ, e ≤ r.toBudget.energy ∧
        1-r.toBudget.analyticLoss e ≤
          (∫ t in (0:ℝ)..1, integrand N r.degree t).re / (2*E2 N)) : frozen :=
  frozen_from_checked (by norm_num) revised_checked hAnalysis

#print axioms revised_checked
#print axioms entry_analytic_key
#print axioms frozen_of_revised_analysis
end GBLinnikRevisedBudget
