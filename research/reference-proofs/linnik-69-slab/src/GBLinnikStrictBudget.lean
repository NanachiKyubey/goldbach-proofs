import GBLinnikPaperInterface

open MeasureTheory Finset
namespace GBLinnikStrictBudget
open GBLinnikSlabs GBLinnikBudget GBLinnikFrozenAssembly GBLinnikPaperInterface

structure Budget where
  shiftLoss : ℝ
  unsplittable : ℝ
  exceptionalMajor : ℝ
  remainingMajor : ℝ
  cutoff : ℝ
  energy : ℝ
  exceptionalMinor : ℝ
  majorAll : ℝ
  majorOne : ℝ
  dyadic : ℝ

def Budget.charge (b : Budget) : ℝ :=
  b.shiftLoss + b.unsplittable + (b.exceptionalMajor + b.remainingMajor) +
    b.cutoff*b.energy + b.exceptionalMinor + (b.majorAll+b.cutoff*b.majorOne+b.dyadic)

def Budget.analyticLoss (b : Budget) (energyDifference : ℝ) : ℝ :=
  b.shiftLoss + (b.exceptionalMajor+b.remainingMajor) +
    b.cutoff*energyDifference + b.exceptionalMinor + (b.majorAll+b.cutoff*b.majorOne+b.dyadic)

theorem Budget.loss_le_charge (b : Budget) {energyDifference : ℝ}
    (hCut : 0 ≤ b.cutoff) (hUnspl : 0 ≤ b.unsplittable)
    (hEnergy : energyDifference ≤ b.energy) :
    b.analyticLoss energyDifference ≤ b.charge := by
  have h := mul_le_mul_of_nonneg_left hEnergy hCut
  unfold Budget.analyticLoss Budget.charge
  linarith only [h,hUnspl]

theorem margin_from_paper_rhs (b : Budget) {J energyDifference : ℝ}
    (hCut : 0 ≤ b.cutoff) (hUnspl : 0 ≤ b.unsplittable)
    (hEnergy : energyDifference ≤ b.energy)
    (hSemantics : 1-b.analyticLoss energyDifference ≤ J)
    (hNumerics : b.charge ≤ 9745/10000) :
    (255/10000 : ℝ) ≤ J := by
  have h := b.loss_le_charge hCut hUnspl hEnergy
  linarith only [h,hSemantics,hNumerics]

theorem frozen_from_strict_group
    (h : printedGRH → ∀ N, baseN < N → Even N → slab N ∈ Icc 71 139 →
      ∃ (d : ℕ) (b : Budget) (energyDifference : ℝ),
        7 ≤ d ∧ d ≤ 10 ∧ 0 ≤ b.cutoff ∧ 0 ≤ b.unsplittable ∧ energyDifference ≤ b.energy ∧
        1-b.analyticLoss energyDifference ≤ (∫ t in (0:ℝ)..1, integrand N d t).re/(2*E2 N) ∧
        b.charge ≤ 9745/10000) :
    frozen := by
  apply frozen_from_normalized_integral
  intro hG N hn he hl
  obtain ⟨d,b,e,hd,hD,hCut,hU,hE,hSem,hNum⟩ := h hG N hn he hl
  have hMargin := margin_from_paper_rhs b hCut hU hE hSem hNum
  exact ⟨d,hd,hD,(by norm_num : (1/6750:ℝ) < 255/10000).trans_le hMargin⟩

end GBLinnikStrictBudget
#print axioms GBLinnikStrictBudget.frozen_from_strict_group
