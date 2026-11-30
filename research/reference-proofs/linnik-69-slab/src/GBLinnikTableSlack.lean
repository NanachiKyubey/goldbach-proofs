import GBLinnikTableWitness
namespace GBLinnikTableSlack
open GBLinnikTable GBLinnikTableArithmetic GBLinnikTableInterface
open GBLinnikStrictBudget GBLinnikFrozenAssembly GBLinnikSlabs GBLinnikBudget GBLinnikPaperInterface

def scaled (a d b : ℚ) (r : Record) : Record :=
  { r with
    majorAll := a * r.majorAll
    majorOne := a * r.majorOne
    dyadic := d * r.dyadic
    exceptionalMinor := b * r.exceptionalMinor }

def checked (cap : ℚ) (rs : List Record) : Prop :=
  ∀ c ∈ valid, ((lookup rs c).map (fun r => decide
    (7 ≤ r.degree ∧ r.degree ≤ 10 ∧ 0 ≤ r.cutoff ∧
     0 ≤ r.unsplittable ∧ r.charge ≤ cap))).getD false = true

instance (cap : ℚ) (rs : List Record) : Decidable (checked cap rs) := by
  unfold checked
  infer_instance

theorem checked_spec {cap : ℚ} {rs : List Record} (h : checked cap rs)
    {c : Cell} (hc : c ∈ valid) :
    let r := entry rs c
    7 ≤ r.degree ∧ r.degree ≤ 10 ∧ 0 ≤ r.toBudget.cutoff ∧
      0 ≤ r.toBudget.unsplittable ∧ r.toBudget.charge ≤ (cap : ℝ) := by
  have hw := h c hc
  cases he : lookup rs c with
  | none => simp [he] at hw
  | some r =>
    have hv : 7 ≤ r.degree ∧ r.degree ≤ 10 ∧ 0 ≤ r.cutoff ∧
        0 ≤ r.unsplittable ∧ r.charge ≤ cap := by simpa [he] using hw
    obtain ⟨hd,hD,hC,hU,hQ⟩ := hv
    simp only [entry, he, Option.getD_some]
    refine ⟨hd,hD,?_,?_,?_⟩
    · change (0:ℝ) ≤ (r.cutoff : ℝ)
      exact_mod_cast hC
    · change (0:ℝ) ≤ (r.unsplittable : ℝ)
      exact_mod_cast hU
    · rw [← r.cast_charge]
      exact_mod_cast hQ

theorem frozen_from_checked {cap : ℚ} {rs : List Record}
    (hc : (cap : ℝ) < 6749/6750) (h : checked cap rs)
    (hAnalysis : printedGRH → ∀ N c, baseN < N → Even N →
      slab N ∈ Finset.Icc 71 139 → admissibleCell N c →
      let r := entry rs c
      ∃ energyDifference : ℝ, energyDifference ≤ r.toBudget.energy ∧
        1-r.toBudget.analyticLoss energyDifference ≤
          (∫ t in (0:ℝ)..1, integrand N r.degree t).re / (2*E2 N)) : frozen := by
  apply frozen_from_normalized_integral
  intro hg N hn he hl
  let c := index N
  let r := entry rs c
  have hs : admissibleCell N c := index_spec N hn hl
  obtain ⟨hd,hD,hC,hU,hB⟩ := checked_spec h hs.1
  obtain ⟨e,hE,hI⟩ := hAnalysis hg N c hn he hl hs
  have hLoss := r.toBudget.loss_le_charge hC hU hE
  exact ⟨r.degree,hd,hD,by linarith only [hc,hB,hI,hLoss]⟩

#print axioms frozen_from_checked
end GBLinnikTableSlack
