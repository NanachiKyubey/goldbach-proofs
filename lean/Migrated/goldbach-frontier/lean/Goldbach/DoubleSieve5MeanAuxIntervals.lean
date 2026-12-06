import Goldbach.DoubleSieve5MeanAuxReplacement

/-! Endpoint control for the reciprocal-prime comparison. -/

namespace Goldbach.DS5Mean

open MeasureTheory

/-- A half-open comparison on the common compact support extends to all intervals,
with a single endpoint atom as the possible extra cost. -/
theorem intervalDiscrepancy_of_Ioc {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b E A : ℝ} (hE : 0 ≤ E) (hA : 0 ≤ A)
    (hμ : μ (Set.Icc a b)ᶜ = 0) (hν : ν (Set.Icc a b)ᶜ = 0)
    (hAtom : ∀ u : ℝ, μ.real {u} ≤ A) (hNoAtom : ∀ u : ℝ, ν.real {u} = 0)
    (hIoc : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b → |μ.real (Set.Ioc c d) - ν.real (Set.Ioc c d)| ≤ E) :
    IntervalDiscrepancy μ ν (E + A) := by
  intro S _ hord
  let T := S ∩ Set.Icc a b
  let c := sInf T
  let d := sSup T
  have hm : μ.real T = μ.real S := by
    simp only [T, measureReal_def, measure_inter_conull hμ]
  have hn : ν.real T = ν.real S := by
    simp only [T, measureReal_def, measure_inter_conull hν]
  rw [← hm, ← hn]
  by_cases hT : T.Nonempty
  · have hTa : BddBelow T := ⟨a, fun _ h => h.2.1⟩
    have hTb : BddAbove T := ⟨b, fun _ h => h.2.2⟩
    have hac : a ≤ c := le_csInf hT (fun _ h => h.2.1)
    have hcd : c ≤ d := csInf_le_csSup hT hTa hTb
    have hdb : d ≤ b := csSup_le hT (fun _ h => h.2.2)
    have hs : T ⊆ Set.Icc c d := subset_Icc_csInf_csSup hTa hTb
    have ht : Set.Ioo c d ⊆ T := by
      intro u hu
      obtain ⟨x, hx, hxu⟩ := exists_lt_of_csInf_lt hT hu.1
      obtain ⟨y, hy, huy⟩ := exists_lt_of_lt_csSup hT hu.2
      exact (Set.ordConnected_def.mp (hord.inter Set.ordConnected_Icc) hx hy) ⟨hxu.le, huy.le⟩
    have h₁ : T ⊆ Set.Ioc c d ∪ {c} := by
      intro u hu
      obtain ⟨hcu, hud⟩ := hs hu
      rcases hcu.eq_or_lt with he | hl
      · exact Or.inr he.symm
      · exact Or.inl ⟨hl, hud⟩
    have h₂ : Set.Ioc c d ⊆ T ∪ {d} := by
      intro u hu
      rcases hu.2.eq_or_lt with he | hl
      · exact Or.inr he
      · exact Or.inl (ht ⟨hu.1, hl⟩)
    have hμ₁ := ((measureReal_mono (μ := μ) h₁).trans (measureReal_union_le _ _)).trans
      (add_le_add_right (hAtom c) _)
    have hμ₂ := ((measureReal_mono (μ := μ) h₂).trans (measureReal_union_le _ _)).trans
      (add_le_add_right (hAtom d) _)
    have hνe : ν.real T = ν.real (Set.Ioc c d) := by
      have hν₁ := (measureReal_mono (μ := ν) h₁).trans (measureReal_union_le _ _)
      have hν₂ := (measureReal_mono (μ := ν) h₂).trans (measureReal_union_le _ _)
      rw [hNoAtom, add_zero] at hν₁ hν₂
      exact le_antisymm hν₁ hν₂
    rw [hνe]
    have hε := abs_le.mp (hIoc c d hac hcd hdb)
    apply abs_le.mpr
    constructor <;> linarith only [hμ₁, hμ₂, hε.1, hε.2]
  · rw [Set.not_nonempty_iff_eq_empty.mp hT]
    simp [add_nonneg hE hA]

end Goldbach.DS5Mean
