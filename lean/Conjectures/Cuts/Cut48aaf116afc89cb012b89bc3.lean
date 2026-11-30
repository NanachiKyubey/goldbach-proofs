import Mathlib

-- child 1 zh: 在允许数字集合中，对有双素数表示的偶数给出主导人口规模的下界。
-- child 1 en: Lower-bound represented even targets in the digit-restricted population.
-- child 2 zh: 将允许数字中的偶数精确分成有表示与无表示两类。
-- child 2 en: Partition the digit-restricted even targets into represented and exceptional cases.
theorem Conjectures.Cuts.Cut48aaf116afc89cb012b89bc3
    (hRepresented :
      ∀ [DecidablePred (fun n : ℕ =>
        ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)],
      ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card →
        ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          let A := (Finset.Icc 1 X).filter
            (fun n => (b.digits n).all (fun d => decide (d ∈ D)))
          let E := A.filter (fun n => Even n)
          let good := fun n : ℕ =>
            ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
          let R := E.filter good
          (R.card : ℝ) + C * Real.sqrt (A.card : ℝ) ≥ (E.card : ℝ))
    (hPartition :
      ∀ (E : Finset ℕ) (good : ℕ → Prop) [DecidablePred good],
        (E.card : ℝ) =
          ((E.filter good).card : ℝ) +
            ((E.filter (fun n => ¬ good n)).card : ℝ)) :
    ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card →
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        let A := (Finset.Icc 1 X).filter
          (fun n => (b.digits n).all (fun d => decide (d ∈ D)))
        let bad := fun n : ℕ =>
          Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
        ((@Finset.filter ℕ bad (Classical.decPred bad) A).card : ℝ) ≤
          C * Real.sqrt (A.card : ℝ) := by
  intro b hb D hD hDcard
  classical
  obtain ⟨C, hC, X₀, hLocal⟩ := hRepresented b hb D hD hDcard
  refine ⟨C, hC, X₀, ?_⟩
  intro X hX₀
  let A := (Finset.Icc 1 X).filter
    (fun n => (b.digits n).all (fun d => decide (d ∈ D)))
  let E := A.filter (fun n => Even n)
  let good := fun n : ℕ =>
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
  have hLower := hLocal X hX₀
  have hSplit := hPartition E good
  change ((E.filter good).card : ℝ) + C * Real.sqrt (A.card : ℝ) ≥
    (E.card : ℝ) at hLower
  change (E.card : ℝ) =
    ((E.filter good).card : ℝ) +
      ((E.filter (fun n => ¬ good n)).card : ℝ) at hSplit
  have hBadSet :
      E.filter (fun n => ¬ good n) =
        @Finset.filter ℕ (fun n => Even n ∧ ¬ good n)
          (Classical.decPred _) A := by
    ext n
    simp only [Finset.mem_filter, E]
    tauto
  have hBadEqReal := congrArg (fun s : Finset ℕ => (s.card : ℝ)) hBadSet
  linarith
