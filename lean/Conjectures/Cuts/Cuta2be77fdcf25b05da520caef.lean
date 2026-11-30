import Mathlib

-- child 1 zh: 对不含零的允许数字集证明例外目标的平方根上界。
-- child 1 en: Prove the square-root exceptional bound for digit sets that omit zero.
-- child 2 zh: 对含零的允许数字集证明同一平方根上界。
-- child 2 en: Prove the same square-root exceptional bound for digit sets containing zero.
theorem Conjectures.Cuts.Cuta2be77fdcf25b05da520caef
    (hNoZero :
      ∀ [DecidablePred (fun n : ℕ =>
        ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)],
        ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card →
          0 ∉ D →
          ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
            let A := (Finset.Icc 1 X).filter
              (fun n => (b.digits n).all (fun d => decide (d ∈ D)))
            let E := A.filter (fun n => Even n)
            let good := fun n : ℕ =>
              ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
            let R := E.filter good
            (R.card : ℝ) + C * Real.sqrt (A.card : ℝ) ≥ (E.card : ℝ))
    (hHasZero :
      ∀ [DecidablePred (fun n : ℕ =>
        ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)],
        ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card →
          0 ∈ D →
          ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
            let A := (Finset.Icc 1 X).filter
              (fun n => (b.digits n).all (fun d => decide (d ∈ D)))
            let E := A.filter (fun n => Even n)
            let good := fun n : ℕ =>
              ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
            let R := E.filter good
            (R.card : ℝ) + C * Real.sqrt (A.card : ℝ) ≥ (E.card : ℝ)) :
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
          (R.card : ℝ) + C * Real.sqrt (A.card : ℝ) ≥ (E.card : ℝ) := by
  intro inst b hb D hD hDcard
  by_cases hZero : 0 ∈ D
  · exact hHasZero b hb D hD hDcard hZero
  · exact hNoZero b hb D hD hDcard hZero
