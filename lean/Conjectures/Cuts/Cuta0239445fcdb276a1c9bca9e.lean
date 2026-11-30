import Mathlib

-- child 1 zh: 对偶数底数证明三数字字母表的例外上界。
-- child 1 en: Prove the three-digit alphabet bound for even bases.
-- child 2 zh: 对奇数底数证明同一例外上界。
-- child 2 en: Prove the same bound for odd bases.
theorem Conjectures.Cuts.Cuta0239445fcdb276a1c9bca9e
    (hEvenBase :
      ∀ [DecidablePred (fun n : ℕ =>
        ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)],
        ∀ b : ℕ, 2 ≤ b → Even b →
          ∀ D : Finset ℕ, D ⊆ Finset.range b →
            3 ≤ D.card → D.card = 3 → 0 ∉ D →
            ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
              let A := (Finset.Icc 1 X).filter
                (fun n => (b.digits n).all (fun d => decide (d ∈ D)))
              let E := A.filter (fun n => Even n)
              let good := fun n : ℕ =>
                ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
              let R := E.filter good
              (R.card : ℝ) + C * Real.sqrt (A.card : ℝ) ≥ (E.card : ℝ))
    (hOddBase :
      ∀ [DecidablePred (fun n : ℕ =>
        ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)],
        ∀ b : ℕ, 2 ≤ b → ¬ Even b →
          ∀ D : Finset ℕ, D ⊆ Finset.range b →
            3 ≤ D.card → D.card = 3 → 0 ∉ D →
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
      ∀ b : ℕ, 2 ≤ b →
        ∀ D : Finset ℕ, D ⊆ Finset.range b →
          3 ≤ D.card → D.card = 3 → 0 ∉ D →
          ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
            let A := (Finset.Icc 1 X).filter
              (fun n => (b.digits n).all (fun d => decide (d ∈ D)))
            let E := A.filter (fun n => Even n)
            let good := fun n : ℕ =>
              ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
            let R := E.filter good
            (R.card : ℝ) + C * Real.sqrt (A.card : ℝ) ≥ (E.card : ℝ) := by
  intro inst b hb D hD hDcard hEq hZero
  by_cases hEven : Even b
  · exact hEvenBase b hb hEven D hD hDcard hEq hZero
  · exact hOddBase b hb hEven D hD hDcard hEq hZero
