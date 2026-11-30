import Mathlib

-- child 1 zh: 单独处理不含零且恰有两个允许数字的字母表。
-- child 1 en: Handle zero-free alphabets with exactly two allowed digits.
-- child 2 zh: 处理不含零且至少有三个允许数字的字母表。
-- child 2 en: Handle zero-free alphabets with at least three allowed digits.
theorem Conjectures.Cuts.Cut869575f027d0d07af6cccaeb
    (hTwo :
      ∀ [DecidablePred (fun n : ℕ =>
        ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)],
        ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b →
          2 ≤ D.card → D.card = 2 → 0 ∉ D →
          ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
            let A := (Finset.Icc 1 X).filter
              (fun n => (b.digits n).all (fun d => decide (d ∈ D)))
            let E := A.filter (fun n => Even n)
            let good := fun n : ℕ =>
              ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
            let R := E.filter good
            (R.card : ℝ) + C * Real.sqrt (A.card : ℝ) ≥ (E.card : ℝ))
    (hMany :
      ∀ [DecidablePred (fun n : ℕ =>
        ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)],
        ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b →
          3 ≤ D.card → 0 ∉ D →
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
      ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b →
        2 ≤ D.card → 0 ∉ D →
        ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          let A := (Finset.Icc 1 X).filter
            (fun n => (b.digits n).all (fun d => decide (d ∈ D)))
          let E := A.filter (fun n => Even n)
          let good := fun n : ℕ =>
            ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
          let R := E.filter good
          (R.card : ℝ) + C * Real.sqrt (A.card : ℝ) ≥ (E.card : ℝ) := by
  intro inst b hb D hD hDcard hZero
  by_cases hTwoCard : D.card = 2
  · exact hTwo b hb D hD hDcard hTwoCard hZero
  · have hManyCard : 3 ≤ D.card := by omega
    exact hMany b hb D hD hManyCard hZero
