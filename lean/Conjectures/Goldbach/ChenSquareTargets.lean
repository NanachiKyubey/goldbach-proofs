import Mathlib
import Conjectures.Cuts.Cut7efff205cefc119489df1080
import Conjectures.Cuts.Task763de5f85b2797f6b7a9f994
import Conjectures.Cuts.Task499aafec0108780dbe144c35
import Conjectures.Cuts.Task29b8bb2aa376cb5aa234a647
import Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

theorem Conjectures.Goldbach.ChenSquareTargets : (by
  classical
  let chen := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2
  let good := fun n : ℕ => ∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n
  exact ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → (((Finset.Icc 1 X).filter (fun t => ¬good (6*t^2+4))).card:ℝ) ≤ (X:ℝ)^(1-δ)) := by
  exact Conjectures.Cuts.Cut7efff205cefc119489df1080
    Conjectures.Cuts.Task763de5f85b2797f6b7a9f994
    Conjectures.Cuts.Task499aafec0108780dbe144c35
    Conjectures.Cuts.Task29b8bb2aa376cb5aa234a647
    Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
