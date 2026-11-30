import Mathlib

namespace Conjectures.Cuts

theorem Taskf2c197e3e9e3d0e88ec2b3f9 :
    ∀ x1 ≤ (20 : ℕ), (4000000000000000000 : ℕ) < x1 → (30 : ℕ) ∣ x1 →
      ↑x1 < Real.exp (Real.exp (19 / 5 : ℝ)) →
      (∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ x6 + x7 = x1) ∨
        ∃ (x6 : ℕ) (x7 : ℕ) (x8 : ℕ) (x9 : ℕ) (x10 : ℕ) (x11 : ℕ),
          x6 ≠ x9 ∧
            (Nat.Prime x6 ∧ Nat.Prime x7 ∧ Nat.Prime x8 ∧ x7 < x8 ∧ ¬x7 ∣ x1 ∧
              x1 < x7 ^ (3 : ℕ) ∧ x1 = x6 + x7 * x8) ∧
            Nat.Prime x9 ∧ Nat.Prime x10 ∧ Nat.Prime x11 ∧ x10 < x11 ∧ ¬x10 ∣ x1 ∧
              x1 < x10 ^ (3 : ℕ) ∧ x1 = x9 + x10 * x11 := by
  intro x1 hx1 hbig _ _
  omega

end Conjectures.Cuts
