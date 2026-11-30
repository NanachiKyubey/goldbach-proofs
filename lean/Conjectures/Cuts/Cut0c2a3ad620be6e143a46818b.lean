import Mathlib

/-!
# Cut of `L-goldbach-cut-32e7c66956e0698cadb0b43e`

The frozen statement is split by the parity of the outer x3: every x3 is even or odd,
so an estimate at the even x3s together with an estimate at the odd x3s covers all of them.
The witnesses stay inside the halves, so each x3 keeps its own choice of parameters and the two
premises do not mention each other.

* `h₁` (even x3)
* `h₂` (odd x3)

Sources: the task statement and the plain statement of the task.  No outside proof modules are
imported; the assembly is a case split on the parity of x3.
-/

-- child 1 zh: 偶 x3 上的情形。
-- child 1 en: even x3
-- child 2 zh: 奇 x3 上的情形。
-- child 2 en: odd x3

theorem Conjectures.Cuts.Cut0c2a3ad620be6e143a46818b
    (h₁ : let x1 : ℕ → ℤ → ℤ → Prop := fun (x1 : ℕ) (x2 x3 : ℤ) => (3 : ℤ) ∣ x2 ∧ (3 : ℤ) ∣ x3 ∨ (3 : ℤ) ∣ x2 ∧ ¬(3 : ℤ) ∣ x3 ∧ ¬(3 : ℤ) ∣ (↑x1 : ℤ) - x3 ∨ ¬(3 : ℤ) ∣ x2 ∧ (3 : ℤ) ∣ x3 ∧ ¬(3 : ℤ) ∣ (↑x1 : ℤ) - x2 ∨ ¬(3 : ℤ) ∣ x2 ∧ ¬(3 : ℤ) ∣ x3 ∧ (3 : ℤ) ∣ (↑x1 : ℤ) - x2 - x3; have x2 : ℕ → ℤ → ℤ → Finset ℕ := fun (x2 : ℕ) (x3 x4 : ℤ) => {x5 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime (x2 - x5) ∧ (1 : ℤ) < (↑x5 : ℤ) + x3 ∧ (1 : ℤ) < (↑(x2 - x5) : ℤ) + x4 ∧ ((↑x5 : ℤ) + x3).toNat.primeFactorsList.length ≤ (2 : ℕ) ∧ ((↑(x2 - x5) : ℤ) + x4).toNat.primeFactorsList.length ≤ (2 : ℕ)}; ∀ (x3 : ℕ), Even x3 →   ∃ (x4 : ℝ),     (0 : ℝ) < x4 ∧       x4 < (1 : ℝ) ∧         ∃ (x5 : ℕ),           ∀ (x6 : ℕ),             x5 ≤ x6 →               ∀ (x8 x9 : ℤ),                 x8 ≠ (0 : ℤ) →                   x9 ≠ (0 : ℤ) →                     Even x8 →                       Even x9 →                         (↑x8.natAbs : ℝ) ≤ Real.log (↑x6 : ℝ) ^ x3 →                           (↑x9.natAbs : ℝ) ≤ Real.log (↑x6 : ℝ) ^ x3 →                             let x16 : ℕ → Prop := fun (x16 : ℕ) => Even x16 ∧ x1 x16 x8 x9 ∧ (x2 x16 x8 x9).card = (0 : ℕ);                             (↑(Finset.filter x16 (Finset.Icc (4 : ℕ) x6)).card : ℝ) ≤ (↑x6 : ℝ) ^ ((1 : ℝ) - x4))
    (h₂ : let x1 : ℕ → ℤ → ℤ → Prop := fun (x1 : ℕ) (x2 x3 : ℤ) => (3 : ℤ) ∣ x2 ∧ (3 : ℤ) ∣ x3 ∨ (3 : ℤ) ∣ x2 ∧ ¬(3 : ℤ) ∣ x3 ∧ ¬(3 : ℤ) ∣ (↑x1 : ℤ) - x3 ∨ ¬(3 : ℤ) ∣ x2 ∧ (3 : ℤ) ∣ x3 ∧ ¬(3 : ℤ) ∣ (↑x1 : ℤ) - x2 ∨ ¬(3 : ℤ) ∣ x2 ∧ ¬(3 : ℤ) ∣ x3 ∧ (3 : ℤ) ∣ (↑x1 : ℤ) - x2 - x3; have x2 : ℕ → ℤ → ℤ → Finset ℕ := fun (x2 : ℕ) (x3 x4 : ℤ) => {x5 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime (x2 - x5) ∧ (1 : ℤ) < (↑x5 : ℤ) + x3 ∧ (1 : ℤ) < (↑(x2 - x5) : ℤ) + x4 ∧ ((↑x5 : ℤ) + x3).toNat.primeFactorsList.length ≤ (2 : ℕ) ∧ ((↑(x2 - x5) : ℤ) + x4).toNat.primeFactorsList.length ≤ (2 : ℕ)}; ∀ (x3 : ℕ), Odd x3 →   ∃ (x4 : ℝ),     (0 : ℝ) < x4 ∧       x4 < (1 : ℝ) ∧         ∃ (x5 : ℕ),           ∀ (x6 : ℕ),             x5 ≤ x6 →               ∀ (x8 x9 : ℤ),                 x8 ≠ (0 : ℤ) →                   x9 ≠ (0 : ℤ) →                     Even x8 →                       Even x9 →                         (↑x8.natAbs : ℝ) ≤ Real.log (↑x6 : ℝ) ^ x3 →                           (↑x9.natAbs : ℝ) ≤ Real.log (↑x6 : ℝ) ^ x3 →                             let x16 : ℕ → Prop := fun (x16 : ℕ) => Even x16 ∧ x1 x16 x8 x9 ∧ (x2 x16 x8 x9).card = (0 : ℕ);                             (↑(Finset.filter x16 (Finset.Icc (4 : ℕ) x6)).card : ℝ) ≤ (↑x6 : ℝ) ^ ((1 : ℝ) - x4)) :
    (let x1 : ℕ → ℤ → ℤ → Prop := fun (x1 : ℕ) (x2 x3 : ℤ) => (3 : ℤ) ∣ x2 ∧ (3 : ℤ) ∣ x3 ∨ (3 : ℤ) ∣ x2 ∧ ¬(3 : ℤ) ∣ x3 ∧ ¬(3 : ℤ) ∣ (↑x1 : ℤ) - x3 ∨ ¬(3 : ℤ) ∣ x2 ∧ (3 : ℤ) ∣ x3 ∧ ¬(3 : ℤ) ∣ (↑x1 : ℤ) - x2 ∨ ¬(3 : ℤ) ∣ x2 ∧ ¬(3 : ℤ) ∣ x3 ∧ (3 : ℤ) ∣ (↑x1 : ℤ) - x2 - x3; have x2 : ℕ → ℤ → ℤ → Finset ℕ := fun (x2 : ℕ) (x3 x4 : ℤ) => {x5 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime (x2 - x5) ∧ (1 : ℤ) < (↑x5 : ℤ) + x3 ∧ (1 : ℤ) < (↑(x2 - x5) : ℤ) + x4 ∧ ((↑x5 : ℤ) + x3).toNat.primeFactorsList.length ≤ (2 : ℕ) ∧ ((↑(x2 - x5) : ℤ) + x4).toNat.primeFactorsList.length ≤ (2 : ℕ)}; ∀ (x3 : ℕ),   ∃ (x4 : ℝ),     (0 : ℝ) < x4 ∧       x4 < (1 : ℝ) ∧         ∃ (x5 : ℕ),           ∀ (x6 : ℕ),             x5 ≤ x6 →               ∀ (x8 x9 : ℤ),                 x8 ≠ (0 : ℤ) →                   x9 ≠ (0 : ℤ) →                     Even x8 →                       Even x9 →                         (↑x8.natAbs : ℝ) ≤ Real.log (↑x6 : ℝ) ^ x3 →                           (↑x9.natAbs : ℝ) ≤ Real.log (↑x6 : ℝ) ^ x3 →                             let x16 : ℕ → Prop := fun (x16 : ℕ) => Even x16 ∧ x1 x16 x8 x9 ∧ (x2 x16 x8 x9).card = (0 : ℕ);                             (↑(Finset.filter x16 (Finset.Icc (4 : ℕ) x6)).card : ℝ) ≤ (↑x6 : ℝ) ^ ((1 : ℝ) - x4)) := by
  intro x1 x2
  intro x3
  rcases Nat.even_or_odd x3 with hev | hodd
  · exact h₁ x3 hev
  · exact h₂ x3 hodd
