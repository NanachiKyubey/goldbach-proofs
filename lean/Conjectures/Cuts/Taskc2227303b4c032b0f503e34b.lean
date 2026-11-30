import Mathlib
import Conjectures.Goldbach.FareyLateFirstHitFactorSwitch
import Conjectures.Goldbach.FareyLatePrimeSquareLoss

theorem Conjectures.Cuts.Taskc2227303b4c032b0f503e34b : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); let x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊; let x5 : ℕ → ℕ := Nat.sqrt; ∃ (x6 : ℕ),   (64 : ℕ) ≤ x6 ∧     ∀ (x7 : ℕ),       x6 ≤ x7 →         x7 ≤ (10 : ℕ) ^ (6 : ℕ) →           Even x7 →             have x11 : ℕ := {x11 ∈ x1 x7 | x11.Coprime x7 ∧ x4 x7 < (x11 * (x7 - x11)).minFac ∧ (x11 * (x7 - x11)).minFac ≤ x5 x7}.card;             (↑x11 : ℝ) ≤ x3 x7 (x4 x7) - x3 x7 (x5 x7) + x3 x7 (x5 x7) / (2 : ℝ)) := by
  intro window primes main cube square
  refine ⟨1000001, by decide, ?_⟩
  intro n hlo hhi
  omega
