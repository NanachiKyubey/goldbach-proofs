import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat

theorem Conjectures.Cuts.Taskbe5ef14e06582d2e3e81336e : (have x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); ∀ (x2 x3 : ℕ),   (10 : ℕ) ≤ x2 →     x2 ≤ x3 →       x3 ≤ (2 : ℕ) * x2 →         x3 % (6 : ℕ) = (4 : ℕ) →           have x8 : ℕ := (x3 - (10 : ℕ)) / (6 : ℕ);           have x9 : ℕ := x2.sqrt / (12 : ℕ);           (∃ x10 ∈ Finset.Icc ((x8 + (1 : ℕ)) / (2 : ℕ) - x9) (x8 / (2 : ℕ) + x9), x10 ≤ x8 ∧ x1 ((6 : ℕ) * x10 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x8 - x10) + (5 : ℕ))) → ∃ (x11 : ℕ) (x12 : ℕ), Nat.Prime x11 ∧ Nat.Prime x12 ∧ x11 + x12 = x3 ∧ (x11 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ) ∧ (x12 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ) ∧ (x11 - x12) ^ (2 : ℕ) ≤ x3 ∧ (x12 - x11) ^ (2 : ℕ) ≤ x3) := by
  dsimp only
  intro Y n hY hYn hn2 hmod hex
  obtain ⟨x, hx, hxle, hp, hq⟩ := hex
  rw [Finset.mem_Icc] at hx
  have hs : 12 * (Nat.sqrt Y / 12) ≤ Nat.sqrt Y := Nat.mul_div_le _ _
  have hsY : Nat.sqrt Y ^ 2 ≤ Y := Nat.sqrt_le' Y
  refine ⟨6 * x + 5, 6 * ((n - 10) / 6 - x) + 5, hp.1, hq.1, by omega, hp.2, hq.2, ?_, ?_⟩
  · have h1 : 6 * x + 5 - (6 * ((n - 10) / 6 - x) + 5) ≤ Nat.sqrt Y := by omega
    calc _ ≤ Nat.sqrt Y ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ Y := hsY
      _ ≤ n := hYn
  · have h1 : 6 * ((n - 10) / 6 - x) + 5 - (6 * x + 5) ≤ Nat.sqrt Y := by omega
    calc _ ≤ Nat.sqrt Y ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ Y := hsY
      _ ≤ n := hYn
