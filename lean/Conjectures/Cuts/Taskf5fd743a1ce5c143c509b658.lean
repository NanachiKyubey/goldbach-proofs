import Mathlib.Algebra.BigOperators.Fin
import Conjectures.Cuts.Task0b7ca415fd2b71f513610b91

theorem Conjectures.Cuts.Taskf5fd743a1ce5c143c509b658 : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 ≤ (1000000 : ℕ) → x2 % (8 : ℕ) = (6 : ℕ) → x2 % (16 : ℕ) ≠ (6 : ℕ) → ∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ ∃ (x10 : Fin (6 : ℕ) → ℕ), x2 = x8 + x9 + ∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ))) := by
  refine ⟨16, ?_⟩
  intro n hn₀ heven hn₁ _ _
  have hshiftEven : Even (n - 2) := by
    obtain ⟨k, hk⟩ := heven
    exact ⟨k - 1, by omega⟩
  -- The verified pair for the shifted target leaves six copies of two.
  obtain ⟨p, _, hp, hq⟩ :=
    Conjectures.Cuts.Task0b7ca415fd2b71f513610b91 (n - 2) hshiftEven (by omega) (by omega)
  refine ⟨p, n - 2 - 10 - p, hp, hq, fun _ => 0, ?_⟩
  change n = p + (n - 2 - 10 - p) + ∑ _ : Fin 6, (2 : ℕ) ^ (0 + 1)
  have hsum : (∑ _ : Fin 6, (2 : ℕ) ^ (0 + 1)) = 12 := by decide
  have hq₂ := hq.two_le
  rw [hsum]
  omega
