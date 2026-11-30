import Mathlib

-- child 1 zh: 有限段 x3 ≤ 1000，剩余界成立。
-- child 1 en: Finite range x3 up to 1000, the remaining bound holds.
-- child 2 zh: 大段 1000 < x3 ≤ 10^12，同一下界成立。
-- child 2 en: Large range above 1000 up to 10^12, the same lower bound holds.

theorem Conjectures.Cuts.Cutfa3e1d08b91776f6a71d2159
    (h1 : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → x3 ≤ (1000 : ℕ) →       have x6 : ℕ := (2 : ℕ) ^ x3;       have x7 : ℕ := (2 : ℕ) ^ (x3 - x3 / (4 : ℕ));       have x8 : ℕ := (2 : ℕ) ^ (x3 / (4 : ℕ) - (3 : ℕ));       have x9 : ℕ → ℕ → ℕ := fun (x9 x10 : ℕ) => x6 / (2 : ℕ) + x9 * x7 + x10;       have x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => x1 (x9 x10 x11);       have x11 : ℕ → ℕ → ℝ := fun (x11 x12 : ℕ) => x1 (x6 - x9 x11 x12);       -↑x6 / (128 : ℝ) ≤ ∑ x12 ∈ Finset.range x8, (∑ x13 ∈ Finset.range x7, ∑ x14 ∈ Finset.range x7, if x14 ≤ x13 then (0 : ℝ) else (x10 x12 x13 - x10 x12 x14) * (x11 x12 x13 - x11 x12 x14)) / ((2 : ℝ) * ↑x7))
    (h2 : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → (1000 : ℕ) < x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) →       have x6 : ℕ := (2 : ℕ) ^ x3;       have x7 : ℕ := (2 : ℕ) ^ (x3 - x3 / (4 : ℕ));       have x8 : ℕ := (2 : ℕ) ^ (x3 / (4 : ℕ) - (3 : ℕ));       have x9 : ℕ → ℕ → ℕ := fun (x9 x10 : ℕ) => x6 / (2 : ℕ) + x9 * x7 + x10;       have x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => x1 (x9 x10 x11);       have x11 : ℕ → ℕ → ℝ := fun (x11 x12 : ℕ) => x1 (x6 - x9 x11 x12);       -↑x6 / (128 : ℝ) ≤ ∑ x12 ∈ Finset.range x8, (∑ x13 ∈ Finset.range x7, ∑ x14 ∈ Finset.range x7, if x14 ≤ x13 then (0 : ℝ) else (x10 x12 x13 - x10 x12 x14) * (x11 x12 x13 - x11 x12 x14)) / ((2 : ℝ) * ↑x7)) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); ∃ (x2 : ℕ),   ∀ x3 ≥ x2,     x3 ≤ (10 : ℕ) ^ (12 : ℕ) →       have x6 : ℕ := (2 : ℕ) ^ x3;       have x7 : ℕ := (2 : ℕ) ^ (x3 - x3 / (4 : ℕ));       have x8 : ℕ := (2 : ℕ) ^ (x3 / (4 : ℕ) - (3 : ℕ));       have x9 : ℕ → ℕ → ℕ := fun (x9 x10 : ℕ) => x6 / (2 : ℕ) + x9 * x7 + x10;       have x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => x1 (x9 x10 x11);       have x11 : ℕ → ℕ → ℝ := fun (x11 x12 : ℕ) => x1 (x6 - x9 x11 x12);       -↑x6 / (128 : ℝ) ≤ ∑ x12 ∈ Finset.range x8, (∑ x13 ∈ Finset.range x7, ∑ x14 ∈ Finset.range x7, if x14 ≤ x13 then (0 : ℝ) else (x10 x12 x13 - x10 x12 x14) * (x11 x12 x13 - x11 x12 x14)) / ((2 : ℝ) * ↑x7)) := by
  obtain ⟨n1, h1⟩ := h1
  obtain ⟨n2, h2⟩ := h2
  refine ⟨max n1 n2, ?_⟩
  intro x3 hx h12
  by_cases hle : x3 ≤ (1000 : ℕ)
  · exact h1 x3 (le_trans (le_max_left n1 n2) hx) hle
  · exact h2 x3 (le_trans (le_max_right n1 n2) hx) (by omega) h12
