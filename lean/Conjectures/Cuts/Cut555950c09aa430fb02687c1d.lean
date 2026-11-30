import Mathlib
import Conjectures.Goldbach.MajorNumeratorDilation

/-!
# Cut of the lower-half task

The frozen statement asks, for all large X, for an exceptional set of even targets in
[X, 3X/2] of size at most C X^(4/7), outside which each target admits an arc-width profile
with the one-sided minor-arc bound -(3/4) n.  This file splits that target interval at its
midpoint 5X/4 and isolates the two halves as independent closed premises.  The gluing takes
the union of the two exceptional sets, whose sizes add, and applies the half that contains
the target.

* premise 1: even targets in [X, 5X/4];
* premise 2: even targets in (5X/4, 3X/2].
-/

-- child 1 zh: 下半区的下四分之一（解析输入）：同样的例外集与自适应弧宽单侧界，但只对 [X, 5X/4] 中的偶数 n 陈述。
-- child 1 en: Lower quarter of the lower half (analytic input): the same exceptional set and adaptive arc-width one-sided bound, stated only for even n in [X, 5X/4].
-- child 2 zh: 下半区的上四分之一（解析输入）：同样的结论，但只对 (5X/4, 3X/2] 中的偶数 n 陈述。
-- child 2 en: Upper quarter of the lower half (analytic input): the same conclusion, stated only for even n in (5X/4, 3X/2].

theorem Conjectures.Cuts.Cut555950c09aa430fb02687c1d
    (h₁ : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ x2, ∃ (x5 : Finset ℕ), ↑x5.card ≤ x1 * ↑x3 ^ (4 / 7 : ℝ) ∧ ∀ x6 ∈ {x7 ∈ Finset.Icc x3 ((2 : ℕ) * x3) | Even x7 ∧ (2 : ℕ) * x7 ≤ (3 : ℕ) * x3 ∧ (4 : ℕ) * x7 ≤ (5 : ℕ) * x3}, x6 ∉ x5 → ∃ (x9 : ℕ → ℕ → ℝ), (∀ (x10 x11 : ℕ), (1 / 2 : ℝ) ≤ x9 x10 x11 ∧ x9 x10 x11 ≤ (2 : ℝ)) ∧ -(3 / 4 : ℝ) * ↑x6 ≤ (∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ) ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - ↑x13 / ↑x12| ≤ x9 x12 x13 * ↑(Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) / (↑x12 * ↑x6)}ᶜ.indicator (fun (x11 : ℝ) => (∑ x12 ∈ Finset.range (x6 + (1 : ℕ)), ↑(if Nat.Prime x12 then Real.log ↑x12 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x12 * x11)) * Complex.I)) ^ (2 : ℕ) * Complex.exp (↑((2 : ℝ) * Real.pi * (-↑x6 * x11)) * Complex.I)) x10).re))
    (h₂ : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ x2, ∃ (x5 : Finset ℕ), ↑x5.card ≤ x1 * ↑x3 ^ (4 / 7 : ℝ) ∧ ∀ x6 ∈ {x7 ∈ Finset.Icc x3 ((2 : ℕ) * x3) | Even x7 ∧ (2 : ℕ) * x7 ≤ (3 : ℕ) * x3 ∧ ¬ ((4 : ℕ) * x7 ≤ (5 : ℕ) * x3)}, x6 ∉ x5 → ∃ (x9 : ℕ → ℕ → ℝ), (∀ (x10 x11 : ℕ), (1 / 2 : ℝ) ≤ x9 x10 x11 ∧ x9 x10 x11 ≤ (2 : ℝ)) ∧ -(3 / 4 : ℝ) * ↑x6 ≤ (∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ) ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - ↑x13 / ↑x12| ≤ x9 x12 x13 * ↑(Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) / (↑x12 * ↑x6)}ᶜ.indicator (fun (x11 : ℝ) => (∑ x12 ∈ Finset.range (x6 + (1 : ℕ)), ↑(if Nat.Prime x12 then Real.log ↑x12 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x12 * x11)) * Complex.I)) ^ (2 : ℕ) * Complex.exp (↑((2 : ℝ) * Real.pi * (-↑x6 * x11)) * Complex.I)) x10).re)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ x2, ∃ (x5 : Finset ℕ), ↑x5.card ≤ x1 * ↑x3 ^ (4 / 7 : ℝ) ∧ ∀ x6 ∈ {x7 ∈ Finset.Icc x3 ((2 : ℕ) * x3) | Even x7 ∧ (2 : ℕ) * x7 ≤ (3 : ℕ) * x3}, x6 ∉ x5 → ∃ (x9 : ℕ → ℕ → ℝ), (∀ (x10 x11 : ℕ), (1 / 2 : ℝ) ≤ x9 x10 x11 ∧ x9 x10 x11 ≤ (2 : ℝ)) ∧ -(3 / 4 : ℝ) * ↑x6 ≤ (∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ) ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - ↑x13 / ↑x12| ≤ x9 x12 x13 * ↑(Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) / (↑x12 * ↑x6)}ᶜ.indicator (fun (x11 : ℝ) => (∑ x12 ∈ Finset.range (x6 + (1 : ℕ)), ↑(if Nat.Prime x12 then Real.log ↑x12 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x12 * x11)) * Complex.I)) ^ (2 : ℕ) * Complex.exp (↑((2 : ℝ) * Real.pi * (-↑x6 * x11)) * Complex.I)) x10).re) := by
  obtain ⟨C₁, hC₁, N₁, h₁⟩ := h₁
  obtain ⟨C₂, hC₂, N₂, h₂⟩ := h₂
  refine ⟨C₁ + C₂, by linarith, max N₁ N₂, ?_⟩
  intro X hX
  obtain ⟨D₁, hD₁, h₁⟩ := h₁ X (le_trans (le_max_left N₁ N₂) hX)
  obtain ⟨D₂, hD₂, h₂⟩ := h₂ X (le_trans (le_max_right N₁ N₂) hX)
  refine ⟨D₁ ∪ D₂, ?_, ?_⟩
  · calc ((D₁ ∪ D₂).card : ℝ) ≤ (D₁.card : ℝ) + (D₂.card : ℝ) := by
          exact_mod_cast Finset.card_union_le D₁ D₂
      _ ≤ C₁ * (X : ℝ) ^ (4 / 7 : ℝ) + C₂ * (X : ℝ) ^ (4 / 7 : ℝ) := add_le_add hD₁ hD₂
      _ = (C₁ + C₂) * (X : ℝ) ^ (4 / 7 : ℝ) := by ring
  · intro n hn hnD
    have hnI : n ∈ Finset.Icc X (2 * X) := (Finset.mem_filter.mp hn).1
    have hnP : Even n ∧ (2 : ℕ) * n ≤ (3 : ℕ) * X := (Finset.mem_filter.mp hn).2
    have hnD₁ : n ∉ D₁ := fun h => hnD (Finset.mem_union.mpr (Or.inl h))
    have hnD₂ : n ∉ D₂ := fun h => hnD (Finset.mem_union.mpr (Or.inr h))
    by_cases hq : (4 : ℕ) * n ≤ (5 : ℕ) * X
    · exact h₁ n (Finset.mem_filter.mpr ⟨hnI, ⟨hnP.1, hnP.2, hq⟩⟩) hnD₁
    · exact h₂ n (Finset.mem_filter.mpr ⟨hnI, ⟨hnP.1, hnP.2, hq⟩⟩) hnD₂
