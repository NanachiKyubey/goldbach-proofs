import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
child 1 zh: 左半段：在 (X/2, 3X/4] 这一段上，不能写成两个素数之和的偶数个数同样服从 X^(4/7+ε) 的上界。
child 1 en: Left half: on the segment (X/2, 3X/4] the number of even integers that are not a sum of two primes obeys the same X^(4/7+ε) upper bound.
child 2 zh: 右半段：在 (3X/4, X] 这一段上，同样的计数同样服从该上界。
child 2 en: Right half: on the segment (3X/4, X] the same count obeys the same upper bound.
-/

theorem Conjectures.Cuts.Cut9b7748641abdf0893252736e
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 →
      ↑{x7 ∈ Finset.Icc (x5 / (2 : ℕ) + (1 : ℕ)) (3 * x5 / (4 : ℕ)) |
        (4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)}.card ≤
        x3 * ↑x5 ^ ((4 / 7 : ℝ) + x1))
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 →
      ↑{x7 ∈ Finset.Icc (3 * x5 / (4 : ℕ) + (1 : ℕ)) x5 |
        (4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)}.card ≤
        x3 * ↑x5 ^ ((4 / 7 : ℝ) + x1)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 →
      ↑{x7 ∈ Finset.Icc (x5 / (2 : ℕ) + (1 : ℕ)) x5 |
        (4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)}.card ≤
        x3 * ↑x5 ^ ((4 / 7 : ℝ) + x1)) := by
  intro x1 hx1
  obtain ⟨C₁, N₁, hC₁, hN₁⟩ := h₁ x1 hx1
  obtain ⟨C₂, N₂, hC₂, hN₂⟩ := h₂ x1 hx1
  refine ⟨C₁ + C₂, max N₁ N₂, add_pos hC₁ hC₂, ?_⟩
  intro X hX
  have h1' := hN₁ X (le_trans (le_max_left _ _) hX)
  have h2' := hN₂ X (le_trans (le_max_right _ _) hX)
  have hset : {x7 ∈ Finset.Icc (X / (2 : ℕ) + (1 : ℕ)) X |
        (4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)} =
      ({x7 ∈ Finset.Icc (X / (2 : ℕ) + (1 : ℕ)) (3 * X / (4 : ℕ)) |
          (4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)} ∪
       {x7 ∈ Finset.Icc (3 * X / (4 : ℕ) + (1 : ℕ)) X |
          (4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)}) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hc : x ≤ 3 * X / 4
      · exact Or.inl ⟨⟨h1, hc⟩, h3⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, h3⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨h1, by omega⟩, h3⟩
      · exact ⟨⟨by omega, h2⟩, h3⟩
  calc
    (↑{x7 ∈ Finset.Icc (X / (2 : ℕ) + (1 : ℕ)) X |
        (4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)}.card : ℝ) =
      (↑({x7 ∈ Finset.Icc (X / (2 : ℕ) + (1 : ℕ)) (3 * X / (4 : ℕ)) |
            (4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)} ∪
          {x7 ∈ Finset.Icc (3 * X / (4 : ℕ) + (1 : ℕ)) X |
            (4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)}).card : ℝ) := by
          rw [hset]
    _ ≤ (↑{x7 ∈ Finset.Icc (X / (2 : ℕ) + (1 : ℕ)) (3 * X / (4 : ℕ)) |
            (4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)}.card : ℝ) +
        (↑{x7 ∈ Finset.Icc (3 * X / (4 : ℕ) + (1 : ℕ)) X |
            (4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)}.card : ℝ) := by
          exact_mod_cast (Finset.card_union_le _ _)
    _ ≤ C₁ * (↑X : ℝ) ^ ((4 / 7 : ℝ) + x1) + C₂ * (↑X : ℝ) ^ ((4 / 7 : ℝ) + x1) := add_le_add h1' h2'
    _ = (C₁ + C₂) * (↑X : ℝ) ^ ((4 / 7 : ℝ) + x1) := by ring
