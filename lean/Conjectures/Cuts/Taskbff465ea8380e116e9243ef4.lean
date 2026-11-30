import Mathlib

namespace Conjectures.Cuts.Taskbff465ea8380e116e9243ef4_aux

/-- Orientation normalisation for one tile: from a unit direction `(a, b)` produce an
equivalent direction `(a', b')` (a symmetry of the square applied to the tile's own frame)
with `a' ≥ |b'|`, the same length, the same `|a| + |b|`, and the same rotated square. -/
lemma orient_exists (a b : ℝ) :
    ∃ a' b' : ℝ,
      a' ≥ |b'| ∧
      a' ^ (2 : ℕ) + b' ^ (2 : ℕ) = a ^ (2 : ℕ) + b ^ (2 : ℕ) ∧
      |a'| + |b'| = |a| + |b| ∧
      ∀ X Y : ℝ,
        (|a' * X + b' * Y| = |a * X + b * Y| ∧ |-b' * X + a' * Y| = |-b * X + a * Y|) ∨
        (|a' * X + b' * Y| = |-b * X + a * Y| ∧ |-b' * X + a' * Y| = |a * X + b * Y|) := by
  by_cases h1 : |a| ≥ |b|
  · by_cases h2 : 0 ≤ a
    · refine ⟨|a|, b, h1, ?_, ?_, ?_⟩
      · rw [sq_abs]
      · rw [abs_abs]
      · intro X Y; left
        constructor
        · have h : |a| * X + b * Y = a * X + b * Y := by rw [abs_of_nonneg h2]
          rw [h]
        · have h : -b * X + |a| * Y = -b * X + a * Y := by rw [abs_of_nonneg h2]
          rw [h]
    · have ha : a < 0 := by linarith
      refine ⟨|a|, -b, ?_, ?_, ?_, ?_⟩
      · rw [abs_neg]; exact h1
      · rw [sq_abs]; ring
      · rw [abs_abs, abs_neg]
      · intro X Y; left
        constructor
        · have h : |a| * X + -b * Y = -(a * X + b * Y) := by rw [abs_of_neg ha]; ring
          rw [h, abs_neg]
        · have h : -(-b) * X + |a| * Y = -(-b * X + a * Y) := by rw [abs_of_neg ha]; ring
          rw [h, abs_neg]
  · have h1' : |a| < |b| := by linarith
    by_cases h2 : 0 ≤ b
    · refine ⟨|b|, -a, ?_, ?_, ?_, ?_⟩
      · rw [abs_neg]; exact le_of_lt h1'
      · rw [sq_abs]; ring
      · rw [abs_abs, abs_neg, add_comm]
      · intro X Y; right
        constructor
        · have h : |b| * X + -a * Y = -(-b * X + a * Y) := by rw [abs_of_nonneg h2]; ring
          rw [h, abs_neg]
        · have h : -(-a) * X + |b| * Y = a * X + b * Y := by rw [abs_of_nonneg h2]; ring
          rw [h]
    · have hb : b < 0 := by linarith
      refine ⟨|b|, a, le_of_lt h1', ?_, ?_, ?_⟩
      · rw [sq_abs]; ring
      · rw [abs_abs, add_comm]
      · intro X Y; right
        constructor
        · have h : |b| * X + a * Y = -b * X + a * Y := by rw [abs_of_neg hb]
          rw [h]
        · have h : -a * X + |b| * Y = -(a * X + b * Y) := by rw [abs_of_neg hb]; ring
          rw [h, abs_neg]

/-- The two descriptions of the rotated square agree. -/
lemma region_iff {a b a' b' : ℝ}
    (h : ∀ X Y : ℝ,
      (|a' * X + b' * Y| = |a * X + b * Y| ∧ |-b' * X + a' * Y| = |-b * X + a * Y|) ∨
      (|a' * X + b' * Y| = |-b * X + a * Y| ∧ |-b' * X + a' * Y| = |a * X + b * Y|))
    (X Y : ℝ) :
    (|a' * X + b' * Y| < (1 / 2 : ℝ) ∧ |-b' * X + a' * Y| < (1 / 2 : ℝ)) ↔
    (|a * X + b * Y| < (1 / 2 : ℝ) ∧ |-b * X + a * Y| < (1 / 2 : ℝ)) := by
  rcases h X Y with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; exact and_comm

end Conjectures.Cuts.Taskbff465ea8380e116e9243ef4_aux

open Conjectures.Cuts.Taskbff465ea8380e116e9243ef4_aux

theorem Conjectures.Cuts.Taskbff465ea8380e116e9243ef4 :
    ∀ (x1 : ℝ), (∃ (x2 : Fin (17 : ℕ) → ℝ) (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ), (∀ (x6 : Fin (17 : ℕ)), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * (x1 - x2 x6) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * (x1 - x3 x6)) ∧ ∀ (x6 x7 : Fin (17 : ℕ)), x6 ≠ x7 → ∀ (x9 x10 : ℝ), |x4 x6 * (x9 - x2 x6) + x5 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) ∧ |-x5 x6 * (x9 - x2 x6) + x4 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) → ¬(|x4 x7 * (x9 - x2 x7) + x5 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ) ∧ |-x5 x7 * (x9 - x2 x7) + x4 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ))) → ∃ (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x5 x7 ≥ |x6 x7|) ∧ (∀ (x7 : Fin (17 : ℕ)), x5 x7 ^ (2 : ℕ) + x6 x7 ^ (2 : ℕ) = (1 : ℝ) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x3 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (x1 - x3 x7) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x4 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (x1 - x4 x7)) ∧ ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), |x5 x7 * (x10 - x3 x7) + x6 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) ∧ |-x6 x7 * (x10 - x3 x7) + x5 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) → ¬(|x5 x8 * (x10 - x3 x8) + x6 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ) ∧ |-x6 x8 * (x10 - x3 x8) + x5 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ)) := by
  intro x1 h
  rcases h with ⟨x2, x3, x4, x5, hP, hQ⟩
  choose a' b' ha' hsq hab hreg using fun i => orient_exists (x4 i) (x5 i)
  refine ⟨x2, x3, a', b', ha', ?_, ?_⟩
  · intro i
    obtain ⟨h0, h1, h2, h3, h4⟩ := hP i
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hsq i]; exact h0
    · rw [hab i]; exact h1
    · rw [hab i]; exact h2
    · rw [hab i]; exact h3
    · rw [hab i]; exact h4
  · intro i j hij X Y hnew
    have hold : |x4 i * (X - x2 i) + x5 i * (Y - x3 i)| < (1 / 2 : ℝ) ∧
        |-x5 i * (X - x2 i) + x4 i * (Y - x3 i)| < (1 / 2 : ℝ) :=
      (region_iff (hreg i) (X - x2 i) (Y - x3 i)).mp hnew
    have hnot := hQ i j hij X Y hold
    intro hnewj
    exact hnot ((region_iff (hreg j) (X - x2 j) (Y - x3 j)).mp hnewj)
