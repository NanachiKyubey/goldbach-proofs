import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

theorem Conjectures.Cuts.Task3dcf9f14b05d277c959043df : (∀ (x1 x2 x3 x4 : Fin (17 : ℕ) → ℝ), (∀ (x5 : Fin (17 : ℕ)), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ)) → (∀ (x6 x7 : Fin (17 : ℕ)), x6 ≠ x7 → ∀ (x9 x10 : ℝ), |x3 x6 * (x9 - x1 x6) + x4 x6 * (x10 - x2 x6)| < (1 / 2 : ℝ) ∧ |-x4 x6 * (x9 - x1 x6) + x3 x6 * (x10 - x2 x6)| < (1 / 2 : ℝ) → ¬(|x3 x7 * (x9 - x1 x7) + x4 x7 * (x10 - x2 x7)| < (1 / 2 : ℝ) ∧ |-x4 x7 * (x9 - x1 x7) + x3 x7 * (x10 - x2 x7)| < (1 / 2 : ℝ))) → ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → (1 : ℝ) ≤ (x1 x7 - x1 x8) ^ (2 : ℕ) + (x2 x7 - x2 x8) ^ (2 : ℕ)) := by
  intro x1 x2 x3 x4 hframe hdis i j hij
  by_contra hlt
  push_neg at hlt
  have key : ∀ a b u v : ℝ, a ^ 2 + b ^ 2 = 1 →
      |a * u + b * v| < 1 / 2 ∨ True := fun _ _ _ _ _ => Or.inr trivial
  have bound : ∀ a b u v : ℝ, a ^ 2 + b ^ 2 = 1 → u ^ 2 + v ^ 2 < 1 / 4 →
      |a * u + b * v| < 1 / 2 := by
    intro a b u v hab huv
    have hexp : (a * u + b * v) ^ 2 = (a ^ 2 + b ^ 2) * (u ^ 2 + v ^ 2) - (a * v - b * u) ^ 2 := by
      ring
    rw [hab, one_mul] at hexp
    have h4 : (a * u + b * v) ^ 2 < 1 / 4 := by
      have := sq_nonneg (a * v - b * u)
      linarith
    rw [abs_lt]
    constructor <;> nlinarith [h4]
  set m1 := (x1 i + x1 j) / 2 with hm1
  set m2 := (x2 i + x2 j) / 2 with hm2
  have hqi : (m1 - x1 i) ^ 2 + (m2 - x2 i) ^ 2 < 1 / 4 := by
    have e1 : m1 - x1 i = (x1 j - x1 i) / 2 := by rw [hm1]; ring
    have e2 : m2 - x2 i = (x2 j - x2 i) / 2 := by rw [hm2]; ring
    rw [e1, e2]
    nlinarith [hlt]
  have hqj : (m1 - x1 j) ^ 2 + (m2 - x2 j) ^ 2 < 1 / 4 := by
    have e1 : m1 - x1 j = (x1 i - x1 j) / 2 := by rw [hm1]; ring
    have e2 : m2 - x2 j = (x2 i - x2 j) / 2 := by rw [hm2]; ring
    rw [e1, e2]
    nlinarith [hlt]
  have hdi : |x3 i * (m1 - x1 i) + x4 i * (m2 - x2 i)| < 1 / 2 ∧
      |-x4 i * (m1 - x1 i) + x3 i * (m2 - x2 i)| < 1 / 2 := by
    constructor
    · exact bound _ _ _ _ (hframe i) hqi
    · have hf : (-x4 i) ^ 2 + (x3 i) ^ 2 = 1 := by
        have := hframe i; nlinarith
      exact bound _ _ _ _ hf hqi
  have hdj : |x3 j * (m1 - x1 j) + x4 j * (m2 - x2 j)| < 1 / 2 ∧
      |-x4 j * (m1 - x1 j) + x3 j * (m2 - x2 j)| < 1 / 2 := by
    constructor
    · exact bound _ _ _ _ (hframe j) hqj
    · have hf : (-x4 j) ^ 2 + (x3 j) ^ 2 = 1 := by
        have := hframe j; nlinarith
      exact bound _ _ _ _ hf hqj
  exact hdis i j hij m1 m2 hdi hdj
