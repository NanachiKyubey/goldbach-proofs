import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

theorem Conjectures.Cuts.Task8e261390be19fa2af60f32f5 : (∀ (x1 x2 x3 x4 : Fin (17 : ℕ) → ℝ), (∀ (x5 : Fin (17 : ℕ)), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ)) → (∀ (x6 x7 : Fin (17 : ℕ)), x6 ≠ x7 → ∀ (x9 x10 : ℝ), |x3 x6 * (x9 - x1 x6) + x4 x6 * (x10 - x2 x6)| < (1 / 2 : ℝ) ∧ |-x4 x6 * (x9 - x1 x6) + x3 x6 * (x10 - x2 x6)| < (1 / 2 : ℝ) → ¬(|x3 x7 * (x9 - x1 x7) + x4 x7 * (x10 - x2 x7)| < (1 / 2 : ℝ) ∧ |-x4 x7 * (x9 - x1 x7) + x3 x7 * (x10 - x2 x7)| < (1 / 2 : ℝ))) → ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → |x1 x7 - x1 x8| ≤ (367553 / 400000 : ℝ) → |x2 x7 - x2 x8| ≤ (367553 / 400000 : ℝ) → (394 / 1000 : ℝ) ≤ |x1 x7 - x1 x8| ∧ (394 / 1000 : ℝ) ≤ |x2 x7 - x2 x8|) := by
  intro x1 x2 x3 x4 hframe hdis i j hij hdx hdy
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
  have hd2 : (1 : ℝ) ≤ (x1 i - x1 j) ^ 2 + (x2 i - x2 j) ^ 2 := by
    by_contra hlt
    push_neg at hlt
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
  constructor
  · by_contra h1
    push_neg at h1
    have e1 : (x1 i - x1 j) ^ 2 < (394 / 1000 : ℝ) ^ 2 := by
      nlinarith [h1, abs_nonneg (x1 i - x1 j), sq_abs (x1 i - x1 j)]
    have e2 : (x2 i - x2 j) ^ 2 ≤ (367553 / 400000 : ℝ) ^ 2 := by
      nlinarith [hdy, abs_nonneg (x2 i - x2 j), sq_abs (x2 i - x2 j)]
    norm_num at e1 e2
    linarith [hd2, e1, e2]
  · by_contra h1
    push_neg at h1
    have e1 : (x2 i - x2 j) ^ 2 < (394 / 1000 : ℝ) ^ 2 := by
      nlinarith [h1, abs_nonneg (x2 i - x2 j), sq_abs (x2 i - x2 j)]
    have e2 : (x1 i - x1 j) ^ 2 ≤ (367553 / 400000 : ℝ) ^ 2 := by
      nlinarith [hdx, abs_nonneg (x1 i - x1 j), sq_abs (x1 i - x1 j)]
    norm_num at e1 e2
    linarith [hd2, e1, e2]
