import Mathlib

/-! Cut of `L-goldbach-cut-22f1e5d4b3cb7b6c705bd772` into an initial segment and a tail.

child 1 zh: 初段 n ≤ 10^12（无阈值）。
child 1 en: Initial segment n <= 10^12 (no threshold).
child 2 zh: 尾段 n > 10^12（保留阈值）。
child 2 en: Tail n > 10^12 (threshold retained).
-/

theorem Conjectures.Cuts.Cut59ed124d2c5777b66639e6ea
    (h1 : ∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ x3, x3 ≤ (10 : ℕ) ^ (12 : ℕ) →         have x5 : Finset ℕ := Finset.filter Odd (Finset.Ico x3 ((2 : ℕ) * x3));         have x6 : ℕ → ℕ := fun (x6 : ℕ) => {x7 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ)) | Nat.Prime (x6 - (2 : ℕ) ^ x7)}.card;         ↑(∑ x7 ∈ x5, (x6 x7 - (1 : ℕ))) ≤ ((1 : ℝ) / ((2 : ℝ) * Real.log (2 : ℝ)) - (1 / 2 : ℝ) - x1) * ↑x5.card)
    (h2 : ∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∃ (x2 : ℕ), ∀ x3 ≥ x2, (10 : ℕ) ^ (12 : ℕ) < x3 →         have x5 : Finset ℕ := Finset.filter Odd (Finset.Ico x3 ((2 : ℕ) * x3));         have x6 : ℕ → ℕ := fun (x6 : ℕ) => {x7 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ)) | Nat.Prime (x6 - (2 : ℕ) ^ x7)}.card;         ↑(∑ x7 ∈ x5, (x6 x7 - (1 : ℕ))) ≤ ((1 : ℝ) / ((2 : ℝ) * Real.log (2 : ℝ)) - (1 / 2 : ℝ) - x1) * ↑x5.card) :
    (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∃ (x2 : ℕ),       ∀ x3 ≥ x2,         have x5 : Finset ℕ := Finset.filter Odd (Finset.Ico x3 ((2 : ℕ) * x3));         have x6 : ℕ → ℕ := fun (x6 : ℕ) => {x7 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ)) | Nat.Prime (x6 - (2 : ℕ) ^ x7)}.card;         ↑(∑ x7 ∈ x5, (x6 x7 - (1 : ℕ))) ≤ ((1 : ℝ) / ((2 : ℝ) * Real.log (2 : ℝ)) - (1 / 2 : ℝ) - x1) * ↑x5.card) := by
  obtain ⟨c1, hc1, H1⟩ := h1
  obtain ⟨c2, hc2, N, H2⟩ := h2
  refine ⟨min c1 c2, lt_min hc1 hc2, max N ((10 : ℕ) ^ (12 : ℕ)), ?_⟩
  intro n hn
  have hK : (0:ℝ) ≤ ↑(Finset.filter Odd (Finset.Ico n (2 * n))).card := by positivity
  have hle : (1 : ℝ) / ((2 : ℝ) * Real.log (2 : ℝ)) - (1 / 2 : ℝ) - c1
      ≤ (1 : ℝ) / ((2 : ℝ) * Real.log (2 : ℝ)) - (1 / 2 : ℝ) - min c1 c2 := by
    have := min_le_left c1 c2; linarith
  have hle2 : (1 : ℝ) / ((2 : ℝ) * Real.log (2 : ℝ)) - (1 / 2 : ℝ) - c2
      ≤ (1 : ℝ) / ((2 : ℝ) * Real.log (2 : ℝ)) - (1 / 2 : ℝ) - min c1 c2 := by
    have := min_le_right c1 c2; linarith
  by_cases h : n ≤ (10 : ℕ) ^ (12 : ℕ)
  · exact le_trans (H1 n h) (mul_le_mul_of_nonneg_right hle hK)
  · push_neg at h
    exact le_trans (H2 n (le_trans (le_max_left _ _) hn) h) (mul_le_mul_of_nonneg_right hle2 hK)
