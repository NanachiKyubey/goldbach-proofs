import Mathlib

-- child 1 zh: 在半窗允许的正间距上，偶间距的素因子局部修正因子的平方和至多为常数乘以对数平方窗宽。
-- child 1 en: Bound the sum of squared local factors over positive gaps of the half-window by a constant times the log-squared scale.
-- child 2 zh: 在半窗允许的正间距上，对数平方加权的奇素数对间距计数平方和至多为常数乘以对数平方与素数个数平方的组合尺度。
-- child 2 en: Bound the sum of squared log-square-scaled prime-pair gap counts over positive gaps of the half-window by a constant times the combined scale.

theorem Conjectures.Cuts.Cut155a87644caabf3fc870e215
    (h₁ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Even x1 then ∏ x2 ∈ x1.primeFactors with (2 : ℕ) < x2, ((↑x2 : ℝ) - (1 : ℝ)) / ((↑x2 : ℝ) - (2 : ℝ)) else (0 : ℝ); ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∀ (x3 : ℝ), (2 : ℝ) ≤ x3 → have x5 : ℝ := Real.log x3 ^ (2 : ℕ); have x6 : ℕ := ⌊x3 / (2 : ℝ)⌋₊; have x7 : ℕ := ⌊(x3 + (123 : ℝ) * x5) / (2 : ℝ)⌋₊; ∑ x8 ∈ Finset.Icc (1 : ℕ) (x7 - x6), x1 x8 ^ (2 : ℕ) ≤ x2 * x5)
    (h₂ : ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∀ (x3 : ℝ), (2 : ℝ) ≤ x3 → have x5 : ℝ := Real.log x3 ^ (2 : ℕ); have x6 : ℕ := ⌊x3 / (2 : ℝ)⌋₊; have x7 : ℕ := ⌊(x3 + (123 : ℝ) * x5) / (2 : ℝ)⌋₊; have x8 : Finset ℕ := {x8 ∈ Finset.Ioc x6 x7 | Nat.Prime x8 ∧ Odd x8}; have x9 : ℝ := (↑x8.card : ℝ) ^ (2 : ℕ); have x10 : ℕ → ℝ := fun (x10 : ℕ) => (↑{x11 ∈ x8 | x11 + x10 ∈ x8}.card : ℝ); ∑ x11 ∈ Finset.Icc (1 : ℕ) (x7 - x6), (x5 * x10 x11) ^ (2 : ℕ) ≤ x2 * x5 * (x9 * x5 + x9 ^ (2 : ℕ))) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Even x1 then ∏ x2 ∈ x1.primeFactors with (2 : ℕ) < x2, ((↑x2 : ℝ) - (1 : ℝ)) / ((↑x2 : ℝ) - (2 : ℝ)) else (0 : ℝ); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∀ (x3 : ℝ),       (2 : ℝ) ≤ x3 →         have x5 : ℝ := Real.log x3 ^ (2 : ℕ);         have x6 : ℕ := ⌊x3 / (2 : ℝ)⌋₊;         have x7 : ℕ := ⌊(x3 + (123 : ℝ) * x5) / (2 : ℝ)⌋₊;         have x8 : Finset ℕ := {x8 ∈ Finset.Ioc x6 x7 | Nat.Prime x8 ∧ Odd x8};         have x9 : ℝ := (↑x8.card : ℝ) ^ (2 : ℕ);         have x10 : ℕ → ℝ := fun (x10 : ℕ) => (↑{x11 ∈ x8 | x11 + x10 ∈ x8}.card : ℝ);         ∑ x11 ∈ Finset.Icc (1 : ℕ) (x7 - x6), (x5 * x10 x11 - x9 * x1 x11) ^ (2 : ℕ) ≤ x2 * x5 * (x9 * x5 + x9 ^ (2 : ℕ))) := by
  rcases h₁ with ⟨c1, hc1_pos, hc1⟩
  rcases h₂ with ⟨c2, hc2_pos, hc2⟩
  refine ⟨2 * c2 + 2 * c1, by linarith, ?_⟩
  intro x3 hx3
  let x1 : ℕ → ℝ := fun (x1 : ℕ) => if Even x1 then ∏ x2 ∈ x1.primeFactors with (2 : ℕ) < x2, ((↑x2 : ℝ) - (1 : ℝ)) / ((↑x2 : ℝ) - (2 : ℝ)) else (0 : ℝ)
  let x5 : ℝ := Real.log x3 ^ (2 : ℕ)
  let x6 : ℕ := ⌊x3 / (2 : ℝ)⌋₊
  let x7 : ℕ := ⌊(x3 + (123 : ℝ) * x5) / (2 : ℝ)⌋₊
  let x8 : Finset ℕ := {x8 ∈ Finset.Ioc x6 x7 | Nat.Prime x8 ∧ Odd x8}
  let x9 : ℝ := (↑x8.card : ℝ) ^ (2 : ℕ)
  let x10 : ℕ → ℝ := fun (x10 : ℕ) => (↑{x11 ∈ x8 | x11 + x10 ∈ x8}.card : ℝ)
  have h1_bound : ∑ k ∈ Finset.Icc (1 : ℕ) (x7 - x6), x1 k ^ (2 : ℕ) ≤ c1 * x5 := hc1 x3 hx3
  have h2_bound : ∑ k ∈ Finset.Icc (1 : ℕ) (x7 - x6), (x5 * x10 k) ^ (2 : ℕ) ≤ c2 * x5 * (x9 * x5 + x9 ^ (2 : ℕ)) := hc2 x3 hx3
  change ∑ k ∈ Finset.Icc (1 : ℕ) (x7 - x6), (x5 * x10 k - x9 * x1 k) ^ (2 : ℕ) ≤ (2 * c2 + 2 * c1) * x5 * (x9 * x5 + x9 ^ (2 : ℕ))
  have h_term (k : ℕ) : (x5 * x10 k - x9 * x1 k) ^ (2 : ℕ) ≤
      2 * (x5 * x10 k) ^ (2 : ℕ) + (2 * x9 ^ (2 : ℕ)) * x1 k ^ (2 : ℕ) := by
    have h_id : (x5 * x10 k - x9 * x1 k) ^ (2 : ℕ) + (x5 * x10 k + x9 * x1 k) ^ (2 : ℕ) =
        2 * (x5 * x10 k) ^ (2 : ℕ) + (2 * x9 ^ (2 : ℕ)) * x1 k ^ (2 : ℕ) := by ring
    have h_nn : (0 : ℝ) ≤ (x5 * x10 k + x9 * x1 k) ^ (2 : ℕ) := sq_nonneg (x5 * x10 k + x9 * x1 k)
    linarith
  have h_sum : ∑ k ∈ Finset.Icc (1 : ℕ) (x7 - x6), (x5 * x10 k - x9 * x1 k) ^ (2 : ℕ) ≤
      ∑ k ∈ Finset.Icc (1 : ℕ) (x7 - x6), (2 * (x5 * x10 k) ^ (2 : ℕ) + (2 * x9 ^ (2 : ℕ)) * x1 k ^ (2 : ℕ)) :=
    Finset.sum_le_sum (fun k _ => h_term k)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h_sum
  have hx5_nn : (0 : ℝ) ≤ x5 := sq_nonneg (Real.log x3)
  have hx9_nn : (0 : ℝ) ≤ x9 := sq_nonneg (↑x8.card : ℝ)
  have h1_scaled : (2 * x9 ^ (2 : ℕ)) * ∑ k ∈ Finset.Icc (1 : ℕ) (x7 - x6), x1 k ^ (2 : ℕ) ≤
      (2 * x9 ^ (2 : ℕ)) * (c1 * x5) :=
    mul_le_mul_of_nonneg_left h1_bound (by positivity)
  have h2_scaled : 2 * ∑ k ∈ Finset.Icc (1 : ℕ) (x7 - x6), (x5 * x10 k) ^ (2 : ℕ) ≤
      2 * (c2 * x5 * (x9 * x5 + x9 ^ (2 : ℕ))) := by linarith
  have h_extra : (0 : ℝ) ≤ 2 * c1 * x5 * (x9 * x5) := by positivity
  have h_alg : (2 * c2 + 2 * c1) * x5 * (x9 * x5 + x9 ^ (2 : ℕ)) =
      2 * (c2 * x5 * (x9 * x5 + x9 ^ (2 : ℕ))) + (2 * x9 ^ (2 : ℕ)) * (c1 * x5) + 2 * c1 * x5 * (x9 * x5) := by ring
  linarith
