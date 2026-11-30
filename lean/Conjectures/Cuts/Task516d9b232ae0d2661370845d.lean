import Mathlib

/- L-joshi-abc-cut-516d9b232ae0d2661370845d, module Conjectures.Cuts.Task516d9b232ae0d2661370845d.
   zh: L-joshi-abc-cut-1ee90a51fc18cb9f5c92b41a 的拆题前提 1/2：对每个正自然数 x1，
       log (1 + x1) ≤ log (16 * (1 + x1 + x1 ^ 2)) / 2。
   en: Cut premise 1/2: for every positive natural number x1,
       log (1 + x1) <= log (16 * (1 + x1 + x1 ^ 2)) / 2.
   Method (adapted from Conjectures.JoshiAbc.FreyHeight, the same shape with a = 1, b = x1):
   multiply through by 2, rewrite 2 * log (1 + x1) as log ((1 + x1) ^ 2) with `Real.log_pow`,
   and compare the arguments by monotonicity of `Real.log`, the polynomial inequality
   (1 + x1) ^ 2 <= 16 * (1 + x1 + x1 ^ 2) following from x1 >= 1 by `nlinarith`. -/

theorem Conjectures.Cuts.Task516d9b232ae0d2661370845d :
    ∀ (x1 : ℕ), (0 : ℕ) < x1 →
      Real.log ((1 : ℝ) + ↑x1) ≤
        Real.log ((16 : ℝ) * ((1 : ℝ) + ↑x1 + ↑x1 ^ (2 : ℕ))) / (2 : ℝ) := by
  intro x1 hx
  have hx' : (1 : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast hx
  have h1 : (0 : ℝ) < 1 + (x1 : ℝ) := by linarith
  have h2 : (0 : ℝ) < (16 : ℝ) * ((1 : ℝ) + (x1 : ℝ) + (x1 : ℝ) ^ (2 : ℕ)) := by positivity
  have h3 : (1 + (x1 : ℝ)) ^ 2 ≤ (16 : ℝ) * ((1 : ℝ) + (x1 : ℝ) + (x1 : ℝ) ^ (2 : ℕ)) := by
    nlinarith [sq_nonneg ((x1 : ℝ) - 1)]
  have hlog : Real.log ((1 + (x1 : ℝ)) ^ 2) ≤
      Real.log ((16 : ℝ) * ((1 : ℝ) + (x1 : ℝ) + (x1 : ℝ) ^ (2 : ℕ))) :=
    Real.log_le_log (by positivity) h3
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith
