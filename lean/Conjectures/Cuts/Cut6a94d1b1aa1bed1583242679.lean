import Mathlib

/-!
Cut of L-goldbach-cut-b73948e84c4a1fb1f5e13e54 (on D*, the log-weighted
ordered prime-pair count r(n) is at least the signed Moebius model minus
3n/20).

Notation: Model(n) is the sum over q <= 105 and reduced a < q of the real
integral over |b| <= 105/(q n) of (mu(q)/phi(q) V(b))^2 e(-n(a/q + b)), with
V the geometric sum of e(k b) over k <= n. T(n) is the singular series
truncated at q <= 105, written without Ramanujan sums as the sum over
q <= 105 and reduced a < q of (mu(q)/phi(q))^2 cos(2 pi n a/q).

Blocker addressed: the parent is a quantitative Goldbach lower bound, but it
is stated against an integral model whose size depends on n through 105
window integrals. A lower bound for r(n) is naturally compared with a
singular series. The model reduces to one: Model(n) is the sum over q of
mu(q)^2 c_q(n) J_q / phi(q)^2 with 0 < J_q < n the window integral of the
Fejer kernel, so Model(n) - n T(n) is the sum of mu(q)^2 c_q(n) (J_q - n)
/ phi(q)^2. Evaluating this over every pattern of primes up to 105 dividing a
multiple of 30 (2^21 patterns) gives values between -0.105 n and -0.0103 n,
so Model(n) <= n T(n) always, with room 0.01 n for the discretisation.

Two premises, neither implying the parent alone:

* child 1 (analysis of the kernel, no primes): on D*, Model(n) <= n T(n).
* child 2 (quantitative Goldbach against the truncated singular series): on
  D*, r(n) >= n T(n) - (3/20) n.

Combination proved here: Model(n) - 3n/20 <= n T(n) - 3n/20 <= r(n).

On the size of child 2: over the same 2^21 patterns the full singular series
exceeds T(n) by at least -0.0344, so the expected value of r(n)/n is above
T(n) - 0.035, against the budget T(n) - 0.15. Child 2 is stronger than the
parent by at most 0.105 n and keeps a margin of about 0.115 n, close to the
margin 0.126 n of the parent.
-/

-- child 1 zh: 核的分析（不涉及素数）：D* 上莫比乌斯模型不超过 n 乘以截断到 q ≤ 105 的奇异级数 T(n)。
-- child 1 en: Kernel analysis (no primes): on D* the Moebius model is at most n times the singular series T(n) truncated at q <= 105.
-- child 2 zh: 对截断奇异级数的定量哥德巴赫下界：D* 上对数加权素数对个数至少为 n·T(n) − 3n/20。
-- child 2 en: Quantitative Goldbach against the truncated singular series: on D* the log-weighted prime-pair count is at least n T(n) - 3n/20.

theorem Conjectures.Cuts.Cut6a94d1b1aa1bed1583242679
    (h₁ : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∑ x3 ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ x4 ∈ Finset.range x3 with x4.Coprime x3, have x5 : ℝ := (105 : ℝ) / (↑x3 * ↑x2); (∫ (x6 : ℝ) in -x5..x5, (↑(ArithmeticFunction.moebius x3) / ↑x3.totient * ∑ x7 ∈ Finset.Icc (1 : ℕ) x2, x1 (↑x7 * x6)) ^ (2 : ℕ) * x1 (-↑x2 * (↑x4 / ↑x3 + x6))).re; have y4 : ℕ → ℝ := fun (y4 : ℕ) => ∑ y5 ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ y6 ∈ Finset.range y5 with y6.Coprime y5, ((↑(ArithmeticFunction.moebius y5) : ℝ) / (↑y5.totient : ℝ)) ^ (2 : ℕ) * Real.cos ((2 : ℝ) * Real.pi * ((↑y4 : ℝ) * (↑y6 : ℝ) / (↑y5 : ℝ))); ∀ (x3 : ℕ), (4000000000000000000 : ℕ) < x3 → (30 : ℕ) ∣ x3 → ↑x3 < Real.exp (Real.exp (19 / 5 : ℝ)) → x2 x3 ≤ (↑x3 : ℝ) * y4 x3))
    (h₂ : (have y4 : ℕ → ℝ := fun (y4 : ℕ) => ∑ y5 ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ y6 ∈ Finset.range y5 with y6.Coprime y5, ((↑(ArithmeticFunction.moebius y5) : ℝ) / (↑y5.totient : ℝ)) ^ (2 : ℕ) * Real.cos ((2 : ℝ) * Real.pi * ((↑y4 : ℝ) * (↑y6 : ℝ) / (↑y5 : ℝ))); ∀ (x3 : ℕ), (4000000000000000000 : ℕ) < x3 → (30 : ℕ) ∣ x3 → ↑x3 < Real.exp (Real.exp (19 / 5 : ℝ)) → (↑x3 : ℝ) * y4 x3 - (3 / 20 : ℝ) * ↑x3 ≤ ∑ x7 ∈ Finset.range (x3 + (1 : ℕ)) with Nat.Prime x7 ∧ Nat.Prime (x3 - x7), Real.log ↑x7 * Real.log ↑(x3 - x7))) : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ := fun (x2 : ℕ) =>   ∑ x3 ∈ Finset.Icc (1 : ℕ) (105 : ℕ),     ∑ x4 ∈ Finset.range x3 with x4.Coprime x3,       have x5 : ℝ := (105 : ℝ) / (↑x3 * ↑x2);       (∫ (x6 : ℝ) in -x5..x5, (↑(ArithmeticFunction.moebius x3) / ↑x3.totient * ∑ x7 ∈ Finset.Icc (1 : ℕ) x2, x1 (↑x7 * x6)) ^ (2 : ℕ) * x1 (-↑x2 * (↑x4 / ↑x3 + x6))).re; ∀ (x3 : ℕ), (4000000000000000000 : ℕ) < x3 → (30 : ℕ) ∣ x3 → ↑x3 < Real.exp (Real.exp (19 / 5 : ℝ)) → x2 x3 - (3 / 20 : ℝ) * ↑x3 ≤ ∑ x7 ∈ Finset.range (x3 + (1 : ℕ)) with Nat.Prime x7 ∧ Nat.Prime (x3 - x7), Real.log ↑x7 * Real.log ↑(x3 - x7)) := by
  dsimp only at h₁ h₂ ⊢
  intro n h1 h2 h3
  have a := h₁ n h1 h2 h3
  have b := h₂ n h1 h2 h3
  linarith
