import Mathlib

-- child 1 zh: 非本原主特征损失（无条件初等引理）：对 73.2 ≤ y 与任意正整数模数 d，主特征加权和 ψ(y, χ₀) 与切比雪夫函数 ψ(y) 之差至多为 ω(d) log y。
-- child 1 en: Imprimitive principal-character loss (unconditional elementary lemma): for y >= 73.2 and any positive modulus d, the difference between psi(y, chi_0) and Chebyshev psi(y) has norm at most omega(d) log y.
-- child 2 zh: Schoenfeld 黎曼猜想核心界：对 73.2 ≤ y，‖ψ(y) − y‖ ≤ √y · log²y / (8π)。
-- child 2 en: Schoenfeld RH core bound: for y >= 73.2, ‖psi(y) - y‖ <= sqrt(y) * log(y)^2 / (8 * pi).

theorem Conjectures.Cuts.Cut22d6edb8e48eb54b0c8ac228
    (h₁ : ∀ (x1 : ℝ) (x2 : ℕ) [x3 : NeZero x2], 73.2 ≤ x1 →
      ‖∑ x5 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x5) * (1 : DirichletCharacter ℂ x2) ↑x5 -
        ∑ x5 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, (↑(ArithmeticFunction.vonMangoldt x5) : ℂ)‖
        ≤ ↑x2.primeFactors.card * Real.log x1)
    (h₂ : ∀ (x1 : ℝ), 73.2 ≤ x1 →
      ‖∑ x5 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, (↑(ArithmeticFunction.vonMangoldt x5) : ℂ) - ↑x1‖
        ≤ √x1 * (Real.log x1 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi))) :
    (∀ (x1 : ℝ) (x2 : ℕ) [x3 : NeZero x2], 73.2 ≤ x1 →
      ‖∑ x5 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x5) * (1 : DirichletCharacter ℂ x2) ↑x5 - ↑x1‖
        ≤ √x1 * (Real.log x1 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi)) + ↑x2.primeFactors.card * Real.log x1) := by
  intro x1 x2 _ hx1
  have h1 := h₁ x1 x2 hx1
  have h2 := h₂ x1 hx1
  have htri : ‖∑ x5 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x5) * (1 : DirichletCharacter ℂ x2) ↑x5 - ↑x1‖ ≤
      ‖∑ x5 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x5) * (1 : DirichletCharacter ℂ x2) ↑x5 -
        ∑ x5 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, (↑(ArithmeticFunction.vonMangoldt x5) : ℂ)‖ +
      ‖∑ x5 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, (↑(ArithmeticFunction.vonMangoldt x5) : ℂ) - ↑x1‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le
      (∑ x5 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x5) * (1 : DirichletCharacter ℂ x2) ↑x5 -
        ∑ x5 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, (↑(ArithmeticFunction.vonMangoldt x5) : ℂ))
      (∑ x5 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, (↑(ArithmeticFunction.vonMangoldt x5) : ℂ) - ↑x1)
  linarith
