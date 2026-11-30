import Mathlib

-- child 1 zh: 二次样条去光滑误差在 δ = 1/(2√x) 处无条件不超过 √x 乘以四分之一 log x。
-- child 1 en: The quadratic-spline unsmoothing error at δ = 1/(2√x) is unconditionally at most √x times one quarter of log x.
-- child 2 zh: 在纯 Mathlib GRH 下，δ = 1/(2√x) 处的光滑特征和不超过 √x 乘以 log²x/(8π) + log q·log x/(2π) + 二分之一 log x + 二分之一 log q。
-- child 2 en: Under Mathlib-only GRH the smoothed character sum at δ = 1/(2√x) is at most √x times log²x/(8π) + log q·log x/(2π) + one half of log x + one half of log q.
theorem Conjectures.Cuts.Cutb87606bea05c5a33063d79d1
    (h₁ : ∀ (x : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      (10 : ℝ) ^ (8 : ℕ) ≤ x → (3 : ℕ) ≤ q →
      ‖(∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ ↑n) -
        (∑ n ∈ Finset.Icc (1 : ℕ) ⌊Real.exp ((1 / 2 : ℝ) / √x) * x⌋₊,
          ((ArithmeticFunction.vonMangoldt n *
            (if Real.log ((n : ℝ) / x) ≤ -((1 / 2 : ℝ) / √x) then 1
             else if Real.log ((n : ℝ) / x) ≤ 0 then
               1 - (Real.log ((n : ℝ) / x) + (1 / 2 : ℝ) / √x) ^ 2 / (2 * ((1 / 2 : ℝ) / √x) ^ 2)
             else if Real.log ((n : ℝ) / x) < (1 / 2 : ℝ) / √x then
               ((1 / 2 : ℝ) / √x - Real.log ((n : ℝ) / x)) ^ 2 / (2 * ((1 / 2 : ℝ) / √x) ^ 2)
             else 0) : ℝ) : ℂ) * χ ↑n)‖ ≤
        √x * ((1 / 4 : ℝ) * Real.log x))
    (h₂ : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re →
        x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →
      ∀ (x : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        (10 : ℝ) ^ (8 : ℕ) ≤ x → (3 : ℕ) ≤ q → (q : ℝ) < √x → χ.IsPrimitive →
        χ ≠ (1 : DirichletCharacter ℂ q) →
        ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊Real.exp ((1 / 2 : ℝ) / √x) * x⌋₊,
          ((ArithmeticFunction.vonMangoldt n *
            (if Real.log ((n : ℝ) / x) ≤ -((1 / 2 : ℝ) / √x) then 1
             else if Real.log ((n : ℝ) / x) ≤ 0 then
               1 - (Real.log ((n : ℝ) / x) + (1 / 2 : ℝ) / √x) ^ 2 / (2 * ((1 / 2 : ℝ) / √x) ^ 2)
             else if Real.log ((n : ℝ) / x) < (1 / 2 : ℝ) / √x then
               ((1 / 2 : ℝ) / √x - Real.log ((n : ℝ) / x)) ^ 2 / (2 * ((1 / 2 : ℝ) / √x) ^ 2)
             else 0) : ℝ) : ℂ) * χ ↑n‖ ≤
          √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
            Real.log (q : ℝ) * Real.log x / ((2 : ℝ) * Real.pi) +
            (1 / 2 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ))) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), (10 : ℝ) ^ (8 : ℕ) ≤ x2 → (3 : ℕ) ≤ x3 → ↑x3 < √x2 → x5.IsPrimitive → x5 ≠ (1 : DirichletCharacter ℂ x3) → ‖∑ x11 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x11) * x5 ↑x11‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) := by
  intro hGRH x q inst χ hx hq hqx hprim hne
  have h1 := h₁ x q χ hx hq
  have h2 := h₂ hGRH x q χ hx hq hqx hprim hne
  calc
    ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ ↑n‖ =
        ‖(∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ ↑n) -
          (∑ n ∈ Finset.Icc (1 : ℕ) ⌊Real.exp ((1 / 2 : ℝ) / √x) * x⌋₊,
            ((ArithmeticFunction.vonMangoldt n *
              (if Real.log ((n : ℝ) / x) ≤ -((1 / 2 : ℝ) / √x) then 1
               else if Real.log ((n : ℝ) / x) ≤ 0 then
                 1 - (Real.log ((n : ℝ) / x) + (1 / 2 : ℝ) / √x) ^ 2 / (2 * ((1 / 2 : ℝ) / √x) ^ 2)
               else if Real.log ((n : ℝ) / x) < (1 / 2 : ℝ) / √x then
                 ((1 / 2 : ℝ) / √x - Real.log ((n : ℝ) / x)) ^ 2 / (2 * ((1 / 2 : ℝ) / √x) ^ 2)
               else 0) : ℝ) : ℂ) * χ ↑n) +
          (∑ n ∈ Finset.Icc (1 : ℕ) ⌊Real.exp ((1 / 2 : ℝ) / √x) * x⌋₊,
            ((ArithmeticFunction.vonMangoldt n *
              (if Real.log ((n : ℝ) / x) ≤ -((1 / 2 : ℝ) / √x) then 1
               else if Real.log ((n : ℝ) / x) ≤ 0 then
                 1 - (Real.log ((n : ℝ) / x) + (1 / 2 : ℝ) / √x) ^ 2 / (2 * ((1 / 2 : ℝ) / √x) ^ 2)
               else if Real.log ((n : ℝ) / x) < (1 / 2 : ℝ) / √x then
                 ((1 / 2 : ℝ) / √x - Real.log ((n : ℝ) / x)) ^ 2 / (2 * ((1 / 2 : ℝ) / √x) ^ 2)
               else 0) : ℝ) : ℂ) * χ ↑n)‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖(∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ ↑n) -
          (∑ n ∈ Finset.Icc (1 : ℕ) ⌊Real.exp ((1 / 2 : ℝ) / √x) * x⌋₊,
            ((ArithmeticFunction.vonMangoldt n *
              (if Real.log ((n : ℝ) / x) ≤ -((1 / 2 : ℝ) / √x) then 1
               else if Real.log ((n : ℝ) / x) ≤ 0 then
                 1 - (Real.log ((n : ℝ) / x) + (1 / 2 : ℝ) / √x) ^ 2 / (2 * ((1 / 2 : ℝ) / √x) ^ 2)
               else if Real.log ((n : ℝ) / x) < (1 / 2 : ℝ) / √x then
                 ((1 / 2 : ℝ) / √x - Real.log ((n : ℝ) / x)) ^ 2 / (2 * ((1 / 2 : ℝ) / √x) ^ 2)
               else 0) : ℝ) : ℂ) * χ ↑n)‖ +
        ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊Real.exp ((1 / 2 : ℝ) / √x) * x⌋₊,
          ((ArithmeticFunction.vonMangoldt n *
            (if Real.log ((n : ℝ) / x) ≤ -((1 / 2 : ℝ) / √x) then 1
             else if Real.log ((n : ℝ) / x) ≤ 0 then
               1 - (Real.log ((n : ℝ) / x) + (1 / 2 : ℝ) / √x) ^ 2 / (2 * ((1 / 2 : ℝ) / √x) ^ 2)
             else if Real.log ((n : ℝ) / x) < (1 / 2 : ℝ) / √x then
               ((1 / 2 : ℝ) / √x - Real.log ((n : ℝ) / x)) ^ 2 / (2 * ((1 / 2 : ℝ) / √x) ^ 2)
             else 0) : ℝ) : ℂ) * χ ↑n‖ := norm_add_le _ _
    _ ≤ √x * ((1 / 4 : ℝ) * Real.log x) +
        √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
          Real.log (q : ℝ) * Real.log x / ((2 : ℝ) * Real.pi) +
          (1 / 2 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ)) := add_le_add h1 h2
    _ = √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
          Real.log (q : ℝ) * Real.log x / ((2 : ℝ) * Real.pi) +
          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ)) := by ring
