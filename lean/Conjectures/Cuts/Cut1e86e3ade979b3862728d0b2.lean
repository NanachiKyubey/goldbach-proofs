import Mathlib

-- child 1 zh: 对所有 4×10¹⁸ < n ≤ 10¹⁹，把冯·曼戈尔特和换成对数加权的素数和，固定 105 次弧实部的单侧损失至多为 n/500000。
-- child 1 en: For every 4e18 < n ≤ 1e19, the fixed-105 minor-arc coefficient with von Mangoldt weights is at least the prime-only coefficient minus n/500000.
-- child 2 zh: 在原题第一段中，对数加权素数和的固定 105 次弧实部至少为 −899999n/500000。
-- child 2 en: On the original first slice, the logarithmically weighted prime-only fixed-105 minor-arc coefficient is at least -899999n/500000.

theorem Conjectures.Cuts.Cut1e86e3ade979b3862728d0b2
  (hLoss :
    let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    let S := fun (n : ℕ) (t : ℝ) =>
      ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt k : ℂ) * E ((k : ℝ) * t)
    let P := fun (n : ℕ) (t : ℝ) =>
      ∑ k ∈ (Finset.Icc 1 n).filter Nat.Prime, (Real.log (k : ℝ) : ℂ) * E ((k : ℝ) * t)
    let A := fun n : ℕ => {t : ℝ | ∃ (q a : ℕ) (z : ℤ),
      1 ≤ q ∧ q ≤ 105 ∧ a < q ∧ a.Coprime q ∧
      |t - ((a : ℝ) / q + (z : ℝ))| ≤ 105 / ((q : ℝ) * n)}
    ∀ n : ℕ, 4000000000000000000 < n → n ≤ 10 ^ 19 →
      (∫ t in Set.Icc (0 : ℝ) 1 \ A n, (P n t) ^ 2 * E (-(n : ℝ) * t)).re - (n : ℝ) / 500000 ≤
      (∫ t in Set.Icc (0 : ℝ) 1 \ A n, (S n t) ^ 2 * E (-(n : ℝ) * t)).re)
  (hPrime :
    let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    let P := fun (n : ℕ) (t : ℝ) =>
      ∑ k ∈ (Finset.Icc 1 n).filter Nat.Prime, (Real.log (k : ℝ) : ℂ) * E ((k : ℝ) * t)
    let A := fun n : ℕ => {t : ℝ | ∃ (q a : ℕ) (z : ℤ),
      1 ≤ q ∧ q ≤ 105 ∧ a < q ∧ a.Coprime q ∧
      |t - ((a : ℝ) / q + (z : ℝ))| ≤ 105 / ((q : ℝ) * n)}
    ∀ n : ℕ, 4000000000000000000 < n → 30 ∣ n →
      (n : ℝ) < Real.exp (Real.exp (19 / 5 : ℝ)) → n ≤ 10 ^ 19 →
      -(899999 / 500000 : ℝ) * (n : ℝ) ≤
      (∫ t in Set.Icc (0 : ℝ) 1 \ A n, (P n t) ^ 2 * E (-(n : ℝ) * t)).re) :
  (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, ↑(ArithmeticFunction.vonMangoldt x4) * x1 (↑x4 * x3); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℤ), (1 : ℕ) ≤ x5 ∧ x5 ≤ (105 : ℕ) ∧ x6 < x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 / ↑x5 + ↑x7)| ≤ (105 : ℝ) / (↑x5 * ↑x3)}; ∀ (x4 : ℕ), (4000000000000000000 : ℕ) < x4 → (30 : ℕ) ∣ x4 → ↑x4 < Real.exp (Real.exp (19 / 5 : ℝ)) → x4 ≤ (10 : ℕ) ^ (19 : ℕ) → -(9 / 5 : ℝ) * ↑x4 ≤ (∫ (x9 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) \ x3 x4, x2 x4 x9 ^ (2 : ℕ) * x1 (-↑x4 * x9)).re) := by
  dsimp only at hLoss hPrime ⊢
  intro n hn hd hExp hCap
  linarith only [hLoss n hn hCap, hPrime n hn hd hExp hCap]
