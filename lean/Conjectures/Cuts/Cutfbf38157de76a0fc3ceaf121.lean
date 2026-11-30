import Mathlib

-- child 1 zh: 在纯 Mathlib GRH 下，对 100 <= x <= 10^8、3 <= q < sqrt(x) 与任意本原非主特征 χ mod q，仅对素数求和的特征和满足 ‖∑_{p<=x} Λ(p) χ(p)‖ <= sqrt(x) * (log^2 x / (8*pi) + log q * log x / (2*pi) + (3/8) * log x + (1/2) * log q)。
-- child 1 en: Under Mathlib GRH, for 100 <= x <= 10^8, 3 <= q < sqrt(x), and any primitive non-principal character chi mod q, the prime-only Mangoldt character sum is bounded by sqrt(x) * (log^2 x / (8*pi) + log q * log x / (2*pi) + (3/8) * log x + (1/2) * log q).
-- child 2 zh: 无条件高次素数幂尾项界：对任意 100 <= x <= 10^8，所有非素数项的冯·曼戈尔特权重之和满足 ∑_{1<=n<=floor(x), ¬Prime n} Λ(n) <= (3/8) * sqrt(x) * log x。
-- child 2 en: Unconditional higher prime-power tail bound: for every real x with 100 <= x <= 10^8, the sum of von Mangoldt weights over non-prime n in [1, floor(x)] is at most (3/8) * sqrt(x) * log x.

theorem Conjectures.Cuts.Cutfbf38157de76a0fc3ceaf121
    (hPrimeSum :
      (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ),
          (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) →
          DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →
        ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3),
          (100 : ℝ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (8 : ℕ) → (3 : ℕ) ≤ x3 → ↑x3 < √x2 →
          x5.IsPrimitive → x5 ≠ (1 : DirichletCharacter ℂ x3) →
          ‖∑ x12 ∈ (Finset.Icc (1 : ℕ) ⌊x2⌋₊).filter Nat.Prime,
              ↑(ArithmeticFunction.vonMangoldt x12) * x5 ↑x12‖ ≤
            √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
              Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) +
              (3 / 8 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3))
    (hPrimePowerTail :
      ∀ (x : ℝ), (100 : ℝ) ≤ x → x ≤ (10 : ℝ) ^ (8 : ℕ) →
        ∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun k => ¬ Nat.Prime k),
          ArithmeticFunction.vonMangoldt n ≤ (3 / 8 : ℝ) * √x * Real.log x) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), (100 : ℝ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (8 : ℕ) → (3 : ℕ) ≤ x3 → ↑x3 < √x2 → x5.IsPrimitive → x5 ≠ (1 : DirichletCharacter ℂ x3) → ‖∑ x12 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x12) * x5 ↑x12‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) := by
  intro hGRH x q hq χ hx1 hx2 hq3 hqlt hprim hne1
  have hsplit :
      (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) =
        (∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter Nat.Prime,
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) +
        (∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun k => ¬ Nat.Prime k),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) := by
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc (1 : ℕ) ⌊x⌋₊) Nat.Prime
      (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))).symm
  rw [hsplit]
  have htri := norm_add_le
    (∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter Nat.Prime,
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))
    (∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun k => ¬ Nat.Prime k),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))
  have hprime := hPrimeSum hGRH x q χ hx1 hx2 hq3 hqlt hprim hne1
  have htail_norm :
      ‖∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun k => ¬ Nat.Prime k),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
        ∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun k => ¬ Nat.Prime k),
          ArithmeticFunction.vonMangoldt n := by
    calc
      ‖∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun k => ¬ Nat.Prime k),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖
          ≤ ∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun k => ¬ Nat.Prime k),
              ‖(ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun k => ¬ Nat.Prime k),
              ArithmeticFunction.vonMangoldt n := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have hχ : ‖χ (n : ZMod q)‖ ≤ 1 := by
              by_cases hu : IsUnit (n : ZMod q)
              · obtain ⟨u, hu_eq⟩ := hu
                rw [← hu_eq]
                have hpow : (χ (u : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
                  rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
                have hnorm_pow : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ ≤ 1 ^ Fintype.card (ZMod q)ˣ := by
                  rw [← norm_pow, hpow, norm_one, one_pow]
                exact le_of_pow_le_pow_left₀ Fintype.card_ne_zero (by norm_num) hnorm_pow
              · rw [χ.map_nonunit hu, norm_zero]
                norm_num
            nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
  have htail := hPrimePowerTail x hx1 hx2
  calc
    ‖∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter Nat.Prime,
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) +
        ∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun k => ¬ Nat.Prime k),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖
        ≤ ‖∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter Nat.Prime,
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ +
          ‖∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun k => ¬ Nat.Prime k),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ := htri
    _ ≤ √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
            Real.log ↑q * Real.log x / ((2 : ℝ) * Real.pi) +
            (3 / 8 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑q) +
          (3 / 8 : ℝ) * √x * Real.log x := add_le_add hprime (le_trans htail_norm htail)
    _ = √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
            Real.log ↑q * Real.log x / ((2 : ℝ) * Real.pi) +
            (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑q) := by ring
