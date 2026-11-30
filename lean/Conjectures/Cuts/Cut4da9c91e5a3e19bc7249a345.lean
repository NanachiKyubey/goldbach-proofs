import Mathlib

-- child 1 zh: 用分部求和消去从 x 到十的十九次方的切比雪夫误差积分后，归一化剩余误差至多为 0.001。此项负责素数幂归一化、常数精度及远尾误差。
-- child 1 en: After cancelling the Chebyshev error integral from x to ten to the nineteenth power, the normalized remainder is at most 0.001. This isolates prime-power normalization, constant precision, and the distant tail.
-- child 2 zh: 从 x 到十的十九次方的有符号切比雪夫误差积分，乘以根号 x 与 log x 后，至少为负 0.048。此项保留误差的符号抵消。
-- child 2 en: The signed Chebyshev error integral from x to ten to the nineteenth power, multiplied by sqrt x times log x, is at least minus 0.048.

theorem Conjectures.Cuts.Cut4da9c91e5a3e19bc7249a345
    (hNormalization : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.filter Nat.Prime (Finset.Ioc (0 : ℕ) x1); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∑ x3 ∈ x1 x2.sqrt, (1 : ℝ) / ((2 : ℝ) * ↑x3 ^ (2 : ℕ)) + ∑ x3 ∈ x1 x2, ∑ x4 ∈ Finset.range (38 : ℕ), if x3 ^ (x4 + (3 : ℕ)) ≤ x2 then (1 : ℝ) / (↑(x4 + (3 : ℕ)) * ↑x3 ^ (x4 + (3 : ℕ))) else (0 : ℝ); ∀ (x3 : ℝ), (90000000000 : ℝ) ≤ x3 → x3 ≤ (10 : ℝ) ^ (12 : ℕ) → √x3 * Real.log x3 * (∑ x6 ∈ ⌊x3⌋₊.primesLE, (1 : ℝ) / ↑x6 + x2 ⌊x3⌋₊ - Real.log (Real.log x3) - 0.57721566492) ≤ (Chebyshev.psi x3 - x3) / √x3 - √x3 * Real.log x3 * (∫ t in x3..((10 : ℝ) ^ (19 : ℕ)), (Chebyshev.psi t - t) * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) + (1 / 1000 : ℝ)))
    (hSignedIntegral : (∀ (x3 : ℝ), (90000000000 : ℝ) ≤ x3 → x3 ≤ (10 : ℝ) ^ (12 : ℕ) → -(48 / 1000 : ℝ) ≤ √x3 * Real.log x3 * (∫ t in x3..((10 : ℝ) ^ (19 : ℕ)), (Chebyshev.psi t - t) * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)))) :
    (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.filter Nat.Prime (Finset.Ioc (0 : ℕ) x1); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∑ x3 ∈ x1 x2.sqrt, (1 : ℝ) / ((2 : ℝ) * ↑x3 ^ (2 : ℕ)) + ∑ x3 ∈ x1 x2, ∑ x4 ∈ Finset.range (38 : ℕ), if x3 ^ (x4 + (3 : ℕ)) ≤ x2 then (1 : ℝ) / (↑(x4 + (3 : ℕ)) * ↑x3 ^ (x4 + (3 : ℕ))) else (0 : ℝ); ∀ (x3 : ℝ), (90000000000 : ℝ) ≤ x3 → x3 ≤ (10 : ℝ) ^ (12 : ℕ) → √x3 * Real.log x3 * (∑ x6 ∈ ⌊x3⌋₊.primesLE, (1 : ℝ) / ↑x6 + x2 ⌊x3⌋₊ - Real.log (Real.log x3) - 0.57721566492) ≤ (Chebyshev.psi x3 - x3) / √x3 + 49e-3) := by
  classical
  intro P Q x hxLower hxUpper
  have hN := hNormalization x hxLower hxUpper
  have hI := hSignedIntegral x hxLower hxUpper
  change √x * Real.log x *
      (∑ p ∈ ⌊x⌋₊.primesLE, (1 : ℝ) / ↑p + Q ⌊x⌋₊ -
        Real.log (Real.log x) - 0.57721566492) ≤
      (Chebyshev.psi x - x) / √x - √x * Real.log x *
        (∫ t in x..((10 : ℝ) ^ (19 : ℕ)),
          (Chebyshev.psi t - t) * (Real.log t + 1) /
            (t ^ 2 * (Real.log t) ^ 2)) + (1 / 1000 : ℝ) at hN
  linarith only [hN, hI]
