import Mathlib
import Conjectures.TwinPrimes.WindowBridge
import Conjectures.TwinPrimes.DivisorBridge
import Conjectures.TwinPrimes.EnergyBridgeV2

-- child 1 zh: 低阶有限事实：奇素数修正 Euler 因子的无限乘积（孪生素数常数）严格为正且有有限上界。
-- child 1 en: Low-order finite fact: the infinite product of odd-prime corrected Euler factors, the twin-prime constant, is strictly positive and finitely bounded above.
-- child 2 zh: 高阶渐近核心：沿无界尺度，冻结长除数段的带权素数和最终至少达到正常数 1。
-- child 2 en: High-order asymptotic core: along unbounded scales the frozen long-divisor weighted prime sum eventually reaches at least the positive constant 1.

theorem Conjectures.Cuts.Cut8357d833fe7ada4b625287a9
    (h₁ : have x5 : ℝ := ∏' (x5 : ℕ), if Nat.Prime x5 ∧ (2 : ℕ) < x5 then (1 : ℝ) - (1 : ℝ) / ((↑x5 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ); (0 : ℝ) < x5 ∧ x5 < (2 : ℝ))
    (h₂ : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range ((2 : ℕ) * x1 + (1 : ℕ)) | x1 < x2 ∧ (50 : ℕ) * x2 < (51 : ℕ) * x1}; have x2 : ℕ → ℝ := fun (x2 : ℕ) => -(↑((ArithmeticFunction.moebius : ℕ → ℤ) x2) : ℝ) * Real.log (↑x2 : ℝ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊√(↑x4 : ℝ) / Real.log ((2 : ℝ) + (↑x4 : ℝ)) ^ (5 : ℕ)⌋₊; have x6 : ℕ → ℝ := fun (x6 : ℕ) => (∑ x7 ∈ x1 x6 with Nat.Prime x7, Real.log (↑x7 : ℝ) * {x8 ∈ (x7 + (2 : ℕ)).divisors | x3 x6 < x8 ∧ x4 x6 < x8}.sum x2) / (↑x6 : ℝ); ∀ (x8 : ℕ), ∃ (x9 : ℕ), x8 < x9 ∧ (1 : ℝ) ≤ x6 x9) :
    (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range ((2 : ℕ) * x1 + (1 : ℕ)) | x1 < x2 ∧ (50 : ℕ) * x2 < (51 : ℕ) * x1}; have x2 : ℕ → ℝ := fun (x2 : ℕ) => -(↑((ArithmeticFunction.moebius : ℕ → ℤ) x2) : ℝ) * Real.log (↑x2 : ℝ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊√(↑x4 : ℝ) / Real.log ((2 : ℝ) + (↑x4 : ℝ)) ^ (5 : ℕ)⌋₊; have x5 : ℝ := ∏' (x5 : ℕ), if Nat.Prime x5 ∧ (2 : ℕ) < x5 then (1 : ℝ) - (1 : ℝ) / ((↑x5 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ); have x6 : ℕ → ℝ := fun (x6 : ℕ) => (∑ x7 ∈ x1 x6 with Nat.Prime x7, Real.log (↑x7 : ℝ) * {x8 ∈ (x7 + (2 : ℕ)).divisors | x3 x6 < x8 ∧ x4 x6 < x8}.sum x2) / (↑x6 : ℝ); ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), ∃ (x9 : ℕ), x8 < x9 ∧ (-2 : ℝ) * x5 / (50 : ℝ) + x7 < x6 x9) := by
  refine ⟨1, by norm_num, ?_⟩
  intro B
  obtain ⟨X, hB, hle⟩ := h₂ B
  exact ⟨X, hB, lt_of_lt_of_le (by linarith [h₁.1]) hle⟩
