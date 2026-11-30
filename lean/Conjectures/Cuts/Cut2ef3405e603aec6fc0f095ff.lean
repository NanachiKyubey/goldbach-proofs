import Mathlib

open MeasureTheory

-- child 1 zh: 对任意整频率有限指数和，若指标集的大小至多为 M 的二分之一加 η/4 次方，则其大小的八次方至多为 M 的二加 η 次方乘全周期八阶矩，常数为一。
-- child 1 en: For finite sets with cardinality at most M to the power one half plus eta over four, bound the eighth power of the cardinality by M to the power two plus eta times the eighth moment of the sum at arbitrary integer frequencies, with constant one.
-- child 2 zh: 在原四次值窗口和模数范围内，对大小严格超过 M 的二分之一加 η/4 次方的相容例外子集，证明一致的八阶相关界。
-- child 2 en: In the quartic value window and original modulus range, prove the uniform correlation estimate for compatible exceptional subsets strictly larger than M to the power one half plus eta over four.

theorem Conjectures.Cuts.Cut2ef3405e603aec6fc0f095ff
    (smallSets : ∀ (M : ℕ) (η : ℝ) (A : Finset ℕ) (F : ℕ → ℤ),
      2 ≤ M → 0 < η → (A.card : ℝ) ≤ (M : ℝ) ^ (1/2 + η/4 : ℝ) →
      (A.card : ℝ) ^ (8 : ℕ) ≤ (M : ℝ) ^ (2 + η) *
        (∫ t in Set.Icc (0 : ℝ) 1, ‖∑ n ∈ A, Complex.exp (((F n : ℂ) * (2 * Real.pi * Complex.I)) * (t : ℂ))‖ ^ (8 : ℕ)))
    (largeSets : ∀ (P : Polynomial ℤ) (k : ℕ) (η : ℝ),
      P.natDegree = 4 → 0 < P.leadingCoeff → 0 < η →
      ∃ D : ℝ, 1 ≤ D ∧ ∃ M₀ : ℕ, ∀ (M X d a b : ℕ) (A : Finset ℕ),
        (M₀ ≤ M ∧ 2 ≤ M ∧ M ^ 4 ≤ X ∧
          X ≤ 16 * (2 * P.leadingCoeff.natAbs + 1) * M ^ 4 ∧
          2 ≤ d ∧ (d : ℝ) ≤ (1 + Real.log M) ^ k ∧
          a < d ∧ b < d ∧ a.Coprime d ∧ b.Coprime d ∧ A ⊆ Finset.Ico M (2*M)) →
        (∀ n ∈ A, let m := 2 * P.eval (n : ℤ)
          (X : ℤ) < 2 * m ∧ m ≤ X ∧ (d : ℤ) ∣ m - a - b ∧
            ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p : ℤ) + q = m ∧ p % d = a) →
        (M : ℝ) ^ (1/2 + η/4 : ℝ) < (A.card : ℝ) →
        (A.card : ℝ) ^ (8 : ℕ) ≤ D * (M : ℝ) ^ (2 + η) *
          (∫ t in Set.Icc (0 : ℝ) 1, ‖∑ n ∈ A, Complex.exp ((((-(2 * P.eval (n : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) * (t : ℂ))‖ ^ (8 : ℕ))) :
    (∀ (x1 : Polynomial ℤ),   x1.natDegree = (4 : ℕ) →     (0 : ℤ) < x1.leadingCoeff →       ∀ (x4 : ℕ) (x5 : ℝ),         (0 : ℝ) < x5 →           ∃ (x7 : ℝ),             (0 : ℝ) < x7 ∧               ∃ (x8 : ℕ),                 ∀ (x9 : ℕ),                   x8 ≤ x9 →                     (2 : ℕ) ≤ x9 →                       ∀ (x12 : ℕ),                         x9 ^ (4 : ℕ) ≤ x12 →                           x12 ≤ (16 : ℕ) * ((2 : ℕ) * x1.leadingCoeff.natAbs + (1 : ℕ)) * x9 ^ (4 : ℕ) →                             ∀ (x15 x16 x17 : ℕ),                               (2 : ℕ) ≤ x15 →                                 ↑x15 ≤ ((1 : ℝ) + Real.log ↑x9) ^ x4 →                                   x16 < x15 →                                     x17 < x15 →                                       x16.Coprime x15 →                                         x17.Coprime x15 →                                           ∀ x24 ⊆ Finset.Ico x9 ((2 : ℕ) * x9),                                             (∀ x26 ∈ x24,                                                 have x28 : ℤ := (2 : ℤ) * Polynomial.eval (↑x26) x1;                                                 ↑x12 < (2 : ℤ) * x28 ∧ x28 ≤ ↑x12 ∧ ↑x15 ∣ x28 - ↑x16 - ↑x17 ∧ ¬∃ (x29 : ℕ) (x30 : ℕ), Nat.Prime x29 ∧ Nat.Prime x30 ∧ ↑x29 + ↑x30 = x28 ∧ x29 % x15 = x16) →                                               ↑x24.card ^ (8 : ℕ) ≤ x7 * ↑x9 ^ ((2 : ℝ) + x5) * ∫ (x27 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ), ‖∑ x28 ∈ x24, Complex.exp (↑(-((2 : ℤ) * Polynomial.eval (↑x28) x1)) * ((2 : ℂ) * ↑Real.pi * Complex.I) * ↑x27)‖ ^ (8 : ℕ)) := by
  intro P deg lead k η eta
  obtain ⟨D, oneD, M₀, large⟩ := largeSets P k η deg lead eta
  refine ⟨D, zero_lt_one.trans_le oneD, M₀, ?_⟩
  intro M hm m₂ X lo hi d a b d₂ dlog ha hb ac bc A box bad
  by_cases small : (A.card : ℝ) ≤ (M : ℝ) ^ (1/2 + η/4 : ℝ)
  · let F := fun n : ℕ => -(2 * P.eval (n : ℤ))
    let K := ∫ t in Set.Icc (0 : ℝ) 1, ‖∑ n ∈ A, Complex.exp (((F n : ℂ) * (2 * Real.pi * Complex.I)) * (t : ℂ))‖ ^ (8 : ℕ)
    have hK : 0 ≤ K := integral_nonneg (fun t => pow_nonneg (norm_nonneg _) _)
    have hscale : 0 ≤ (M : ℝ) ^ (2 + η) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    change (A.card : ℝ) ^ (8 : ℕ) ≤ D * (M : ℝ) ^ (2 + η) * K
    calc
      _ ≤ (M : ℝ) ^ (2 + η) * K := smallSets M η A F m₂ eta small
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hscale oneD) hK
  · exact large M X d a b A ⟨hm, m₂, lo, hi, d₂, dlog, ha, hb, ac, bc, box⟩ bad (lt_of_not_ge small)
