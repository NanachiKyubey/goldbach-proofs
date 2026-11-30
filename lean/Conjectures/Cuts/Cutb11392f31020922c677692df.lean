import Mathlib

-- child 1 zh: 指数 0 < A <= 1 时，整个模数区间上的最坏既约类误差总和界成立。
-- child 1 en: For exponents 0 < A <= 1 the summed worst reduced-class error bound holds on the whole modulus interval.
-- child 2 zh: 指数 A > 1 时，同一整区间误差总和界成立。
-- child 2 en: For exponents A > 1 the same bound holds on the whole modulus interval.
-- 两个子命题按指数 A 的取值区间分割冻结命题的全称量词，且都控制整个模数区间，
-- 因此对带唯一大素因子筛选的子集也成立，父题随即成立。

theorem Conjectures.Cuts.Cutb11392f31020922c677692df
    (h₁ : ∀ A : ℝ, 0 < A → A ≤ 1 →
      ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ ∀ X : ℕ, X₀ ≤ X → ∃ B : ℕ → ℝ,
        (∀ q ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊,
          ∀ a : ℕ, Nat.Coprime a q →
            |∑ k ∈ (Finset.Icc (1 : ℕ) X).filter (fun k : ℕ => k % q = a % q),
              ArithmeticFunction.vonMangoldt k - (X : ℝ) / (Nat.totient q : ℝ)| ≤ B q) ∧
        (∑ q ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊, B q) ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ A)
    (h₂ : ∀ A : ℝ, 1 < A →
      ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ ∀ X : ℕ, X₀ ≤ X → ∃ B : ℕ → ℝ,
        (∀ q ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊,
          ∀ a : ℕ, Nat.Coprime a q →
            |∑ k ∈ (Finset.Icc (1 : ℕ) X).filter (fun k : ℕ => k % q = a % q),
              ArithmeticFunction.vonMangoldt k - (X : ℝ) / (Nat.totient q : ℝ)| ≤ B q) ∧
        (∑ q ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊, B q) ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ A) :
    (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc (⌊(↑x1 : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(↑x1 : ℝ) ^ (3 / 5 : ℝ)⌋₊; have x2 : ℕ → ℕ → Bool := fun (x2 x3 : ℕ) => Decidable.decide ((0 : ℕ) < {x4 ∈ x3.primeFactors | x2 ^ (3 : ℕ) < x4 ^ (10 : ℕ)}.card); have x3 : ℕ → ℕ → ℕ → ℝ := fun (x3 x4 x5 : ℕ) => |∑ x6 ∈ Finset.Icc (1 : ℕ) x3 with x6 % x4 = x5 % x4, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x6 - (↑x3 : ℝ) / (↑x4.totient : ℝ)|; ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ) (x7 : ℕ), (0 : ℝ) < x6 ∧ ∀ (x8 : ℕ), x7 ≤ x8 → ∃ (x10 : ℕ → ℝ), (∀ x11 ∈ {x12 ∈ x1 x8 | x2 x8 x12 = Bool.true}, ∀ (x13 : ℕ), x13.Coprime x11 → x3 x8 x11 x13 ≤ x10 x11) ∧ ∑ x11 ∈ x1 x8 with x2 x8 x11 = Bool.true, x10 x11 ≤ x6 * (↑x8 : ℝ) / Real.log (↑x8 : ℝ) ^ x4) := by
  dsimp only
  intro A hA
  have hmain : ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ ∀ X : ℕ, X₀ ≤ X → ∃ B : ℕ → ℝ,
        (∀ q ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊,
          ∀ a : ℕ, Nat.Coprime a q →
            |∑ k ∈ (Finset.Icc (1 : ℕ) X).filter (fun k : ℕ => k % q = a % q),
              ArithmeticFunction.vonMangoldt k - (X : ℝ) / (Nat.totient q : ℝ)| ≤ B q) ∧
        (∑ q ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊, B q) ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    by_cases hle : A ≤ 1
    · exact h₁ A hA hle
    · exact h₂ A (not_le.mp hle)
  obtain ⟨C, X₀, hC, hX⟩ := hmain
  refine ⟨C, X₀, hC, fun X hX0 => ?_⟩
  obtain ⟨B, hB1, hB2⟩ := hX X hX0
  have hBnn : ∀ q ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊, 0 ≤ B q := by
    intro q hq
    exact (abs_nonneg _).trans (hB1 q hq 1 (Nat.coprime_one_left q))
  refine ⟨B, ?_, ?_⟩
  · intro q hq a ha
    exact hB1 q (Finset.mem_of_mem_filter q hq) a ha
  · exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun x hx _ => hBnn x hx)) hB2
