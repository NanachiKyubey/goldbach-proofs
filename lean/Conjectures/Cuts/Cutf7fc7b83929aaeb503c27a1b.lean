import Mathlib

-- child 1 zh: 经典平方根水平以内，各模数的既约类偏差总和有任意对数节省。
-- child 1 en: Below the square-root level, the total reduced-class deviation has arbitrary logarithmic saving.
-- child 2 zh: 平方根至三分之五水平的新增模数段满足同一偏差总和界。
-- child 2 en: The new moduli between the square-root and three-fifths levels satisfy the same deviation bound.
theorem Conjectures.Cuts.Cutf7fc7b83929aaeb503c27a1b
    (h₁ : (let unitDeviationSum : ℕ → ℕ → ℝ := fun X q =>
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        |∑ k ∈ Finset.Icc (1 : ℕ) X with k % q = r,
            (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k -
              (∑ k ∈ Finset.Icc (1 : ℕ) X with k.Coprime q,
                (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k) / (q.totient : ℝ)|
      ∀ (alpha : ℝ), 0 < alpha →
        ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
          (∑ q ∈ (Finset.Icc (1 : ℕ) ⌊(↑X : ℝ) ^ (3 / 5 : ℝ)⌋₊).filter
            (fun q => q ≤ Nat.sqrt X), unitDeviationSum X q) ≤
              C * (X : ℝ) / Real.log (X : ℝ) ^ alpha))
    (h₂ : (let unitDeviationSum : ℕ → ℕ → ℝ := fun X q =>
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        |∑ k ∈ Finset.Icc (1 : ℕ) X with k % q = r,
            (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k -
              (∑ k ∈ Finset.Icc (1 : ℕ) X with k.Coprime q,
                (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k) / (q.totient : ℝ)|
      ∀ (alpha : ℝ), 0 < alpha →
        ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
          (∑ q ∈ (Finset.Icc (1 : ℕ) ⌊(↑X : ℝ) ^ (3 / 5 : ℝ)⌋₊).filter
            (fun q => ¬ q ≤ Nat.sqrt X), unitDeviationSum X q) ≤
              C * (X : ℝ) / Real.log (X : ℝ) ^ alpha)) :
    (∀ (x1 : ℝ), 0 < x1 →
      ∃ (x3 : ℝ) (x4 : ℕ), 0 < x3 ∧
        ∀ (x5 : ℕ), x4 ≤ x5 →
          ∃ (x7 : ℕ → ℝ),
            (∀ x8 ∈ Finset.Icc (1 : ℕ) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊,
              ∀ (x10 : ℕ), Nat.Coprime x10 x8 →
                |∑ x12 ∈ Finset.Icc (1 : ℕ) x5 with x12 % x8 = x10 % x8,
                    (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12 -
                      (∑ x12 ∈ Finset.Icc (1 : ℕ) x5 with x12.Coprime x8,
                        (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x12) /
                          (↑x8.totient : ℝ)| ≤ x7 x8) ∧
              ∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊, x7 x8 ≤
                x3 * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ x1) := by
  intro alpha halpha
  classical
  let unitDeviationSum : ℕ → ℕ → ℝ := fun X q =>
    ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      |∑ k ∈ Finset.Icc (1 : ℕ) X with k % q = r,
          (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k -
            (∑ k ∈ Finset.Icc (1 : ℕ) X with k.Coprime q,
              (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k) / (q.totient : ℝ)|
  obtain ⟨C₁, hC₁, N₁, h₁bound⟩ := h₁ alpha halpha
  obtain ⟨C₂, hC₂, N₂, h₂bound⟩ := h₂ alpha halpha
  refine ⟨C₁ + C₂, max N₁ N₂, add_pos hC₁ hC₂, ?_⟩
  intro X hX
  have hX₁ : N₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX₂ : N₂ ≤ X := le_trans (le_max_right _ _) hX
  have hsmall := h₁bound X hX₁
  have hlarge := h₂bound X hX₂
  refine ⟨fun q => unitDeviationSum X q, ?_, ?_⟩
  · intro q hq a hcop
    have hqpos : 0 < q := (Finset.mem_Icc.mp hq).1
    have hcop' : Nat.Coprime (a % q) q := by
      simpa [Nat.Coprime] using hcop
    have hrange : a % q ∈ Finset.range q :=
      Finset.mem_range.mpr (Nat.mod_lt _ hqpos)
    have hresidue : a % q ∈ (Finset.range q).filter (fun r => Nat.Coprime r q) :=
      Finset.mem_filter.mpr ⟨hrange, hcop'⟩
    let error (r : ℕ) : ℝ :=
      |∑ k ∈ Finset.Icc (1 : ℕ) X with k % q = r,
          (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k -
            (∑ k ∈ Finset.Icc (1 : ℕ) X with k.Coprime q,
              (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k) / (q.totient : ℝ)|
    have hsum := Finset.single_le_sum
      (s := (Finset.range q).filter (fun r => Nat.Coprime r q))
      (f := error)
      (fun r hr => abs_nonneg _)
      hresidue
    change error (a % q) ≤ unitDeviationSum X q
    simpa [unitDeviationSum, error] using hsum
  · change
      (∑ q ∈ Finset.Icc (1 : ℕ) ⌊(↑X : ℝ) ^ (3 / 5 : ℝ)⌋₊,
        unitDeviationSum X q) ≤ (C₁ + C₂) * (↑X : ℝ) / Real.log (↑X : ℝ) ^ alpha
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (Finset.Icc (1 : ℕ) ⌊(↑X : ℝ) ^ (3 / 5 : ℝ)⌋₊)
      (fun q => q ≤ Nat.sqrt X)
      (fun q => unitDeviationSum X q)
    rw [← hsplit]
    calc
      _ ≤ C₁ * (↑X : ℝ) / Real.log (↑X : ℝ) ^ alpha +
          C₂ * (↑X : ℝ) / Real.log (↑X : ℝ) ^ alpha := add_le_add hsmall hlarge
      _ = (C₁ + C₂) * (↑X : ℝ) / Real.log (↑X : ℝ) ^ alpha := by ring
