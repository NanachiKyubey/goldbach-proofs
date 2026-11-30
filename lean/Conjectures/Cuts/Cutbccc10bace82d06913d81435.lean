import Mathlib
import Conjectures.Goldbach.MajorNumeratorDilation

-- child 1 zh: 当外层规模 X 为偶数时，存在统一的例外集预算和弧宽剖面，使区间内每个未删除的偶数 n 满足负尾下界。
-- child 1 en: For even outer scales X, a uniform exceptional-set budget leaves every remaining even n in the interval with an arc-width profile satisfying the negative-tail bound.
-- child 2 zh: 当外层规模 X 为奇数时，同一下界成立。
-- child 2 en: The same bound holds for odd outer scales X.

theorem Conjectures.Cuts.Cutbccc10bace82d06913d81435
    (hEven :
      let arc := fun (n : ℕ) (r : ℕ → ℕ → ℝ) =>
        {t : ℝ | ∃ q a : ℕ,
          1 ≤ q ∧ q ≤ Nat.log 2 (n + 2) ^ 2 ∧ a ≤ q ∧
            Nat.Coprime a q ∧
              |t - (a : ℝ) / (q : ℝ)| ≤
                r q a * (Nat.log 2 (n + 2) ^ 2 : ℕ) / ((q : ℝ) * (n : ℝ))}
      let f := fun (n : ℕ) (t : ℝ) =>
        (∑ k ∈ Finset.range (n + 1),
          (if Nat.Prime k then Real.log (k : ℝ) else 0) *
            Complex.exp (((2 : ℝ) * Real.pi * ((k : ℝ) * t) : ℝ) * Complex.I)) ^ 2 *
          Complex.exp (((2 : ℝ) * Real.pi * (-(n : ℝ) * t) : ℝ) * Complex.I)
      let T := fun (n : ℕ) (r : ℕ → ℕ → ℝ) =>
        (∫ t in (0 : ℝ)..(1 : ℝ), (arc n r)ᶜ.indicator (f n) t).re
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → Even X →
        ∃ D : Finset ℕ,
          (D.card : ℝ) ≤ C * (X : ℝ) ^ (4 / 7 : ℝ) ∧
            ∀ n ∈ {m ∈ Finset.Icc X (2 * X) | Even m ∧ 2 * m ≤ 3 * X},
              n ∉ D →
                ∃ r : ℕ → ℕ → ℝ,
                  (∀ q a : ℕ, (1 / 2 : ℝ) ≤ r q a ∧ r q a ≤ 2) ∧
                    -(3 / 4 : ℝ) * (n : ℝ) ≤ T n r)
    (hOdd :
      let arc := fun (n : ℕ) (r : ℕ → ℕ → ℝ) =>
        {t : ℝ | ∃ q a : ℕ,
          1 ≤ q ∧ q ≤ Nat.log 2 (n + 2) ^ 2 ∧ a ≤ q ∧
            Nat.Coprime a q ∧
              |t - (a : ℝ) / (q : ℝ)| ≤
                r q a * (Nat.log 2 (n + 2) ^ 2 : ℕ) / ((q : ℝ) * (n : ℝ))}
      let f := fun (n : ℕ) (t : ℝ) =>
        (∑ k ∈ Finset.range (n + 1),
          (if Nat.Prime k then Real.log (k : ℝ) else 0) *
            Complex.exp (((2 : ℝ) * Real.pi * ((k : ℝ) * t) : ℝ) * Complex.I)) ^ 2 *
          Complex.exp (((2 : ℝ) * Real.pi * (-(n : ℝ) * t) : ℝ) * Complex.I)
      let T := fun (n : ℕ) (r : ℕ → ℕ → ℝ) =>
        (∫ t in (0 : ℝ)..(1 : ℝ), (arc n r)ᶜ.indicator (f n) t).re
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → Odd X →
        ∃ D : Finset ℕ,
          (D.card : ℝ) ≤ C * (X : ℝ) ^ (4 / 7 : ℝ) ∧
            ∀ n ∈ {m ∈ Finset.Icc X (2 * X) | Even m ∧ 2 * m ≤ 3 * X},
              n ∉ D →
                ∃ r : ℕ → ℕ → ℝ,
                  (∀ q a : ℕ, (1 / 2 : ℝ) ≤ r q a ∧ r q a ≤ 2) ∧
                    -(3 / 4 : ℝ) * (n : ℝ) ≤ T n r) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ x2, ∃ (x5 : Finset ℕ), ↑x5.card ≤ x1 * ↑x3 ^ (4 / 7 : ℝ) ∧ ∀ x6 ∈ {x7 ∈ Finset.Icc x3 ((2 : ℕ) * x3) | Even x7 ∧ (2 : ℕ) * x7 ≤ (3 : ℕ) * x3}, x6 ∉ x5 → ∃ (x9 : ℕ → ℕ → ℝ), (∀ (x10 x11 : ℕ), (1 / 2 : ℝ) ≤ x9 x10 x11 ∧ x9 x10 x11 ≤ (2 : ℝ)) ∧ -(3 / 4 : ℝ) * ↑x6 ≤ (∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), {x11 : ℝ | ∃ (x12 : ℕ) (x13 : ℕ), (1 : ℕ) ≤ x12 ∧ x12 ≤ Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ) ∧ x13 ≤ x12 ∧ x13.Coprime x12 ∧ |x11 - ↑x13 / ↑x12| ≤ x9 x12 x13 * ↑(Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) / (↑x12 * ↑x6)}ᶜ.indicator (fun (x11 : ℝ) => (∑ x12 ∈ Finset.range (x6 + (1 : ℕ)), ↑(if Nat.Prime x12 then Real.log ↑x12 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x12 * x11)) * Complex.I)) ^ (2 : ℕ) * Complex.exp (↑((2 : ℝ) * Real.pi * (-↑x6 * x11)) * Complex.I)) x10).re) := by
  dsimp only at hEven hOdd ⊢
  obtain ⟨CEven, hCEven, NEven, hEven⟩ := hEven
  obtain ⟨COdd, hCOdd, NOdd, hOdd⟩ := hOdd
  refine ⟨max CEven COdd, ?_, max NEven NOdd, ?_⟩
  · rcases le_total CEven COdd with hle | hle
    · rw [max_eq_right hle]
      exact hCOdd
    · rw [max_eq_left hle]
      exact hCEven
  · intro X hX
    have hNXEven : NEven ≤ X := (le_max_left NEven NOdd).trans hX
    have hNXOdd : NOdd ≤ X := (le_max_right NEven NOdd).trans hX
    have hXpow : (0 : ℝ) ≤ (X : ℝ) ^ (4 / 7 : ℝ) :=
      Real.rpow_nonneg (by positivity) _
    rcases Nat.even_or_odd X with hparity | hparity
    · obtain ⟨D, hD, hrest⟩ := hEven X hNXEven hparity
      refine ⟨D, ?_, hrest⟩
      exact hD.trans (mul_le_mul_of_nonneg_right (le_max_left CEven COdd) hXpow)
    · obtain ⟨D, hD, hrest⟩ := hOdd X hNXOdd hparity
      refine ⟨D, ?_, hrest⟩
      exact hD.trans (mul_le_mul_of_nonneg_right (le_max_right CEven COdd) hXpow)
