import Mathlib

/- Cut of L-goldbach-cut-6a69a591a70543aba2fd6a0e.

   The frozen target bounds, for tolerance exponent x1 in (2/3, 1), the number of targets
   congruent to 4 modulo 6 with no Chen-type decomposition inside every short interval
   [x9*x7, (x9+1)*x7) with x7 <= x9 <= 8*x7.  The cut halves the admissible band of
   window starts at x9 = 4*x7, giving an inner band pinned to the origin x7^2 and an
   outer band running out to 8*x7^2.

   child 1 zh: 内带 x7 ≤ x9 ≤ 4·x7 上，同一短区间内坏目标计数不超过 x7^(1−x1)。
   child 1 en: On the inner band x7 <= x9 <= 4*x7 the same short-interval count stays below x7^(1-x1).

   child 2 zh: 外带 4·x7 < x9 ≤ 8·x7 上，同一短区间内坏目标计数不超过 x7^(1−x1)。
   child 2 en: On the outer band 4*x7 < x9 <= 8*x7 the same short-interval count stays below x7^(1-x1). -/

theorem Conjectures.Cuts.Cut690246e4e5cb2421b8f71e55
    (hp1 : ∀ (x1 : ℝ), (2 / 3 : ℝ) < x1 → x1 < (1 : ℝ) →
      let x4 : ℕ → Prop := fun (x4 : ℕ) => Nat.Prime x4 ∧ (x4 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ);
      let x5 : ℕ → Prop := fun (x5 : ℕ) => x5 % (6 : ℕ) = (4 : ℕ) ∧ {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x4 x6 ∧ x4 (x5 - x6)}.card = (0 : ℕ);
      ∃ (x6 : ℕ), ∀ x7 ≥ x6, ∀ (x9 : ℕ), x7 ≤ x9 → x9 ≤ (4 : ℕ) * x7 → (↑(Finset.filter x5 (Finset.Ico (x9 * x7) ((x9 + (1 : ℕ)) * x7))).card : ℝ) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - x1))
    (hp2 : ∀ (x1 : ℝ), (2 / 3 : ℝ) < x1 → x1 < (1 : ℝ) →
      let x4 : ℕ → Prop := fun (x4 : ℕ) => Nat.Prime x4 ∧ (x4 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ);
      let x5 : ℕ → Prop := fun (x5 : ℕ) => x5 % (6 : ℕ) = (4 : ℕ) ∧ {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x4 x6 ∧ x4 (x5 - x6)}.card = (0 : ℕ);
      ∃ (x6 : ℕ), ∀ x7 ≥ x6, ∀ (x9 : ℕ), (4 : ℕ) * x7 < x9 → x9 ≤ (8 : ℕ) * x7 → (↑(Finset.filter x5 (Finset.Ico (x9 * x7) ((x9 + (1 : ℕ)) * x7))).card : ℝ) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - x1))
    : (∀ (x1 : ℝ),   (2 / 3 : ℝ) < x1 →     x1 < (1 : ℝ) →       let x4 : ℕ → Prop := fun (x4 : ℕ) => Nat.Prime x4 ∧ (x4 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ);       let x5 : ℕ → Prop := fun (x5 : ℕ) => x5 % (6 : ℕ) = (4 : ℕ) ∧ {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x4 x6 ∧ x4 (x5 - x6)}.card = (0 : ℕ);       ∃ (x6 : ℕ), ∀ x7 ≥ x6, ∀ (x9 : ℕ), x7 ≤ x9 → x9 ≤ (8 : ℕ) * x7 → (↑(Finset.filter x5 (Finset.Ico (x9 * x7) ((x9 + (1 : ℕ)) * x7))).card : ℝ) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - x1)) := by
  intro x1 hx1 hx13
  obtain ⟨N1, hN1⟩ := hp1 x1 hx1 hx13
  obtain ⟨N2, hN2⟩ := hp2 x1 hx1 hx13
  intro x4 x5
  refine ⟨max N1 N2, ?_⟩
  intro x7 hx7 x9 h9lo h9hi
  by_cases hle : x9 ≤ (4 : ℕ) * x7
  · exact hN1 x7 (le_trans (le_max_left _ _) hx7) x9 h9lo hle
  · have hgt : (4 : ℕ) * x7 < x9 := not_le.mp hle
    exact hN2 x7 (le_trans (le_max_right _ _) hx7) x9 hgt h9hi