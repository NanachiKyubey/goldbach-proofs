import Mathlib

/- Cut of L-goldbach-cut-46252a8123dedd6190c1fed4.

   The frozen target bounds, for every tolerance exponent x1 in (1/3, 2/3], the number of
   targets congruent to 4 modulo 6 with no Chen-type decomposition inside every short
   interval [x9*x7, (x9+1)*x7) whose start lies in the admitted band x7 <= x9 <= 8*x7.
   The cut splits that band into three consecutive stretches at x9 = 2*x7 and x9 = 4*x7.
   The stretch adjacent to the origin x7^2, the middle stretch and the far stretch are
   fed by different sieve inputs, and each is a self-contained statement.

   child 1 zh: 第一段 x7 ≤ x9 ≤ 2·x7 上，同一短区间内坏目标计数不超过 x7^(1−x1)。
   child 1 en: On the first stretch x7 <= x9 <= 2*x7 the short-interval count stays below x7^(1-x1).

   child 2 zh: 第二段 2·x7 < x9 ≤ 4·x7 上，同一短区间内坏目标计数不超过 x7^(1−x1)。
   child 2 en: On the second stretch 2*x7 < x9 <= 4*x7 the same count stays below x7^(1-x1).

   child 3 zh: 第三段 4·x7 < x9 ≤ 8·x7 上，同一短区间内坏目标计数不超过 x7^(1−x1)。
   child 3 en: On the third stretch 4*x7 < x9 <= 8*x7 the same count stays below x7^(1-x1). -/

theorem Conjectures.Cuts.Cut3d5a2bef4baee2144f7e588d
    (hp1 : ∀ (x1 : ℝ), (1 / 3 : ℝ) < x1 → x1 ≤ (2 / 3 : ℝ) →
      let x4 : ℕ → Prop := fun (x4 : ℕ) => Nat.Prime x4 ∧ (x4 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ);
      let x5 : ℕ → Prop := fun (x5 : ℕ) => x5 % (6 : ℕ) = (4 : ℕ) ∧ {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x4 x6 ∧ x4 (x5 - x6)}.card = (0 : ℕ);
      ∃ (x6 : ℕ), ∀ x7 ≥ x6, ∀ (x9 : ℕ), x7 ≤ x9 → x9 ≤ (2 : ℕ) * x7 → (↑(Finset.filter x5 (Finset.Ico (x9 * x7) ((x9 + (1 : ℕ)) * x7))).card : ℝ) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - x1))
    (hp2 : ∀ (x1 : ℝ), (1 / 3 : ℝ) < x1 → x1 ≤ (2 / 3 : ℝ) →
      let x4 : ℕ → Prop := fun (x4 : ℕ) => Nat.Prime x4 ∧ (x4 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ);
      let x5 : ℕ → Prop := fun (x5 : ℕ) => x5 % (6 : ℕ) = (4 : ℕ) ∧ {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x4 x6 ∧ x4 (x5 - x6)}.card = (0 : ℕ);
      ∃ (x6 : ℕ), ∀ x7 ≥ x6, ∀ (x9 : ℕ), (2 : ℕ) * x7 < x9 → x9 ≤ (4 : ℕ) * x7 → (↑(Finset.filter x5 (Finset.Ico (x9 * x7) ((x9 + (1 : ℕ)) * x7))).card : ℝ) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - x1))
    (hp3 : ∀ (x1 : ℝ), (1 / 3 : ℝ) < x1 → x1 ≤ (2 / 3 : ℝ) →
      let x4 : ℕ → Prop := fun (x4 : ℕ) => Nat.Prime x4 ∧ (x4 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ);
      let x5 : ℕ → Prop := fun (x5 : ℕ) => x5 % (6 : ℕ) = (4 : ℕ) ∧ {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x4 x6 ∧ x4 (x5 - x6)}.card = (0 : ℕ);
      ∃ (x6 : ℕ), ∀ x7 ≥ x6, ∀ (x9 : ℕ), (4 : ℕ) * x7 < x9 → x9 ≤ (8 : ℕ) * x7 → (↑(Finset.filter x5 (Finset.Ico (x9 * x7) ((x9 + (1 : ℕ)) * x7))).card : ℝ) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - x1))
    : (∀ (x1 : ℝ),   (1 / 3 : ℝ) < x1 →     x1 ≤ (2 / 3 : ℝ) →       let x4 : ℕ → Prop := fun (x4 : ℕ) => Nat.Prime x4 ∧ (x4 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ);       let x5 : ℕ → Prop := fun (x5 : ℕ) => x5 % (6 : ℕ) = (4 : ℕ) ∧ {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x4 x6 ∧ x4 (x5 - x6)}.card = (0 : ℕ);       ∃ (x6 : ℕ), ∀ x7 ≥ x6, ∀ (x9 : ℕ), x7 ≤ x9 → x9 ≤ (8 : ℕ) * x7 → (↑(Finset.filter x5 (Finset.Ico (x9 * x7) ((x9 + (1 : ℕ)) * x7))).card : ℝ) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - x1)) := by
  intro x1 hx1 hx2
  obtain ⟨N1, hN1⟩ := hp1 x1 hx1 hx2
  obtain ⟨N2, hN2⟩ := hp2 x1 hx1 hx2
  obtain ⟨N3, hN3⟩ := hp3 x1 hx1 hx2
  intro x4 x5
  refine ⟨max (max N1 N2) N3, ?_⟩
  intro x7 hx7 x9 h9lo h9hi
  by_cases h1 : x9 ≤ (2 : ℕ) * x7
  · exact hN1 x7 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx7) x9 h9lo h1
  · have hgt1 : (2 : ℕ) * x7 < x9 := not_le.mp h1
    by_cases h2 : x9 ≤ (4 : ℕ) * x7
    · exact hN2 x7 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx7) x9 hgt1 h2
    · have hgt2 : (4 : ℕ) * x7 < x9 := not_le.mp h2
      exact hN3 x7 (le_trans (le_max_right _ _) hx7) x9 hgt2 h9hi