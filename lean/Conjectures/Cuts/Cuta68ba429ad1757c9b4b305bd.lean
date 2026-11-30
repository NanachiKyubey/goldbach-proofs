import Mathlib

/- Cut of L-goldbach-cut-75073aeec8255aa9da2bd567.

   The frozen target bounds, for every tolerance exponent x1 in (0, 1/3], the number of
   targets congruent to 4 modulo 6 with no Chen-type decomposition inside every short
   interval [x9*x7, (x9+1)*x7) with x7 <= x9 <= 8*x7.  The cut splits that interval
   family at x9 = 2*x7: the near band sits right above the origin x7^2, the far band
   runs up to 8*x7^2, and the two bands are fed by different sieve inputs.

   child 1 zh: 近端带 x7 ≤ x9 ≤ 2·x7 上，同一短区间内坏目标计数不超过 x7^(1−x1)。
   child 1 en: On the near band x7 <= x9 <= 2*x7 the same short-interval count stays below x7^(1-x1).

   child 2 zh: 远端带 2·x7 < x9 ≤ 8·x7 上，同一短区间内坏目标计数不超过 x7^(1−x1)。
   child 2 en: On the far band 2*x7 < x9 <= 8*x7 the same short-interval count stays below x7^(1-x1). -/

theorem Conjectures.Cuts.Cuta68ba429ad1757c9b4b305bd
    (hp1 : ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 / 3 : ℝ) →
      let x4 : ℕ → Prop := fun (x4 : ℕ) => Nat.Prime x4 ∧ (x4 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ);
      let x5 : ℕ → Prop := fun (x5 : ℕ) => x5 % (6 : ℕ) = (4 : ℕ) ∧ {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x4 x6 ∧ x4 (x5 - x6)}.card = (0 : ℕ);
      ∃ (x6 : ℕ), ∀ x7 ≥ x6, ∀ (x9 : ℕ), x7 ≤ x9 → x9 ≤ (2 : ℕ) * x7 → (↑(Finset.filter x5 (Finset.Ico (x9 * x7) ((x9 + (1 : ℕ)) * x7))).card : ℝ) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - x1))
    (hp2 : ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 / 3 : ℝ) →
      let x4 : ℕ → Prop := fun (x4 : ℕ) => Nat.Prime x4 ∧ (x4 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ);
      let x5 : ℕ → Prop := fun (x5 : ℕ) => x5 % (6 : ℕ) = (4 : ℕ) ∧ {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x4 x6 ∧ x4 (x5 - x6)}.card = (0 : ℕ);
      ∃ (x6 : ℕ), ∀ x7 ≥ x6, ∀ (x9 : ℕ), (2 : ℕ) * x7 < x9 → x9 ≤ (8 : ℕ) * x7 → (↑(Finset.filter x5 (Finset.Ico (x9 * x7) ((x9 + (1 : ℕ)) * x7))).card : ℝ) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - x1))
    : (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     x1 ≤ (1 / 3 : ℝ) →       let x4 : ℕ → Prop := fun (x4 : ℕ) => Nat.Prime x4 ∧ (x4 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ);       let x5 : ℕ → Prop := fun (x5 : ℕ) => x5 % (6 : ℕ) = (4 : ℕ) ∧ {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x4 x6 ∧ x4 (x5 - x6)}.card = (0 : ℕ);       ∃ (x6 : ℕ), ∀ x7 ≥ x6, ∀ (x9 : ℕ), x7 ≤ x9 → x9 ≤ (8 : ℕ) * x7 → (↑(Finset.filter x5 (Finset.Ico (x9 * x7) ((x9 + (1 : ℕ)) * x7))).card : ℝ) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - x1)) := by
  intro x1 hx1 hx13
  obtain ⟨N1, hN1⟩ := hp1 x1 hx1 hx13
  obtain ⟨N2, hN2⟩ := hp2 x1 hx1 hx13
  intro x4 x5
  refine ⟨max N1 N2, ?_⟩
  intro x7 hx7 x9 h9lo h9hi
  by_cases hle : x9 ≤ (2 : ℕ) * x7
  · exact hN1 x7 (le_trans (le_max_left _ _) hx7) x9 h9lo hle
  · have hgt : (2 : ℕ) * x7 < x9 := not_le.mp hle
    exact hN2 x7 (le_trans (le_max_right _ _) hx7) x9 hgt h9hi