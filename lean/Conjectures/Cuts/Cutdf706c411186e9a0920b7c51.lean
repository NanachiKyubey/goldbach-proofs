import Mathlib
-- child 1 zh: 下界密度：存在正常数 x1 和阈值 x3，使主项计数不少于 x1 倍 x4。
-- child 1 en: Lower density: for some positive constant x1 the main count is at least x1 times x4.
-- child 2 zh: 上界密度：存在正常数 x2 和阈值 x3，使主项与两重计数的加权和至多为 x2 倍 x4。
-- child 2 en: Upper density: the weighted sum of the main and the double counts is at most x2 times x4.

theorem Conjectures.Cuts.Cutdf706c411186e9a0920b7c51
    (h1 : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x3 : ℕ),
        ∀ x4 ≥ x3,
          have x6 : ℕ := Nat.log (2 : ℕ) x4 / (2 : ℕ);
          have x7 : Finset ℕ := Finset.Icc (1 : ℕ) (x6 / (2 : ℕ));
          have x8 : Finset ℕ := Finset.Icc (x6 / (2 : ℕ) + (1 : ℕ)) x6;
          have x9 : Finset ℕ := Finset.filter Odd (Finset.Ico x4 ((2 : ℕ) * x4));
          have x10 : ℕ → ℕ → ℕ := fun (x10 x11 : ℕ) =>
            ∑ x12 ∈ Finset.powersetCard x10 x7, ∑ x13 ∈ Finset.powersetCard x11 x8,
              {x14 ∈ x9 | ∀ x15 ∈ x12 ∪ x13, Nat.Prime (x14 - (2 : ℕ) ^ x15)}.card;
          x1 * ↑x4 ≤ ↑(x10 (1 : ℕ) (1 : ℕ)))
    (h2 : ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ),
        ∀ x4 ≥ x3,
          have x6 : ℕ := Nat.log (2 : ℕ) x4 / (2 : ℕ);
          have x7 : Finset ℕ := Finset.Icc (1 : ℕ) (x6 / (2 : ℕ));
          have x8 : Finset ℕ := Finset.Icc (x6 / (2 : ℕ) + (1 : ℕ)) x6;
          have x9 : Finset ℕ := Finset.filter Odd (Finset.Ico x4 ((2 : ℕ) * x4));
          have x10 : ℕ → ℕ → ℕ := fun (x10 x11 : ℕ) =>
            ∑ x12 ∈ Finset.powersetCard x10 x7, ∑ x13 ∈ Finset.powersetCard x11 x8,
              {x14 ∈ x9 | ∀ x15 ∈ x12 ∪ x13, Nat.Prime (x14 - (2 : ℕ) ^ x15)}.card;
          ↑(x10 (1 : ℕ) (1 : ℕ) + (2 : ℕ) * x10 (2 : ℕ) (1 : ℕ) + (2 : ℕ) * x10 (1 : ℕ) (2 : ℕ)
              + (4 : ℕ) * x10 (2 : ℕ) (2 : ℕ)) ≤ x2 * ↑x4)
    : ∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ),
        ∀ x4 ≥ x3,
          have x6 : ℕ := Nat.log (2 : ℕ) x4 / (2 : ℕ);
          have x7 : Finset ℕ := Finset.Icc (1 : ℕ) (x6 / (2 : ℕ));
          have x8 : Finset ℕ := Finset.Icc (x6 / (2 : ℕ) + (1 : ℕ)) x6;
          have x9 : Finset ℕ := Finset.filter Odd (Finset.Ico x4 ((2 : ℕ) * x4));
          have x10 : ℕ → ℕ → ℕ := fun (x10 x11 : ℕ) =>
            ∑ x12 ∈ Finset.powersetCard x10 x7, ∑ x13 ∈ Finset.powersetCard x11 x8,
              {x14 ∈ x9 | ∀ x15 ∈ x12 ∪ x13, Nat.Prime (x14 - (2 : ℕ) ^ x15)}.card;
          x1 * ↑x4 ≤ ↑(x10 (1 : ℕ) (1 : ℕ)) ∧
            ↑(x10 (1 : ℕ) (1 : ℕ) + (2 : ℕ) * x10 (2 : ℕ) (1 : ℕ) + (2 : ℕ) * x10 (1 : ℕ) (2 : ℕ)
                + (4 : ℕ) * x10 (2 : ℕ) (2 : ℕ)) ≤ x2 * ↑x4 := by
  obtain ⟨x1, hx1, x3a, hA⟩ := h1
  obtain ⟨x2, hx2, x3b, hB⟩ := h2
  exact ⟨x1, x2, hx1, hx2, max x3a x3b, fun x4 hx4 =>
    ⟨hA x4 (le_trans (le_max_left x3a x3b) hx4), hB x4 (le_trans (le_max_right x3a x3b) hx4)⟩⟩
