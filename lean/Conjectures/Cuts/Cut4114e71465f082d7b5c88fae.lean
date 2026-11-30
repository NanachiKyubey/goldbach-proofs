import Mathlib

-- child 1 zh: 二幂带质量下界，只对带内偶数指标 j 求和的偶指标子带情形。
-- child 1 en: Dyadic band mass lower bound restricted to the even band indices j.
-- child 2 zh: 二幂带质量下界，只对带内奇数指标 j 求和的奇指标子带情形。
-- child 2 en: Dyadic band mass lower bound restricted to the odd band indices j.
theorem Conjectures.Cuts.Cut4114e71465f082d7b5c88fae
    (h₁ :
      have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ);
      have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∑ x3 ∈ Finset.range (x2 + (1 : ℕ)) with x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * x2, x1 x3 * x1 (x2 - x3);
      ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → (10 : ℕ) ^ (6 : ℕ) ≤ x5 → Odd x5 →
        have x9 : Finset ℕ := Finset.Icc (x5 / (4 : ℕ) + (1 : ℕ)) (x5 / (2 : ℕ));
        x3 * ↑(x9.filter Even).card * (2 : ℝ) ^ x5 ≤ ∑ x10 ∈ x9.filter Even, x2 ((2 : ℕ) ^ x5 - (2 : ℕ) ^ x10))
    (h₂ :
      have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ);
      have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∑ x3 ∈ Finset.range (x2 + (1 : ℕ)) with x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * x2, x1 x3 * x1 (x2 - x3);
      ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → (10 : ℕ) ^ (6 : ℕ) ≤ x5 → Odd x5 →
        have x9 : Finset ℕ := Finset.Icc (x5 / (4 : ℕ) + (1 : ℕ)) (x5 / (2 : ℕ));
        x3 * ↑(x9.filter (fun j => ¬ Even j)).card * (2 : ℝ) ^ x5 ≤ ∑ x10 ∈ x9.filter (fun j => ¬ Even j), x2 ((2 : ℕ) ^ x5 - (2 : ℕ) ^ x10)) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ);
    have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∑ x3 ∈ Finset.range (x2 + (1 : ℕ)) with x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * x2, x1 x3 * x1 (x2 - x3);
    ∃ (x3 : ℝ),   (0 : ℝ) < x3 ∧     ∃ (x4 : ℕ),       ∀ (x5 : ℕ),         x4 ≤ x5 →           (10 : ℕ) ^ (6 : ℕ) ≤ x5 →             Odd x5 →               have x9 : Finset ℕ := Finset.Icc (x5 / (4 : ℕ) + (1 : ℕ)) (x5 / (2 : ℕ));               x3 * ↑x9.card * (2 : ℝ) ^ x5 ≤ ∑ x10 ∈ x9, x2 ((2 : ℕ) ^ x5 - (2 : ℕ) ^ x10)) := by
  obtain ⟨c1, hc1, N1, h1⟩ := h₁
  obtain ⟨c2, hc2, N2, h2⟩ := h₂
  refine ⟨min c1 c2, lt_min hc1 hc2, max N1 N2, fun k hk hbig hodd => ?_⟩
  dsimp only
  set x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ) with hx1
  set x2 : ℕ → ℝ := fun (x2 : ℕ) => ∑ x3 ∈ Finset.range (x2 + (1 : ℕ)) with x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * x2, x1 x3 * x1 (x2 - x3) with hx2
  set x9 : Finset ℕ := Finset.Icc (k / (4 : ℕ) + (1 : ℕ)) (k / (2 : ℕ)) with hx9
  have he := h1 k ((le_max_left N1 N2).trans hk) hbig hodd
  have ho := h2 k ((le_max_right N1 N2).trans hk) hbig hodd
  dsimp only at he ho
  have hcard : (x9.filter Even).card + (x9.filter (fun j => ¬ Even j)).card = x9.card :=
    Finset.card_filter_add_card_filter_not (s := x9) Even
  have hsum : (∑ j ∈ x9.filter Even, x2 ((2 : ℕ) ^ k - (2 : ℕ) ^ j)) + (∑ j ∈ x9.filter (fun j => ¬ Even j), x2 ((2 : ℕ) ^ k - (2 : ℕ) ^ j)) = ∑ j ∈ x9, x2 ((2 : ℕ) ^ k - (2 : ℕ) ^ j) :=
    Finset.sum_filter_add_sum_filter_not x9 Even (fun j => x2 ((2 : ℕ) ^ k - (2 : ℕ) ^ j))
  have hsplit : min c1 c2 * ↑x9.card * (2 : ℝ) ^ k
      = min c1 c2 * ↑(x9.filter Even).card * (2 : ℝ) ^ k + min c1 c2 * ↑(x9.filter (fun j => ¬ Even j)).card * (2 : ℝ) ^ k := by
    rw [← hcard]
    push_cast
    ring
  have hb1 : min c1 c2 * ↑(x9.filter Even).card * (2 : ℝ) ^ k ≤ ∑ j ∈ x9.filter Even, x2 ((2 : ℕ) ^ k - (2 : ℕ) ^ j) := by
    refine le_trans ?_ he
    calc min c1 c2 * ↑(x9.filter Even).card * (2 : ℝ) ^ k
        = min c1 c2 * (↑(x9.filter Even).card * (2 : ℝ) ^ k) := by ring
      _ ≤ c1 * (↑(x9.filter Even).card * (2 : ℝ) ^ k) := by
          exact mul_le_mul_of_nonneg_right (min_le_left c1 c2) (by positivity)
      _ = c1 * ↑(x9.filter Even).card * (2 : ℝ) ^ k := by ring
  have hb2 : min c1 c2 * ↑(x9.filter (fun j => ¬ Even j)).card * (2 : ℝ) ^ k ≤ ∑ j ∈ x9.filter (fun j => ¬ Even j), x2 ((2 : ℕ) ^ k - (2 : ℕ) ^ j) := by
    refine le_trans ?_ ho
    calc min c1 c2 * ↑(x9.filter (fun j => ¬ Even j)).card * (2 : ℝ) ^ k
        = min c1 c2 * (↑(x9.filter (fun j => ¬ Even j)).card * (2 : ℝ) ^ k) := by ring
      _ ≤ c2 * (↑(x9.filter (fun j => ¬ Even j)).card * (2 : ℝ) ^ k) := by
          exact mul_le_mul_of_nonneg_right (min_le_right c1 c2) (by positivity)
      _ = c2 * ↑(x9.filter (fun j => ¬ Even j)).card * (2 : ℝ) ^ k := by ring
  calc min c1 c2 * ↑x9.card * (2 : ℝ) ^ k
      = min c1 c2 * ↑(x9.filter Even).card * (2 : ℝ) ^ k + min c1 c2 * ↑(x9.filter (fun j => ¬ Even j)).card * (2 : ℝ) ^ k := hsplit
    _ ≤ (∑ j ∈ x9.filter Even, x2 ((2 : ℕ) ^ k - (2 : ℕ) ^ j)) + (∑ j ∈ x9.filter (fun j => ¬ Even j), x2 ((2 : ℕ) ^ k - (2 : ℕ) ^ j)) := add_le_add hb1 hb2
    _ = ∑ j ∈ x9, x2 ((2 : ℕ) ^ k - (2 : ℕ) ^ j) := hsum
