import Mathlib

theorem Conjectures.Cuts.Task2d7f6da9caefa0bf290b0ca2 :
    (∀ (x1 : ℕ → Bool) (x2 : ℝ), (0 : ℝ) < x2 → (∃ (x4 : ℝ) (x5 : ℕ), (0 : ℝ) < x4 ∧ ∀ (x6 : ℕ), x5 ≤ x6 → ↑{x8 ∈ Finset.Icc x6 ((2 : ℕ) * x6) | x1 x8 = Bool.true}.card ≤ x4 * ↑x6 ^ ((4 / 7 : ℝ) + x2)) → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), ↑{x7 ∈ Finset.Icc (4 : ℕ) x6 | x1 x7 = Bool.true}.card ≤ x5 * (↑x6 + (1 : ℝ)) ^ ((4 / 7 : ℝ) + x2)) := by
  intro bad e he ⟨C, N0, hC, hdyadic⟩
  let a : ℝ := 4 / 7 + e
  let weight (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ a
  let block (l u : ℕ) := (Finset.Icc l u).filter (fun n => bad n = true)
  have hhalf : (1 / 2 : ℝ) ≤ a := by
    dsimp [a]
    linarith
  have ha : 0 ≤ a := by linarith only [hhalf]
  have hfactor : (5 / 8 : ℝ) ^ a ≤ 4 / 5 := calc
    (5 / 8 : ℝ) ^ a ≤ (5 / 8 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hhalf
    _ ≤ 4 / 5 := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have split (N M : ℕ) (hNM : N ≤ 2 * M) :
      (block 4 N).card ≤ (block 4 M).card + (block M (2 * M)).card := by
    have cover : block 4 N ⊆ block 4 M ∪ block M (2 * M) := by
      intro n hn
      obtain ⟨hI, hb⟩ := Finset.mem_filter.mp hn
      obtain ⟨h4, hnN⟩ := Finset.mem_Icc.mp hI
      by_cases hnM : n ≤ M
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h4, hnM⟩, hb⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnN.trans hNM⟩, hb⟩)
    exact (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  let K := 2 * N0 + 8
  let D : ℝ := max (5 * C) (K : ℝ)
  have hbudget : 5 * C ≤ D := le_max_left _ _
  have hD : 0 < D := lt_of_lt_of_le (by linarith : 0 < 5 * C) hbudget
  refine ⟨D, hD, ?_⟩
  change ∀ N : ℕ, ((block 4 N).card : ℝ) ≤ D * weight N
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    have hunit : 1 ≤ weight N :=
      Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg N)) ha
    by_cases hsmall : N < K
    · have hcard : (block 4 N).card ≤ K := calc
        (block 4 N).card ≤ (Finset.Icc 4 N).card := Finset.card_filter_le _ _
        _ ≤ K := by
          rw [Nat.card_Icc]
          omega
      calc
        ((block 4 N).card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hcard
        _ ≤ D := le_max_right _ _
        _ ≤ D * weight N := le_mul_of_one_le_right hD.le hunit
    · let M := (N + 1) / 2
      have hlarge : 2 * N0 + 8 ≤ N := le_of_not_gt hsmall
      have hlt : M < N := by dsimp [M]; omega
      have hstart : N0 ≤ M := by dsimp [M]; omega
      have hcover : N ≤ 2 * M := by dsimp [M]; omega
      have hscale : (M : ℝ) + 1 ≤ (5 / 8 : ℝ) * ((N : ℝ) + 1) := by
        have hn : 8 * (M + 1) ≤ 5 * (N + 1) := by dsimp [M]; omega
        have hr : (8 : ℝ) * ((M : ℝ) + 1) ≤ 5 * ((N : ℝ) + 1) := by
          exact_mod_cast hn
        linarith only [hr]
      have hshrink : weight M ≤ (4 / 5 : ℝ) * weight N := calc
        weight M ≤ ((5 / 8 : ℝ) * ((N : ℝ) + 1)) ^ a :=
          Real.rpow_le_rpow (by positivity) hscale ha
        _ = (5 / 8 : ℝ) ^ a * weight N := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ (4 / 5 : ℝ) * weight N := mul_le_mul_of_nonneg_right hfactor (zero_le_one.trans hunit)
      have hMN : (M : ℝ) ≤ (N : ℝ) + 1 := by
        exact_mod_cast (show M ≤ N + 1 by omega)
      have htail : ((block M (2 * M)).card : ℝ) ≤ C * weight N :=
        (hdyadic M hstart).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg M) hMN ha) hC.le)
      calc
        ((block 4 N).card : ℝ) ≤ ((block 4 M).card : ℝ) + ((block M (2 * M)).card : ℝ) := by
          exact_mod_cast split N M hcover
        _ ≤ D * weight M + C * weight N := add_le_add (ih M hlt) htail
        _ ≤ D * ((4 / 5 : ℝ) * weight N) + C * weight N := by
          exact add_le_add (mul_le_mul_of_nonneg_left hshrink hD.le) le_rfl
        _ = (D * (4 / 5 : ℝ) + C) * weight N := by ring
        _ ≤ D * weight N := mul_le_mul_of_nonneg_right (by linarith only [hbudget]) (zero_le_one.trans hunit)
