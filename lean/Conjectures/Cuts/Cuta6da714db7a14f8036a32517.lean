import Mathlib

-- child 1 zh: 在 X 大于 1000000 的倍长区间上，两个跨频带二幂移位的冯·曼戈尔特相关和具有一致的线性下界 c * X。
-- child 1 en: On dyadic intervals with X > 1000000, the shifted von Mangoldt correlation at two cross-band power-of-two shifts has a uniform linear lower bound c * X.
-- child 2 zh: 在 X 大于 1000000 的倍长区间上，单个自然数移位后非素数项的冯·曼戈尔特权重乘以 log(2X) 之和一致地为 o(X)。
-- child 2 en: On dyadic intervals with X > 1000000, the sum of von Mangoldt weights at nonprime shifted values multiplied by log(2X) is uniformly o(X).

theorem Conjectures.Cuts.Cuta6da714db7a14f8036a32517
    (h_corr : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X ≥ Max.max N 3, 1000000 < X →
      ∀ a ∈ Finset.Icc 1 (Nat.log 2 X / 2 / 2),
      ∀ b ∈ Finset.Icc (Nat.log 2 X / 2 / 2 + 1) (Nat.log 2 X / 2),
        c * (X : ℝ) ≤ ∑ n ∈ Finset.Ico X (2 * X),
          ArithmeticFunction.vonMangoldt (n - 2 ^ a) * ArithmeticFunction.vonMangoldt (n - 2 ^ b))
    (h_pp : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X ≥ N, 1000000 < X → ∀ s : ℕ,
      ∑ n ∈ (Finset.Ico X (2 * X)).filter (fun n => ¬ Nat.Prime (n - s)),
        ArithmeticFunction.vonMangoldt (n - s) * Real.log (2 * (X : ℝ)) ≤ ε * (X : ℝ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ Max.max x2 (3 : ℕ), (1000000 : ℕ) < x3 → ∀ x6 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ)), ∀ x8 ∈ Finset.Icc (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ) + (1 : ℕ)) (Nat.log (2 : ℕ) x3 / (2 : ℕ)), x1 * ↑x3 / Real.log ↑x3 ^ (2 : ℕ) ≤ ↑{x10 ∈ Finset.Ico x3 ((2 : ℕ) * x3) | Nat.Prime (x10 - (2 : ℕ) ^ x6) ∧ Nat.Prime (x10 - (2 : ℕ) ^ x8)}.card) := by
  classical
  have vonMangoldt_le_log_two_mul : ∀ {m X : ℕ}, m ≤ 2 * X → 1 ≤ X →
      ArithmeticFunction.vonMangoldt m ≤ Real.log (2 * (X : ℝ)) := by
    intro m X hm hX
    have h2X_ge_one : (1 : ℝ) ≤ 2 * (X : ℝ) := by
      have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    by_cases hm0 : m = 0
    · subst hm0
      simp only [ArithmeticFunction.map_zero]
      exact Real.log_nonneg h2X_ge_one
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      have hm_le : (m : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hm
      exact le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log hm_pos hm_le)
  obtain ⟨c, hc, N₁, hC⟩ := h_corr
  obtain ⟨N₂, hP⟩ := h_pp (c / 4) (by positivity)
  refine ⟨c / 8, by positivity, max N₁ N₂, ?_⟩
  intro X hX hXbig a ha b hb
  have hX1 : X ≥ Max.max N₁ 3 := le_trans (max_le_max_right 3 (le_max_left N₁ N₂)) hX
  have hX2 : X ≥ N₂ := le_trans (le_max_right N₁ N₂) (le_trans (le_max_left _ 3) hX)
  have hX_ge_one : 1 ≤ X := by omega
  let I := Finset.Ico X (2 * X)
  let P := I.filter (fun n => Nat.Prime (n - 2 ^ a) ∧ Nat.Prime (n - 2 ^ b))
  let B₁ := I.filter (fun n => ¬ Nat.Prime (n - 2 ^ a))
  let B₂ := I.filter (fun n => ¬ Nat.Prime (n - 2 ^ b))
  let f : ℕ → ℝ := fun n =>
    ArithmeticFunction.vonMangoldt (n - 2 ^ a) * ArithmeticFunction.vonMangoldt (n - 2 ^ b)
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  have hcover : I ⊆ (P ∪ B₁) ∪ B₂ := by
    intro n hn
    by_cases hp1 : Nat.Prime (n - 2 ^ a)
    · by_cases hp2 : Nat.Prime (n - 2 ^ b)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hp1, hp2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, hp2⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, hp1⟩))
  have hsum_union : ∀ s t : Finset ℕ, ∑ n ∈ s ∪ t, f n ≤ (∑ n ∈ s, f n) + (∑ n ∈ t, f n) := by
    intro s t
    have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
    have h2 : 0 ≤ ∑ n ∈ s ∩ t, f n := Finset.sum_nonneg (fun n _ => hf_nonneg n)
    linarith
  have hsum_split : ∑ n ∈ I, f n ≤ (∑ n ∈ P, f n) + (∑ n ∈ B₁, f n) + (∑ n ∈ B₂, f n) := by
    calc ∑ n ∈ I, f n
        ≤ ∑ n ∈ (P ∪ B₁) ∪ B₂, f n :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun n _ _ => hf_nonneg n)
      _ ≤ (∑ n ∈ P ∪ B₁, f n) + (∑ n ∈ B₂, f n) := hsum_union (P ∪ B₁) B₂
      _ ≤ (∑ n ∈ P, f n) + (∑ n ∈ B₁, f n) + (∑ n ∈ B₂, f n) := by
          linarith [hsum_union P B₁]
  have hP_bound : ∑ n ∈ P, f n ≤ (P.card : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
    calc ∑ n ∈ P, f n
        ≤ ∑ _n ∈ P, (Real.log (2 * (X : ℝ))) ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnI : n ∈ I := (Finset.mem_filter.mp hn).1
          have hn_lt : n < 2 * X := (Finset.mem_Ico.mp hnI).2
          have h1 : ArithmeticFunction.vonMangoldt (n - 2 ^ a) ≤ Real.log (2 * (X : ℝ)) :=
            vonMangoldt_le_log_two_mul (le_trans (Nat.sub_le n _) hn_lt.le) hX_ge_one
          have h2 : ArithmeticFunction.vonMangoldt (n - 2 ^ b) ≤ Real.log (2 * (X : ℝ)) :=
            vonMangoldt_le_log_two_mul (le_trans (Nat.sub_le n _) hn_lt.le) hX_ge_one
          rw [sq]
          exact mul_le_mul h1 h2 ArithmeticFunction.vonMangoldt_nonneg
            (le_trans ArithmeticFunction.vonMangoldt_nonneg h1)
      _ = (P.card : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hB₁_bound : ∑ n ∈ B₁, f n ≤ (c / 4) * (X : ℝ) := by
    have hle : ∑ n ∈ B₁, f n ≤
        ∑ n ∈ B₁, ArithmeticFunction.vonMangoldt (n - 2 ^ a) * Real.log (2 * (X : ℝ)) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hnI : n ∈ I := (Finset.mem_filter.mp hn).1
      have hn_lt : n < 2 * X := (Finset.mem_Ico.mp hnI).2
      exact mul_le_mul_of_nonneg_left
        (vonMangoldt_le_log_two_mul (le_trans (Nat.sub_le n _) hn_lt.le) hX_ge_one)
        ArithmeticFunction.vonMangoldt_nonneg
    exact le_trans hle (hP X hX2 hXbig (2 ^ a))
  have hB₂_bound : ∑ n ∈ B₂, f n ≤ (c / 4) * (X : ℝ) := by
    have hle : ∑ n ∈ B₂, f n ≤
        ∑ n ∈ B₂, ArithmeticFunction.vonMangoldt (n - 2 ^ b) * Real.log (2 * (X : ℝ)) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hnI : n ∈ I := (Finset.mem_filter.mp hn).1
      have hn_lt : n < 2 * X := (Finset.mem_Ico.mp hnI).2
      rw [show f n = ArithmeticFunction.vonMangoldt (n - 2 ^ b) *
          ArithmeticFunction.vonMangoldt (n - 2 ^ a) by ring]
      exact mul_le_mul_of_nonneg_left
        (vonMangoldt_le_log_two_mul (le_trans (Nat.sub_le n _) hn_lt.le) hX_ge_one)
        ArithmeticFunction.vonMangoldt_nonneg
    exact le_trans hle (hP X hX2 hXbig (2 ^ b))
  have hmain : (c / 2) * (X : ℝ) ≤ (P.card : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
    have hlow := hC X hX1 hXbig a ha b hb
    linarith
  have hX_gt_two : (2 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 2 < X)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hlog2X_le : Real.log (2 * (X : ℝ)) ≤ 2 * Real.log (X : ℝ) := by
    have h2X_le : 2 * (X : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith
    calc Real.log (2 * (X : ℝ))
        ≤ Real.log ((X : ℝ) ^ 2) := Real.log_le_log (by positivity) h2X_le
      _ = 2 * Real.log (X : ℝ) := by rw [Real.log_pow]; ring
  have hlog2X_nonneg : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by linarith)
  have hsq_le : (Real.log (2 * (X : ℝ))) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
    have hmul : (Real.log (2 * (X : ℝ))) ^ 2 ≤ (2 * Real.log (X : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlog2X_nonneg hlog2X_le 2
    linarith
  have hP_nonneg : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
  have hstep : (c / 2) * (X : ℝ) ≤ (P.card : ℝ) * (4 * (Real.log (X : ℝ)) ^ 2) :=
    le_trans hmain (mul_le_mul_of_nonneg_left hsq_le hP_nonneg)
  have hden_pos : 0 < (Real.log (X : ℝ)) ^ 2 := pow_pos hlogX_pos 2
  rw [div_le_iff₀ hden_pos]
  linarith
