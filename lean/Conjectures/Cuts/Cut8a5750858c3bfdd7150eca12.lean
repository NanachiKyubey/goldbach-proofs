import Mathlib

-- child 1 zh: 对任意 1 ≤ r < 5/4，当终点 X ≤ H^r 时，长 H 的回溯窗口中哥德巴赫例外数至多为 C H^(4r/5)，常数和起算点对 r 一致。
-- child 1 en: Uniform power saving for wide backward windows. For all 1 ≤ r < 5/4 and X ≤ H^r, the exception count is at most C times H to the power 4r/5, with common constants.
-- child 2 zh: 平方根至五分之六次幂之间的窗口：当 H ≥ √X 且 H^(6/5) < X 时，对真实例外数取得固定幂节省。
-- child 2 en: Uniform power saving for the remaining intermediate lengths, where H is at least the square root of X and H to the power 6/5 is less than X.

theorem Conjectures.Cuts.Cut8a5750858c3bfdd7150eca12
    (hwide : ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ r : ℝ, 1 ≤ r → r < 5/4 →
      ∀ X H : ℕ, T ≤ X → H ≤ X → (X:ℝ) ≤ (H:ℝ)^r →
      (((Finset.Icc (X-H) X).filter (fun n => 4 ≤ n ∧ Even n ∧
        ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) ≤ C * (H:ℝ)^(r*(4/5 : ℝ)))
    (hmid : ∃ d C : ℝ, 0 < d ∧ d < 1 ∧ 0 < C ∧ ∃ T : ℕ, ∀ X H : ℕ,
      T ≤ X → H ≤ X → (X:ℝ)^(1/2 : ℝ) ≤ H → (H:ℝ)^(6/5 : ℝ) < X →
      (((Finset.Icc (X-H) X).filter (fun n => 4 ≤ n ∧ Even n ∧
        ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) ≤ C * (H:ℝ)^(1-d)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x7 : ℝ) → (↑x6 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x7 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card : ℝ) ≤ x4 * (↑x7 : ℝ) ^ ((1 : ℝ) - x3)) := by
  intro ε _
  obtain ⟨A,hA,N,hwide⟩ := hwide
  obtain ⟨d,B,hd,hd1,hB,M,hmid⟩ := hmid
  refine ⟨min d (1/25),max A B,lt_min hd (by norm_num),lt_of_le_of_lt (min_le_left ..) hd1,
    lt_of_lt_of_le hA (le_max_left ..),max (max N M) 1,?_⟩
  intro X H hX hHX _ hs
  have hNM := (le_max_left ..).trans hX
  have hN : N ≤ X := (le_max_left ..).trans hNM
  have hM : M ≤ X := (le_max_right ..).trans hNM
  have h1 : 1 ≤ X := (le_max_right ..).trans hX
  have hh1 : 1 ≤ (H:ℝ) := (Real.one_le_rpow (by exact_mod_cast h1) (by norm_num)).trans hs
  by_cases h : (X:ℝ) ≤ (H:ℝ)^(6/5 : ℝ)
  · apply (hwide (6/5) (by norm_num) (by norm_num) X H hN hHX h).trans
    apply mul_le_mul (le_max_left ..) _ (by positivity) (le_trans hA.le (le_max_left ..))
    apply Real.rpow_le_rpow_of_exponent_le hh1
    linarith [min_le_right d (1/25 : ℝ)]
  · apply (hmid X H hM hHX hs (lt_of_not_ge h)).trans
    apply mul_le_mul (le_max_right ..) _ (by positivity) (le_trans hB.le (le_max_right ..))
    exact Real.rpow_le_rpow_of_exponent_le hh1 (by linarith [min_le_left d (1/25 : ℝ)])
