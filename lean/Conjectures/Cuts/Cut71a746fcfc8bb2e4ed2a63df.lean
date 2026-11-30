import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

-- child 1 zh: 控制第一段的素数对数和，并把二的二十五次方处的上界锁定在 33550426。
-- child 1 en: Bound the prime log sum through two to the twenty-fifth power, including the endpoint budget 33550426.
-- child 2 zh: 仅估计二的二十五次方之后新增的素数对数和，给出到二的二十六次方的增量和终点预算。
-- child 2 en: Bound prime log increments between the two dyadic anchors and certify the upper endpoint increment.
-- child 3 zh: 从二的二十六次方重新开始素数筛，控制直到一亿的素数对数增量。
-- child 3 en: Bound prime log increments from the second dyadic anchor through one hundred million.
-- child 4 zh: 对一万以内的自然数证明最小公倍数的平方不超过八的对应次幂，从而控制素数幂修正项。
-- child 4 en: Bound the square of the running least common multiple by eight to the index through ten thousand.

open Real Chebyshev in
theorem Conjectures.Cuts.Cut71a746fcfc8bb2e4ed2a63df
    (first : Chebyshev.theta 33554432 ≤ 33550426 ∧
      ∀ x : ℝ, 1000000 ≤ x → x ≤ 33554432 → Chebyshev.theta x ≤ x - 0.23 * √x)
    (middle : Chebyshev.theta 67108864 - Chebyshev.theta 33554432 ≤ (67100616 - 33550426 : ℝ) ∧
      ∀ x : ℝ, 33554432 ≤ x → x ≤ 67108864 →
        Chebyshev.theta x - Chebyshev.theta 33554432 ≤ x - 0.23 * √x - 33550426)
    (last : ∀ x : ℝ, 67108864 ≤ x → x ≤ 100000000 →
      Chebyshev.theta x - Chebyshev.theta 67108864 ≤ x - 0.23 * √x - 67100616)
    (smallPowers : ∀ n : ℕ, n ≤ 10000 → Nat.lcmUpto n ^ 2 ≤ 8^n) : (∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  have psi_small {y : ℝ} (hy : 0 ≤ y) (hi : y ≤ 10000) :
      Chebyshev.psi y ≤ (3 / 2 * log 2) * y := by
    let n := ⌊y⌋₊
    have hn : n ≤ 10000 := Nat.floor_le_of_le hi
    have h : Nat.lcmUpto n * Nat.lcmUpto n ≤ 8^n := by simpa only [sq] using smallPowers n hn
    have hR : (Nat.lcmUpto n : ℝ) * Nat.lcmUpto n ≤ (8 : ℝ)^n := by exact_mod_cast h
    have hp : 0 < (Nat.lcmUpto n : ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
    have hl := Real.log_le_log (mul_pos hp hp) hR
    rw [Real.log_mul hp.ne' hp.ne', Real.log_pow, show (8:ℝ) = 2^3 by norm_num,
      Real.log_pow] at hl
    rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
    apply le_trans (b := (3 / 2 * log 2) * n)
    · change log (Nat.lcmUpto n : ℝ) ≤ _
      push_cast at hl
      linarith
    · exact mul_le_mul_of_nonneg_left (Nat.floor_le hy) (by positivity)

  intro x lo hi
  norm_num at lo hi
  have ht : Chebyshev.theta x ≤ x - 0.23 * √x := by
    by_cases h₁ : x ≤ 33554432
    · exact first.2 x lo h₁
    by_cases h₂ : x ≤ 67108864
    · linarith only [first.1, middle.2 x (le_of_not_ge h₁) h₂]
    · linarith only [first.1, middle.1, last x (le_of_not_ge h₂) hi]
  have hx : 0 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hs : √x ≤ 10000 := (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
  have hhalf : x ^ (2 : ℝ)⁻¹ = √x := by rw [Real.sqrt_eq_rpow]; norm_num
  have hr (m : ℝ) (hm : (2:ℝ) ≤ m) : x ^ m⁻¹ ≤ 10000 := by
    apply le_trans (b := x ^ (2:ℝ)⁻¹) _ (hhalf ▸ hs)
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by exact inv_anti₀ (by norm_num) hm)
  have h6 : (10:ℝ) ≤ x ^ (6:ℝ)⁻¹ := by
    apply (Real.le_rpow_inv_iff_of_pos (by norm_num) hx (by norm_num : (0:ℝ)<6)).2
    norm_num; exact lo
  have h30 : (40:ℝ) ≤ x ^ ((3:ℝ)/10) := by
    rw [show (3:ℝ)/10 = 3 * (10:ℝ)⁻¹ by norm_num, Real.rpow_mul hx]
    apply (Real.le_rpow_inv_iff_of_pos (by norm_num) (by positivity) (by norm_num : (0:ℝ)<10)).2
    norm_num
    calc _ ≤ (1000000:ℝ)^3 := by norm_num
         _ ≤ x^3 := by gcongr
  have product (a b : ℝ) (hab : a+b=(2:ℝ)⁻¹) : x^a * x^b = √x := by
    rw [← Real.rpow_add (by linarith : 0 < x), hab, hhalf]
  have h3 : 10 * x ^ (3:ℝ)⁻¹ ≤ √x := by
    rw [← product (3:ℝ)⁻¹ (6:ℝ)⁻¹ (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg hx _)
  have h5 : 40 * x ^ (5:ℝ)⁻¹ ≤ √x := by
    rw [← product (5:ℝ)⁻¹ ((3:ℝ)/10) (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_left h30 (Real.rpow_nonneg hx _)
  have cost := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have ub (m : ℝ) (hm : 2 ≤ m) : Chebyshev.psi (x ^ m⁻¹) ≤ 1.04 * x ^ m⁻¹ := by
    apply (psi_small (Real.rpow_nonneg hx _) (hr m hm)).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx _)
    linarith [Real.log_two_lt_d9]
  have u2 := ub 2 (by norm_num)
  rw [hhalf] at u2
  rw [hhalf] at cost
  linarith [ub 3 (by norm_num), ub 5 (by norm_num)]
