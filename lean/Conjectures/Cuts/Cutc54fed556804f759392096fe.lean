import Mathlib

/-!
# 按方法拆分：过渡段 ψ 误差下界 = BKLNW 表 8 的 Büthe 行 + Platt–Trudgian 行

父题：对 10¹⁹ ≤ x 且 log x ≤ 3000，−8.75·10⁻⁷ · x / log x ≤ ψ(x) − x。

文献输入：S. Broadbent, H. Kadiri, A. Lumley, N. Ng, K. Wilk,
Sharper bounds for the Chebyshev function θ(x), Math. Comp. 90 (2021), no. 331, 2281–2315,
附录 B.1 的表 8（arXiv:2002.11068v2）：对表中相邻的 b < b′，
在 e^b ≤ x ≤ e^b′ 上 |ψ(x) − x| < ε(b, b′)·x。表 8 的说明写明：
b ∈ {20, …, 2000} 的行用 Büthe 的光滑化方法计算
（J. Büthe, Math. Comp. 85 (2016), no. 301, 2483–2498, Theorem 1：只假设 RH 验证到有限高度时的
π(x)、ψ(x) 估计；这里的验证高度 H₀ = 2 445 999 556 030），
b ≥ 2500 的行用 BKLNW 的 Theorem 13（Platt–Trudgian 的截断 Perron 公式加零点密度，
D. Platt, T. Trudgian, The error term in the prime number theorem, Math. Comp. 90 (2021), 871–881）。
两段方法不同、文献来源不同，所以按方法拆成两个子题，各自只含所需的单侧下界（即 x − ψ(x) 的上界）：

* child 1（Büthe 行）：表 8 中 b = 40, 45, 50 三行，以及 b = 100, …, 2000 各行
  （它们的 ε 都不超过 b = 100 行的 2.45299·10⁻¹²，最后一行一直用到 e^2500）。
* child 2（Platt–Trudgian 行）：表 8 中 b = 2500 一行（用到 e^3000）。

本文件证明的只是初等的算术拼接：10¹⁹ > e^40；在 [e^b, e^b′] 上 log x ≤ b′，
而各行都满足 ε·b′ ≤ 8.75·10⁻⁷（最紧的是 b = 40 行：1.93378·10⁻⁸ × 45 = 8.70201·10⁻⁷），
所以 x − ψ(x) < ε·x ≤ 8.75·10⁻⁷·x/log x。
-/

-- child 1 zh: BKLNW 2021 表 8 的 Büthe 方法行（下侧）：e^40..e^45、e^45..e^50、e^50..e^100、e^100..e^2500 上 x − ψ(x) 分别小于 1.93378e-8·x、1.09073e-8·x、1.11990e-9·x、2.45299e-12·x。
-- child 1 en: Büthe-method rows of BKLNW 2021 Table 8 (lower side): on e^40..e^45, e^45..e^50, e^50..e^100 and e^100..e^2500, x - psi(x) is below 1.93378e-8 x, 1.09073e-8 x, 1.11990e-9 x and 2.45299e-12 x respectively.
-- child 2 zh: BKLNW 2021 表 8 的 Platt–Trudgian 方法行（下侧）：e^2500 ≤ x ≤ e^3000 时 x − ψ(x) < 9.06304e-13·x。
-- child 2 en: Platt-Trudgian-method row of BKLNW 2021 Table 8 (lower side): for e^2500 <= x <= e^3000, x - psi(x) < 9.06304e-13 x.

theorem Conjectures.Cuts.Cutc54fed556804f759392096fe
    (hButhe : ∀ (x1 : ℝ),
      (Real.exp (40 : ℝ) ≤ x1 → x1 ≤ Real.exp (45 : ℝ) → x1 - Chebyshev.psi x1 < 1.93378e-8 * x1) ∧
      (Real.exp (45 : ℝ) ≤ x1 → x1 ≤ Real.exp (50 : ℝ) → x1 - Chebyshev.psi x1 < 1.09073e-8 * x1) ∧
      (Real.exp (50 : ℝ) ≤ x1 → x1 ≤ Real.exp (100 : ℝ) → x1 - Chebyshev.psi x1 < 1.11990e-9 * x1) ∧
      (Real.exp (100 : ℝ) ≤ x1 → x1 ≤ Real.exp (2500 : ℝ) → x1 - Chebyshev.psi x1 < 2.45299e-12 * x1))
    (hPT : ∀ (x1 : ℝ), Real.exp (2500 : ℝ) ≤ x1 → x1 ≤ Real.exp (3000 : ℝ) →
      x1 - Chebyshev.psi x1 < 9.06304e-13 * x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (3000 : ℝ) → -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x hx hlog
  -- 10^19 > e^40, via e < 2.7182818286
  have he40 : Real.exp (40 : ℝ) < (10 : ℝ) ^ (19 : ℕ) := by
    have h1 : Real.exp (40 : ℝ) = Real.exp 1 ^ (40 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    calc Real.exp 1 ^ (40 : ℕ) < (2.7182818286 : ℝ) ^ (40 : ℕ) :=
          pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
      _ < (10 : ℝ) ^ (19 : ℕ) := by norm_num
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hL40 : (40 : ℝ) ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]; linarith
  have hLpos : 0 < Real.log x := by linarith
  -- one table row gives the target once eps * b' ≤ 875e-9 and log x ≤ b'
  have key : ∀ ε b : ℝ, 0 ≤ ε → Real.log x ≤ b → ε * b ≤ 875e-9 →
      x - Chebyshev.psi x < ε * x → -(875e-9 * x / Real.log x) ≤ Chebyshev.psi x - x := by
    intro ε b hε hb hεb hψ
    suffices hs : x - Chebyshev.psi x ≤ 875e-9 * x / Real.log x by linarith
    rw [le_div_iff₀ hLpos]
    have h1 : ε * Real.log x ≤ 875e-9 := le_trans (mul_le_mul_of_nonneg_left hb hε) hεb
    have h2 : (x - Chebyshev.psi x) * Real.log x ≤ ε * x * Real.log x :=
      mul_le_mul_of_nonneg_right hψ.le hLpos.le
    have h3 : ε * x * Real.log x ≤ 875e-9 * x := by
      have h4 := mul_le_mul_of_nonneg_left h1 hxpos.le
      calc ε * x * Real.log x = x * (ε * Real.log x) := by ring
        _ ≤ x * 875e-9 := h4
        _ = 875e-9 * x := by ring
    linarith
  have lo : ∀ b : ℝ, b ≤ Real.log x → Real.exp b ≤ x := fun b hb =>
    (Real.le_log_iff_exp_le hxpos).mp hb
  have up : ∀ b : ℝ, Real.log x ≤ b → x ≤ Real.exp b := fun b hb =>
    (Real.log_le_iff_le_exp hxpos).mp hb
  obtain ⟨r45, r50, r100, r2500⟩ := hButhe x
  by_cases c1 : Real.log x ≤ 45
  · exact key 1.93378e-8 45 (by norm_num) c1 (by norm_num) (r45 (lo 40 hL40) (up 45 c1))
  push Not at c1
  by_cases c2 : Real.log x ≤ 50
  · exact key 1.09073e-8 50 (by norm_num) c2 (by norm_num) (r50 (lo 45 c1.le) (up 50 c2))
  push Not at c2
  by_cases c3 : Real.log x ≤ 100
  · exact key 1.11990e-9 100 (by norm_num) c3 (by norm_num) (r100 (lo 50 c2.le) (up 100 c3))
  push Not at c3
  by_cases c4 : Real.log x ≤ 2500
  · exact key 2.45299e-12 2500 (by norm_num) c4 (by norm_num) (r2500 (lo 100 c3.le) (up 2500 c4))
  push Not at c4
  exact key 9.06304e-13 3000 (by norm_num) hlog (by norm_num) (hPT x (lo 2500 c4.le) (up 3000 hlog))
