import Mathlib

/- L-goldbach-cut-6f0166e278a8eef5cc989f3e, module Conjectures.Cuts.Cutb8e29be38e9d5054dd1162e8.
   parent zh: 短窗口（X^(7/120+ε) ≤ H < √X）：同一对数幂节省。
   parent en: Short windows (X^(7/120+eps) <= H < sqrt X): the same logarithmic power saving.
   h₁ zh: 方差核心：对短窗 X^(7/120+ε) ≤ H < √X、模数 d ≤ (1+log X)^k 与既约剩余类对 (a,b)，窗口内偶数且 n ≡ a+b (mod d) 的子集上，剩余受限双素数表示计数 r(n) 相对均匀主项 μ = X/φ(d)²/(1+log X)² 的二阶矩最终不超过 C·H·X²/(φ(d)⁴(1+log X)^{A+4})。
   h₁ en: Variance core: on short windows X^(7/120+eps) <= H < sqrt X with modulus d <= (1+log X)^k and coprime residue classes (a,b), the second moment of the residue-restricted two-prime representation count r(n) around the uniform main term mu = X/phi(d)^2/(1+log X)^2 over the even n in the window with n ≡ a+b (mod d) is eventually at most C·H·X^2/(phi(d)^4(1+log X)^{A+4}).
   h₂ zh: 记账：有限集上非负函数的零点集基数乘 μ² 不超过其关于 μ 的二阶矩。
   h₂ en: Bookkeeping: on a finite set, the number of zeros of a nonnegative function times mu^2 is at most its second moment around mu.
   目标集合是窗口内偶数且 n ≡ a+b (mod d)、且无剩余受限双素数表示的 n 的集合，即 r(n) = 0 的零点集。
   由 child 2，零点数乘 μ² 不超过 r 关于 μ 的二阶矩；由 child 1（取 A 为目标的 x4、k 为 x1、ε 为 x2）该二阶矩
   不超过 C·H·X²/(φ(d)⁴(1+log X)^{x4+4})。代入 μ² = X²/(φ(d)⁴(1+log X)⁴) 恰好等于
   C·H/(1+log X)^{x4}·μ²，两侧同除 μ² > 0 即得目标上界，常数取 C。
-/
theorem Conjectures.Cuts.Cutb8e29be38e9d5054dd1162e8
    (h₁ : ∀ (A : ℕ) (k : ℕ) (ε : ℝ), (0 : ℝ) < ε → ∃ (C : ℝ), (0 : ℝ) < C ∧ ∃ (T : ℕ), ∀ (X H d a b : ℕ), T ≤ X → (↑X : ℝ) ^ ((7 : ℝ) / 120 + ε) ≤ (↑H : ℝ) → (↑H : ℝ) < (↑X : ℝ) ^ ((1 : ℝ) / 2) → (1 : ℕ) ≤ d → (↑d : ℝ) ≤ ((1 : ℝ) + Real.log (↑X : ℝ)) ^ k → a < d → b < d → a.Coprime d → b.Coprime d → (∑ n ∈ (Finset.Icc (X - H) X).filter (fun n => Even n ∧ n % d = (a + b) % d), ((↑((Finset.range (n + 1)).filter (fun m => Nat.Prime m ∧ Nat.Prime (n - m) ∧ m % d = a ∧ (n - m) % d = b)).card : ℝ) - (↑X : ℝ) / ((↑(Nat.totient d) : ℝ) ^ 2 * ((1 : ℝ) + Real.log (↑X : ℝ)) ^ 2)) ^ 2) ≤ C * (↑H : ℝ) * (↑X : ℝ) ^ 2 / ((↑(Nat.totient d) : ℝ) ^ 4 * ((1 : ℝ) + Real.log (↑X : ℝ)) ^ (A + 4)))
    (h₂ : ∀ (s z : Finset ℕ) (f : ℕ → ℝ) (μ : ℝ), (0 : ℝ) < μ → (∀ i ∈ z, i ∈ s ∧ f i = 0) → (∀ i ∈ s, (0 : ℝ) ≤ f i) → (↑z.card : ℝ) * μ ^ 2 ≤ ∑ i ∈ s, (f i - μ) ^ 2)
    :
    (∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → ∀ (x12 x13 x14 : ℕ), (1 : ℕ) ≤ x14 → (↑x14 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x1 → x12 < x14 → x13 < x14 → x12.Coprime x14 → x13.Coprime x14 → (↑x8 : ℝ) < (↑x7 : ℝ) ^ (1 / 2 : ℝ) → (↑{x22 ∈ Finset.Icc (x7 - x8) x7 | Even x22 ∧ x22 % x14 = (x12 + x13) % x14 ∧ ¬(0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23) ∧ x23 % x14 = x12 ∧ (x22 - x23) % x14 = x13}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4) := by
  intro x1 x2 hx2 x4
  obtain ⟨C, hC, T, hT⟩ := h₁ x4 x1 x2 hx2
  refine ⟨C, hC, T, fun x7 x8 hx6le _hx8le hx8low x12 x13 x14 h14pos h14k h12lt h13lt h12co h13co hHsqrt => ?_⟩
  have hx7ge1 : 1 ≤ x7 := by
    by_cases h0 : x7 = 0
    · subst h0
      have h2 : ((↑(0 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) : ℝ) = 0 := by norm_num
      rw [h2] at hHsqrt
      exact absurd hHsqrt (by linarith [(show (0 : ℝ) ≤ (↑x8 : ℝ) from Nat.cast_nonneg x8)])
    · omega
  have hx7r : (1 : ℝ) ≤ (↑x7 : ℝ) := by exact_mod_cast hx7ge1
  have hx7p : (0 : ℝ) < (↑x7 : ℝ) := lt_of_lt_of_le zero_lt_one hx7r
  have hLpos : (0 : ℝ) < (1 : ℝ) + Real.log (↑x7 : ℝ) := by
    have h0 := Real.log_nonneg hx7r
    linarith
  have hφp : (0 : ℝ) < (↑(Nat.totient x14) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hB := (hT x7 x8 x14 x12 x13 hx6le hx8low hHsqrt h14pos h14k h12lt h13lt h12co h13co)
  set z : Finset ℕ := (Finset.Icc (x7 - x8) x7).filter (fun x22 => Even x22 ∧ x22 % x14 = (x12 + x13) % x14 ∧
    ¬(0 : ℕ) < ((Finset.range (x22 + 1)).filter
      (fun x23 => Nat.Prime x23 ∧ Nat.Prime (x22 - x23) ∧ x23 % x14 = x12 ∧ (x22 - x23) % x14 = x13)).card) with hzdef
  set s : Finset ℕ := (Finset.Icc (x7 - x8) x7).filter (fun n => Even n ∧ n % x14 = (x12 + x13) % x14) with hsdef
  set f : ℕ → ℝ := fun n => ((Finset.range (n + 1)).filter
    (fun m => Nat.Prime m ∧ Nat.Prime (n - m) ∧ m % x14 = x12 ∧ (n - m) % x14 = x13)).card with hfdef
  set μ : ℝ := (↑x7 : ℝ) / ((↑(Nat.totient x14) : ℝ) ^ 2 * ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ 2) with hμdef
  have hμpos : (0 : ℝ) < μ := div_pos hx7p (mul_pos (pow_pos hφp 2) (pow_pos hLpos 2))
  have hμ2pos : (0 : ℝ) < μ ^ 2 := pow_pos hμpos 2
  have hzsub : ∀ i ∈ z, i ∈ s ∧ f i = 0 := by
    intro i hi
    rw [hzdef] at hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi
    obtain ⟨hin, heven, hres, hcard⟩ := hi
    have hc0 : ((Finset.range (i + 1)).filter
        (fun m => Nat.Prime m ∧ Nat.Prime (i - m) ∧ m % x14 = x12 ∧ (i - m) % x14 = x13)).card = 0 := by omega
    refine ⟨?_, ?_⟩
    · rw [hsdef]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hin, ⟨heven, hres⟩⟩
    · rw [hfdef]
      exact Nat.cast_eq_zero.mpr hc0
  have hA := h₂ s z f μ hμpos hzsub (fun i _ => Nat.cast_nonneg _)
  refine le_of_mul_le_mul_right ?_ hμ2pos
  calc (↑z.card : ℝ) * μ ^ 2 ≤ ∑ i ∈ s, (f i - μ) ^ 2 := hA
    _ ≤ C * (↑x8 : ℝ) * (↑x7 : ℝ) ^ 2 / ((↑(Nat.totient x14) : ℝ) ^ 4 * ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ (x4 + 4)) := hB
    _ = C * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4 * μ ^ 2 := by
        rw [pow_add, hμdef]
        field_simp [hx7p, hφp, hLpos]
