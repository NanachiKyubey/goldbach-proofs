import Mathlib
import Conjectures.JoshiAbc.HeightBridge

-- child 1 zh: 预备不等式：正参数下对数函数自身的单调放大，log n ≤ (1+ε) log n。
-- child 1 en: Preliminary inequality: log n ≤ (1+ε) log n for every natural number n and positive epsilon.
-- child 2 zh: 高质量区核心：当根基乘积严格小于 v 的平方时的 ABC 高度上界。
-- child 2 en: High-quality core: the ABC height bound when the radical product is strictly below v squared.

theorem Conjectures.Cuts.Cut7b73964796799fd931a92768
    (hpre : ∀ (ε : ℝ), (0 : ℝ) < ε → ∀ (n : ℕ),
      Real.log (n : ℝ) ≤ ((1 : ℝ) + ε) * Real.log (n : ℝ))
    (hcore : ∀ (ε : ℝ), (0 : ℝ) < ε → ∃ (C : ℝ), ∀ (u v : ℕ),
      (0 : ℕ) < u → u < v → u.Coprime v → Odd (v - u) → v ≠ (4 : ℕ) * u →
      u.primeFactors.prod id * v.primeFactors.prod id * (v - u).primeFactors.prod id * (v + u).primeFactors.prod id < v ^ (2 : ℕ) →
      Real.log ↑(v ^ (2 : ℕ)) ≤ ((1 : ℝ) + ε) * Real.log ↑(u.primeFactors.prod id * v.primeFactors.prod id * (v - u).primeFactors.prod id * (v + u).primeFactors.prod id) + C) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Odd (x5 - x4) → x5 ≠ (4 : ℕ) * x4 → Real.log ↑(x5 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x1) * Real.log ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * (x5 - x4).primeFactors.prod id * (x5 + x4).primeFactors.prod id) + x3) := by
  intro x1 hx1
  rcases hcore x1 hx1 with ⟨C, hC⟩
  refine ⟨max C 0, ?_⟩
  intro x4 x5 hx4 hlt hcop hodd hne
  let R : ℕ := x4.primeFactors.prod id * x5.primeFactors.prod id * (x5 - x4).primeFactors.prod id * (x5 + x4).primeFactors.prod id
  by_cases hle : x5 ^ (2 : ℕ) ≤ R
  · have hx5 : 0 < x5 := lt_trans hx4 hlt
    have hsq : (0 : ℝ) < (↑(x5 ^ (2 : ℕ)) : ℝ) := by exact_mod_cast (pow_pos hx5 2)
    have hleR : (↑(x5 ^ (2 : ℕ)) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hle
    have hlog : Real.log ↑(x5 ^ (2 : ℕ)) ≤ Real.log (R : ℝ) := by
      exact Real.log_le_log hsq hleR
    have hchain : Real.log ↑(x5 ^ (2 : ℕ)) ≤ (1 + x1) * Real.log (R : ℝ) := by
      exact le_trans hlog (hpre x1 hx1 R)
    have hmax : (0 : ℝ) ≤ max C 0 := le_max_right C 0
    dsimp [R] at hchain ⊢
    linarith
  · have hltR : R < x5 ^ (2 : ℕ) := Nat.lt_of_not_le hle
    have hhigh := hC x4 x5 hx4 hlt hcop hodd hne hltR
    have hmax : C ≤ max C 0 := le_max_left C 0
    change Real.log ↑(x5 ^ (2 : ℕ)) ≤ (1 + x1) * Real.log (R : ℝ) + max C 0
    linarith
