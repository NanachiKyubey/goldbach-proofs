import Mathlib

-- child 1 zh: 低质量区域情形：当 v 的平方不超过四个因子根基乘积时，对数高度不等式在常数项为零时直接成立。
-- child 1 en: Low-quality zone: when v squared is at most the product of the four factor radicals, the logarithmic height inequality holds directly with additive constant zero.
-- child 2 zh: 偶差情形下的根基乘法分解恒等式：当 0 < u < v、u 与 v 互素且 v - u 为偶数时，乘积 u * v * ((v - u) / 2) * ((v + u) / 2) 的根基等于四个因子各自根基的乘积。
-- child 2 en: Factored radical identity for even difference: when 0 < u < v, u and v are coprime, and v - u is even, the radical of u * v * ((v - u) / 2) * ((v + u) / 2) equals the product of the four individual radicals.
-- child 3 zh: 高质量区域前沿：当 0 < u < v、u 与 v 互素、v - u 为偶数且合并根基小于 v 的平方时，存在仅依赖正参数 ε 的常数 C 满足合并根基形式的 ABC 高度上界。
-- child 3 en: High-quality zone frontier: when 0 < u < v, u and v are coprime, v - u is even, and the combined radical is strictly smaller than v squared, there exists a constant C depending only on positive epsilon satisfying the combined-radical ABC height bound.

theorem Conjectures.Cuts.Cut604fccc269535cb726ca40f0
    (h1 : ∀ (ε : ℝ), (0 : ℝ) < ε → ∀ (u v : ℕ), (0 : ℕ) < u → u < v → v ^ (2 : ℕ) ≤ u.primeFactors.prod id * v.primeFactors.prod id * ((v - u) / (2 : ℕ)).primeFactors.prod id * ((v + u) / (2 : ℕ)).primeFactors.prod id → Real.log ↑(v ^ (2 : ℕ)) ≤ ((1 : ℝ) + ε) * Real.log ↑(u.primeFactors.prod id * v.primeFactors.prod id * ((v - u) / (2 : ℕ)).primeFactors.prod id * ((v + u) / (2 : ℕ)).primeFactors.prod id))
    (h2 : ∀ (u v : ℕ), (0 : ℕ) < u → u < v → u.Coprime v → Even (v - u) → (u * v * ((v - u) / (2 : ℕ)) * ((v + u) / (2 : ℕ))).primeFactors.prod id = u.primeFactors.prod id * v.primeFactors.prod id * ((v - u) / (2 : ℕ)).primeFactors.prod id * ((v + u) / (2 : ℕ)).primeFactors.prod id)
    (h3 : ∀ (ε : ℝ), (0 : ℝ) < ε → ∃ (C : ℝ), ∀ (u v : ℕ), (0 : ℕ) < u → u < v → u.Coprime v → Even (v - u) → (u * v * ((v - u) / (2 : ℕ)) * ((v + u) / (2 : ℕ))).primeFactors.prod id < v ^ (2 : ℕ) → Real.log ↑(v ^ (2 : ℕ)) ≤ ((1 : ℝ) + ε) * Real.log ↑((u * v * ((v - u) / (2 : ℕ)) * ((v + u) / (2 : ℕ))).primeFactors.prod id) + C) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Even (x5 - x4) → Real.log ↑(x5 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x1) * Real.log ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * ((x5 - x4) / (2 : ℕ)).primeFactors.prod id * ((x5 + x4) / (2 : ℕ)).primeFactors.prod id) + x3) := by
  intro x1 hx1
  rcases h3 x1 hx1 with ⟨C, hC⟩
  refine ⟨max C 0, ?_⟩
  intro x4 x5 hx4 hlt hcop heven
  by_cases hle : x5 ^ (2 : ℕ) ≤ x4.primeFactors.prod id * x5.primeFactors.prod id * ((x5 - x4) / (2 : ℕ)).primeFactors.prod id * ((x5 + x4) / (2 : ℕ)).primeFactors.prod id
  · have hlow := h1 x1 hx1 x4 x5 hx4 hlt hle
    have h0 : (0 : ℝ) ≤ max C 0 := le_max_right C 0
    linarith
  · have hrad := h2 x4 x5 hx4 hlt hcop heven
    have hlt_rad : (x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id < x5 ^ (2 : ℕ) := by
      rw [hrad]
      exact Nat.lt_of_not_le hle
    have hhigh := hC x4 x5 hx4 hlt hcop heven hlt_rad
    rw [hrad] at hhigh
    have hCmax : C ≤ max C 0 := le_max_left C 0
    linarith
