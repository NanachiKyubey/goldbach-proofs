import Mathlib

-- child 1 zh: 偶差高质量区域前沿：当 0 < u < v、u 与 v 互素、v - u 为偶数且合并根基 rad(u * v * ((v - u) / 2) * ((v + u) / 2)) < v^2 时，对任意正 ε 存在常数 C 使 log(v^2) ≤ (1 + ε) * log(rad(u * v * ((v - u) / 2) * ((v + u) / 2))) + C。
-- child 1 en: High-quality zone frontier for even difference: when 0 < u < v, u and v are coprime, v - u is even, and the combined radical of u * v * ((v - u) / 2) * ((v + u) / 2) is strictly smaller than v squared, for every positive epsilon there exists a constant C satisfying the combined-radical ABC height bound.
-- child 2 zh: 偶差情形下的根基乘法分解恒等式：当 0 < u < v、u 与 v 互素且 v - u 为偶数时，乘积 u * v * ((v - u) / 2) * ((v + u) / 2) 的根基等于四个因子各自根基的乘积。
-- child 2 en: Factored radical identity for even difference: when 0 < u < v, u and v are coprime, and v - u is even, the radical of u * v * ((v - u) / 2) * ((v + u) / 2) equals the product of the four individual radicals.

theorem Conjectures.Cuts.Cut11af09e1f0a9888883eaaa64
    (hHighQuality :
      ∀ (x1 : ℝ), (0 : ℝ) < x1 →
        ∃ (x3 : ℝ),
          ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Even (x5 - x4) →
            (x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id < x5 ^ (2 : ℕ) →
            Real.log ↑(x5 ^ (2 : ℕ)) ≤
              ((1 : ℝ) + x1) *
                Real.log ↑((x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id) + x3)
    (hRadMul :
      ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Even (x5 - x4) →
        (x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id =
          x4.primeFactors.prod id * x5.primeFactors.prod id *
          ((x5 - x4) / (2 : ℕ)).primeFactors.prod id * ((x5 + x4) / (2 : ℕ)).primeFactors.prod id) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Even (x5 - x4) → Real.log ↑(x5 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x1) * Real.log ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * ((x5 - x4) / (2 : ℕ)).primeFactors.prod id * ((x5 + x4) / (2 : ℕ)).primeFactors.prod id) + x3) := by
  intro x1 hx1
  obtain ⟨C, hC⟩ := hHighQuality x1 hx1
  refine ⟨max C 0, ?_⟩
  intro x4 x5 hx4 hx45 hcop heven
  set R : ℕ :=
    x4.primeFactors.prod id * x5.primeFactors.prod id *
      ((x5 - x4) / (2 : ℕ)).primeFactors.prod id * ((x5 + x4) / (2 : ℕ)).primeFactors.prod id
  have hrad :
      (x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id = R :=
    hRadMul x4 x5 hx4 hx45 hcop heven
  by_cases hlt : R < x5 ^ (2 : ℕ)
  · have hlt' :
        (x4 * x5 * ((x5 - x4) / (2 : ℕ)) * ((x5 + x4) / (2 : ℕ))).primeFactors.prod id < x5 ^ (2 : ℕ) := by
      rw [hrad]
      exact hlt
    have hmain := hC x4 x5 hx4 hx45 hcop heven hlt'
    rw [hrad] at hmain
    linarith [le_max_left C 0]
  · have hle : x5 ^ (2 : ℕ) ≤ R := Nat.le_of_not_lt hlt
    have hvpos : 0 < x5 ^ (2 : ℕ) := by
      have hv : 0 < x5 := lt_trans hx4 hx45
      positivity
    have hvRpos : (0 : ℝ) < ↑(x5 ^ (2 : ℕ)) := by exact_mod_cast hvpos
    have hleR : (↑(x5 ^ (2 : ℕ)) : ℝ) ≤ (↑R : ℝ) := by exact_mod_cast hle
    have hRone : (1 : ℝ) ≤ (↑R : ℝ) := by
      have h1 : 1 ≤ R := le_trans hvpos hle
      exact_mod_cast h1
    have hlog_le : Real.log ↑(x5 ^ (2 : ℕ)) ≤ Real.log (↑R : ℝ) :=
      Real.log_le_log hvRpos hleR
    have hlog_nonneg : 0 ≤ Real.log (↑R : ℝ) := Real.log_nonneg hRone
    have hC0 : (0 : ℝ) ≤ max C 0 := le_max_right C 0
    nlinarith
