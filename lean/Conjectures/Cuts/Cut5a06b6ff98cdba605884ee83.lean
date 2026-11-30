import Mathlib
import Conjectures.JoshiAbc.HeightBridge

-- child 1 zh: 平衡区间 v ≤ 2u 中，充分大的 v 满足无常数的乘法 ABC 界。
-- child 1 en: In the balanced range v ≤ 2u, the constant-free multiplicative ABC bound holds for sufficiently large v.
-- child 2 zh: 非平衡区间 2u < v 中，充分大的 v 满足无常数的乘法 ABC 界。
-- child 2 en: In the unbalanced range 2u < v, the constant-free multiplicative ABC bound holds for sufficiently large v.

theorem Conjectures.Cuts.Cut5a06b6ff98cdba605884ee83
    (h₁ : ∀ ε : ℝ, 0 < ε → ∃ V₀ : ℕ, ∀ u v : ℕ,
      0 < u → u < v → V₀ ≤ v → v ≤ 2 * u → u.Coprime v → Odd (v - u) →
      (u * v * (v - u) * (v + u)).primeFactors.prod id < v ^ 2 →
      ((v ^ 2 : ℕ) : ℝ) ≤
        (((u * v * (v - u) * (v + u)).primeFactors.prod id : ℕ) : ℝ) ^ ((1 : ℝ) + ε))
    (h₂ : ∀ ε : ℝ, 0 < ε → ∃ V₀ : ℕ, ∀ u v : ℕ,
      0 < u → 2 * u < v → V₀ ≤ v → u.Coprime v → Odd (v - u) →
      (u * v * (v - u) * (v + u)).primeFactors.prod id < v ^ 2 →
      ((v ^ 2 : ℕ) : ℝ) ≤
        (((u * v * (v - u) * (v + u)).primeFactors.prod id : ℕ) : ℝ) ^ ((1 : ℝ) + ε)) : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Odd (x5 - x4) → (x4 * x5 * (x5 - x4) * (x5 + x4)).primeFactors.prod id < x5 ^ (2 : ℕ) → Real.log ↑(x5 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x1) * Real.log ↑((x4 * x5 * (x5 - x4) * (x5 + x4)).primeFactors.prod id) + x3) := by
  intro ε hε
  obtain ⟨V₁, hV₁⟩ := h₁ ε hε
  obtain ⟨V₂, hV₂⟩ := h₂ ε hε
  let V := max (max V₁ V₂) 1
  refine ⟨Real.log ((V ^ 2 : ℕ) : ℝ), ?_⟩
  have hV₁_le : V₁ ≤ V := le_trans (le_max_left _ _) (le_max_left _ _)
  have hV₂_le : V₂ ≤ V := le_trans (le_max_right _ _) (le_max_left _ _)
  have hV_one : 1 ≤ V := le_max_right _ _
  have hV_sq : 1 ≤ V ^ 2 := Nat.one_le_pow 2 V (by omega)
  have hC_nonneg : 0 ≤ Real.log ((V ^ 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hV_sq)
  intro u v hu huv hcop hodd hqual
  let rad := (u * v * (v - u) * (v + u)).primeFactors.prod id
  change Real.log ((v ^ 2 : ℕ) : ℝ) ≤ (1 + ε) * Real.log (rad : ℝ) +
    Real.log ((V ^ 2 : ℕ) : ℝ)
  have hrad_nat_pos : 0 < rad := Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).pos
  have hrad_pos : (0 : ℝ) < (rad : ℝ) := by exact_mod_cast hrad_nat_pos
  have hv_pos : 0 < v := hu.trans huv
  have hv_sq_pos : (0 : ℝ) < ((v ^ 2 : ℕ) : ℝ) := by positivity
  by_cases hv : V ≤ v
  · have hmul : ((v ^ 2 : ℕ) : ℝ) ≤ (rad : ℝ) ^ ((1 : ℝ) + ε) := by
      by_cases hbal : v ≤ 2 * u
      · exact hV₁ u v hu huv (hV₁_le.trans hv) hbal hcop hodd hqual
      · exact hV₂ u v hu (lt_of_not_ge hbal) (hV₂_le.trans hv) hcop hodd hqual
    have hlog := Real.log_le_log hv_sq_pos hmul
    rw [Real.log_rpow hrad_pos] at hlog
    exact hlog.trans (le_add_of_nonneg_right hC_nonneg)
  · have hv_sq_le : v ^ 2 ≤ V ^ 2 :=
      Nat.pow_le_pow_left (le_of_lt (lt_of_not_ge hv)) 2
    have hlog := Real.log_le_log hv_sq_pos (by exact_mod_cast hv_sq_le :
      ((v ^ 2 : ℕ) : ℝ) ≤ ((V ^ 2 : ℕ) : ℝ))
    have hrad_one : 1 ≤ rad := hrad_nat_pos
    have hlog_rad_nonneg : 0 ≤ Real.log (rad : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hrad_one)
    have hterm : 0 ≤ (1 + ε) * Real.log (rad : ℝ) :=
      mul_nonneg (by linarith) hlog_rad_nonneg
    exact hlog.trans (le_add_of_nonneg_left hterm)
