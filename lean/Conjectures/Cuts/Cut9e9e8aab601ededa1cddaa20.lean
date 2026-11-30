import Mathlib

open Finset Filter
open scoped Topology

-- child 1 zh: 对所有允许的 N、p 和截断 X，纯素数对数权重的相关差满足原问题的正指数界。
-- child 1 en: Uniform positive-exponent bound for the prime-log-weight correlation difference at every permitted N, p, and cutoff X.
-- child 2 zh: 对所有允许的 N、p、X，von Mangoldt 相关差比纯素数对数权重的相关差至多大 8N(log N)²。
-- child 2 en: Uniformly at each permitted N, p, X, the Mangoldt correlation difference exceeds the prime-log correlation difference by at most 8N(log N)².
theorem Conjectures.Cuts.Cut9e9e8aab601ededa1cddaa20
    (h₁ :
      let P : ℕ → ℝ := fun n => if n.Prime then Real.log n else 0
      let C : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun w X q =>
        ∑ k ∈ Icc 1 ((X-1)/q), ∑ j ∈ range (X-q*k), w j * w (j+q*k)
      ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N p : ℕ,
        N₀ ≤ N → 2 ≤ N → Nat.Prime p → (p^2)^2 ≤ N → N ≤ 4*(p^2)^2 →
        ∀ X ≤ N, C P X (p^2) - C P X p / p ≤ (N:ℝ)^(1+η))
    (h₂ :
      let P : ℕ → ℝ := fun n => if n.Prime then Real.log n else 0
      let C : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun w X q =>
        ∑ k ∈ Icc 1 ((X-1)/q), ∑ j ∈ range (X-q*k), w j * w (j+q*k)
      ∀ N p : ℕ, 2 ≤ N → Nat.Prime p → (p^2)^2 ≤ N → N ≤ 4*(p^2)^2 →
        ∀ X ≤ N,
          C ArithmeticFunction.vonMangoldt X (p^2) - C ArithmeticFunction.vonMangoldt X p / p
            ≤ C P X (p^2) - C P X p / p + 8 * N * (Real.log N)^2) :
  (have x1 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x1 : ℕ → ℝ) (x2 x3 : ℕ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) ((x2 - (1 : ℕ)) / x3), ∑ x5 ∈ Finset.range (x2 - x3 * x4), x1 x5 * x1 (x5 + x3 * x4); ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℕ), ∀ (x5 x6 : ℕ), x4 ≤ x5 → (2 : ℕ) ≤ x5 → Nat.Prime x6 → (x6 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x5 → x5 ≤ (4 : ℕ) * (x6 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ x12 ≤ x5, x1 (fun (x14 : ℕ) => ArithmeticFunction.vonMangoldt x14) x12 (x6 ^ (2 : ℕ)) - x1 (fun (x14 : ℕ) => ArithmeticFunction.vonMangoldt x14) x12 x6 / ↑x6 ≤ ↑x5 ^ ((1 : ℝ) + x2)) := by
  intro C ε hε
  dsimp only at h₁ h₂
  obtain ⟨M, hM⟩ := h₁ (ε/2) (by positivity)
  have hl := (isLittleO_log_rpow_rpow_atTop (2:ℝ) hε).bound
    (show (0:ℝ) < 1/16 by norm_num)
  have hlnat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hl
  have ht : Tendsto (fun N : ℕ => (N:ℝ)^(ε/2:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < ε/2 by positivity)).comp tendsto_natCast_atTop_atTop
  have hall : ∀ᶠ N : ℕ in atTop,
      N ≥ M ∧ (2:ℝ) ≤ (N:ℝ)^(ε/2:ℝ) ∧
      ‖Real.log (N:ℝ)^(2:ℝ)‖ ≤ (1/16:ℝ)*‖(N:ℝ)^ε‖ := by
    filter_upwards [eventually_ge_atTop M, ht.eventually_ge_atTop 2, hlnat] with N h1 h2 h3
    exact ⟨h1,h2,h3⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hall
  refine ⟨N₀, ?_⟩
  intro N p hbound hN hp hlow hhigh X hX
  obtain ⟨hM', ht', hl'⟩ := hN₀ N hbound
  have hnpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hprime_bound := hM N p hM' hN hp hlow hhigh X hX
  have hred := h₂ N p hN hp hlow hhigh X hX
  have hlog' : (Real.log (N:ℝ))^2 ≤ (1/16:ℝ)*(N:ℝ)^ε := by
    simpa only [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (N:ℝ))),
      abs_of_nonneg (Real.rpow_nonneg hnpos.le _)] using hl'
  have hpow : (N:ℝ)^ε = (N:ℝ)^(ε/2:ℝ) * (N:ℝ)^(ε/2:ℝ) := by
    rw [← Real.rpow_add hnpos]
    congr 1
    ring
  have hprime_scale : (N:ℝ)^(1+ε/2) ≤ (1/2:ℝ) * (N:ℝ)^(1+ε) := by
    rw [Real.rpow_add hnpos, Real.rpow_add hnpos, Real.rpow_one, hpow]
    have ht_nonneg := Real.rpow_nonneg hnpos.le (ε/2)
    have h := mul_le_mul_of_nonneg_left
      (show (N:ℝ)^(ε/2:ℝ) ≤ (1/2:ℝ)*((N:ℝ)^(ε/2:ℝ)*(N:ℝ)^(ε/2:ℝ)) by nlinarith)
      hnpos.le
    nlinarith
  have herr : 8 * N * (Real.log (N:ℝ))^2 ≤ (1/2:ℝ) * (N:ℝ)^(1+ε) := by
    rw [Real.rpow_add hnpos, Real.rpow_one]
    have h := mul_le_mul_of_nonneg_left hlog' (show 0 ≤ 8*(N:ℝ) by positivity)
    nlinarith
  linarith