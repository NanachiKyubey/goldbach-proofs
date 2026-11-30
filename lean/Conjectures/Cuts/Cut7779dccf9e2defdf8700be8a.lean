import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- child 1 zh: 重复素因子重数超额部分（负 Pell 方程机制）：对充分大的偶数 x，下带中 (v_p(n²+1) - 1) log p 之和不超过 (1/100) x log x。
-- child 1 en: Repeated prime-factor multiplicity excess (negative Pell mechanism): for all sufficiently large even x, the sum of (v_p(n^2+1) - 1) log p over the lower middle band is at most (1/100) x log x.
-- child 2 zh: 单重素因子计数主项（解析筛法/Kloosterman 核心）：对充分大的偶数 x，下带中每个素因子计一次 log p 的总和不超过 (45/100) x log x。
-- child 2 en: Simple prime-factor incidence core (analytic Kloosterman/sieve mechanism): for all sufficiently large even x, the sum of log p once per prime factor in the lower middle band is at most (45/100) x log x.

theorem Conjectures.Cuts.Cut7779dccf9e2defdf8700be8a
    (h₁ : ∃ (X : ℕ), ∀ x ≥ X, Even x →
      ∑ n ∈ Finset.Ioc x ((2 : ℕ) * x),
        {p ∈ (n ^ (2 : ℕ) + (1 : ℕ)).primeFactors | x < p ∧ p ^ (100000 : ℕ) ≤ n ^ (132301 : ℕ) ∧ p ^ (20 : ℕ) ≤ n ^ (23 : ℕ)}.sum
          (fun p => (↑((n ^ (2 : ℕ) + (1 : ℕ)).factorization p - (1 : ℕ)) : ℝ) * Real.log (↑p : ℝ)) ≤
        (1 / 100 : ℝ) * (↑x : ℝ) * Real.log (↑x : ℝ))
    (h₂ : ∃ (X : ℕ), ∀ x ≥ X, Even x →
      ∑ n ∈ Finset.Ioc x ((2 : ℕ) * x),
        {p ∈ (n ^ (2 : ℕ) + (1 : ℕ)).primeFactors | x < p ∧ p ^ (100000 : ℕ) ≤ n ^ (132301 : ℕ) ∧ p ^ (20 : ℕ) ≤ n ^ (23 : ℕ)}.sum
          (fun p => Real.log (↑p : ℝ)) ≤
        (45 / 100 : ℝ) * (↑x : ℝ) * Real.log (↑x : ℝ)) :
    (have x1 : ℕ → ℕ → ℝ := fun (x1 x2 : ℕ) => ↑((x1 ^ (2 : ℕ) + (1 : ℕ)).factorization x2) * Real.log ↑x2; have x2 : ℕ → Bool → ℝ := fun (x2 : ℕ) (x3 : Bool) => ∑ x4 ∈ Finset.Ioc x2 ((2 : ℕ) * x2), {x5 ∈ (x4 ^ (2 : ℕ) + (1 : ℕ)).primeFactors | x2 < x5 ∧ x5 ^ (100000 : ℕ) ≤ x4 ^ (132301 : ℕ) ∧ if x3 = Bool.true then x5 ^ (20 : ℕ) ≤ x4 ^ (23 : ℕ) else x4 ^ (23 : ℕ) < x5 ^ (20 : ℕ)}.sum (x1 x4); ∃ (x3 : ℕ), ∀ x4 ≥ x3, Even x4 → x2 x4 Bool.true ≤ (46 / 100 : ℝ) * ↑x4 * Real.log ↑x4) := by
  intro x1 x2
  obtain ⟨X₁, hX₁⟩ := h₁
  obtain ⟨X₂, hX₂⟩ := h₂
  refine ⟨max X₁ X₂, fun x hx hev => ?_⟩
  have h1 := hX₁ x (le_trans (le_max_left X₁ X₂) hx) hev
  have h2 := hX₂ x (le_trans (le_max_right X₁ X₂) hx) hev
  have hsplit : x2 x Bool.true =
      (∑ n ∈ Finset.Ioc x ((2 : ℕ) * x),
        {p ∈ (n ^ (2 : ℕ) + (1 : ℕ)).primeFactors | x < p ∧ p ^ (100000 : ℕ) ≤ n ^ (132301 : ℕ) ∧ p ^ (20 : ℕ) ≤ n ^ (23 : ℕ)}.sum
          (fun p => (↑((n ^ (2 : ℕ) + (1 : ℕ)).factorization p - (1 : ℕ)) : ℝ) * Real.log (↑p : ℝ))) +
      (∑ n ∈ Finset.Ioc x ((2 : ℕ) * x),
        {p ∈ (n ^ (2 : ℕ) + (1 : ℕ)).primeFactors | x < p ∧ p ^ (100000 : ℕ) ≤ n ^ (132301 : ℕ) ∧ p ^ (20 : ℕ) ≤ n ^ (23 : ℕ)}.sum
          (fun p => Real.log (↑p : ℝ))) := by
    dsimp only [x2, x1]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    have hfilt :
        {x5 ∈ (n ^ (2 : ℕ) + (1 : ℕ)).primeFactors | x < x5 ∧ x5 ^ (100000 : ℕ) ≤ n ^ (132301 : ℕ) ∧ if Bool.true = Bool.true then x5 ^ (20 : ℕ) ≤ n ^ (23 : ℕ) else n ^ (23 : ℕ) < x5 ^ (20 : ℕ)} =
        {p ∈ (n ^ (2 : ℕ) + (1 : ℕ)).primeFactors | x < p ∧ p ^ (100000 : ℕ) ≤ n ^ (132301 : ℕ) ∧ p ^ (20 : ℕ) ≤ n ^ (23 : ℕ)} := by
      simp
    rw [hfilt, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hp_mem : p ∈ (n ^ (2 : ℕ) + (1 : ℕ)).primeFactors := (Finset.mem_filter.mp hp).1
    have hpos : 1 ≤ (n ^ (2 : ℕ) + (1 : ℕ)).factorization p := by
      have hne : (n ^ (2 : ℕ) + (1 : ℕ)).factorization p ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hp_mem
      omega
    have hcast : (↑((n ^ (2 : ℕ) + (1 : ℕ)).factorization p) : ℝ) =
        (↑((n ^ (2 : ℕ) + (1 : ℕ)).factorization p - (1 : ℕ)) : ℝ) + (1 : ℝ) := by
      have hnat : (n ^ (2 : ℕ) + (1 : ℕ)).factorization p =
          ((n ^ (2 : ℕ) + (1 : ℕ)).factorization p - 1) + 1 := by omega
      conv_lhs => rw [hnat]
      push_cast
      rfl
    rw [hcast]
    ring
  rw [hsplit]
  linarith
