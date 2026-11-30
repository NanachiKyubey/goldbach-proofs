import Mathlib

-- child 1 zh: 预备不等式：存在正数 C，使每个 r ≥ 1 的平方不超过 C 乘 r 的实数三次幂。
-- child 1 en: Preparatory inequality: a positive constant C with r squared at most C times the real cube of r for every r ≥ 1.
-- child 2 zh: 核心估计：极端高质量互素三元组满足以固定自然数指数二表示的上界。
-- child 2 en: Core estimate: extreme-quality coprime triples satisfy an upper bound with fixed natural exponent two.

theorem Conjectures.Cuts.Cutb14ed9cc2f2393226b61f5e8
    (h₁ : ∃ (C : ℝ), (0 : ℝ) < C ∧ ∀ (r : ℝ), (1 : ℝ) ≤ r → r ^ (2 : ℕ) ≤ C * r ^ (3 : ℝ))
    (h₂ : ∃ (K : ℝ), (0 : ℝ) < K ∧ ∃ (N : ℕ), ∀ (a b : ℕ),
        (0 : ℕ) < a → a < b → a.Coprime b → N ≤ a + b →
        (a * b * (a + b)).primeFactors.prod id < a + b →
        (a * b * (a + b)).primeFactors.prod id ^ (2 : ℕ) < a + b →
        (a : ℝ) + (b : ℝ) ≤ K * (((a * b * (a + b)).primeFactors.prod id : ℕ) : ℝ) ^ (2 : ℕ)) :
    (∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 → (x4 * x5 * (x4 + x5)).primeFactors.prod id < x4 + x5 → (x4 * x5 * (x4 + x5)).primeFactors.prod id ^ (2 : ℕ) < x4 + x5 → ↑x4 + ↑x5 ≤ x2 * ↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) ^ x1) := by
  rcases h₁ with ⟨C, hCpos, hC⟩
  rcases h₂ with ⟨K, hKpos, N, hmain⟩
  refine ⟨3, K * C, by norm_num, mul_pos hKpos hCpos, N, ?_⟩
  intro a b ha hab hcop hN hrad hrad2
  let R : ℕ := (a * b * (a + b)).primeFactors.prod id
  have hRpos_nat : 0 < R := by
    dsimp [R]
    apply Finset.prod_pos
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).pos
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hRpos_nat)
  have hboost : (R : ℝ) ^ (2 : ℕ) ≤ C * (R : ℝ) ^ (3 : ℝ) := hC (R : ℝ) hR1
  have hb : (a : ℝ) + (b : ℝ) ≤ K * (R : ℝ) ^ (2 : ℕ) := by
    simpa [R] using hmain a b ha hab hcop hN hrad hrad2
  change (a : ℝ) + (b : ℝ) ≤ (K * C) * (R : ℝ) ^ (3 : ℝ)
  calc
    (a : ℝ) + (b : ℝ) ≤ K * (R : ℝ) ^ (2 : ℕ) := hb
    _ ≤ K * (C * (R : ℝ) ^ (3 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hboost (le_of_lt hKpos)
    _ = (K * C) * (R : ℝ) ^ (3 : ℝ) := by ring
