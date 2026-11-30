import Mathlib

-- child 1 en: Multiplicative weak abc bound on high-quality coprime triples whose sum is at most the square of the radical.
-- child 1 zh: 和不超过根积平方的高质量互素三元组上的乘性弱 abc 上界。
-- child 2 en: Multiplicative weak abc bound on extreme-quality coprime triples whose sum exceeds the square of the radical.
-- child 2 zh: 和严格大于根积平方的极端高质量互素三元组上的乘性弱 abc 上界。
theorem Conjectures.Cuts.Cut9f3a6c4489a8f689ef53c40e
    (h₁ : ∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ),
      ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 →
        (x4 * x5 * (x4 + x5)).primeFactors.prod id < x4 + x5 →
        x4 + x5 ≤ ((x4 * x5 * (x4 + x5)).primeFactors.prod id) ^ (2 : ℕ) →
        ↑x4 + ↑x5 ≤ x2 * ↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) ^ x1)
    (h₂ : ∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ),
      ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 →
        (x4 * x5 * (x4 + x5)).primeFactors.prod id < x4 + x5 →
        ((x4 * x5 * (x4 + x5)).primeFactors.prod id) ^ (2 : ℕ) < x4 + x5 →
        ↑x4 + ↑x5 ≤ x2 * ↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) ^ x1) :
    (∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 → (x4 * x5 * (x4 + x5)).primeFactors.prod id < x4 + x5 → ↑x4 + ↑x5 ≤ x2 * ↑((x4 * x5 * (x4 + x5)).primeFactors.prod id) ^ x1) := by
  rcases h₁ with ⟨B₁, K₁, hB₁, hK₁, N₁, hh₁⟩
  rcases h₂ with ⟨B₂, K₂, hB₂, hK₂, N₂, hh₂⟩
  refine ⟨max B₁ B₂, max K₁ K₂, lt_of_lt_of_le hB₁ (le_max_left _ _),
    lt_of_lt_of_le hK₁ (le_max_left _ _), max N₁ N₂, ?_⟩
  intro a b ha hab hcop hN hrad_lt
  set R : ℕ := (a * b * (a + b)).primeFactors.prod id
  have hR_ne : R ≠ 0 := by
    dsimp [R]
    exact Finset.prod_ne_zero_iff.mpr (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hR_ne
  rcases le_or_gt (a + b) (R ^ 2) with hle | hgt
  · have hb := hh₁ a b ha hab hcop ((le_max_left N₁ N₂).trans hN) hrad_lt hle
    have hrpow : (R : ℝ) ^ B₁ ≤ (R : ℝ) ^ max B₁ B₂ :=
      Real.rpow_le_rpow_of_exponent_le hR1 (le_max_left B₁ B₂)
    exact hb.trans (mul_le_mul (le_max_left K₁ K₂) hrpow (by positivity) (by positivity))
  · have hb := hh₂ a b ha hab hcop ((le_max_right N₁ N₂).trans hN) hrad_lt hgt
    have hrpow : (R : ℝ) ^ B₂ ≤ (R : ℝ) ^ max B₁ B₂ :=
      Real.rpow_le_rpow_of_exponent_le hR1 (le_max_right B₁ B₂)
    exact hb.trans (mul_le_mul (le_max_right K₁ K₂) hrpow (by positivity) (by positivity))
