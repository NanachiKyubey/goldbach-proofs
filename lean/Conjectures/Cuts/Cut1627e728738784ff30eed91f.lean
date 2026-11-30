import Mathlib

-- Parent: L-goldbach-cut-ffa0c4922ce86b4bfc8a72b3 (vaughan-bilinear: twisted singular-series-subtracted prime correlation sum).
-- Obstacle: the cutoff X ranges over all 0 <= X <= N (with p^4 <= N <= 4 p^4).
-- On the subcritical cutoff range X <= p^3, raw triangle inequality + Chebyshev theta(X) <= (log 4) X +
-- the elementary Euler-product average sum_{k <= M} prod_{q|k, q>=3} (1 + 1/(q-2)) <= 2 M gives
-- <= (log 4 + 8) * N^(5/4) * log N << N^(5/4 + eps) with ZERO oscillation cancellation needed.
-- Genuine cosine and singular-series cancellation occurs strictly on the supercritical range p^3 < X <= N.

-- child 1 zh: 亚临界截断 X ≤ p^3 上，无需任何余弦相消，扭曲奇异级数差和无条件满足上界 (log 4 + 8) * N^(5/4) * log N（纯初等切比雪夫与欧拉乘积均值界）。
-- child 1 en: On the subcritical cutoff range X <= p^3, the twisted singular-series-subtracted prime correlation sum unconditionally satisfies the upper bound (log 4 + 8) * N^(5/4) * log N by elementary Chebyshev and Euler-product averaging alone.
-- child 2 zh: 超临界抵消区 p^3 < X ≤ N 上，扭曲奇异级数差和满足原界 N^(5/4 + ε)（零常数收紧）。
-- child 2 en: On the supercritical cancellation range p^3 < X <= N, the twisted singular-series-subtracted prime correlation sum satisfies the original bound N^(5/4 + eps) with zero constant tightening.

open Filter Finset
open scoped Topology

theorem Conjectures.Cuts.Cut1627e728738784ff30eed91f
    (hSub :
      let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
      let S : ℝ → ℕ → ℕ → ℝ := fun c p k =>
        (2 : ℝ) * c * ((p : ℝ) - 1) / ((p : ℝ) - 2) *
          if Even k then ∏ q ∈ (k.primeFactors.erase 2).erase p, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) else 0
      ∀ (c : ℝ), 0 ≤ c → c ≤ 1 → ∀ (N p X r : ℕ),
        Nat.Prime p → p ≠ 2 → (p ^ 2) ^ 2 ≤ N → X ≤ p ^ 3 →
        ∑ k ∈ Finset.Icc p ((X - 1) / p),
          (∑ j ∈ Finset.range (X - p * k), w j * w (j + p * k) - ((X - p * k : ℕ) : ℝ) * S c p k) *
            Real.cos ((2 : ℝ) * Real.pi * ((r : ℝ) * (k : ℝ) / (p : ℝ))) ≤
        (Real.log 4 + 8) * (N : ℝ) ^ (5 / 4 : ℝ) * Real.log (N : ℝ))
    (hSup :
      let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
      let S : ℝ → ℕ → ℕ → ℝ := fun c p k =>
        (2 : ℝ) * c * ((p : ℝ) - 1) / ((p : ℝ) - 2) *
          if Even k then ∏ q ∈ (k.primeFactors.erase 2).erase p, ((1 : ℝ) + (1 : ℝ) / ((q : ℝ) - 2)) else 0
      ∃ (c : ℝ), 0 ≤ c ∧ c ≤ 1 ∧ ∀ (ε : ℝ), 0 < ε → ∃ (N₀ : ℕ), ∀ (N p : ℕ),
        N₀ ≤ N → 2 ≤ N → Nat.Prime p → p ≠ 2 → (p ^ 2) ^ 2 ≤ N → N ≤ 4 * (p ^ 2) ^ 2 →
        ∀ X, p ^ 3 < X → X ≤ N → ∀ (r : ℕ), 0 < r → r < p →
          ∑ k ∈ Finset.Icc p ((X - 1) / p),
            (∑ j ∈ Finset.range (X - p * k), w j * w (j + p * k) - ((X - p * k : ℕ) : ℝ) * S c p k) *
              Real.cos ((2 : ℝ) * Real.pi * ((r : ℝ) * (k : ℝ) / (p : ℝ))) ≤
          (N : ℝ) ^ ((5 / 4 : ℝ) + ε)) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℝ → ℕ → ℕ → ℝ := fun (x2 : ℝ) (x3 x4 : ℕ) => (2 : ℝ) * x2 * (↑x3 - (1 : ℝ)) / (↑x3 - (2 : ℝ)) * if Even x4 then ∏ x5 ∈ (x4.primeFactors.erase (2 : ℕ)).erase x3, ((1 : ℝ) + (1 : ℝ) / (↑x5 - (2 : ℝ))) else (0 : ℝ); ∃ (x3 : ℝ), (0 : ℝ) ≤ x3 ∧ x3 ≤ (1 : ℝ) ∧ ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → (2 : ℕ) ≤ x7 → Nat.Prime x8 → x8 ≠ (2 : ℕ) → (x8 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x7 → x7 ≤ (4 : ℕ) * (x8 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ x15 ≤ x7, ∀ (x17 : ℕ), (0 : ℕ) < x17 → x17 < x8 → ∑ x20 ∈ Finset.Icc x8 ((x15 - (1 : ℕ)) / x8), (∑ x21 ∈ Finset.range (x15 - x8 * x20), x1 x21 * x1 (x21 + x8 * x20) - ↑(x15 - x8 * x20) * x2 x3 x8 x20) * Real.cos ((2 : ℝ) * Real.pi * (↑x17 * ↑x20 / ↑x8)) ≤ ↑x7 ^ ((5 / 4 : ℝ) + x4)) := by
  dsimp only at hSub hSup ⊢
  obtain ⟨c, hc0, hc1, hSup_c⟩ := hSup
  refine ⟨c, hc0, hc1, ?_⟩
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hSup_c ε hε
  have hCpos : (0 : ℝ) < Real.log 4 + 8 := by
    have : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  have hl := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) hε).bound
    (show (0 : ℝ) < 1 / (Real.log 4 + 8) by positivity)
  rw [Filter.eventually_atTop] at hl
  obtain ⟨R, hR⟩ := hl
  refine ⟨max N₁ (max 2 ⌈R⌉₊), ?_⟩
  intro N p hN hN2 hp hp2 hp_lo hp_hi X hXN r hr0 hrp
  by_cases hX : X ≤ p ^ 3
  · have hsub := hSub c hc0 hc1 N p X r hp hp2 hp_lo hX
    have hNR : R ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil R) (by exact_mod_cast le_trans (le_max_right 2 _) (le_trans (le_max_right N₁ _) hN))
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlogN : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hbd := hR (N : ℝ) hNR
    rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hlogN, abs_of_nonneg (Real.rpow_nonneg hNpos.le ε)] at hbd
    have hlog_le : (Real.log 4 + 8) * Real.log (N : ℝ) ≤ (N : ℝ) ^ ε := by
      have hmul := mul_le_mul_of_nonneg_left hbd hCpos.le
      calc (Real.log 4 + 8) * Real.log (N : ℝ)
          ≤ (Real.log 4 + 8) * ((1 / (Real.log 4 + 8)) * (N : ℝ) ^ ε) := hmul
        _ = (N : ℝ) ^ ε := by field_simp [hCpos.ne']
    have hpow : (N : ℝ) ^ (5 / 4 : ℝ) * (N : ℝ) ^ ε = (N : ℝ) ^ ((5 / 4 : ℝ) + ε) := by
      rw [Real.rpow_add hNpos]
    have hfinal : (Real.log 4 + 8) * (N : ℝ) ^ (5 / 4 : ℝ) * Real.log (N : ℝ) ≤
        (N : ℝ) ^ ((5 / 4 : ℝ) + ε) := by
      calc (Real.log 4 + 8) * (N : ℝ) ^ (5 / 4 : ℝ) * Real.log (N : ℝ)
          = (N : ℝ) ^ (5 / 4 : ℝ) * ((Real.log 4 + 8) * Real.log (N : ℝ)) := by ring
        _ ≤ (N : ℝ) ^ (5 / 4 : ℝ) * (N : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hNpos.le _)
        _ = (N : ℝ) ^ ((5 / 4 : ℝ) + ε) := hpow
    linarith
  · exact hN₁ N p (le_trans (le_max_left _ _) hN) hN2 hp hp2 hp_lo hp_hi X (Nat.lt_of_not_ge hX) hXN r hr0 hrp
