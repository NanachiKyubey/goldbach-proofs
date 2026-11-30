import Mathlib

-- child 1 zh: 亚临界截断 X ≤ p^3 上，对素数 p 与 p^4 ≤ N，纯素数对数权移位相关和无条件满足 C(w, X, p^2) ≤ (log 4) N log N（仅靠切比雪夫上界，无需抵消）。
-- child 1 en: On the subcritical cutoff range X <= p^3 with prime p and p^4 <= N, the shifted prime-log correlation sum unconditionally satisfies C(w, X, p^2) <= log 4 * N * log N by elementary Chebyshev positivity alone.
-- child 2 zh: 超临界抵消区 p^3 < X ≤ N 上，纯素数对数权的相关差满足 C(w, X, p^2) - C(w, X, p) / p ≤ N^(1 + ε)。
-- child 2 en: On the supercritical cancellation range p^3 < X <= N, the prime-log correlation difference satisfies C(w, X, p^2) - C(w, X, p) / p <= N^(1 + eps).

open Filter Finset
open scoped Topology

theorem Conjectures.Cuts.Cutd573d3132e79b8ba1e1e5698
    (hSub :
      let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
      let C : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun f X q =>
        ∑ k ∈ Finset.Icc 1 ((X - 1) / q), ∑ j ∈ Finset.range (X - q * k), f j * f (j + q * k)
      ∀ (N p X : ℕ), Nat.Prime p → (p ^ 2) ^ 2 ≤ N → X ≤ p ^ 3 →
        C w X (p ^ 2) ≤ Real.log 4 * (N : ℝ) * Real.log (N : ℝ))
    (hSup :
      let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
      let C : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun f X q =>
        ∑ k ∈ Finset.Icc 1 ((X - 1) / q), ∑ j ∈ Finset.range (X - q * k), f j * f (j + q * k)
      ∀ (ε : ℝ), (0 : ℝ) < ε → ∃ (N₀ : ℕ), ∀ (N p : ℕ),
        N₀ ≤ N → 2 ≤ N → Nat.Prime p → (p ^ 2) ^ 2 ≤ N → N ≤ 4 * (p ^ 2) ^ 2 →
        ∀ X, p ^ 3 < X → X ≤ N → C w X (p ^ 2) - C w X p / (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) + ε)) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x2 : ℕ → ℝ) (x3 x4 : ℕ) => ∑ x5 ∈ Finset.Icc (1 : ℕ) ((x3 - (1 : ℕ)) / x4), ∑ x6 ∈ Finset.range (x3 - x4 * x5), x2 x6 * x2 (x6 + x4 * x5); ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → (2 : ℕ) ≤ x6 → Nat.Prime x7 → (x7 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x6 → x6 ≤ (4 : ℕ) * (x7 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ x13 ≤ x6, x2 x1 x13 (x7 ^ (2 : ℕ)) - x2 x1 x13 x7 / ↑x7 ≤ ↑x6 ^ ((1 : ℝ) + x3)) := by
  dsimp only at hSub hSup ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hSup ε hε
  have hl := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) hε).bound (by positivity : (0 : ℝ) < 1 / Real.log 4)
  rw [Filter.eventually_atTop] at hl
  obtain ⟨R, hR⟩ := hl
  refine ⟨max N₁ (max 2 ⌈R⌉₊), ?_⟩
  intro N p hN hN2 hp hp_lo hp_hi X hXN
  by_cases hX : X ≤ p ^ 3
  · have hsub := hSub N p X hp hp_lo hX
    have hw_nonneg : ∀ k : ℕ, (0 : ℝ) ≤ if Nat.Prime k then Real.log (k : ℝ) else 0 := by
      intro k
      split_ifs with hk
      · exact Real.log_nonneg (by exact_mod_cast hk.one_lt.le)
      · exact le_rfl
    have hCp_nonneg : (0 : ℝ) ≤
        (∑ k ∈ Finset.Icc 1 ((X - 1) / p),
          ∑ j ∈ Finset.range (X - p * k),
            (if Nat.Prime j then Real.log (j : ℝ) else 0) *
              (if Nat.Prime (j + p * k) then Real.log ((j + p * k : ℕ) : ℝ) else 0)) / (p : ℝ) := by
      refine div_nonneg (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => ?_) (Nat.cast_nonneg p)
      exact mul_nonneg (hw_nonneg j) (hw_nonneg (j + p * k))
    have hNR : R ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil R) (by exact_mod_cast le_trans (le_max_right 2 _) (le_trans (le_max_right N₁ _) hN))
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    have hlog4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
    have hlogN : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hbd := hR (N : ℝ) hNR
    rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hlogN, abs_of_nonneg (Real.rpow_nonneg hNpos.le ε)] at hbd
    have hlog_le : Real.log 4 * Real.log (N : ℝ) ≤ (N : ℝ) ^ ε := by
      have hmul := mul_le_mul_of_nonneg_left hbd hlog4.le
      calc Real.log 4 * Real.log (N : ℝ)
          ≤ Real.log 4 * ((1 / Real.log 4) * (N : ℝ) ^ ε) := hmul
        _ = (N : ℝ) ^ ε := by field_simp [hlog4.ne']
    have hpow : (N : ℝ) * (N : ℝ) ^ ε = (N : ℝ) ^ ((1 : ℝ) + ε) := by
      rw [Real.rpow_add hNpos, Real.rpow_one]
    have hfinal : Real.log 4 * (N : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) + ε) := by
      calc Real.log 4 * (N : ℝ) * Real.log (N : ℝ)
          = (N : ℝ) * (Real.log 4 * Real.log (N : ℝ)) := by ring
        _ ≤ (N : ℝ) * (N : ℝ) ^ ε := mul_le_mul_of_nonneg_left hlog_le hNpos.le
        _ = (N : ℝ) ^ ((1 : ℝ) + ε) := hpow
    linarith
  · exact hN₁ N p (le_trans (le_max_left _ _) hN) hN2 hp hp_lo hp_hi X (Nat.lt_of_not_ge hX) hXN
