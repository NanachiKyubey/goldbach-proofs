import Mathlib

/-!
Subcritical shifted prime-log correlation via Chebyshev positivity.

With q = p^2 and X ≤ p^3 there are M = (X - 1) / q ≤ p shifts m. For each shift, the factor
w(n + q m) is at most log N because n + q m < X ≤ p^3 ≤ N, and the remaining sum of w over
n < X is at most θ(X) ≤ log 4 · X. Hence the total is at most log 4 · log N · M X and
M X ≤ p^4 ≤ N.
-/

namespace Conjectures.Cuts.Task71981b7ae1000671a947a983Aux

open Finset

theorem core (W : ℕ → ℝ) (hW0 : ∀ n, 0 ≤ W n) (N p X : ℕ) (hp : p.Prime)
    (hN : (p ^ 2) ^ 2 ≤ N) (hX : X ≤ p ^ 3)
    (hWle : ∀ k ≤ N, W k ≤ Real.log N)
    (hsum : ∑ n ∈ range X, W n ≤ Real.log 4 * X) :
    ∑ m ∈ Icc 1 ((X - 1) / p ^ 2), ∑ n ∈ range (X - p ^ 2 * m), W n * W (n + p ^ 2 * m)
      ≤ Real.log 4 * N * Real.log N := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hp2pos : 0 < p ^ 2 := pow_pos hp.pos 2
  have h4 : p ^ 4 ≤ N := by
    have h := hN
    rw [← pow_mul] at h
    simpa using h
  have hp3N : p ^ 3 ≤ N := le_trans (pow_le_pow_right₀ hp1 (by norm_num)) h4
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  set M := (X - 1) / p ^ 2 with hMdef
  have hinner : ∀ m ∈ Icc 1 M,
      ∑ n ∈ range (X - p ^ 2 * m), W n * W (n + p ^ 2 * m)
        ≤ Real.log N * (Real.log 4 * X) := by
    intro m hm
    have hmM : m ≤ M := (mem_Icc.mp hm).2
    have hqm : m * p ^ 2 ≤ X - 1 := (Nat.le_div_iff_mul_le hp2pos).mp hmM
    calc ∑ n ∈ range (X - p ^ 2 * m), W n * W (n + p ^ 2 * m)
        ≤ ∑ n ∈ range (X - p ^ 2 * m), W n * Real.log N := by
          apply sum_le_sum
          intro n hn
          have hn' := mem_range.mp hn
          apply mul_le_mul_of_nonneg_left _ (hW0 n)
          apply hWle
          set a := p ^ 2 * m with ha
          set b := p ^ 3 with hb
          have hqm' : a ≤ X - 1 := by rw [ha, mul_comm]; exact hqm
          omega
      _ ≤ ∑ n ∈ range X, W n * Real.log N :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (Nat.sub_le _ _))
            (fun n _ _ => mul_nonneg (hW0 n) hlogN)
      _ = Real.log N * ∑ n ∈ range X, W n := by rw [← sum_mul, mul_comm]
      _ ≤ Real.log N * (Real.log 4 * X) := mul_le_mul_of_nonneg_left hsum hlogN
  have hMp : M ≤ p := by
    have h1 : M * p ^ 2 ≤ X - 1 := (Nat.le_div_iff_mul_le hp2pos).mp le_rfl
    have h2 : M * p ^ 2 < p * p ^ 2 := by
      have : p * p ^ 2 = p ^ 3 := by ring
      rw [this]
      have hp3pos : 0 < p ^ 3 := pow_pos hp.pos 3
      have hX1 : X - 1 < p ^ 3 := by omega
      exact lt_of_le_of_lt h1 hX1
    exact (Nat.lt_of_mul_lt_mul_right h2).le
  have hMX : M * X ≤ N := by
    have : M * X ≤ p * p ^ 3 := Nat.mul_le_mul hMp hX
    have e : p * p ^ 3 = p ^ 4 := by ring
    omega
  have hMXr : (M : ℝ) * X ≤ N := by exact_mod_cast hMX
  calc ∑ m ∈ Icc 1 M, ∑ n ∈ range (X - p ^ 2 * m), W n * W (n + p ^ 2 * m)
      ≤ ∑ m ∈ Icc 1 M, Real.log N * (Real.log 4 * X) := sum_le_sum hinner
    _ = (M : ℝ) * (Real.log N * (Real.log 4 * X)) := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
        simp
    _ = Real.log 4 * Real.log N * ((M : ℝ) * X) := by ring
    _ ≤ Real.log 4 * Real.log N * N :=
        mul_le_mul_of_nonneg_left hMXr (mul_nonneg hlog4 hlogN)
    _ = Real.log 4 * N * Real.log N := by ring

theorem prime_log_sum_le (X : ℕ) :
    ∑ n ∈ range X, (if Nat.Prime n then Real.log n else 0) ≤ Real.log 4 * X := by
  rw [← sum_filter]
  calc ∑ n ∈ range X with Nat.Prime n, Real.log n
      ≤ ∑ n ∈ Ioc 0 X with Nat.Prime n, Real.log n := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro n hn
          simp only [mem_filter, mem_range, mem_Ioc] at hn ⊢
          exact ⟨⟨hn.2.pos, hn.1.le⟩, hn.2⟩
        · intro n _ _
          exact Real.log_natCast_nonneg n
    _ = Chebyshev.theta X := by rw [Chebyshev.theta, Nat.floor_natCast]
    _ ≤ Real.log 4 * X := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg X)

end Conjectures.Cuts.Task71981b7ae1000671a947a983Aux

theorem Conjectures.Cuts.Task71981b7ae1000671a947a983 : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x2 : ℕ → ℝ) (x3 x4 : ℕ) => ∑ x5 ∈ Finset.Icc (1 : ℕ) ((x3 - (1 : ℕ)) / x4), ∑ x6 ∈ Finset.range (x3 - x4 * x5), x2 x6 * x2 (x6 + x4 * x5); ∀ (x3 x4 x5 : ℕ), Nat.Prime x4 → (x4 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x3 → x5 ≤ x4 ^ (3 : ℕ) → x2 x1 x5 (x4 ^ (2 : ℕ)) ≤ Real.log (4 : ℝ) * ↑x3 * Real.log ↑x3) := by
  dsimp only
  intro N p X hp hN hX
  have hW0 : ∀ n : ℕ, 0 ≤ (if Nat.Prime n then Real.log n else 0) := by
    intro n
    split_ifs
    · exact Real.log_natCast_nonneg n
    · exact le_refl 0
  have hWle : ∀ k ≤ N, (if Nat.Prime k then Real.log k else 0) ≤ Real.log N := by
    intro k hk
    split_ifs with hkp
    · exact Real.log_le_log (by exact_mod_cast hkp.pos) (by exact_mod_cast hk)
    · exact Real.log_natCast_nonneg N
  exact Conjectures.Cuts.Task71981b7ae1000671a947a983Aux.core
    (fun n => if Nat.Prime n then Real.log n else 0) hW0 N p X hp hN hX hWle
    (Conjectures.Cuts.Task71981b7ae1000671a947a983Aux.prime_log_sum_le X)
