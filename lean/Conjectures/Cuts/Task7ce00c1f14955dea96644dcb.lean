import Mathlib

open Finset

theorem Conjectures.Cuts.Task7ce00c1f14955dea96644dcb : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 → (have x4 : Finset ℕ := Finset.filter Nat.Prime (Finset.Ioc x2 ((2 : ℕ) * x2)); have x5 : Finset ℕ := {x5 ∈ Finset.range ((2 : ℕ) * x2) | x5 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x2}; ↑x4.card * ↑x5.card ≤ x1 * ↑x2 * √((2 : ℝ) * ↑x2) / Real.log ↑x2)) := by
  refine ⟨16, by norm_num, ?_⟩
  intro x2 h2
  set A : Finset ℕ := (Finset.Ioc x2 (2 * x2)).filter Nat.Prime with hA
  set B : Finset ℕ := (Finset.range (2 * x2)).filter (fun k => k ^ 2 + 1 < 2 * x2) with hB
  have hx2 : (0 : ℝ) < (x2 : ℝ) := by exact_mod_cast (by omega : 0 < x2)
  have hx2' : (1 : ℝ) < (x2 : ℝ) := by exact_mod_cast (by omega : 1 < x2)
  have hlog : 0 < Real.log (x2 : ℝ) := Real.log_pos hx2'
  show (A.card : ℝ) * (B.card : ℝ) ≤ 16 * (x2 : ℝ) * √(2 * (x2 : ℝ)) / Real.log (x2 : ℝ)
  have h2xnn : (0 : ℝ) ≤ 2 * (x2 : ℝ) := by positivity
  have h2x1 : (1 : ℝ) ≤ 2 * (x2 : ℝ) := by nlinarith
  have hfloor : ⌊2 * (x2 : ℝ)⌋₊ = 2 * x2 := by
    have hcast : 2 * (x2 : ℝ) = ((2 * x2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Nat.floor_natCast]
  have hA_bound : (A.card : ℝ) * Real.log (x2 : ℝ) ≤ Real.log 4 * (2 * (x2 : ℝ)) := by
    have hsum1 : ∑ p ∈ A, Real.log (x2 : ℝ) ≤ ∑ p ∈ A, Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      simp only [A, Finset.mem_filter, Finset.mem_Ioc] at hp
      exact Real.log_le_log hx2 (by exact_mod_cast (le_of_lt hp.1.1))
    have hsum2 : ∑ p ∈ A, Real.log (p : ℝ) ≤ Chebyshev.theta (2 * (x2 : ℝ)) := by
      rw [Chebyshev.theta, hfloor]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [A, Finset.mem_filter, Finset.mem_Ioc] at hp
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
      · intro p hp _
        simp only [Finset.mem_filter] at hp
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hp.2.two_le)
        exact Real.log_nonneg hp1
    have htheta : Chebyshev.theta (2 * (x2 : ℝ)) ≤ Real.log 4 * (2 * (x2 : ℝ)) :=
      Chebyshev.theta_le_log4_mul_x h2xnn
    have hconst : (A.card : ℝ) * Real.log (x2 : ℝ) = ∑ p ∈ A, Real.log (x2 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    linarith
  have hB_bound : (B.card : ℝ) ≤ 2 * √(2 * (x2 : ℝ)) := by
    have hsub : B ⊆ Finset.range (Nat.ceil (√(2 * (x2 : ℝ)))) := by
      intro k hk
      simp only [B, Finset.mem_filter, Finset.mem_range] at hk ⊢
      have hk2 : ((k : ℝ)) ^ 2 + 1 < 2 * (x2 : ℝ) := by exact_mod_cast hk.2
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hksq : ((k : ℝ)) ^ 2 < 2 * (x2 : ℝ) := by linarith
      have hsq : (√(2 * (x2 : ℝ))) ^ 2 = 2 * (x2 : ℝ) := Real.sq_sqrt h2xnn
      have hklt : (k : ℝ) < √(2 * (x2 : ℝ)) := by nlinarith [Real.sqrt_nonneg (2 * (x2 : ℝ))]
      exact Nat.lt_ceil.mpr hklt
    have hcard : B.card ≤ Nat.ceil (√(2 * (x2 : ℝ))) := by
      have h := Finset.card_le_card hsub
      simpa using h
    have hceil : ((Nat.ceil (√(2 * (x2 : ℝ))) : ℕ) : ℝ) ≤ √(2 * (x2 : ℝ)) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (Real.sqrt_nonneg (2 * (x2 : ℝ))))
    have hcardr : (B.card : ℝ) ≤ (Nat.ceil (√(2 * (x2 : ℝ))) : ℝ) := by exact_mod_cast hcard
    have hsqrt1 : (1 : ℝ) ≤ √(2 * (x2 : ℝ)) := by
      rw [show (1 : ℝ) = √1 by simp]
      exact Real.sqrt_le_sqrt h2x1
    linarith
  have hlog4 : Real.log 4 ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hstep3 : Real.log 4 * (2 * (x2 : ℝ)) * (2 * √(2 * (x2 : ℝ))) ≤ 16 * (x2 : ℝ) * √(2 * (x2 : ℝ)) := by
    have h4 : Real.log 4 * 4 ≤ 16 := by linarith [hlog4]
    have hnn : (0 : ℝ) ≤ (x2 : ℝ) * √(2 * (x2 : ℝ)) := by positivity
    calc Real.log 4 * (2 * (x2 : ℝ)) * (2 * √(2 * (x2 : ℝ)))
        = (Real.log 4 * 4) * ((x2 : ℝ) * √(2 * (x2 : ℝ))) := by ring
      _ ≤ 16 * ((x2 : ℝ) * √(2 * (x2 : ℝ))) := mul_le_mul_of_nonneg_right h4 hnn
      _ = 16 * (x2 : ℝ) * √(2 * (x2 : ℝ)) := by ring
  have hprod : (A.card : ℝ) * (B.card : ℝ) * Real.log (x2 : ℝ) ≤ 16 * (x2 : ℝ) * √(2 * (x2 : ℝ)) := by
    have hAb : (0 : ℝ) ≤ (A.card : ℝ) * Real.log (x2 : ℝ) := by positivity
    have hBb : (0 : ℝ) ≤ (B.card : ℝ) := by positivity
    have h1 : (A.card : ℝ) * (B.card : ℝ) * Real.log (x2 : ℝ) = ((A.card : ℝ) * Real.log (x2 : ℝ)) * (B.card : ℝ) := by ring
    rw [h1]
    have hstep : ((A.card : ℝ) * Real.log (x2 : ℝ)) * (B.card : ℝ) ≤ (Real.log 4 * (2 * (x2 : ℝ))) * (2 * √(2 * (x2 : ℝ))) := by
      apply mul_le_mul hA_bound hB_bound hBb (by positivity)
    linarith [hstep, hstep3]
  rw [le_div_iff₀ hlog]
  exact hprod
