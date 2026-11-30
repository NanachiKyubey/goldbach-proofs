import Mathlib

theorem Conjectures.Cuts.Task1206f68ae9e572047b947f93 :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x2) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), ↑(x4 x6) * x2 (↑x6 * x5); ∀ (x4 : ℝ), (5 / 4 : ℝ) ≤ x4 → ∃ (x6 : ℕ), ∀ (x7 : ℕ), x6 ≤ x7 → ∀ (x9 : ℝ), ‖x3 x7 x1 x9‖ ≤ ↑x7 ^ ((3 / 4 : ℝ) + x4)) := by
  change
    (let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0;
      let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I);
      let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n + 1)) (fun k => (u k : ℂ) * E ((k : ℝ) * t));
      ∀ (η : ℝ), (5 / 4 : ℝ) ≤ η → ∃ (N : ℕ), ∀ (n : ℕ), N ≤ n → ∀ (t : ℝ), ‖S n w t‖ ≤ (n : ℝ) ^ ((3 / 4 : ℝ) + η))
  dsimp only
  intro η hη
  refine ⟨2, fun n hn t => ?_⟩
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ‖((if Nat.Prime k then Real.log (k : ℝ) else (0 : ℝ) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ ≤ (n : ℝ) - 1 := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    by_cases hp : Nat.Prime k
    · simp only [hp, ↓reduceIte]
      have hk_ge2 : 2 ≤ k := hp.two_le
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hlog_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
      rw [abs_of_nonneg hlog_nonneg]
      have hlog_sub : Real.log (k : ℝ) ≤ (k : ℝ) - 1 := Real.log_le_sub_one_of_pos hk_pos
      have hk_real : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le
      linarith
    · simp only [hp, ↓reduceIte, abs_zero]
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
  have hsum : ‖∑ k ∈ Finset.range (n + 1),
      ((if Nat.Prime k then Real.log (k : ℝ) else (0 : ℝ) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ ≤ (n : ℝ) ^ (2 : ℕ) := by
    calc ‖∑ k ∈ Finset.range (n + 1), _‖
        ≤ ∑ k ∈ Finset.range (n + 1), ‖((if Nat.Prime k then Real.log (k : ℝ) else (0 : ℝ) : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (n + 1), ((n : ℝ) - 1) := Finset.sum_le_sum hterm
      _ = (((n + 1 : ℕ) : ℝ)) * ((n : ℝ) - 1) := by simp; ring
      _ ≤ (n : ℝ) ^ (2 : ℕ) := by push_cast; nlinarith
  have h2_le : (n : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) ^ ((3 / 4 : ℝ) + η) := by
    rw [← Real.rpow_natCast (n : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num; linarith)
  exact le_trans hsum h2_le
