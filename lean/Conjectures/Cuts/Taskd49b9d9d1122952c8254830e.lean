import Mathlib

theorem Conjectures.Cuts.Taskd49b9d9d1122952c8254830e :
    (∀ (x1 : ℝ) (x2 : ℕ) [x3 : NeZero x2] (x4 : DirichletCharacter ℂ x2), (100 : ℝ) ≤ x1 → ‖∑ x6 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊ with Nat.Prime x6.sqrt ∧ x6.sqrt ^ (2 : ℕ) = x6, ↑(ArithmeticFunction.vonMangoldt x6) * x4 ↑x6‖ ≤ Real.log (4 : ℝ) * √x1) := by
  intro x q _ χ hx
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hsq0 : (0 : ℝ) ≤ √x := Real.sqrt_nonneg x
  calc
    ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n,
        ↑(ArithmeticFunction.vonMangoldt n) * χ ↑n‖
      ≤ ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n,
          ‖(↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ ↑n‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n,
          ArithmeticFunction.vonMangoldt n := by
        apply Finset.sum_le_sum
        intro n _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hχ : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _
        have hL : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
        nlinarith
    _ = Chebyshev.theta (√x) := by
        rw [Chebyshev.theta]
        refine Finset.sum_bij (fun n _ => n.sqrt) ?_ ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hn ⊢
          rcases hn with ⟨⟨_, hnx⟩, hp, hsq⟩
          refine ⟨⟨hp.pos, ?_⟩, hp⟩
          rw [Nat.le_floor_iff hsq0]
          have hns : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp hnx
          have hp2 : ((n.sqrt : ℝ)) ^ 2 ≤ x := by
            have hcast : ((n.sqrt : ℝ)) ^ 2 = (n : ℝ) := by exact_mod_cast hsq
            linarith
          have h1 : √(((n.sqrt : ℝ)) ^ 2) ≤ √x := Real.sqrt_le_sqrt hp2
          rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h1
        · intro n₁ hn₁ n₂ hn₂ heq
          simp only [Finset.mem_filter] at hn₁ hn₂
          calc
            n₁ = n₁.sqrt ^ 2 := hn₁.2.2.symm
            _ = n₂.sqrt ^ 2 := by rw [heq]
            _ = n₂ := hn₂.2.2
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
          refine ⟨p ^ 2, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_Icc]
            have hsqrt_p : (p ^ 2).sqrt = p := by
              rw [pow_two]
              exact Nat.sqrt_eq p
            refine ⟨⟨by nlinarith [hp.2.one_le], ?_⟩, ?_, ?_⟩
            · rw [Nat.le_floor_iff hx0]
              have hp_le : (p : ℝ) ≤ √x := (Nat.le_floor_iff hsq0).mp hp.1.2
              have hsq_le : (p : ℝ) ^ 2 ≤ (√x) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le 2
              rw [Real.sq_sqrt hx0] at hsq_le
              exact_mod_cast hsq_le
            · rw [hsqrt_p]
              exact hp.2
            · rw [hsqrt_p]
          · rw [pow_two]
            exact Nat.sqrt_eq p
        · intro n hn
          simp only [Finset.mem_filter] at hn
          have hnsq : n = n.sqrt ^ 2 := hn.2.2.symm
          conv_lhs => rw [hnsq]
          rw [ArithmeticFunction.vonMangoldt_apply_pow (by norm_num : (2 : ℕ) ≠ 0),
            ArithmeticFunction.vonMangoldt_apply_prime hn.2.1]
    _ ≤ Real.log (4 : ℝ) * √x := Chebyshev.theta_le_log4_mul_x hsq0
