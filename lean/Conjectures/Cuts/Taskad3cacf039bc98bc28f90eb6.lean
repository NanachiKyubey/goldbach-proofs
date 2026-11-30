import Mathlib

private lemma log_two_lt_695 : Real.log (2 : ℝ) < (695 / 1000 : ℝ) := by
  have h1 : (2 : ℝ) < Real.exp (695 / 1000 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (695 / 1000 : ℝ)) (by norm_num) 5
    have hval : (2 : ℝ) < ∑ i ∈ Finset.range 5, (695 / 1000 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have h2 := Real.log_lt_log (by norm_num) h1
  rwa [Real.log_exp] at h2

private lemma log_three_lt_1105 : Real.log (3 : ℝ) < (1105 / 1000 : ℝ) := by
  have h1 : (3 : ℝ) < Real.exp (1105 / 1000 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1105 / 1000 : ℝ)) (by norm_num) 6
    have hval : (3 : ℝ) < ∑ i ∈ Finset.range 6, (1105 / 1000 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have h2 := Real.log_lt_log (by norm_num) h1
  rwa [Real.log_exp] at h2

private lemma log_four_lt_139 : Real.log (4 : ℝ) < (139 / 100 : ℝ) := by
  have h4 : Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    ring
  linarith [log_two_lt_695]

private lemma theta_le_log_two_of_lt_three {y : ℝ} (hy : y < 3) :
    Chebyshev.theta y ≤ Real.log (2 : ℝ) := by
  rw [Chebyshev.theta]
  calc
    ∑ p ∈ Finset.Ioc 0 ⌊y⌋₊ with Nat.Prime p, Real.log (p : ℝ)
      ≤ ∑ p ∈ ({2} : Finset ℕ), Real.log (p : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_singleton] at hp ⊢
          have hy0 : 0 ≤ y := by
            by_contra hneg
            push_neg at hneg
            have hfl : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
            omega
          have hpy : (p : ℝ) < 3 := lt_of_le_of_lt ((Nat.le_floor_iff hy0).mp hp.1.2) hy
          have hp3 : p < 3 := by exact_mod_cast hpy
          have hp2 : 2 ≤ p := hp.2.two_le
          omega
        · intro p _ _
          exact Real.log_natCast_nonneg p
    _ = Real.log (2 : ℝ) := by simp

private lemma theta_le_log_six_of_lt_five {y : ℝ} (hy : y < 5) :
    Chebyshev.theta y ≤ Real.log (2 : ℝ) + Real.log (3 : ℝ) := by
  rw [Chebyshev.theta]
  calc
    ∑ p ∈ Finset.Ioc 0 ⌊y⌋₊ with Nat.Prime p, Real.log (p : ℝ)
      ≤ ∑ p ∈ ({2, 3} : Finset ℕ), Real.log (p : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
          have hy0 : 0 ≤ y := by
            by_contra hneg
            push_neg at hneg
            have hfl : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
            omega
          have hpy : (p : ℝ) < 5 := lt_of_le_of_lt ((Nat.le_floor_iff hy0).mp hp.1.2) hy
          have hp5 : p < 5 := by exact_mod_cast hpy
          have hp2 : 2 ≤ p := hp.2.two_le
          have hne4 : p ≠ 4 := by
            intro h4
            rw [h4] at hp
            exact (by norm_num : ¬ Nat.Prime 4) hp.2
          omega
        · intro p _ _
          exact Real.log_natCast_nonneg p
    _ = Real.log (2 : ℝ) + Real.log (3 : ℝ) := by simp

private lemma rpow_div_sqrt_le {x c : ℝ} {a b : ℝ} (hx : 0 < x) (hc : 0 < c)
    (ha : 0 < a) (hpow : c ^ (1 / a) ≤ x) (hexp : b + a = 1 / 2) :
    x ^ b ≤ Real.sqrt x / c := by
  have hx0 : 0 ≤ x := hx.le
  rw [le_div_iff₀ hc, Real.sqrt_eq_rpow]
  have h1 : c ≤ x ^ a := by
    have h2 : (c ^ (1 / a)) ^ a ≤ x ^ a :=
      Real.rpow_le_rpow (Real.rpow_nonneg hc.le _) hpow ha.le
    rw [← Real.rpow_mul hc.le, one_div_mul_cancel ha.ne', Real.rpow_one] at h2
    exact h2
  calc
    x ^ b * c ≤ x ^ b * x ^ a :=
      mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx0 _)
    _ = x ^ (b + a) := (Real.rpow_add hx b a).symm
    _ = x ^ (1 / 2 : ℝ) := by rw [hexp]

theorem Conjectures.Cuts.Taskad3cacf039bc98bc28f90eb6 :
    (∀ (x1 : ℝ) (x2 : ℕ) [x3 : NeZero x2] (x4 : DirichletCharacter ℂ x2), (100 : ℝ) ≤ x1 → ‖∑ x6 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊ with ¬Nat.Prime x6 ∧ ¬(Nat.Prime x6.sqrt ∧ x6.sqrt ^ (2 : ℕ) = x6), ↑(ArithmeticFunction.vonMangoldt x6) * x4 ↑x6‖ ≤ (3 / 2 : ℝ) * √x1) := by
  intro x q _ χ hx
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hsq0 : (0 : ℝ) ≤ √x := Real.sqrt_nonneg x
  have hstep1 :
      ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with ¬Nat.Prime n ∧ ¬(Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n),
          ↑(ArithmeticFunction.vonMangoldt n) * χ ↑n‖ ≤
        ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with ¬Nat.Prime n ∧ ¬(Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n),
          ArithmeticFunction.vonMangoldt n := by
    calc
      ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with ¬Nat.Prime n ∧ ¬(Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n),
          ↑(ArithmeticFunction.vonMangoldt n) * χ ↑n‖
        ≤ ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with ¬Nat.Prime n ∧ ¬(Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n),
            ‖(↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ ↑n‖ := norm_sum_le _ _
      _ ≤ _ := by
          apply Finset.sum_le_sum
          intro n _
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hχ : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _
          have hL : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
          nlinarith
  -- Express the sum over k >= 3 as (psi x - theta x) - theta (sqrt x)
  have hsq_sum :
      ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n,
          ArithmeticFunction.vonMangoldt n = Chebyshev.theta (√x) := by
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
  have hnp_split :
      Chebyshev.psi x - Chebyshev.theta x =
        Chebyshev.theta (√x) +
        ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with ¬Nat.Prime n ∧ ¬(Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n),
          ArithmeticFunction.vonMangoldt n := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, ← hsq_sum]
    have hIcc :
        (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n) =
          (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n) ∪
          (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n ∧ ¬ (Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_union]
      constructor
      · rintro ⟨⟨h0, h2⟩, hnp⟩
        by_cases hsq : Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n
        · exact Or.inl ⟨⟨by omega, h2⟩, hsq⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hnp, hsq⟩
      · rintro (⟨⟨h1, h2⟩, hsq⟩ | ⟨⟨h1, h2⟩, hnp, _⟩)
        · refine ⟨⟨by omega, h2⟩, ?_⟩
          intro hp
          have h1' : n = n.sqrt * n.sqrt := hsq.2.symm.trans (pow_two n.sqrt)
          rw [h1', Nat.prime_mul_iff] at hp
          rcases hp with ⟨_, hEq⟩ | ⟨_, hEq⟩
          · exact hsq.1.ne_one hEq
          · exact hsq.1.ne_one hEq
        · exact ⟨⟨by omega, h2⟩, hnp⟩
    have hdisj :
        Disjoint
          ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n))
          ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n ∧ ¬ (Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n))) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_filter] at hn1 hn2
      exact hn2.2.2 hn1.2
    rw [hIcc, Finset.sum_union hdisj]
  set N := ⌊Real.log x / Real.log (2 : ℝ)⌋₊
  have hlog2pos : (0 : ℝ) < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hN6 : 6 ≤ N := by
    rw [Nat.le_floor_iff (div_nonneg (Real.log_nonneg (by linarith)) hlog2pos.le)]
    rw [le_div_iff₀ hlog2pos]
    have h64 : (2 : ℝ) ^ (6 : ℕ) ≤ x := by norm_num; linarith
    have hlog := Real.log_le_log (by positivity) h64
    rw [Real.log_pow] at hlog
    linarith
  have hsum_k3 :
      ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with ¬Nat.Prime n ∧ ¬(Nat.Prime n.sqrt ∧ n.sqrt ^ (2 : ℕ) = n),
          ArithmeticFunction.vonMangoldt n =
        ∑ k ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) := by
    have h1 := Chebyshev.psi_eq_theta_add_sum_theta hx2
    have h2 : ∑ k ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) =
        Chebyshev.theta (√x) + ∑ k ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) := by
      have hsp : Finset.Icc 2 N = insert 2 (Finset.Icc 3 N) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsp, Finset.sum_insert (by simp)]
      congr 1
      rw [Real.sqrt_eq_rpow]
      norm_num
    linarith
  refine hstep1.trans ?_
  rw [hsum_k3]
  -- Split off k = 3, 4, 5 and the tail k in Icc 6 N
  have hsplit345 :
      ∑ k ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) =
        Chebyshev.theta (x ^ ((1 : ℝ) / 3)) +
        Chebyshev.theta (x ^ ((1 : ℝ) / 4)) +
        Chebyshev.theta (x ^ ((1 : ℝ) / 5)) +
        ∑ k ∈ Finset.Icc 6 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) := by
    have hA : Finset.Icc 3 N = insert 3 (insert 4 (insert 5 (Finset.Icc 6 N))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hA, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    norm_num
    ring
  rw [hsplit345]
  have htail_le :
      ∑ k ∈ Finset.Icc 6 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) ≤
        ((N - 5 : ℕ) : ℝ) * Chebyshev.theta (x ^ ((1 : ℝ) / 6)) := by
    calc
      ∑ k ∈ Finset.Icc 6 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ)))
        ≤ ∑ _k ∈ Finset.Icc 6 N, Chebyshev.theta (x ^ ((1 : ℝ) / 6)) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk6 : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          apply Chebyshev.theta_mono
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          exact one_div_le_one_div_of_le (by norm_num) hk6
      _ = ((Finset.Icc 6 N).card : ℝ) * Chebyshev.theta (x ^ ((1 : ℝ) / 6)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((N - 5 : ℕ) : ℝ) * Chebyshev.theta (x ^ ((1 : ℝ) / 6)) := by
          congr 2
          rw [Nat.card_Icc]
          omega
  have hl4 : Real.log (4 : ℝ) < (139 / 100 : ℝ) := log_four_lt_139
  have hl2 : Real.log (2 : ℝ) < (695 / 1000 : ℝ) := log_two_lt_695
  have hl3 : Real.log (3 : ℝ) < (1105 / 1000 : ℝ) := log_three_lt_1105
  have hl4pos : (0 : ℝ) ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  by_cases hx512 : x < 512
  · -- Case A: 100 <= x < 512
    have hsq10 : (10 : ℝ) ≤ √x := by
      have : √(100 : ℝ) ≤ √x := Real.sqrt_le_sqrt hx
      have h10 : √(100 : ℝ) = 10 := by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hN8 : N ≤ 8 := by
      have hlt : Real.log x / Real.log (2 : ℝ) < 9 := by
        rw [div_lt_iff₀ hlog2pos]
        have hlt' : Real.log x < Real.log ((2 : ℝ) ^ (9 : ℕ)) :=
          Real.log_lt_log hxpos (by norm_num; linarith)
        rw [Real.log_pow] at hlt'
        push_cast at hlt'
        linarith
      have hnat : N < 9 := (Nat.floor_lt (div_nonneg (Real.log_nonneg (by linarith)) hlog2pos.le)).mpr hlt
      omega
    have hk3 : Chebyshev.theta (x ^ ((1 : ℝ) / 3)) ≤ (139 / 100 : ℝ) * (√x / (215 / 100 : ℝ)) := by
      have hth := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0 ((1 : ℝ) / 3))
      have hrp : x ^ ((1 : ℝ) / 3) ≤ √x / (215 / 100 : ℝ) := by
        apply rpow_div_sqrt_le hxpos (by norm_num) (a := (1 / 6 : ℝ)) (by norm_num)
        · have h6 : ((215 / 100 : ℝ)) ^ ((1 : ℝ) / (1 / 6 : ℝ)) = ((215 / 100 : ℝ)) ^ (6 : ℕ) := by
            norm_num
          rw [h6]
          norm_num
          linarith
        · norm_num
      have hmul : Real.log (4 : ℝ) * x ^ ((1 : ℝ) / 3) ≤ (139 / 100 : ℝ) * (√x / (215 / 100 : ℝ)) := by
        calc
          Real.log (4 : ℝ) * x ^ ((1 : ℝ) / 3)
            ≤ Real.log (4 : ℝ) * (√x / (215 / 100 : ℝ)) := mul_le_mul_of_nonneg_left hrp hl4pos
          _ ≤ (139 / 100 : ℝ) * (√x / (215 / 100 : ℝ)) :=
              mul_le_mul_of_nonneg_right hl4.le (by positivity)
      linarith
    have hk4 : Chebyshev.theta (x ^ ((1 : ℝ) / 4)) ≤ (139 / 100 : ℝ) * (√x / (31 / 10 : ℝ)) := by
      have hth := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0 ((1 : ℝ) / 4))
      have hrp : x ^ ((1 : ℝ) / 4) ≤ √x / (31 / 10 : ℝ) := by
        apply rpow_div_sqrt_le hxpos (by norm_num) (a := (1 / 4 : ℝ)) (by norm_num)
        · have h4 : ((31 / 10 : ℝ)) ^ ((1 : ℝ) / (1 / 4 : ℝ)) = ((31 / 10 : ℝ)) ^ (4 : ℕ) := by
            norm_num
          rw [h4]
          norm_num
          linarith
        · norm_num
      have hmul : Real.log (4 : ℝ) * x ^ ((1 : ℝ) / 4) ≤ (139 / 100 : ℝ) * (√x / (31 / 10 : ℝ)) := by
        calc
          Real.log (4 : ℝ) * x ^ ((1 : ℝ) / 4)
            ≤ Real.log (4 : ℝ) * (√x / (31 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hrp hl4pos
          _ ≤ (139 / 100 : ℝ) * (√x / (31 / 10 : ℝ)) :=
              mul_le_mul_of_nonneg_right hl4.le (by positivity)
      linarith
    have hk5 : Chebyshev.theta (x ^ ((1 : ℝ) / 5)) ≤ (18 / 10 : ℝ) := by
      have hlt5 : x ^ ((1 : ℝ) / 5) < 5 := by
        have h1 : x ^ ((1 : ℝ) / 5) < ((5 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) :=
          Real.rpow_lt_rpow hx0 (by norm_num; linarith) (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
        norm_num at h1
        exact h1
      linarith [theta_le_log_six_of_lt_five hlt5]
    have hk6 : Chebyshev.theta (x ^ ((1 : ℝ) / 6)) ≤ (695 / 1000 : ℝ) := by
      have hlt3 : x ^ ((1 : ℝ) / 6) < 3 := by
        have h1 : x ^ ((1 : ℝ) / 6) < ((3 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) :=
          Real.rpow_lt_rpow hx0 (by norm_num; linarith) (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
        norm_num at h1
        exact h1
      linarith [theta_le_log_two_of_lt_three hlt3]
    have hN5 : ((N - 5 : ℕ) : ℝ) ≤ 3 := by
      exact_mod_cast (by omega : N - 5 ≤ 3)
    have htail : ∑ k ∈ Finset.Icc 6 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) ≤ 3 * (695 / 1000 : ℝ) := by
      calc
        ∑ k ∈ Finset.Icc 6 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ)))
          ≤ ((N - 5 : ℕ) : ℝ) * Chebyshev.theta (x ^ ((1 : ℝ) / 6)) := htail_le
        _ ≤ 3 * (695 / 1000 : ℝ) := by
            have hth0 : 0 ≤ Chebyshev.theta (x ^ ((1 : ℝ) / 6)) := Chebyshev.theta_nonneg _
            nlinarith
    linarith
  · push_neg at hx512
    by_cases hx4096 : x < 4096
    · -- Case B: 512 <= x < 4096
      have hsq226 : (226 / 10 : ℝ) ≤ √x := by
        have h1 : √(((226 / 10 : ℝ)) ^ 2) ≤ √x := Real.sqrt_le_sqrt (by norm_num; linarith)
        rwa [Real.sqrt_sq (by norm_num)] at h1
      have hN11 : N ≤ 11 := by
        have hlt : Real.log x / Real.log (2 : ℝ) < 12 := by
          rw [div_lt_iff₀ hlog2pos]
          have hlt' : Real.log x < Real.log ((2 : ℝ) ^ (12 : ℕ)) :=
            Real.log_lt_log hxpos (by norm_num; linarith)
          rw [Real.log_pow] at hlt'
          push_cast at hlt'
          linarith
        have hnat : N < 12 := (Nat.floor_lt (div_nonneg (Real.log_nonneg (by linarith)) hlog2pos.le)).mpr hlt
        omega
      have hk3 : Chebyshev.theta (x ^ ((1 : ℝ) / 3)) ≤ (139 / 100 : ℝ) * (√x / (28 / 10 : ℝ)) := by
        have hth := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0 ((1 : ℝ) / 3))
        have hrp : x ^ ((1 : ℝ) / 3) ≤ √x / (28 / 10 : ℝ) := by
          apply rpow_div_sqrt_le hxpos (by norm_num) (a := (1 / 6 : ℝ)) (by norm_num)
          · have h6 : ((28 / 10 : ℝ)) ^ ((1 : ℝ) / (1 / 6 : ℝ)) = ((28 / 10 : ℝ)) ^ (6 : ℕ) := by norm_num
            rw [h6]; norm_num; linarith
          · norm_num
        calc
          Chebyshev.theta (x ^ ((1 : ℝ) / 3))
            ≤ Real.log (4 : ℝ) * x ^ ((1 : ℝ) / 3) := hth
          _ ≤ Real.log (4 : ℝ) * (√x / (28 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hrp hl4pos
          _ ≤ (139 / 100 : ℝ) * (√x / (28 / 10 : ℝ)) :=
              mul_le_mul_of_nonneg_right hl4.le (by positivity)
      have hk4 : Chebyshev.theta (x ^ ((1 : ℝ) / 4)) ≤ (139 / 100 : ℝ) * (√x / (47 / 10 : ℝ)) := by
        have hth := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0 ((1 : ℝ) / 4))
        have hrp : x ^ ((1 : ℝ) / 4) ≤ √x / (47 / 10 : ℝ) := by
          apply rpow_div_sqrt_le hxpos (by norm_num) (a := (1 / 4 : ℝ)) (by norm_num)
          · have h4 : ((47 / 10 : ℝ)) ^ ((1 : ℝ) / (1 / 4 : ℝ)) = ((47 / 10 : ℝ)) ^ (4 : ℕ) := by norm_num
            rw [h4]; norm_num; linarith
          · norm_num
        calc
          Chebyshev.theta (x ^ ((1 : ℝ) / 4))
            ≤ Real.log (4 : ℝ) * x ^ ((1 : ℝ) / 4) := hth
          _ ≤ Real.log (4 : ℝ) * (√x / (47 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hrp hl4pos
          _ ≤ (139 / 100 : ℝ) * (√x / (47 / 10 : ℝ)) :=
              mul_le_mul_of_nonneg_right hl4.le (by positivity)
      have hk5 : Chebyshev.theta (x ^ ((1 : ℝ) / 5)) ≤ (139 / 100 : ℝ) * (√x / (64 / 10 : ℝ)) := by
        have hth := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0 ((1 : ℝ) / 5))
        have hrp : x ^ ((1 : ℝ) / 5) ≤ √x / (64 / 10 : ℝ) := by
          apply rpow_div_sqrt_le hxpos (by norm_num) (a := (3 / 10 : ℝ)) (by norm_num)
          · have hpow3 : ((64 / 10 : ℝ)) ^ (10 : ℕ) ≤ x ^ (3 : ℕ) := by
              have h512 : (512 : ℝ) ^ (3 : ℕ) ≤ x ^ (3 : ℕ) :=
                pow_le_pow_left₀ (by norm_num) hx512 3
              norm_num at h512 ⊢
              linarith
            have h1 : (((64 / 10 : ℝ)) ^ (10 : ℕ)) ^ ((1 : ℝ) / 3) ≤ (x ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
              Real.rpow_le_rpow (by positivity) hpow3 (by norm_num)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast, ← Real.rpow_mul hx0] at h1
            norm_num at h1 ⊢
            exact h1
          · norm_num
        calc
          Chebyshev.theta (x ^ ((1 : ℝ) / 5))
            ≤ Real.log (4 : ℝ) * x ^ ((1 : ℝ) / 5) := hth
          _ ≤ Real.log (4 : ℝ) * (√x / (64 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hrp hl4pos
          _ ≤ (139 / 100 : ℝ) * (√x / (64 / 10 : ℝ)) :=
              mul_le_mul_of_nonneg_right hl4.le (by positivity)
      have hk6 : Chebyshev.theta (x ^ ((1 : ℝ) / 6)) ≤ (18 / 10 : ℝ) := by
        have hlt5 : x ^ ((1 : ℝ) / 6) < 5 := by
          have h1 : x ^ ((1 : ℝ) / 6) < ((5 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) :=
            Real.rpow_lt_rpow hx0 (by norm_num; linarith) (by norm_num)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
          norm_num at h1
          exact h1
        linarith [theta_le_log_six_of_lt_five hlt5]
      have hN5 : ((N - 5 : ℕ) : ℝ) ≤ 6 := by
        exact_mod_cast (by omega : N - 5 ≤ 6)
      have htail : ∑ k ∈ Finset.Icc 6 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) ≤ 6 * (18 / 10 : ℝ) := by
        calc
          ∑ k ∈ Finset.Icc 6 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ)))
            ≤ ((N - 5 : ℕ) : ℝ) * Chebyshev.theta (x ^ ((1 : ℝ) / 6)) := htail_le
          _ ≤ 6 * (18 / 10 : ℝ) := by
              have hth0 : 0 ≤ Chebyshev.theta (x ^ ((1 : ℝ) / 6)) := Chebyshev.theta_nonneg _
              nlinarith
      linarith
    · -- Case C: 4096 <= x
      push_neg at hx4096
      have hx16_ge4 : (4 : ℝ) ≤ x ^ ((1 : ℝ) / 6) := by
        have h1 : ((4 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) ≤ x ^ ((1 : ℝ) / 6) :=
          Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
        norm_num at h1
        exact h1
      have hk3 : Chebyshev.theta (x ^ ((1 : ℝ) / 3)) ≤ (139 / 100 : ℝ) * (√x / 4) := by
        have hth := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0 ((1 : ℝ) / 3))
        have hrp : x ^ ((1 : ℝ) / 3) ≤ √x / 4 := by
          apply rpow_div_sqrt_le hxpos (by norm_num) (a := (1 / 6 : ℝ)) (by norm_num)
          · have h6 : (4 : ℝ) ^ ((1 : ℝ) / (1 / 6 : ℝ)) = (4 : ℝ) ^ (6 : ℕ) := by norm_num
            rw [h6]; norm_num; linarith
          · norm_num
        calc
          Chebyshev.theta (x ^ ((1 : ℝ) / 3))
            ≤ Real.log (4 : ℝ) * x ^ ((1 : ℝ) / 3) := hth
          _ ≤ Real.log (4 : ℝ) * (√x / 4) := mul_le_mul_of_nonneg_left hrp hl4pos
          _ ≤ (139 / 100 : ℝ) * (√x / 4) := mul_le_mul_of_nonneg_right hl4.le (by positivity)
      have hk4 : Chebyshev.theta (x ^ ((1 : ℝ) / 4)) ≤ (139 / 100 : ℝ) * (√x / 8) := by
        have hth := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0 ((1 : ℝ) / 4))
        have hrp : x ^ ((1 : ℝ) / 4) ≤ √x / 8 := by
          apply rpow_div_sqrt_le hxpos (by norm_num) (a := (1 / 4 : ℝ)) (by norm_num)
          · have h4 : (8 : ℝ) ^ ((1 : ℝ) / (1 / 4 : ℝ)) = (8 : ℝ) ^ (4 : ℕ) := by norm_num
            rw [h4]; norm_num; linarith
          · norm_num
        calc
          Chebyshev.theta (x ^ ((1 : ℝ) / 4))
            ≤ Real.log (4 : ℝ) * x ^ ((1 : ℝ) / 4) := hth
          _ ≤ Real.log (4 : ℝ) * (√x / 8) := mul_le_mul_of_nonneg_left hrp hl4pos
          _ ≤ (139 / 100 : ℝ) * (√x / 8) := mul_le_mul_of_nonneg_right hl4.le (by positivity)
      have hk5 : Chebyshev.theta (x ^ ((1 : ℝ) / 5)) ≤ (139 / 100 : ℝ) * (√x / 12) := by
        have hth := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0 ((1 : ℝ) / 5))
        have hrp : x ^ ((1 : ℝ) / 5) ≤ √x / 12 := by
          apply rpow_div_sqrt_le hxpos (by norm_num) (a := (3 / 10 : ℝ)) (by norm_num)
          · have hpow3 : (12 : ℝ) ^ (10 : ℕ) ≤ x ^ (3 : ℕ) := by
              have h4096' : (4096 : ℝ) ^ (3 : ℕ) ≤ x ^ (3 : ℕ) :=
                pow_le_pow_left₀ (by norm_num) hx4096 3
              norm_num at h4096' ⊢
              linarith
            have h1 : ((12 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 3) ≤ (x ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
              Real.rpow_le_rpow (by positivity) hpow3 (by norm_num)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast, ← Real.rpow_mul hx0] at h1
            norm_num at h1 ⊢
            exact h1
          · norm_num
        calc
          Chebyshev.theta (x ^ ((1 : ℝ) / 5))
            ≤ Real.log (4 : ℝ) * x ^ ((1 : ℝ) / 5) := hth
          _ ≤ Real.log (4 : ℝ) * (√x / 12) := mul_le_mul_of_nonneg_left hrp hl4pos
          _ ≤ (139 / 100 : ℝ) * (√x / 12) := mul_le_mul_of_nonneg_right hl4.le (by positivity)
      -- Bound the tail by 3/4 * sqrt(x)
      have hlog_bound : 2 * Real.log x - 5 * Real.log (4 : ℝ) ≤ 3 * x ^ ((1 : ℝ) / 6) := by
        have hu : (0 : ℝ) < x ^ ((1 : ℝ) / 6) / 4 := by positivity
        have hlu := Real.log_le_sub_one_of_pos hu
        rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hxpos] at hlu
        linarith
      have hN5_le : ((N - 5 : ℕ) : ℝ) ≤ Real.log x / Real.log (2 : ℝ) - 5 := by
        have hsub : ((N - 5 : ℕ) : ℝ) = (N : ℝ) - 5 := by
          rw [Nat.cast_sub (by omega : 5 ≤ N)]
          norm_num
        rw [hsub]
        have hfl : (N : ℝ) ≤ Real.log x / Real.log (2 : ℝ) :=
          Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog2pos.le)
        linarith
      have hlog4_div : Real.log (4 : ℝ) / Real.log (2 : ℝ) = 2 := by
        have h4 : Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) := by
          have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [this, Real.log_pow]
          ring
        rw [h4]
        field_simp [hlog2pos.ne']
      have htail : ∑ k ∈ Finset.Icc 6 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) ≤ (3 / 4 : ℝ) * √x := by
        have hth6 := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0 ((1 : ℝ) / 6))
        have hsq_rpow : x ^ ((1 : ℝ) / 6) * x ^ ((1 : ℝ) / 6) = x ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_add hxpos]
          norm_num
        have hrp3 : x ^ ((1 : ℝ) / 3) ≤ √x / 4 := by
          apply rpow_div_sqrt_le hxpos (by norm_num) (a := (1 / 6 : ℝ)) (by norm_num)
          · have h6 : (4 : ℝ) ^ ((1 : ℝ) / (1 / 6 : ℝ)) = (4 : ℝ) ^ (6 : ℕ) := by norm_num
            rw [h6]; norm_num; linarith
          · norm_num
        calc
          ∑ k ∈ Finset.Icc 6 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ)))
            ≤ ((N - 5 : ℕ) : ℝ) * Chebyshev.theta (x ^ ((1 : ℝ) / 6)) := htail_le
          _ ≤ (Real.log x / Real.log (2 : ℝ) - 5) * (Real.log (4 : ℝ) * x ^ ((1 : ℝ) / 6)) := by
              have hth0 := Chebyshev.theta_nonneg (x ^ ((1 : ℝ) / 6))
              have hN0 : (0 : ℝ) ≤ ((N - 5 : ℕ) : ℝ) := Nat.cast_nonneg _
              calc
                ((N - 5 : ℕ) : ℝ) * Chebyshev.theta (x ^ ((1 : ℝ) / 6))
                  ≤ ((N - 5 : ℕ) : ℝ) * (Real.log (4 : ℝ) * x ^ ((1 : ℝ) / 6)) :=
                    mul_le_mul_of_nonneg_left hth6 hN0
                _ ≤ (Real.log x / Real.log (2 : ℝ) - 5) * (Real.log (4 : ℝ) * x ^ ((1 : ℝ) / 6)) :=
                    mul_le_mul_of_nonneg_right hN5_le (by positivity)
          _ = (2 * Real.log x - 5 * Real.log (4 : ℝ)) * x ^ ((1 : ℝ) / 6) := by
              have h4 : Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) := by
                have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
                rw [this, Real.log_pow]; ring
              rw [h4]
              field_simp [hlog2pos.ne']
          _ ≤ (3 * x ^ ((1 : ℝ) / 6)) * x ^ ((1 : ℝ) / 6) :=
              mul_le_mul_of_nonneg_right hlog_bound (Real.rpow_nonneg hx0 _)
          _ = 3 * x ^ ((1 : ℝ) / 3) := by rw [mul_assoc, hsq_rpow]
          _ ≤ 3 * (√x / 4) := mul_le_mul_of_nonneg_left hrp3 (by norm_num)
          _ = (3 / 4 : ℝ) * √x := by ring
      linarith
