import Mathlib

private lemma two_mul_pow_six_lt_two_pow (k : ℕ) (hk : 32 ≤ k) :
    2 * (k : ℝ) ^ 6 < (2 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hmR : (32 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hstep1 : ((m + 1 : ℕ) : ℝ) ≤ (33 / 32 : ℝ) * (m : ℝ) := by
      push_cast
      linarith
    have hstep2 : ((m + 1 : ℕ) : ℝ) ^ 6 ≤ ((33 / 32 : ℝ) * (m : ℝ)) ^ 6 := by
      gcongr
    have hstep3 : (33 / 32 : ℝ) ^ 6 ≤ 2 := by norm_num
    have hstep4 : ((m + 1 : ℕ) : ℝ) ^ 6 ≤ 2 * (m : ℝ) ^ 6 := by
      calc
        ((m + 1 : ℕ) : ℝ) ^ 6 ≤ ((33 / 32 : ℝ) * (m : ℝ)) ^ 6 := hstep2
        _ = (33 / 32 : ℝ) ^ 6 * (m : ℝ) ^ 6 := by rw [mul_pow]
        _ ≤ 2 * (m : ℝ) ^ 6 := by gcongr
    calc
      2 * ((m + 1 : ℕ) : ℝ) ^ 6 ≤ 2 * (2 * (m : ℝ) ^ 6) := by linarith
      _ < 2 * (2 : ℝ) ^ m := by linarith
      _ = (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

private lemma exp_add_int (m : ℤ) (x : ℝ) :
    Complex.exp (((2 * Real.pi * ((m : ℝ) * (x + 1)) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * ((m : ℝ) * x) : ℝ) : ℂ) * Complex.I) := by
  have heq :
      (((2 * Real.pi * ((m : ℝ) * (x + 1)) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * ((m : ℝ) * x) : ℝ) : ℂ) * Complex.I) +
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem Conjectures.Cuts.Taskfca5d594a5bc5f5a62552cf4 : (∃ (x1 : ℕ),   ∀ (x2 : ℕ),     x1 ≤ x2 →       have x4 : ℕ := (2 : ℕ) ^ x2;       have x5 : Finset ℕ := {x5 ∈ Finset.range (x4 + (1 : ℕ)) | x4 ≤ (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 ≤ (2 : ℕ) * x4};       have x6 : ℝ → ℂ := fun (x6 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x6) * Complex.I);       have x7 : ℝ → ℂ := fun (x7 : ℝ) => ∑ x8 ∈ x5, ↑(ArithmeticFunction.vonMangoldt x8) * x6 (↑x8 * x7);       have x8 : ℕ := ⌊Real.log ↑x4 ^ (2 : ℕ)⌋₊;       have x9 : ℝ := Real.log ↑x4 ^ (2 : ℕ) / ↑x4;       ∑ x10 ∈ Finset.Icc (1 : ℕ) x8, ∑ x11 ∈ Finset.range (x10 + (1 : ℕ)) with x11.Coprime x10, ∫ (x12 : ℝ) in Set.Ioc (0 : ℝ) (1 : ℝ) ∩ Set.Icc (↑x11 / ↑x10 - x9) (↑x11 / ↑x10 + x9), (x7 x12 ^ (2 : ℕ) * x6 (-↑x4 * x12)).re = ∑ x10 ∈ Finset.Icc (1 : ℕ) x8, ∑ x11 ∈ Finset.range x10 with x11.Coprime x10, ∫ (x12 : ℝ) in -x9..x9, (x7 (↑x11 / ↑x10 + x12) ^ (2 : ℕ) * x6 (-↑x4 * (↑x11 / ↑x10 + x12))).re) := by
  refine ⟨32, fun k hk => ?_⟩
  dsimp only
  let N : ℕ := 2 ^ k
  let W : Finset ℕ := (Finset.range (N + 1)).filter (fun p => N ≤ 3 * p ∧ 3 * p ≤ 2 * N)
  let E : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  let S : ℝ → ℂ := fun t => ∑ p ∈ W, (ArithmeticFunction.vonMangoldt p : ℂ) * E ((p : ℝ) * t)
  let Q : ℕ := Nat.floor (Real.log (N : ℝ) ^ 2)
  let δ : ℝ := Real.log (N : ℝ) ^ 2 / (N : ℝ)
  let g : ℝ → ℝ := fun t => (S t ^ 2 * E (-(N : ℝ) * t)).re
  change (∑ q ∈ Finset.Icc 1 Q,
      ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
        ∫ t in Set.Ioc (0 : ℝ) 1 ∩ Set.Icc ((a : ℝ) / (q : ℝ) - δ) ((a : ℝ) / (q : ℝ) + δ), g t) =
    ∑ q ∈ Finset.Icc 1 Q,
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ∫ β in (-δ)..δ, g ((a : ℝ) / (q : ℝ) + β)
  have hg_cont : Continuous g := by
    dsimp only [g, S, E]
    fun_prop
  have hg_per : ∀ t : ℝ, g (t + 1) = g t := by
    intro t
    dsimp only [g]
    have hS : S (t + 1) = S t := by
      dsimp only [S, E]
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      simpa using exp_add_int (p : ℤ) t
    have hE : E (-(N : ℝ) * (t + 1)) = E (-(N : ℝ) * t) := by
      dsimp only [E]
      simpa using exp_add_int (-(N : ℤ)) t
    rw [hS, hE]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    dsimp only [N]
    positivity
  have hlogN_pos : (1 : ℝ) < Real.log (N : ℝ) := by
    have hlog_eq : Real.log (N : ℝ) = (k : ℝ) * Real.log 2 := by
      dsimp only [N]
      push_cast
      rw [Real.log_pow]
    rw [hlog_eq]
    have hlog2 : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hkR : (32 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hlogN_le : Real.log (N : ℝ) ≤ (k : ℝ) := by
    have hlog_eq : Real.log (N : ℝ) = (k : ℝ) * Real.log 2 := by
      dsimp only [N]
      push_cast
      rw [Real.log_pow]
    rw [hlog_eq]
    have hlog2 : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
    calc
      (k : ℝ) * Real.log 2 ≤ (k : ℝ) * 1 := by gcongr
      _ = (k : ℝ) := mul_one _
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have : 0 < Real.log (N : ℝ) ^ 2 := by nlinarith
    exact div_pos this hN_pos
  have hQ_ge1 : 1 ≤ Q := by
    dsimp only [Q]
    rw [Nat.one_le_floor_iff]
    nlinarith
  have h2δQ : 2 * δ * (Q : ℝ) ^ 2 < 1 := by
    dsimp only [δ]
    have hQ_le : (Q : ℝ) ≤ (k : ℝ) ^ 2 := by
      have h1 : (Q : ℝ) ≤ Real.log (N : ℝ) ^ 2 := Nat.floor_le (sq_nonneg _)
      have h2 : Real.log (N : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith
      exact le_trans h1 h2
    have hnum : 2 * Real.log (N : ℝ) ^ 2 * (Q : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 6 := by
      have hlogsq : Real.log (N : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith
      have hQsq : (Q : ℝ) ^ 2 ≤ ((k : ℝ) ^ 2) ^ 2 := by
        have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
        nlinarith
      have h1 : 2 * Real.log (N : ℝ) ^ 2 * (Q : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 2 * ((k : ℝ) ^ 2) ^ 2 := by
        gcongr
      calc
        2 * Real.log (N : ℝ) ^ 2 * (Q : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 2 * ((k : ℝ) ^ 2) ^ 2 := h1
        _ = 2 * (k : ℝ) ^ 6 := by ring
    have hpow : 2 * (k : ℝ) ^ 6 < (N : ℝ) := by
      dsimp only [N]
      push_cast
      exact two_mul_pow_six_lt_two_pow k hk
    have hlt : 2 * Real.log (N : ℝ) ^ 2 * (Q : ℝ) ^ 2 < (N : ℝ) := lt_of_le_of_lt hnum hpow
    rw [show 2 * (Real.log (N : ℝ) ^ 2 / (N : ℝ)) * (Q : ℝ) ^ 2 =
        (2 * Real.log (N : ℝ) ^ 2 * (Q : ℝ) ^ 2) / (N : ℝ) by ring]
    exact (div_lt_one hN_pos).mpr hlt
  have hδQ : δ * (Q : ℝ) < 1 / 2 := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
    have hQsq : (Q : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith
    have h1 : δ * (Q : ℝ) ≤ δ * (Q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hQsq (le_of_lt hδ_pos)
    linarith
  have hδ_lt_half : δ < 1 / 2 := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge1
    nlinarith
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
  by_cases hqeq : q = 1
  · subst hqeq
    have hf1 : (Finset.range 2).filter (fun a => Nat.Coprime a 1) = {0, 1} := by decide
    have hf2 : (Finset.range 1).filter (fun a => Nat.Coprime a 1) = {0} := by decide
    rw [hf1, hf2, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), Finset.sum_singleton]
    have hset0 : Set.Ioc (0 : ℝ) 1 ∩ Set.Icc ((0 : ℝ) / (1 : ℝ) - δ) ((0 : ℝ) / (1 : ℝ) + δ) =
        Set.Ioc (0 : ℝ) δ := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc, zero_div, zero_sub, zero_add]
      constructor
      · rintro ⟨⟨h0, _⟩, ⟨_, hδ⟩⟩
        exact ⟨h0, hδ⟩
      · rintro ⟨h0, hδ⟩
        exact ⟨⟨h0, by linarith⟩, ⟨by linarith, hδ⟩⟩
    have hset1 : Set.Ioc (0 : ℝ) 1 ∩ Set.Icc ((1 : ℝ) / (1 : ℝ) - δ) ((1 : ℝ) / (1 : ℝ) + δ) =
        Set.Icc (1 - δ) 1 := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc, div_one]
      constructor
      · rintro ⟨⟨_, h1⟩, ⟨h1δ, _⟩⟩
        exact ⟨h1δ, h1⟩
      · rintro ⟨h1δ, h1⟩
        exact ⟨⟨by linarith, h1⟩, ⟨h1δ, by linarith⟩⟩
    rw [show ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = (0 : ℝ) / (1 : ℝ) by norm_num]
    rw [show ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = (1 : ℝ) / (1 : ℝ) by norm_num]
    rw [hset0, hset1]
    rw [← intervalIntegral.integral_of_le (le_of_lt hδ_pos)]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : 1 - δ ≤ 1)]
    have hshift1 : (∫ t in (1 - δ)..1, g t) = ∫ β in (-δ)..0, g β := by
      have hc := intervalIntegral.integral_comp_add_right g (1 : ℝ) (a := -δ) (b := 0)
      have hper_eq : (∫ β in (-δ)..0, g (β + 1)) = ∫ β in (-δ)..0, g β := by
        refine intervalIntegral.integral_congr fun β _ => hg_per β
      rw [hper_eq] at hc
      have ha : -δ + 1 = 1 - δ := by ring
      have hb : (0 : ℝ) + 1 = 1 := by ring
      rw [ha, hb] at hc
      exact hc.symm
    rw [hshift1, add_comm]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-δ) 0)
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 δ)
    rw [hadj]
    simp only [zero_div, zero_add]
  · have hq2 : 2 ≤ q := by omega
    have hfilt : (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q) =
        (Finset.range q).filter (fun a => Nat.Coprime a q) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hlt, hcop⟩
        refine ⟨?_, hcop⟩
        by_contra hge
        have haq : a = q := by omega
        rw [haq] at hcop
        simp [Nat.Coprime] at hcop
        omega
      · rintro ⟨hlt, hcop⟩
        exact ⟨by omega, hcop⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_lt : a < q := (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
    have ha_cop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
    have ha_pos : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0] at ha_cop
      simp [Nat.Coprime] at ha_cop
      omega
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hδ_lt_invq : δ < 1 / (q : ℝ) := by
      have hqQ_R : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
      have hmul : δ * (q : ℝ) < 1 := by
        calc
          δ * (q : ℝ) ≤ δ * (Q : ℝ) := by gcongr
          _ < 1 / 2 := hδQ
          _ < 1 := by norm_num
      exact (lt_div_iff₀ hq_pos).mpr hmul
    have hlow : (0 : ℝ) < (a : ℝ) / (q : ℝ) - δ := by
      have h1 : (1 : ℝ) / (q : ℝ) ≤ (a : ℝ) / (q : ℝ) := by
        have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
        exact div_le_div_of_nonneg_right ha1 (le_of_lt hq_pos)
      linarith
    have hhigh : (a : ℝ) / (q : ℝ) + δ < 1 := by
      have ha_le : (a : ℝ) ≤ (q : ℝ) - 1 := by
        have : a + 1 ≤ q := ha_lt
        have hR : ((a + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
        push_cast at hR
        linarith
      have h1 : (a : ℝ) / (q : ℝ) ≤ 1 - 1 / (q : ℝ) := by
        rw [show (1 : ℝ) - 1 / (q : ℝ) = ((q : ℝ) - 1) / (q : ℝ) by field_simp]
        exact div_le_div_of_nonneg_right ha_le (le_of_lt hq_pos)
      linarith
    have hset : Set.Ioc (0 : ℝ) 1 ∩ Set.Icc ((a : ℝ) / (q : ℝ) - δ) ((a : ℝ) / (q : ℝ) + δ) =
        Set.Icc ((a : ℝ) / (q : ℝ) - δ) ((a : ℝ) / (q : ℝ) + δ) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨⟨by linarith, by linarith⟩, h⟩
    rw [hset, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : (a : ℝ) / (q : ℝ) - δ ≤ (a : ℝ) / (q : ℝ) + δ)]
    have hc := intervalIntegral.integral_comp_add_left g ((a : ℝ) / (q : ℝ)) (a := -δ) (b := δ)
    have hlo : (a : ℝ) / (q : ℝ) + -δ = (a : ℝ) / (q : ℝ) - δ := by ring
    rw [hlo] at hc
    exact hc.symm
