import Mathlib

private noncomputable def taskEFun (x : ℝ) : ℂ :=
  Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I)

private theorem taskEFun_norm (x : ℝ) : ‖taskEFun x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I ((2 : ℝ) * Real.pi * x)

private theorem taskEFun_continuous : Continuous taskEFun := by
  unfold taskEFun
  fun_prop

private theorem taskEFun_conj (x : ℝ) : star (taskEFun x) = taskEFun (-x) := by
  dsimp only [taskEFun]
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem taskEFun_add (x y : ℝ) : taskEFun (x + y) = taskEFun x * taskEFun y := by
  dsimp only [taskEFun]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem taskEFun_periodic : Function.Periodic taskEFun 1 := by
  intro x
  rw [add_comm, taskEFun_add, mul_comm]
  have h1 : taskEFun 1 = 1 := by
    dsimp only [taskEFun]
    have hpow : (↑((2 : ℝ) * Real.pi * 1) * Complex.I : ℂ)
        = ↑(1 : ℤ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hpow]
    exact Complex.exp_int_mul_two_pi_mul_I 1
  rw [h1, mul_one]

private theorem taskEFun_integral_diff (k l : ℕ) :
    intervalIntegral (fun t : ℝ => taskEFun (((k : ℝ) - l) * t)) (0 : ℝ) 1 MeasureTheory.volume
      = if k = l then (1 : ℂ) else 0 := by
  by_cases hkl : k = l
  · subst hkl
    simp [taskEFun]
  · simp only [hkl, ↓reduceIte]
    have hm : ((k : ℝ) - l) ≠ 0 := by
      intro h
      exact hkl (Nat.cast_injective (sub_eq_zero.mp h))
    let c : ℂ := ↑((2 : ℝ) * Real.pi * ((k : ℝ) - l)) * Complex.I
    have hc : c ≠ 0 := by
      refine mul_ne_zero ?_ Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hm)
    let F : ℝ → ℂ := fun t => c⁻¹ * taskEFun (((k : ℝ) - l) * t)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (taskEFun (((k : ℝ) - l) * t)) t := by
      intro t _
      have hlin : HasDerivAt (fun u : ℝ => ↑((2 : ℝ) * Real.pi * ((k : ℝ) - l) * u) * Complex.I) c t := by
        have h1 : HasDerivAt (fun u : ℝ => (2 : ℝ) * Real.pi * ((k : ℝ) - l) * u)
            ((2 : ℝ) * Real.pi * ((k : ℝ) - l)) t := by
          simpa using (hasDerivAt_id t).const_mul ((2 : ℝ) * Real.pi * ((k : ℝ) - l))
        simpa [c] using (h1.ofReal_comp).mul_const Complex.I
      have hexp : HasDerivAt (fun u : ℝ => taskEFun (((k : ℝ) - l) * u))
          (taskEFun (((k : ℝ) - l) * t) * c) t := by
        have hrew : (fun u : ℝ => taskEFun (((k : ℝ) - l) * u))
            = (fun u : ℝ => Complex.exp (↑((2 : ℝ) * Real.pi * ((k : ℝ) - l) * u) * Complex.I)) := by
          ext u
          dsimp only [taskEFun]
          congr 1
          ring_nf
        rw [hrew]
        simpa [taskEFun, mul_assoc] using hlin.cexp
      have hscaled := hexp.const_mul c⁻¹
      have hce : c⁻¹ * (taskEFun (((k : ℝ) - l) * t) * c) = taskEFun (((k : ℝ) - l) * t) := by
        rw [← mul_assoc, mul_comm c⁻¹ _, mul_assoc, inv_mul_cancel₀ hc, mul_one]
      rw [hce] at hscaled
      exact hscaled
    have hcont : Continuous (fun t : ℝ => taskEFun (((k : ℝ) - l) * t)) :=
      taskEFun_continuous.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have h1 : taskEFun (((k : ℝ) - l) * 1) = 1 := by
      dsimp only [taskEFun]
      have hpow : (↑((2 : ℝ) * Real.pi * (((k : ℝ) - l) * 1)) * Complex.I : ℂ)
          = ↑((k : ℤ) - (l : ℤ)) * (2 * ↑Real.pi * Complex.I) := by
        push_cast
        ring
      rw [hpow]
      exact Complex.exp_int_mul_two_pi_mul_I ((k : ℤ) - (l : ℤ))
    have h0 : taskEFun (((k : ℝ) - l) * 0) = 1 := by
      simp [taskEFun]
    have h1' : taskEFun ((k : ℝ) - l) = 1 := by simpa only [mul_one] using h1
    have h0' : taskEFun 0 = 1 := by simpa only [mul_zero] using h0
    dsimp only [F]
    rw [mul_one, mul_zero, h1', h0', sub_self]

private theorem task_continuous_finset_sum {α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {ι : Type*} (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    have hfun : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x
      exact Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem task_intervalIntegrable_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → E)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert i s hi ih =>
    have hfun : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      ext t
      exact Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem task_integral_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → E)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    intervalIntegral (fun t => ∑ i ∈ s, f i t) a b MeasureTheory.volume
      = ∑ i ∈ s, intervalIntegral (f i) a b MeasureTheory.volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfun : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      ext t
      exact Finset.sum_insert hi
    rw [hfun, Finset.sum_insert hi]
    have hfi : IntervalIntegrable (f i) MeasureTheory.volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun t => ∑ j ∈ s, f j t) MeasureTheory.volume a b :=
      task_intervalIntegrable_sum s f a b (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [intervalIntegral.integral_add hfi hfs, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private theorem task_parseval_complex (N : ℕ) (c : ℕ → ℂ) :
    intervalIntegral
        (fun t : ℝ => ‖∑ k ∈ Finset.range (N + 1), c k * taskEFun (k * t)‖ ^ 2)
        (0 : ℝ) 1 MeasureTheory.volume
      = ∑ k ∈ Finset.range (N + 1), ‖c k‖ ^ 2 := by
  let Sfun : ℝ → ℂ := fun t => ∑ k ∈ Finset.range (N + 1), c k * taskEFun (k * t)
  have hsq : ∀ t : ℝ, (‖Sfun t‖ ^ 2 : ℝ)
      = (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
          (c k * star (c l)) * taskEFun (((k : ℝ) - l) * t)).re := by
    intro t
    have hnormSq : ‖Sfun t‖ ^ 2 = (Sfun t * star (Sfun t)).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [hnormSq]
    congr 1
    dsimp only [Sfun]
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [star_mul, taskEFun_conj]
    have harg : (k : ℝ) * t + -((l : ℝ) * t) = ((k : ℝ) - l) * t := by ring
    calc (c k * taskEFun (k * t)) * (taskEFun (-((l : ℝ) * t)) * star (c l))
        = (c k * star (c l)) * (taskEFun (k * t) * taskEFun (-((l : ℝ) * t))) := by ring
      _ = (c k * star (c l)) * taskEFun ((k : ℝ) * t + -((l : ℝ) * t)) := by
          rw [← taskEFun_add]
      _ = (c k * star (c l)) * taskEFun (((k : ℝ) - l) * t) := by rw [harg]
  have hterm_int : ∀ k l : ℕ, IntervalIntegrable
      (fun t : ℝ => (c k * star (c l)) * taskEFun (((k : ℝ) - l) * t))
      MeasureTheory.volume 0 1 := by
    intro k l
    refine Continuous.intervalIntegrable ?_ 0 1
    exact continuous_const.mul (taskEFun_continuous.comp (continuous_const.mul continuous_id))
  have hinner_int : ∀ k ∈ Finset.range (N + 1), IntervalIntegrable
      (fun t : ℝ => ∑ l ∈ Finset.range (N + 1),
        (c k * star (c l)) * taskEFun (((k : ℝ) - l) * t))
      MeasureTheory.volume 0 1 := by
    intro k _
    exact task_intervalIntegrable_sum (Finset.range (N + 1))
      (fun l t => (c k * star (c l)) * taskEFun (((k : ℝ) - l) * t)) 0 1
      fun l _ => hterm_int k l
  have hfun_eq : (fun t : ℝ => ‖Sfun t‖ ^ 2)
      = (fun t : ℝ => (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
          (c k * star (c l)) * taskEFun (((k : ℝ) - l) * t)).re) := funext hsq
  rw [show (fun t : ℝ => ‖∑ k ∈ Finset.range (N + 1), c k * taskEFun (k * t)‖ ^ 2)
      = (fun t : ℝ => ‖Sfun t‖ ^ 2) from rfl, hfun_eq]
  have houter_int : IntervalIntegrable
      (fun t : ℝ => ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        (c k * star (c l)) * taskEFun (((k : ℝ) - l) * t))
      MeasureTheory.volume 0 1 :=
    task_intervalIntegrable_sum (Finset.range (N + 1)) _ 0 1 hinner_int
  have hre : intervalIntegral
      (fun t : ℝ => (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        (c k * star (c l)) * taskEFun (((k : ℝ) - l) * t)).re)
      (0 : ℝ) 1 MeasureTheory.volume
      = (intervalIntegral
        (fun t : ℝ => ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
          (c k * star (c l)) * taskEFun (((k : ℝ) - l) * t))
        (0 : ℝ) 1 MeasureTheory.volume).re := by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.intervalIntegral_comp_comm houter_int
  rw [hre]
  rw [task_integral_finset_sum (Finset.range (N + 1)) _ 0 1 hinner_int]
  have hcalc : ∑ k ∈ Finset.range (N + 1), intervalIntegral
      (fun t : ℝ => ∑ l ∈ Finset.range (N + 1),
        (c k * star (c l)) * taskEFun (((k : ℝ) - l) * t))
      (0 : ℝ) 1 MeasureTheory.volume
      = ∑ k ∈ Finset.range (N + 1), c k * star (c k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [task_integral_finset_sum (Finset.range (N + 1)) _ 0 1 (fun l _ => hterm_int k l)]
    have hrow : ∑ l ∈ Finset.range (N + 1), intervalIntegral
        (fun t : ℝ => (c k * star (c l)) * taskEFun (((k : ℝ) - l) * t))
        (0 : ℝ) 1 MeasureTheory.volume
        = ∑ l ∈ Finset.range (N + 1), (if l = k then c k * star (c l) else 0) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [intervalIntegral.integral_const_mul, taskEFun_integral_diff]
      by_cases h : l = k
      · subst h
        simp
      · have hne : k ≠ l := Ne.symm h
        simp [h, hne]
    rw [hrow, Finset.sum_ite_eq']
    simp [hk]
  rw [hcalc, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem task_arc_disjoint (n : ℕ) (hn : 6 ≤ n) (Q : ℕ)
    (hQ : Q = ⌊(n : ℝ) ^ (2 / 7 : ℝ)⌋₊)
    (q1 q2 a1 a2 : ℕ)
    (hq1 : 1 ≤ q1 ∧ q1 ≤ Q) (hq2 : 1 ≤ q2 ∧ q2 ≤ Q)
    (hcop1 : a1.Coprime q1) (hcop2 : a2.Coprime q2)
    (hne : (q1, a1) ≠ (q2, a2)) :
    Disjoint
      {t : ℝ | |t - (a1 : ℝ) / (q1 : ℝ)| ≤ (Q : ℝ) / ((q1 : ℝ) * (n : ℝ))}
      {t : ℝ | |t - (a2 : ℝ) / (q2 : ℝ)| ≤ (Q : ℝ) / ((q2 : ℝ) * (n : ℝ))} := by
  rw [Set.disjoint_left]
  intro t ht1 ht2
  dsimp only [Set.mem_ofPred_eq] at ht1 ht2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hQ_nonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hQ_le : (Q : ℝ) ≤ (n : ℝ) ^ (2 / 7 : ℝ) := by
    rw [hQ]
    exact Nat.floor_le (by positivity)
  have hpow7 : (2 * (Q : ℝ) ^ 2) ^ (7 : ℕ) < (n : ℝ) ^ (7 : ℕ) := by
    have hQ7 : ((Q : ℝ) ^ 2) ^ (7 : ℕ) ≤ (n : ℝ) ^ (4 : ℕ) := by
      have hpow : (Q : ℝ) ^ 2 ≤ ((n : ℝ) ^ (2 / 7 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hQ_nonneg hQ_le 2
      have hr : (((n : ℝ) ^ (2 / 7 : ℝ)) ^ 2) ^ (7 : ℕ) = (n : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_natCast _ 7, ← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast _ 4]
        congr 1
        norm_num
      exact (pow_le_pow_left₀ (sq_nonneg _) hpow 7).trans_eq hr
    have hn3 : (128 : ℝ) < (n : ℝ) ^ 3 := by
      have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [sq_nonneg (n : ℝ)]
    have h128 : (2 * (Q : ℝ) ^ 2) ^ (7 : ℕ) = 128 * ((Q : ℝ) ^ 2) ^ (7 : ℕ) := by ring
    rw [h128]
    calc 128 * ((Q : ℝ) ^ 2) ^ (7 : ℕ)
        ≤ 128 * (n : ℝ) ^ (4 : ℕ) := mul_le_mul_of_nonneg_left hQ7 (by norm_num)
      _ < (n : ℝ) ^ 3 * (n : ℝ) ^ (4 : ℕ) := mul_lt_mul_of_pos_right hn3 (pow_pos hn_pos 4)
      _ = (n : ℝ) ^ (7 : ℕ) := by ring
  have h2Q2 : 2 * (Q : ℝ) ^ 2 < n := by
    by_contra! hle
    have := pow_le_pow_left₀ hn_pos.le hle 7
    linarith
  have hq1_pos : (0 : ℝ) < q1 := by exact_mod_cast (by omega : 0 < q1)
  have hq2_pos : (0 : ℝ) < q2 := by exact_mod_cast (by omega : 0 < q2)
  have hdiff_ne : (a1 : ℤ) * q2 ≠ a2 * q1 := by
    intro heq
    have heq_nat : a1 * q2 = a2 * q1 := by exact_mod_cast heq
    have hd1 : q1 ∣ a1 * q2 := ⟨a2, by nlinarith⟩
    have hd2 : q2 ∣ a2 * q1 := ⟨a1, by nlinarith⟩
    have hq12 : q1 ∣ q2 := hcop1.symm.dvd_of_dvd_mul_left hd1
    have hq21 : q2 ∣ q1 := hcop2.symm.dvd_of_dvd_mul_left hd2
    have hqq : q1 = q2 := Nat.dvd_antisymm hq12 hq21
    subst hqq
    have haa : a1 = a2 := mul_right_cancel₀ (by omega : q1 ≠ 0) heq_nat
    subst haa
    exact hne rfl
  have hnum_ge : (1 : ℝ) ≤ |(a1 : ℝ) * q2 - a2 * q1| := by
    have hzne : ((a1 : ℤ) * q2 - a2 * q1) ≠ 0 := sub_ne_zero.mpr hdiff_ne
    have hzabs : (1 : ℤ) ≤ |(a1 : ℤ) * q2 - a2 * q1| := Int.one_le_abs hzne
    exact_mod_cast hzabs
  have hcenter : 1 / ((q1 : ℝ) * q2) ≤ |(a1 : ℝ) / q1 - (a2 : ℝ) / q2| := by
    have hrew : (a1 : ℝ) / q1 - (a2 : ℝ) / q2 = ((a1 : ℝ) * q2 - a2 * q1) / (q1 * q2) := by
      field_simp [hq1_pos.ne', hq2_pos.ne']
    rw [hrew, abs_div, abs_of_pos (mul_pos hq1_pos hq2_pos)]
    exact div_le_div_of_nonneg_right hnum_ge (mul_pos hq1_pos hq2_pos).le
  have htri : |(a1 : ℝ) / q1 - (a2 : ℝ) / q2|
      ≤ (Q : ℝ) / (q1 * n) + (Q : ℝ) / (q2 * n) := by
    calc |(a1 : ℝ) / q1 - (a2 : ℝ) / q2|
        = |(t - (a2 : ℝ) / q2) - (t - (a1 : ℝ) / q1)| := by congr 1; ring
      _ ≤ |t - (a2 : ℝ) / q2| + |t - (a1 : ℝ) / q1| := abs_sub _ _
      _ ≤ (Q : ℝ) / (q2 * n) + (Q : ℝ) / (q1 * n) := by linarith
      _ = _ := by ring
  have hrhs : (Q : ℝ) / (q1 * n) + (Q : ℝ) / (q2 * n) < 1 / ((q1 : ℝ) * q2) := by
    have hqsum : (Q : ℝ) * (q1 + q2) ≤ 2 * (Q : ℝ) ^ 2 := by
      have h1 : (q1 : ℝ) ≤ Q := by exact_mod_cast hq1.2
      have h2 : (q2 : ℝ) ≤ Q := by exact_mod_cast hq2.2
      nlinarith
    have hcomb : (Q : ℝ) / (q1 * n) + (Q : ℝ) / (q2 * n)
        = (Q : ℝ) * (q1 + q2) / ((q1 * q2) * n) := by
      field_simp [hq1_pos.ne', hq2_pos.ne', hn_pos.ne']
      ring
    have hrhs2 : 1 / ((q1 : ℝ) * q2) = n / ((q1 * q2) * n) := by
      field_simp [hq1_pos.ne', hq2_pos.ne', hn_pos.ne']
    rw [hcomb, hrhs2]
    exact div_lt_div_of_pos_right (lt_of_le_of_lt hqsum h2Q2) (mul_pos (mul_pos hq1_pos hq2_pos) hn_pos)
  linarith

private theorem task_sum_disjoint_indicator_le {ι : Type*} (s : Finset ι)
    (U : ι → Set ℝ) (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ f t)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (U i) (U j)) (t : ℝ) :
    ∑ i ∈ s, (U i).indicator f t ≤ f t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf t]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    by_cases hti : t ∈ U i
    · have hzero : ∑ j ∈ s, (U j).indicator f t = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : i ≠ j := fun heq => hi (heq ▸ hj)
        have hdj := hdisj i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj) hne
        have hntj : t ∉ U j := Set.disjoint_left.mp hdj hti
        simp [Set.indicator_of_notMem hntj]
      rw [Set.indicator_of_mem hti, hzero, add_zero]
    · rw [Set.indicator_of_notMem hti, zero_add]
      exact ih fun a ha b hb hab =>
        hdisj a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab

private theorem task_harmonic_le (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / m ≤ Real.log N + 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hN0 : N = 0
    · rw [hN0]
      simp
    · have hset : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
      rw [hset, Finset.sum_insert hnot]
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
      have hexp : (N : ℝ) / ((N : ℝ) + 1) ≤ Real.exp (-1 / ((N : ℝ) + 1)) := by
        have := Real.add_one_le_exp (-1 / ((N : ℝ) + 1))
        have heq : -1 / ((N : ℝ) + 1) + 1 = (N : ℝ) / ((N : ℝ) + 1) := by
          field_simp [hN1pos.ne']
          ring
        linarith
      have hlog : Real.log ((N : ℝ) / ((N : ℝ) + 1)) ≤ -1 / ((N : ℝ) + 1) := by
        have := Real.log_le_log (div_pos hNpos hN1pos) hexp
        rwa [Real.log_exp] at this
      rw [Real.log_div hNpos.ne' hN1pos.ne'] at hlog
      have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      have hneg : -1 / ((N : ℝ) + 1) = -(1 / ((N : ℝ) + 1)) := by ring
      rw [hcast]
      rw [hneg] at hlog
      linarith

private theorem task_totient_sq_ge_of_odd {d : ℕ} (hd : 1 ≤ d) (hodd : Odd d) :
    d ≤ d.totient ^ 2 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd1 : d = 1
    · rw [hd1]
      decide
    · have hd2 : 2 ≤ d := by omega
      let p := d.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ d := Nat.minFac_dvd d
      have hpodd : Odd p := hodd.of_dvd_nat hpdvd
      have hp3 : 3 ≤ p := by
        have hp2 := hp.two_le
        by_contra! h
        have : p = 2 := by omega
        rw [this] at hpodd
        exact absurd hpodd (by decide)
      let k := d.factorization p
      have hkpos : 0 < k := hp.factorization_pos_of_dvd (by omega) hpdvd
      let m := d / p ^ k
      have hdecomp : p ^ k * m = d := Nat.ordProj_mul_ordCompl_eq_self d p
      have hcop : Nat.Coprime (p ^ k) m :=
        Nat.Coprime.pow_left k (Nat.coprime_ordCompl hp (by omega))
      have hm_ne : m ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hdecomp
        omega
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm_ne
      have hm_odd : Odd m := hodd.of_dvd_nat ⟨p ^ k, by rw [← hdecomp, mul_comm]⟩
      have hm_lt : m < d := by
        have hpk : 2 ≤ p ^ k := le_trans (by omega) (Nat.le_self_pow hkpos.ne' p)
        nlinarith
      have ihm : m ≤ m.totient ^ 2 := ih m hm_lt hm_pos hm_odd
      have hpk_tot : (p ^ k).totient = p ^ (k - 1) * (p - 1) :=
        Nat.totient_prime_pow hp hkpos
      have hpk_le : p ^ k ≤ (p ^ k).totient ^ 2 := by
        rw [hpk_tot]
        have hp_sq : p ≤ (p - 1) ^ 2 := by
          have hp_eq : p = (p - 1) + 1 := by omega
          have hp1 : 2 ≤ p - 1 := by omega
          nlinarith
        have hpow_le : p ^ (k - 1) ≤ (p ^ (k - 1)) ^ 2 :=
          Nat.le_self_pow (by decide) _
        have hpow_eq : p ^ k = p * p ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, mul_comm]
        rw [hpow_eq]
        calc p * p ^ (k - 1) ≤ (p - 1) ^ 2 * (p ^ (k - 1)) ^ 2 :=
              Nat.mul_le_mul hp_sq hpow_le
          _ = (p ^ (k - 1) * (p - 1)) ^ 2 := by ring
      have htmul := Nat.totient_mul hcop
      rw [← hdecomp, htmul]
      calc p ^ k * m ≤ (p ^ k).totient ^ 2 * m.totient ^ 2 :=
            Nat.mul_le_mul hpk_le ihm
        _ = ((p ^ k).totient * m.totient) ^ 2 := by ring

private theorem task_totient_sq_ge {d : ℕ} (hd : 1 ≤ d) : d ≤ 2 * d.totient ^ 2 := by
  let k := d.factorization 2
  let m := d / 2 ^ k
  have hdecomp : 2 ^ k * m = d := Nat.ordProj_mul_ordCompl_eq_self d 2
  have hcop : Nat.Coprime (2 ^ k) m :=
    Nat.Coprime.pow_left k (Nat.coprime_ordCompl Nat.prime_two (by omega))
  have hm_ne : m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdecomp
    omega
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm_ne
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    by_contra! hm_ne2
    have hdvd2 : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have h2 : ¬ 2 ∣ m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp
      (Nat.coprime_ordCompl Nat.prime_two (by omega))
    exact h2 hdvd2
  have hm_le : m ≤ m.totient ^ 2 := task_totient_sq_ge_of_odd hm_pos hm_odd
  have h2k_le : 2 ^ k ≤ 2 * (2 ^ k).totient ^ 2 := by
    by_cases hk0 : k = 0
    · rw [hk0]
      decide
    · have hkpos : 0 < k := by omega
      rw [Nat.totient_prime_pow Nat.prime_two hkpos]
      simp only [Nat.reduceSub, mul_one]
      have hexp : k ≤ 1 + 2 * (k - 1) := by omega
      calc 2 ^ k ≤ 2 ^ (1 + 2 * (k - 1)) := Nat.pow_le_pow_right (by decide) hexp
        _ = 2 * (2 ^ (k - 1)) ^ 2 := by
            rw [Nat.pow_add, pow_one, mul_comm 2 (k - 1), Nat.pow_mul]
  have htmul := Nat.totient_mul hcop
  rw [← hdecomp, htmul]
  refine le_trans (Nat.mul_le_mul h2k_le hm_le) ?_
  ring_nf
  exact le_rfl

private theorem task_sum_inv_mul_totient_le (Q : ℕ) :
    ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) ≤ 12 := by
  let K := Nat.log 4 Q + 1
  let shell (k : ℕ) : Finset ℕ := Finset.Ico ((4 : ℕ) ^ k) ((4 : ℕ) ^ (k + 1))
  have hcover : Finset.Icc 1 Q ⊆ (Finset.range K).biUnion shell := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdQ : d ≤ Q := (Finset.mem_Icc.mp hd).2
    refine Finset.mem_biUnion.mpr ⟨Nat.log 4 d, Finset.mem_range.mpr ?_, Finset.mem_Ico.mpr ?_⟩
    · have hlog : Nat.log 4 d ≤ Nat.log 4 Q := Nat.log_mono_right hdQ
      omega
    · exact ⟨Nat.pow_log_le_self 4 (by omega), Nat.lt_pow_succ_log_self (by decide) d⟩
  have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint shell := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro d hdi hdj
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hdi
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hdj
    rcases lt_or_gt_of_ne hij with h | h
    · have hpow : 4 ^ (i + 1) ≤ 4 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have hpow : 4 ^ (j + 1) ≤ 4 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hshell : ∀ k : ℕ,
      ∑ d ∈ shell k, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ))
        ≤ 6 * (1 / 2 : ℝ) ^ k := by
    intro k
    have hterm : ∀ d ∈ shell k,
        (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) ≤ 2 / ((8 : ℝ) ^ k) := by
      intro d hd
      obtain ⟨hlo, _⟩ := Finset.mem_Ico.mp hd
      have h4k1 : 1 ≤ (4 : ℕ) ^ k := Nat.one_le_pow k 4 (by decide)
      have hd1 : 1 ≤ d := le_trans h4k1 hlo
      have hd_tot := task_totient_sq_ge hd1
      have h2t : 2 ^ k ≤ 2 * d.totient := by
        have hsq : (2 ^ k) ^ 2 ≤ (2 * d.totient) ^ 2 := by
          calc (2 ^ k) ^ 2 = (4 : ℕ) ^ k := by
                rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_mul, mul_comm, Nat.pow_mul]
            _ ≤ d := hlo
            _ ≤ 2 * d.totient ^ 2 := hd_tot
            _ ≤ (2 * d.totient) ^ 2 := by ring_nf; omega
        by_contra! h
        nlinarith
      have hdR : (4 : ℝ) ^ k ≤ d := by exact_mod_cast hlo
      have h2tR : (2 : ℝ) ^ k ≤ 2 * (d.totient : ℝ) := by exact_mod_cast h2t
      have ht_pos : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd1
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
      have hprod : (8 : ℝ) ^ k ≤ 2 * ((d : ℝ) * (d.totient : ℝ)) := by
        calc (8 : ℝ) ^ k = (4 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
          _ ≤ (d : ℝ) * (2 * (d.totient : ℝ)) := mul_le_mul hdR h2tR (by positivity) hd_pos.le
          _ = 2 * ((d : ℝ) * (d.totient : ℝ)) := by ring
      rw [div_le_div_iff₀ (mul_pos hd_pos ht_pos) (by positivity)]
      linarith
    have hcard : (shell k).card ≤ 3 * 4 ^ k := by
      dsimp only [shell]
      rw [Nat.card_Ico, Nat.pow_succ]
      omega
    have hcardR : ((shell k).card : ℝ) ≤ 3 * (4 : ℝ) ^ k := by exact_mod_cast hcard
    calc ∑ d ∈ shell k, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ))
        ≤ ∑ _d ∈ shell k, (2 / ((8 : ℝ) ^ k)) := Finset.sum_le_sum hterm
      _ = ((shell k).card : ℝ) * (2 / ((8 : ℝ) ^ k)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * (4 : ℝ) ^ k) * (2 / ((8 : ℝ) ^ k)) :=
          mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = 6 * (1 / 2 : ℝ) ^ k := by
          rw [show (8 : ℝ) ^ k = (4 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num]
          have h4ne : (4 : ℝ) ^ k ≠ 0 := by positivity
          calc (3 * (4 : ℝ) ^ k) * (2 / ((4 : ℝ) ^ k * (2 : ℝ) ^ k))
              = 6 * ((4 : ℝ) ^ k / (4 : ℝ) ^ k) * (1 / (2 : ℝ) ^ k) := by ring
            _ = 6 * (1 / 2 : ℝ) ^ k := by rw [div_self h4ne, mul_one, one_div_pow]
  have hgeom : ∑ k ∈ Finset.range K, (6 : ℝ) * (1 / 2 : ℝ) ^ k ≤ 12 := by
    rw [← Finset.mul_sum]
    have hsum : ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k
        = ((1 / 2 : ℝ) ^ K - 1) / ((1 / 2 : ℝ) - 1) :=
      geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) K
    rw [hsum]
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
    have hsimp : ((1 / 2 : ℝ) ^ K - 1) / ((1 / 2 : ℝ) - 1) = 2 - 2 * (1 / 2 : ℝ) ^ K := by ring
    rw [hsimp]
    linarith
  calc ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ))
      ≤ ∑ d ∈ (Finset.range K).biUnion shell,
          (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
    _ = ∑ k ∈ Finset.range K, ∑ d ∈ shell k,
          (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) := Finset.sum_biUnion hdisj
    _ ≤ ∑ k ∈ Finset.range K, (6 : ℝ) * (1 / 2 : ℝ) ^ k := Finset.sum_le_sum fun k _ => hshell k
    _ ≤ 12 := hgeom

private theorem task_prod_primes_totient {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) :
    ((∏ p ∈ T, p).totient : ℝ) = ∏ p ∈ T, ((p : ℝ) - 1) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hps : ∀ r ∈ s, Nat.Prime r := fun r hr => hT r (Finset.mem_insert_of_mem hr)
    have hpp : Nat.Prime p := hT p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ r ∈ s, r) := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      have hrp : r.Prime := hps r hr
      exact (Nat.coprime_primes hpp hrp).mpr fun heq => hp (heq ▸ hr)
    rw [Finset.prod_insert hp, Nat.totient_mul hcop, Nat.totient_prime hpp]
    push_cast
    rw [ih hps, Finset.prod_insert hp]
    have h1 : (1 : ℕ) ≤ p := hpp.pos
    rw [Nat.cast_sub h1]
    simp

private theorem task_prod_primes_dvd {q : ℕ} {T : Finset ℕ} (hT : T ⊆ q.primeFactors) :
    (∏ p ∈ T, p) ∣ q := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hs : s ⊆ q.primeFactors := fun r hr => hT (Finset.mem_insert_of_mem hr)
    have hpp := Nat.prime_of_mem_primeFactors (hT (Finset.mem_insert_self p s))
    have hpdvd : p ∣ q := Nat.dvd_of_mem_primeFactors (hT (Finset.mem_insert_self p s))
    have hcop : Nat.Coprime p (∏ r ∈ s, r) := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      have hpr := Nat.prime_of_mem_primeFactors (hs hr)
      exact (Nat.coprime_primes hpp hpr).mpr fun heq => hp (heq ▸ hr)
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hpdvd (ih hs)

private theorem task_prod_inv_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, f i)⁻¹ = ∏ i ∈ s, (f i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_inv, ih]

private theorem task_sum_inv_totient_le (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ) ≤ 12 * (Real.log Q + 1) := by
  have hq_eq : ∀ q ∈ Finset.Icc 1 Q,
      (1 : ℝ) / (q.totient : ℝ) = ∑ T ∈ q.primeFactors.powerset,
        (1 : ℝ) / ((∏ p ∈ T, p : ℝ) * ((∏ p ∈ T, p).totient : ℝ)) * (1 / ((q / ∏ p ∈ T, p : ℕ) : ℝ)) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqt : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - ((p : ℝ)⁻¹)) := by
      have h := congrArg (Rat.cast (K := ℝ)) (Nat.totient_eq_mul_prod_factors q)
      push_cast at h
      exact h
    have hprod_ne : ∏ p ∈ q.primeFactors, (1 - ((p : ℝ)⁻¹)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    have hinv_tot : (1 : ℝ) / (q.totient : ℝ)
        = (1 / (q : ℝ)) * ∏ p ∈ q.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
      have hprod_eq : ∏ p ∈ q.primeFactors, (1 - ((p : ℝ)⁻¹))⁻¹
          = ∏ p ∈ q.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have hp1' : 1 - ((p : ℝ)⁻¹) ≠ 0 := by
          have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
          linarith
        field_simp [hp0, hp1, hp1']
        ring
      have hpinv : (∏ p ∈ q.primeFactors, (1 - ((p : ℝ)⁻¹)))⁻¹
          = ∏ p ∈ q.primeFactors, (1 - ((p : ℝ)⁻¹))⁻¹ :=
        task_prod_inv_real q.primeFactors (fun p => 1 - (p : ℝ)⁻¹)
      rw [hqt, one_div ((q : ℝ) * _), mul_inv, hpinv, hprod_eq, ← one_div (q : ℝ)]
    rw [hinv_tot, Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTsub : T ⊆ q.primeFactors := Finset.mem_powerset.mp hT
    have hTp : ∀ p ∈ T, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hTsub hp)
    have hdvd : (∏ p ∈ T, p) ∣ q := task_prod_primes_dvd hTsub
    have hd_pos : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp => (hTp p hp).pos
    have hm_pos : 0 < q / ∏ p ∈ T, p := Nat.div_pos (Nat.le_of_dvd hq1 hdvd) hd_pos
    have hqmul : (q : ℝ) = (∏ p ∈ T, p : ℝ) * ((q / ∏ p ∈ T, p : ℕ) : ℝ) := by
      have hnat : (∏ p ∈ T, p) * (q / ∏ p ∈ T, p) = q := Nat.mul_div_cancel' hdvd
      have : ((∏ p ∈ T, p : ℕ) : ℝ) * ((q / ∏ p ∈ T, p : ℕ) : ℝ) = q := by exact_mod_cast hnat
      push_cast at this
      exact this.symm
    have htot := task_prod_primes_totient hTp
    rw [htot, hqmul]
    have hne1 : ∏ p ∈ T, ((p : ℝ) - 1) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hTp p hp).two_le
      linarith
    have hne2 : (∏ p ∈ T, (p : ℝ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hTp p hp).two_le
      linarith
    have hne3 : ((q / ∏ p ∈ T, p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    simp only [one_div]
    push_cast
    rw [← task_prod_inv_real T (fun p => (p : ℝ) - 1)]
    field_simp [hne1, hne2, hne3]
  have hsum_eq : ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)
      = ∑ x ∈ (Finset.Icc 1 Q).sigma (fun q => q.primeFactors.powerset),
          (1 : ℝ) / ((∏ p ∈ x.2, p : ℝ) * ((∏ p ∈ x.2, p).totient : ℝ)) *
            (1 / ((x.1 / ∏ p ∈ x.2, p : ℕ) : ℝ)) := by
    rw [Finset.sum_congr rfl hq_eq]
    exact Finset.sum_sigma' (Finset.Icc 1 Q) (fun q => q.primeFactors.powerset) _
  let Sdom := (Finset.Icc 1 Q).sigma (fun q => q.primeFactors.powerset)
  let f : (Σ q : ℕ, Finset ℕ) → ℕ × ℕ := fun x => (∏ p ∈ x.2, p, x.1 / ∏ p ∈ x.2, p)
  let Tbox := (Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q)
  let g : ℕ × ℕ → ℝ := fun dm => (1 : ℝ) / ((dm.1 : ℝ) * (dm.1.totient : ℝ)) * (1 / (dm.2 : ℝ))
  have hmaps : Finset.image f Sdom ⊆ Tbox := by
    intro dm hdm
    rcases Finset.mem_image.mp hdm with ⟨⟨q, T⟩, hx, rfl⟩
    obtain ⟨hq, hT⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    have hTsub : T ⊆ q.primeFactors := Finset.mem_powerset.mp hT
    have hTp : ∀ p ∈ T, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hTsub hp)
    have hdvd : (∏ p ∈ T, p) ∣ q := task_prod_primes_dvd hTsub
    have hd1 : 1 ≤ ∏ p ∈ T, p := Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (hTp p hp).pos)
    have hdQ : ∏ p ∈ T, p ≤ Q := le_trans (Nat.le_of_dvd hq1 hdvd) hqQ
    have hm1 : 1 ≤ q / ∏ p ∈ T, p := Nat.div_pos (Nat.le_of_dvd hq1 hdvd) hd1
    have hmQ : q / ∏ p ∈ T, p ≤ Q := le_trans (Nat.div_le_self _ _) hqQ
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdQ⟩, Finset.mem_Icc.mpr ⟨hm1, hmQ⟩⟩
  have hinj : Set.InjOn f (Sdom : Set (Σ q : ℕ, Finset ℕ)) := by
    intro ⟨q1, T1⟩ h1 ⟨q2, T2⟩ h2 heq
    obtain ⟨_, hT1⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp h1)
    obtain ⟨_, hT2⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp h2)
    have hdvd1 : (∏ p ∈ T1, p) ∣ q1 := task_prod_primes_dvd (Finset.mem_powerset.mp hT1)
    have hdvd2 : (∏ p ∈ T2, p) ∣ q2 := task_prod_primes_dvd (Finset.mem_powerset.mp hT2)
    have hfe1 : ∏ p ∈ T1, p = ∏ p ∈ T2, p := congrArg Prod.fst heq
    have hfe2 : q1 / ∏ p ∈ T1, p = q2 / ∏ p ∈ T2, p := congrArg Prod.snd heq
    have hq_eq' : q1 = q2 := by
      have h1' : q1 = (∏ p ∈ T1, p) * (q1 / ∏ p ∈ T1, p) := (Nat.mul_div_cancel' hdvd1).symm
      have h2' : (∏ p ∈ T2, p) * (q2 / ∏ p ∈ T2, p) = q2 := Nat.mul_div_cancel' hdvd2
      rw [h1', hfe2, hfe1, h2']
    have hTp1 : ∀ p ∈ T1, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT1 hp)
    have hTp2 : ∀ p ∈ T2, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT2 hp)
    have hT_eq : T1 = T2 := by
      rw [← Nat.primeFactors_prod hTp1, ← Nat.primeFactors_prod hTp2, hfe1]
    subst hq_eq'
    subst hT_eq
    rfl
  have hle_box : ∑ x ∈ Sdom, g (f x) ≤ ∑ dm ∈ Tbox, g dm := by
    refine Finset.sum_le_sum_of_injOn f hinj hmaps (fun _ _ => le_rfl)
      (fun _ _ _ => by dsimp only [g]; positivity)
  have hbox_prod : ∑ dm ∈ Tbox, g dm
      = (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ))) *
          (∑ m ∈ Finset.Icc 1 Q, (1 : ℝ) / m) := by
    dsimp only [Tbox, g]
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
  calc ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)
      = ∑ x ∈ Sdom, g (f x) := by
          rw [hsum_eq]
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp only [g, f]
          push_cast
          rfl
    _ ≤ ∑ dm ∈ Tbox, g dm := hle_box
    _ = (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ))) *
          (∑ m ∈ Finset.Icc 1 Q, (1 : ℝ) / m) := hbox_prod
    _ ≤ 12 * (Real.log Q + 1) := by
        refine mul_le_mul (task_sum_inv_mul_totient_le Q) (task_harmonic_le Q)
          (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)

private theorem task_proper_prime_power_card (n : ℕ) :
    {k ∈ Finset.range (n + 1) | IsPrimePow k ∧ ¬ k.Prime}.card ≤ n.sqrt * Nat.log 2 n := by
  classical
  let box := (Finset.Icc 1 n.sqrt) ×ˢ (Finset.Icc 1 (Nat.log 2 n))
  let powers := box.image (fun z : ℕ × ℕ => z.1 ^ z.2)
  have hsub : {k ∈ Finset.range (n + 1) | IsPrimePow k ∧ ¬ k.Prime} ⊆ powers := by
    intro k hk
    obtain ⟨hr, hpow, hnp⟩ := Finset.mem_filter.mp hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    obtain ⟨a, hal, ha, p, _, he, hp⟩ := (isPrimePow_nat_iff_bounded_log k).mp hpow
    have ha2 : 2 ≤ a := by
      by_contra! h
      have ha1 : a = 1 := by omega
      simp [ha1] at he
      exact hnp (he ▸ hp)
    have hsq : p ^ 2 ≤ n := (Nat.pow_le_pow_right hp.pos ha2).trans (he.symm.le.trans hk_le)
    exact Finset.mem_image.mpr ⟨(p, a), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.pos, Nat.le_sqrt'.mpr hsq⟩,
       Finset.mem_Icc.mpr ⟨by omega, hal.trans (Nat.log_mono_right hk_le)⟩⟩, he.symm⟩
  calc {k ∈ Finset.range (n + 1) | IsPrimePow k ∧ ¬ k.Prime}.card
      ≤ powers.card := Finset.card_le_card hsub
    _ ≤ box.card := Finset.card_image_le
    _ = n.sqrt * Nat.log 2 n := by simp [box]

private noncomputable def taskTrap0 (a b h u : ℝ) : ℝ :=
  max 0 (min 1 (min ((u - a) / h) ((b + h - u) / h)))

private theorem taskTrap0_bounds {a b h : ℝ} (u : ℝ) :
    0 ≤ taskTrap0 a b h u ∧ taskTrap0 a b h u ≤ 1 := by
  dsimp only [taskTrap0]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem taskTrap0_left_zero {a b h u : ℝ} (hh : 0 < h) (hu : u ≤ a) :
    taskTrap0 a b h u = 0 := by
  dsimp only [taskTrap0]
  have h1 : (u - a) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hh.le
  exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) h1))

private theorem taskTrap0_right_zero {a b h u : ℝ} (hh : 0 < h) (hu : b + h ≤ u) :
    taskTrap0 a b h u = 0 := by
  dsimp only [taskTrap0]
  have h1 : (b + h - u) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hh.le
  exact max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) h1))

private theorem taskTrap0_mid_one {a b h u : ℝ} (hh : 0 < h) (hu1 : a + h ≤ u) (hu2 : u ≤ b) :
    taskTrap0 a b h u = 1 := by
  dsimp only [taskTrap0]
  have h1 : 1 ≤ (u - a) / h := (one_le_div hh).mpr (by linarith)
  have h2 : 1 ≤ (b + h - u) / h := (one_le_div hh).mpr (by linarith)
  have hm : 1 ≤ min ((u - a) / h) ((b + h - u) / h) := le_min h1 h2
  rw [min_eq_left hm, max_eq_right zero_le_one]

private theorem taskTrap0_continuous (a b h : ℝ) : Continuous (taskTrap0 a b h) := by
  unfold taskTrap0
  fun_prop

private noncomputable def taskTrapPer (a b h u : ℝ) : ℝ :=
  taskTrap0 a b h (Int.fract u)

private theorem taskTrapPer_periodic (a b h : ℝ) : Function.Periodic (taskTrapPer a b h) 1 := by
  intro u
  dsimp only [taskTrapPer]
  rw [Int.fract_add_one]

private theorem taskTrapPer_continuous {a b h : ℝ} (hh : 0 < h) (ha : 1 / 8 ≤ a)
    (hbh : b + h ≤ 7 / 8) : Continuous (taskTrapPer a b h) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hfr : Int.fract u = 0
  · have hu_fl : u = (⌊u⌋ : ℝ) := by
      have := Int.floor_add_fract u
      linarith
    have hev : taskTrapPer a b h =ᶠ[nhds u] 0 := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds (by linarith : u - 1 / 8 < u) (by linarith : u < u + 1 / 8)) ?_
      intro v hv
      rw [Set.mem_Ioo] at hv
      change taskTrapPer a b h v = 0
      unfold taskTrapPer
      by_cases hle : (⌊u⌋ : ℝ) ≤ v
      · have hv_lt : v < (⌊u⌋ : ℝ) + 1 := by linarith
        have hfl : ⌊v⌋ = ⌊u⌋ := Int.floor_eq_iff.mpr ⟨hle, by exact_mod_cast hv_lt⟩
        have hfv : Int.fract v = v - (⌊u⌋ : ℝ) := by
          dsimp only [Int.fract]
          rw [hfl]
        have hfa : Int.fract v ≤ a := by linarith
        exact taskTrap0_left_zero hh hfa
      · have hlt : v < (⌊u⌋ : ℝ) := lt_of_not_ge hle
        have hle2 : ((⌊u⌋ - 1 : ℤ) : ℝ) ≤ v := by push_cast; linarith
        have hfl : ⌊v⌋ = ⌊u⌋ - 1 := Int.floor_eq_iff.mpr ⟨hle2, by push_cast; linarith⟩
        have hfv : Int.fract v = v - (⌊u⌋ : ℝ) + 1 := by
          dsimp only [Int.fract]
          rw [hfl]
          push_cast
          ring
        have hfb : b + h ≤ Int.fract v := by linarith
        exact taskTrap0_right_zero hh hfb
    exact continuousAt_const.congr hev.symm
  · have hfr_pos : 0 < Int.fract u := lt_of_le_of_ne (Int.fract_nonneg u) (Ne.symm hfr)
    have hfr_lt1 : Int.fract u < 1 := Int.fract_lt_one u
    have hu_lo : (⌊u⌋ : ℝ) < u := by linarith [Int.floor_add_fract u]
    have hu_hi : u < (⌊u⌋ : ℝ) + 1 := by linarith [Int.floor_add_fract u]
    have hev : taskTrapPer a b h =ᶠ[nhds u] (fun v => taskTrap0 a b h (v - (⌊u⌋ : ℝ))) := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds hu_lo hu_hi) ?_
      intro v hv
      rw [Set.mem_Ioo] at hv
      have hfl : ⌊v⌋ = ⌊u⌋ := Int.floor_eq_iff.mpr ⟨hv.1.le, by exact_mod_cast hv.2⟩
      unfold taskTrapPer
      dsimp only [Int.fract]
      rw [hfl]
    have hcont : ContinuousAt (fun v => taskTrap0 a b h (v - (⌊u⌋ : ℝ))) u :=
      ((taskTrap0_continuous a b h).comp (continuous_id.sub continuous_const)).continuousAt
    exact hcont.congr hev.symm

private noncomputable def taskTrapCircle (a b h : ℝ) : AddCircle (1 : ℝ) → ℂ :=
  Quotient.lift (fun u : ℝ => (taskTrapPer a b h u : ℂ)) (by
    intro u v huv
    change QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ)) u v at huv
    rw [QuotientAddGroup.leftRel_apply] at huv
    rcases AddSubgroup.mem_zmultiples_iff.mp huv with ⟨m, hm⟩
    have huv' : v = u + (m : ℝ) * 1 := by
      have : (m : ℝ) * 1 = -u + v := by simpa [zsmul_eq_mul] using hm
      linarith
    rw [huv', (taskTrapPer_periodic a b h).int_mul m] )

private theorem taskTrapCircle_continuous {a b h : ℝ} (hh : 0 < h) (ha : 1 / 8 ≤ a)
    (hbh : b + h ≤ 7 / 8) : Continuous (taskTrapCircle a b h) :=
  (Complex.continuous_ofReal.comp (taskTrapPer_continuous hh ha hbh)).quotient_lift _

private theorem taskTrap_fourier_coeff_bounds {a b h : ℝ} (hh : 0 < h) (ha : 1 / 8 ≤ a)
    (hab : a + h ≤ b) (hbh : b + h ≤ 7 / 8) :
    haveI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let c := fourierCoeff (taskTrapCircle a b h)
    (‖c 0‖ ≤ 1) ∧
    (∀ s : ℤ, s ≠ 0 → ‖c s‖ ≤ 1 / (Real.pi * |(s : ℝ)|) ∧
      ‖c s‖ ≤ 1 / (Real.pi ^ 2 * h * (s : ℝ) ^ 2)) := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  intro c
  have htrap_eq : ∀ u ∈ Set.Icc (0 : ℝ) 1, taskTrapCircle a b h (u : AddCircle (1 : ℝ)) = (taskTrap0 a b h u : ℂ) := by
    intro u hu
    change (taskTrapPer a b h u : ℂ) = (taskTrap0 a b h u : ℂ)
    congr 1
    dsimp only [taskTrapPer]
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · rw [Int.fract_one, taskTrap0_left_zero hh (by linarith), taskTrap0_right_zero hh (by linarith)]
    · rw [Int.fract_eq_self.mpr ⟨hu.1, hu1⟩]
  have hc_int : ∀ s : ℤ,
      c s = intervalIntegral (fun u : ℝ => taskEFun (-(s : ℝ) * u) * (taskTrap0 a b h u : ℂ))
          (0 : ℝ) 1 MeasureTheory.volume := by
    intro s
    dsimp only [c]
    rw [fourierCoeff_eq_intervalIntegral _ s 0]
    simp only [one_div, inv_one, one_smul, zero_add]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    rw [smul_eq_mul, htrap_eq u hu]
    congr 1
    rw [fourier_coe_apply]
    dsimp only [taskEFun]
    congr 1
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · rw [hc_int 0]
    have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) 1,
        ‖taskEFun (-(0 : ℝ) * u) * (taskTrap0 a b h u : ℂ)‖ ≤ (1 : ℝ) := by
      intro u _
      rw [norm_mul, taskEFun_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hbd := taskTrap0_bounds (a := a) (b := b) (h := h) u
      rw [abs_of_nonneg hbd.1]
      exact hbd.2
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    simpa using hnorm
  · intro s hs
    have hsR : (s : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hs
    let k : ℂ := ↑(-(2 : ℝ) * Real.pi * (s : ℝ)) * Complex.I
    have hk_ne : k ≠ 0 := by
      refine mul_ne_zero ?_ Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hsR)
    have hknorm : ‖k‖ = 2 * Real.pi * |(s : ℝ)| := by
      dsimp only [k]
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
      rw [abs_of_neg (by norm_num : -(2 : ℝ) < 0), abs_of_pos Real.pi_pos]
      ring
    let F1 : ℝ → ℂ := fun u => taskEFun (-(s : ℝ) * u) / k
    let F2 : ℝ → ℂ := fun u => taskEFun (-(s : ℝ) * u) / k ^ 2
    have hderiv_e : ∀ u : ℝ, HasDerivAt (fun x : ℝ => taskEFun (-(s : ℝ) * x))
        (taskEFun (-(s : ℝ) * u) * k) u := by
      intro u
      have hlin : HasDerivAt (fun x : ℝ => ↑((2 : ℝ) * Real.pi * (-(s : ℝ) * x)) * Complex.I) k u := by
        have h1 : HasDerivAt (fun x : ℝ => (2 : ℝ) * Real.pi * (-(s : ℝ) * x))
            (-(2 : ℝ) * Real.pi * (s : ℝ)) u := by
          have h0 := (hasDerivAt_id u).const_mul (-(2 : ℝ) * Real.pi * (s : ℝ))
          convert h0 using 1
          · ext x; simp only [id]; ring
          · simp
        simpa [k] using (h1.ofReal_comp).mul_const Complex.I
      exact hlin.cexp
    have hderiv_F1 : ∀ u : ℝ, HasDerivAt F1 (taskEFun (-(s : ℝ) * u)) u := by
      intro u
      have h := (hderiv_e u).div_const k
      convert h using 1
      field_simp [hk_ne]
    have hderiv_F2 : ∀ u : ℝ, HasDerivAt F2 (F1 u) u := by
      intro u
      have h := (hderiv_e u).div_const (k ^ 2)
      convert h using 1
      dsimp only [F1]
      field_simp [hk_ne]
    have hcont_e : Continuous (fun u : ℝ => taskEFun (-(s : ℝ) * u)) :=
      taskEFun_continuous.comp (continuous_const.mul continuous_id)
    have hcont_F1 : Continuous F1 := hcont_e.div_const k
    have hcont_trap : Continuous (fun u : ℝ => taskEFun (-(s : ℝ) * u) * (taskTrap0 a b h u : ℂ)) :=
      hcont_e.mul (Complex.continuous_ofReal.comp (taskTrap0_continuous a b h))
    have h0a : intervalIntegral (fun u : ℝ => taskEFun (-(s : ℝ) * u) * (taskTrap0 a b h u : ℂ))
        0 a MeasureTheory.volume = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun u hu => ?_,
          intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ a)] at hu
      rw [taskTrap0_left_zero hh hu.2, Complex.ofReal_zero, mul_zero]
    have hbh1 : intervalIntegral (fun u : ℝ => taskEFun (-(s : ℝ) * u) * (taskTrap0 a b h u : ℂ))
        (b + h) 1 MeasureTheory.volume = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun u hu => ?_,
          intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le (by linarith : b + h ≤ 1)] at hu
      rw [taskTrap0_right_zero hh hu.1, Complex.ofReal_zero, mul_zero]
    have haah : intervalIntegral (fun u : ℝ => taskEFun (-(s : ℝ) * u) * (taskTrap0 a b h u : ℂ))
        a (a + h) MeasureTheory.volume
        = F1 (a + h) - (1 / (h : ℂ)) * intervalIntegral F1 a (a + h) MeasureTheory.volume := by
      have hcon : intervalIntegral (fun u : ℝ => taskEFun (-(s : ℝ) * u) * (taskTrap0 a b h u : ℂ))
          a (a + h) MeasureTheory.volume
          = intervalIntegral (fun u : ℝ => (((u - a) / h : ℝ) : ℂ) * taskEFun (-(s : ℝ) * u))
              a (a + h) MeasureTheory.volume := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le (by linarith)] at hu
        rw [mul_comm]
        congr 2
        dsimp only [taskTrap0]
        have h1 : 0 ≤ (u - a) / h := div_nonneg (by linarith [hu.1]) hh.le
        have h2 : (u - a) / h ≤ 1 := (div_le_one hh).mpr (by linarith [hu.2])
        have h3 : 1 ≤ (b + h - u) / h := (one_le_div hh).mpr (by linarith [hu.2, hab])
        rw [min_eq_left (le_trans h2 h3), min_eq_right h2, max_eq_right h1]
      rw [hcon]
      have hlin : ∀ u ∈ Set.uIcc a (a + h),
          HasDerivAt (fun x : ℝ => (((x - a) / h : ℝ) : ℂ)) ((1 / h : ℝ) : ℂ) u := by
        intro u _
        have h0 : HasDerivAt (fun x : ℝ => (x - a) / h) (1 / h) u := by
          simpa using ((hasDerivAt_id u).sub_const a).div_const h
        exact h0.ofReal_comp
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hlin
        (fun u _ => hderiv_F1 u) intervalIntegrable_const (hcont_e.intervalIntegrable a (a + h))
      rw [hibp]
      have hbd1 : ((((a + h - a) / h : ℝ) : ℂ)) = 1 := by
        have : (a + h - a) / h = 1 := by rw [add_sub_cancel_left, div_self hh.ne']
        rw [this, Complex.ofReal_one]
      have hbd0 : ((((a - a) / h : ℝ) : ℂ)) = 0 := by simp
      rw [hbd1, hbd0, one_mul, zero_mul, sub_zero, intervalIntegral.integral_const_mul]
      push_cast
      rfl
    have hahb : intervalIntegral (fun u : ℝ => taskEFun (-(s : ℝ) * u) * (taskTrap0 a b h u : ℂ))
        (a + h) b MeasureTheory.volume = F1 b - F1 (a + h) := by
      have hcon : intervalIntegral (fun u : ℝ => taskEFun (-(s : ℝ) * u) * (taskTrap0 a b h u : ℂ))
          (a + h) b MeasureTheory.volume
          = intervalIntegral (fun u : ℝ => taskEFun (-(s : ℝ) * u)) (a + h) b MeasureTheory.volume := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hab] at hu
        rw [taskTrap0_mid_one hh hu.1 hu.2, Complex.ofReal_one, mul_one]
      rw [hcon, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv_F1 u)
        (hcont_e.intervalIntegrable _ _)]
    have hbbh : intervalIntegral (fun u : ℝ => taskEFun (-(s : ℝ) * u) * (taskTrap0 a b h u : ℂ))
        b (b + h) MeasureTheory.volume
        = (1 / (h : ℂ)) * intervalIntegral F1 b (b + h) MeasureTheory.volume - F1 b := by
      have hcon : intervalIntegral (fun u : ℝ => taskEFun (-(s : ℝ) * u) * (taskTrap0 a b h u : ℂ))
          b (b + h) MeasureTheory.volume
          = intervalIntegral (fun u : ℝ => (((b + h - u) / h : ℝ) : ℂ) * taskEFun (-(s : ℝ) * u))
              b (b + h) MeasureTheory.volume := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le (by linarith)] at hu
        rw [mul_comm]
        congr 2
        dsimp only [taskTrap0]
        have h1 : 0 ≤ (b + h - u) / h := div_nonneg (by linarith [hu.2]) hh.le
        have h2 : (b + h - u) / h ≤ 1 := (div_le_one hh).mpr (by linarith [hu.1])
        have h3 : 1 ≤ (u - a) / h := (one_le_div hh).mpr (by linarith [hu.1, hab])
        rw [min_eq_right (le_trans h2 h3), min_eq_right h2, max_eq_right h1]
      rw [hcon]
      have hlin : ∀ u ∈ Set.uIcc b (b + h),
          HasDerivAt (fun x : ℝ => (((b + h - x) / h : ℝ) : ℂ)) ((-1 / h : ℝ) : ℂ) u := by
        intro u _
        have h0 : HasDerivAt (fun x : ℝ => (b + h - x) / h) (-1 / h) u := by
          have hsub := ((hasDerivAt_const u (b + h)).sub (hasDerivAt_id u)).div_const h
          convert hsub using 1
          · ext x; simp only [Pi.sub_apply, id]
          · ring
        exact h0.ofReal_comp
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hlin
        (fun u _ => hderiv_F1 u) intervalIntegrable_const (hcont_e.intervalIntegrable b (b + h))
      rw [hibp]
      have hbd1 : ((((b + h - (b + h)) / h : ℝ) : ℂ)) = 0 := by simp
      have hbd0 : ((((b + h - b) / h : ℝ) : ℂ)) = 1 := by
        have : (b + h - b) / h = 1 := by rw [add_sub_cancel_left, div_self hh.ne']
        rw [this, Complex.ofReal_one]
      rw [hbd1, hbd0, zero_mul, one_mul, zero_sub, intervalIntegral.integral_const_mul]
      have hneg : ((-1 / h : ℝ) : ℂ) = -(1 / (h : ℂ)) := by push_cast; ring
      rw [hneg]
      ring
    have hsplit : c s
        = (1 / (h : ℂ)) * intervalIntegral F1 b (b + h) MeasureTheory.volume
          - (1 / (h : ℂ)) * intervalIntegral F1 a (a + h) MeasureTheory.volume := by
      rw [hc_int s]
      have hI : ∀ x y : ℝ, IntervalIntegrable
          (fun u : ℝ => taskEFun (-(s : ℝ) * u) * (taskTrap0 a b h u : ℂ))
          MeasureTheory.volume x y := fun x y => hcont_trap.intervalIntegrable x y
      rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 a) (hI a 1)]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hI a (a + h)) (hI (a + h) 1)]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hI (a + h) b) (hI b 1)]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hI b (b + h)) (hI (b + h) 1)]
      rw [h0a, hbh1, haah, hahb, hbbh]
      ring
    have hF1_norm : ∀ u : ℝ, ‖F1 u‖ = 1 / (2 * Real.pi * |(s : ℝ)|) := by
      intro u
      dsimp only [F1]
      rw [norm_div, taskEFun_norm, hknorm]
    have hB1_piece : ∀ x : ℝ,
        ‖intervalIntegral F1 x (x + h) MeasureTheory.volume‖ ≤ h / (2 * Real.pi * |(s : ℝ)|) := by
      intro x
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (fun u _ => (hF1_norm u).le) (a := x) (b := x + h)
      simpa [add_sub_cancel_left, abs_of_pos hh, div_eq_mul_inv, mul_comm, mul_assoc] using hbd
    have hbnd1 : ‖c s‖ ≤ 1 / (Real.pi * |(s : ℝ)|) := by
      rw [hsplit]
      have hnorm1 : ‖(1 / (h : ℂ)) * intervalIntegral F1 b (b + h) MeasureTheory.volume‖
          ≤ 1 / (2 * Real.pi * |(s : ℝ)|) := by
        rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hh.le]
        calc (1 / h) * ‖intervalIntegral F1 b (b + h) MeasureTheory.volume‖
            ≤ (1 / h) * (h / (2 * Real.pi * |(s : ℝ)|)) :=
              mul_le_mul_of_nonneg_left (hB1_piece b) (by positivity)
          _ = 1 / (2 * Real.pi * |(s : ℝ)|) := by field_simp [hh.ne']
      have hnorm2 : ‖(1 / (h : ℂ)) * intervalIntegral F1 a (a + h) MeasureTheory.volume‖
          ≤ 1 / (2 * Real.pi * |(s : ℝ)|) := by
        rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hh.le]
        calc (1 / h) * ‖intervalIntegral F1 a (a + h) MeasureTheory.volume‖
            ≤ (1 / h) * (h / (2 * Real.pi * |(s : ℝ)|)) :=
              mul_le_mul_of_nonneg_left (hB1_piece a) (by positivity)
          _ = 1 / (2 * Real.pi * |(s : ℝ)|) := by field_simp [hh.ne']
      calc ‖(1 / (h : ℂ)) * intervalIntegral F1 b (b + h) MeasureTheory.volume
            - (1 / (h : ℂ)) * intervalIntegral F1 a (a + h) MeasureTheory.volume‖
          ≤ ‖(1 / (h : ℂ)) * intervalIntegral F1 b (b + h) MeasureTheory.volume‖
            + ‖(1 / (h : ℂ)) * intervalIntegral F1 a (a + h) MeasureTheory.volume‖ := norm_sub_le _ _
        _ ≤ 1 / (2 * Real.pi * |(s : ℝ)|) + 1 / (2 * Real.pi * |(s : ℝ)|) := add_le_add hnorm1 hnorm2
        _ = 1 / (Real.pi * |(s : ℝ)|) := by ring
    have hF2_norm : ∀ u : ℝ, ‖F2 u‖ = 1 / (4 * Real.pi ^ 2 * (s : ℝ) ^ 2) := by
      intro u
      dsimp only [F2]
      rw [norm_div, taskEFun_norm, norm_pow, hknorm]
      have hsq : |(s : ℝ)| ^ 2 = (s : ℝ) ^ 2 := sq_abs _
      calc 1 / (2 * Real.pi * |(s : ℝ)|) ^ 2
          = 1 / (4 * Real.pi ^ 2 * |(s : ℝ)| ^ 2) := by ring
        _ = 1 / (4 * Real.pi ^ 2 * (s : ℝ) ^ 2) := by rw [hsq]
    have hB2_piece : ∀ x : ℝ,
        ‖intervalIntegral F1 x (x + h) MeasureTheory.volume‖
          ≤ 2 / (4 * Real.pi ^ 2 * (s : ℝ) ^ 2) := by
      intro x
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv_F2 u)
        (hcont_F1.intervalIntegrable x (x + h))]
      calc ‖F2 (x + h) - F2 x‖ ≤ ‖F2 (x + h)‖ + ‖F2 x‖ := norm_sub_le _ _
        _ = 1 / (4 * Real.pi ^ 2 * (s : ℝ) ^ 2) + 1 / (4 * Real.pi ^ 2 * (s : ℝ) ^ 2) := by
            rw [hF2_norm, hF2_norm]
        _ = 2 / (4 * Real.pi ^ 2 * (s : ℝ) ^ 2) := by ring
    have hbnd2 : ‖c s‖ ≤ 1 / (Real.pi ^ 2 * h * (s : ℝ) ^ 2) := by
      rw [hsplit]
      have hpiece : ∀ x : ℝ, ‖(1 / (h : ℂ)) * intervalIntegral F1 x (x + h) MeasureTheory.volume‖
          ≤ 1 / (2 * Real.pi ^ 2 * h * (s : ℝ) ^ 2) := by
        intro x
        rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hh.le]
        calc (1 / h) * ‖intervalIntegral F1 x (x + h) MeasureTheory.volume‖
            ≤ (1 / h) * (2 / (4 * Real.pi ^ 2 * (s : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left (hB2_piece x) (by positivity)
          _ = 1 / (2 * Real.pi ^ 2 * h * (s : ℝ) ^ 2) := by ring
      calc ‖(1 / (h : ℂ)) * intervalIntegral F1 b (b + h) MeasureTheory.volume
            - (1 / (h : ℂ)) * intervalIntegral F1 a (a + h) MeasureTheory.volume‖
          ≤ ‖(1 / (h : ℂ)) * intervalIntegral F1 b (b + h) MeasureTheory.volume‖
            + ‖(1 / (h : ℂ)) * intervalIntegral F1 a (a + h) MeasureTheory.volume‖ := norm_sub_le _ _
        _ ≤ 1 / (2 * Real.pi ^ 2 * h * (s : ℝ) ^ 2) + 1 / (2 * Real.pi ^ 2 * h * (s : ℝ) ^ 2) := by
            exact add_le_add (hpiece b) (hpiece a)
        _ = 1 / (Real.pi ^ 2 * h * (s : ℝ) ^ 2) := by ring
    exact ⟨hbnd1, hbnd2⟩

private theorem taskTrap_fourier_approx {a b h : ℝ} (hh : 0 < h) (ha : 1 / 8 ≤ a)
    (hab : a + h ≤ b) (hbh : b + h ≤ 7 / 8) (H : ℕ) (hH : 1 ≤ H) :
    ∃ c : ℤ → ℂ,
      (∑ s ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), ‖c s‖ ≤ 1 + (2 / Real.pi) * (Real.log H + 1)) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1,
        ‖(taskTrap0 a b h u : ℂ)
          - ∑ s ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), c s * taskEFun ((s : ℝ) * u)‖
          ≤ 2 / (Real.pi ^ 2 * h * (H : ℝ))) := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let c := fourierCoeff (taskTrapCircle a b h)
  refine ⟨c, ?_, ?_⟩
  obtain ⟨hc0, hcs⟩ := taskTrap_fourier_coeff_bounds hh ha hab hbh
  · have hpos_bound : ∑ m ∈ Finset.Icc 1 H, ‖c (m : ℤ)‖ ≤ (1 / Real.pi) * (Real.log H + 1) := by
      calc ∑ m ∈ Finset.Icc 1 H, ‖c (m : ℤ)‖
          ≤ ∑ m ∈ Finset.Icc 1 H, (1 / (Real.pi * (m : ℝ))) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hne : (m : ℤ) ≠ 0 := by omega
            have hb := (hcs (m : ℤ) hne).1
            simpa [abs_of_nonneg (Nat.cast_nonneg m : 0 ≤ (m : ℝ))] using hb
        _ = (1 / Real.pi) * ∑ m ∈ Finset.Icc 1 H, (1 : ℝ) / m := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
        _ ≤ (1 / Real.pi) * (Real.log H + 1) :=
            mul_le_mul_of_nonneg_left (task_harmonic_le H) (by positivity)
    have hneg_bound : ∑ m ∈ Finset.Icc 1 H, ‖c (-(m : ℤ))‖ ≤ (1 / Real.pi) * (Real.log H + 1) := by
      calc ∑ m ∈ Finset.Icc 1 H, ‖c (-(m : ℤ))‖
          ≤ ∑ m ∈ Finset.Icc 1 H, (1 / (Real.pi * (m : ℝ))) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hne : -(m : ℤ) ≠ 0 := by omega
            have hb := (hcs (-(m : ℤ)) hne).1
            simpa [abs_neg, abs_of_nonneg (Nat.cast_nonneg m : 0 ≤ (m : ℝ))] using hb
        _ = (1 / Real.pi) * ∑ m ∈ Finset.Icc 1 H, (1 : ℝ) / m := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
        _ ≤ (1 / Real.pi) * (Real.log H + 1) :=
            mul_le_mul_of_nonneg_left (task_harmonic_le H) (by positivity)
    have hsplit : ∑ s ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), ‖c s‖
        = ‖c 0‖ + ∑ m ∈ Finset.Icc 1 H, ‖c (m : ℤ)‖ + ∑ m ∈ Finset.Icc 1 H, ‖c (-(m : ℤ))‖ := by
      have hset : Finset.Icc (-(H : ℤ)) (H : ℤ)
          = insert 0 ((Finset.Icc 1 H).image (fun m : ℕ => (m : ℤ)) ∪
              (Finset.Icc 1 H).image (fun m : ℕ => -(m : ℤ))) := by
        ext s
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        constructor
        · intro ⟨hs1, hs2⟩
          rcases lt_trichotomy s 0 with hneg | rfl | hpos
          · right; right; exact ⟨(-s).toNat, ⟨by omega, by omega⟩, by omega⟩
          · left; rfl
          · right; left; exact ⟨s.toNat, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨m, ⟨hm1, hm2⟩, rfl⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩) <;> omega
      have h0not : (0 : ℤ) ∉ (Finset.Icc 1 H).image (fun m : ℕ => (m : ℤ)) ∪
          (Finset.Icc 1 H).image (fun m : ℕ => -(m : ℤ)) := by
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
        rintro (⟨m, ⟨hm1, _⟩, heq⟩ | ⟨m, ⟨hm1, _⟩, heq⟩) <;> omega
      have hdisj : Disjoint ((Finset.Icc 1 H).image (fun m : ℕ => (m : ℤ)))
          ((Finset.Icc 1 H).image (fun m : ℕ => -(m : ℤ))) := by
        rw [Finset.disjoint_left]
        simp only [Finset.mem_image, Finset.mem_Icc]
        rintro s ⟨m1, ⟨hm1, _⟩, rfl⟩ ⟨m2, ⟨hm2, _⟩, heq⟩
        omega
      rw [hset, Finset.sum_insert h0not, Finset.sum_union hdisj,
          Finset.sum_image (fun a _ b _ h => by omega),
          Finset.sum_image (fun a _ b _ h => by omega)]
      ring
    rw [hsplit]
    have : (1 / Real.pi) * (Real.log H + 1) + (1 / Real.pi) * (Real.log H + 1)
        = (2 / Real.pi) * (Real.log H + 1) := by ring
    linarith
  · obtain ⟨hc0, hcs⟩ := taskTrap_fourier_coeff_bounds hh ha hab hbh
    have hsumb : Summable c := by
      have hmaj : Summable (fun s : ℤ => (1 / (Real.pi ^ 2 * h) + ‖c 0‖) * (1 / ((s : ℝ) ^ 2 + 1) * 2)) := by
        have hbase : Summable (fun s : ℤ => (1 : ℝ) / ((s : ℝ) ^ 2)) :=
          Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)
        have hzero : Summable (fun s : ℤ => if s = 0 then (1 : ℝ) else 0) :=
          (hasSum_single (0 : ℤ) (fun _ hne => if_neg hne)).summable
        have hcomp : Summable (fun s : ℤ => (1 : ℝ) / ((s : ℝ) ^ 2 + 1)) := by
          refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun s => ?_) (hzero.add hbase)
          by_cases hs0 : s = 0
          · subst hs0; norm_num
          · simp only [hs0, ↓reduceIte, zero_add]
            refine one_div_le_one_div_of_le (by positivity) (by linarith)
        exact ((hcomp.mul_right 2).mul_left _)
      refine Summable.of_norm_bounded hmaj fun s => ?_
      by_cases hs0 : s = 0
      · subst hs0
        simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_add, div_one]
        have : 0 ≤ 1 / (Real.pi ^ 2 * h) := by positivity
        nlinarith [norm_nonneg (c 0)]
      · have hs_ge : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by
          have h1 : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast Int.one_le_abs hs0
          nlinarith [sq_abs (s : ℝ)]
        have h2 : (s : ℝ) ^ 2 + 1 ≤ 2 * (s : ℝ) ^ 2 := by linarith
        have hb := (hcs s hs0).2
        calc ‖c s‖ ≤ 1 / (Real.pi ^ 2 * h * (s : ℝ) ^ 2) := hb
          _ = (1 / (Real.pi ^ 2 * h)) * (1 / (s : ℝ) ^ 2) := by ring
          _ ≤ (1 / (Real.pi ^ 2 * h) + ‖c 0‖) * (1 / ((s : ℝ) ^ 2 + 1) * 2) := by
              have hinv : 1 / (s : ℝ) ^ 2 ≤ 1 / ((s : ℝ) ^ 2 + 1) * 2 := by
                rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
                linarith
              refine mul_le_mul (by linarith [norm_nonneg (c 0)]) hinv (by positivity) (by positivity)
    let fC : C(AddCircle (1 : ℝ), ℂ) := ⟨taskTrapCircle a b h, taskTrapCircle_continuous hh ha hbh⟩
    have hhasSum := hasSum_fourier_series_of_summable (f := fC) hsumb
    intro u hu
    have hhasSum_u : HasSum (fun s : ℤ => c s * taskEFun ((s : ℝ) * u)) (taskTrap0 a b h u : ℂ) := by
      have h1 : HasSum (fun s => (fourierCoeff (⇑fC) s • fourier s) (u : AddCircle (1 : ℝ)))
          (fC (u : AddCircle (1 : ℝ))) :=
        hhasSum.map
          (AddMonoidHom.mk' (fun k : C(AddCircle (1 : ℝ), ℂ) => k (u : AddCircle (1 : ℝ)))
            (fun _ _ => rfl))
          (continuous_eval_const (u : AddCircle (1 : ℝ)))
      have hval : fC (u : AddCircle (1 : ℝ)) = (taskTrap0 a b h u : ℂ) := by
        change taskTrapCircle a b h (u : AddCircle (1 : ℝ)) = (taskTrap0 a b h u : ℂ)
        change (taskTrapPer a b h u : ℂ) = (taskTrap0 a b h u : ℂ)
        congr 1
        dsimp only [taskTrapPer]
        rcases eq_or_lt_of_le hu.2 with rfl | hu1
        · rw [Int.fract_one, taskTrap0_left_zero hh (by linarith), taskTrap0_right_zero hh (by linarith)]
        · rw [Int.fract_eq_self.mpr ⟨hu.1, hu1⟩]
      rw [hval] at h1
      have hc_eq : ∀ s : ℤ, fourierCoeff (⇑fC) s = c s := fun _ => rfl
      refine h1.congr_fun fun s => ?_
      simp only [ContinuousMap.smul_apply, smul_eq_mul, fourier_coe_apply, hc_eq]
      congr 1
      dsimp only [taskEFun]
      congr 1
      push_cast
      ring
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hlim : Filter.Tendsto (fun T : Finset ℤ => ∑ s ∈ T, c s * taskEFun ((s : ℝ) * u))
        Filter.atTop (nhds (taskTrap0 a b h u : ℂ)) := hhasSum_u
    obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.mp hlim ε hε
    let M : ℕ := max H (T0.sup Int.natAbs)
    let TM := Finset.Icc (-(M : ℤ)) (M : ℤ)
    have hsub : T0 ⊆ TM := by
      intro s hsT
      have hle : s.natAbs ≤ M := le_trans (Finset.le_sup hsT) (le_max_right H _)
      simp only [TM, Finset.mem_Icc]
      omega
    have hSH : Finset.Icc (-(H : ℤ)) (H : ℤ) ⊆ TM := by
      intro s hsH
      simp only [TM, Finset.mem_Icc] at hsH ⊢
      have hHM : (H : ℤ) ≤ M := by exact_mod_cast (le_max_left H _)
      omega
    have hT0M := hT0 TM hsub
    rw [dist_eq_norm] at hT0M
    have htail : ‖∑ s ∈ TM, c s * taskEFun ((s : ℝ) * u)
        - ∑ s ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), c s * taskEFun ((s : ℝ) * u)‖
        ≤ 2 / (Real.pi ^ 2 * h * (H : ℝ)) := by
      rw [← Finset.sum_sdiff hSH]
      have hrem : (TM \ Finset.Icc (-(H : ℤ)) (H : ℤ))
          ⊆ (Finset.Icc (H + 1) M).image (fun m : ℕ => (m : ℤ)) ∪
            (Finset.Icc (H + 1) M).image (fun m : ℕ => -(m : ℤ)) := by
        intro s hs
        rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hs
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
        rcases lt_trichotomy s 0 with hneg | rfl | hpos
        · right; exact ⟨(-s).toNat, ⟨by omega, by omega⟩, by omega⟩
        · exfalso; omega
        · left; exact ⟨s.toNat, ⟨by omega, by omega⟩, by omega⟩
      have hdisj_pm : Disjoint ((Finset.Icc (H + 1) M).image (fun m : ℕ => (m : ℤ)))
          ((Finset.Icc (H + 1) M).image (fun m : ℕ => -(m : ℤ))) := by
        rw [Finset.disjoint_left]
        simp only [Finset.mem_image, Finset.mem_Icc]
        rintro s ⟨m1, ⟨hm1, _⟩, rfl⟩ ⟨m2, ⟨hm2, _⟩, heq⟩
        omega
      have hadd : (∑ s ∈ TM \ Finset.Icc (-(H : ℤ)) (H : ℤ), c s * taskEFun ((s : ℝ) * u))
          + ∑ s ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), c s * taskEFun ((s : ℝ) * u)
          - ∑ s ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), c s * taskEFun ((s : ℝ) * u)
          = ∑ s ∈ TM \ Finset.Icc (-(H : ℤ)) (H : ℤ), c s * taskEFun ((s : ℝ) * u) := by ring
      rw [hadd]
      have htele : ∑ m ∈ Finset.Icc (H + 1) M, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (H : ℝ) := by
        have hstep : ∀ m ∈ Finset.Icc (H + 1) M,
            (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
          intro m hm
          have hm2 : 2 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
          have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
          have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
          have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; simp
          rw [hcast, div_sub_div _ _ (by linarith) hm_pos.ne', one_mul, mul_one]
          have hnum : (m : ℝ) - ((m : ℝ) - 1) = 1 := by ring
          rw [hnum]
          have hden : 0 < ((m : ℝ) - 1) * (m : ℝ) := mul_pos (by linarith) hm_pos
          refine one_div_le_one_div_of_le hden (by nlinarith)
        calc ∑ m ∈ Finset.Icc (H + 1) M, (1 : ℝ) / (m : ℝ) ^ 2
            ≤ ∑ m ∈ Finset.Icc (H + 1) M, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) :=
              Finset.sum_le_sum hstep
          _ ≤ 1 / (H : ℝ) := by
              by_cases hHM : H + 1 ≤ M
              · have hIcc : Finset.Icc (H + 1) M
                    = (Finset.range (M - H)).image (fun k => H + 1 + k) := by
                  ext m
                  simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
                  constructor
                  · intro ⟨h1, h2⟩; exact ⟨m - (H + 1), by omega, by omega⟩
                  · rintro ⟨k, hk, rfl⟩; omega
                rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega)]
                have hsum_t := Finset.sum_range_sub' (fun k => (1 : ℝ) / ((H + k : ℕ) : ℝ)) (M - H)
                have hrew : ∑ x ∈ Finset.range (M - H),
                    ((1 : ℝ) / ((H + x : ℕ) : ℝ) - 1 / ((H + (x + 1) : ℕ) : ℝ))
                    = ∑ x ∈ Finset.range (M - H),
                        ((1 : ℝ) / ((H + 1 + x - 1 : ℕ) : ℝ) - 1 / ((H + 1 + x : ℕ) : ℝ)) := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  congr 3 <;> omega
                rw [← hrew, hsum_t]
                simp only [add_zero]
                exact sub_le_self _ (by positivity)
              · have : Finset.Icc (H + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
                rw [this, Finset.sum_empty]
                positivity
      calc ‖∑ s ∈ TM \ Finset.Icc (-(H : ℤ)) (H : ℤ), c s * taskEFun ((s : ℝ) * u)‖
          ≤ ∑ s ∈ TM \ Finset.Icc (-(H : ℤ)) (H : ℤ), ‖c s * taskEFun ((s : ℝ) * u)‖ := norm_sum_le _ _
        _ = ∑ s ∈ TM \ Finset.Icc (-(H : ℤ)) (H : ℤ), ‖c s‖ := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [norm_mul, taskEFun_norm, mul_one]
        _ ≤ ∑ s ∈ (Finset.Icc (H + 1) M).image (fun m : ℕ => (m : ℤ)) ∪
              (Finset.Icc (H + 1) M).image (fun m : ℕ => -(m : ℤ)), ‖c s‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hrem fun _ _ _ => norm_nonneg _
        _ = ∑ m ∈ Finset.Icc (H + 1) M, ‖c (m : ℤ)‖
            + ∑ m ∈ Finset.Icc (H + 1) M, ‖c (-(m : ℤ))‖ := by
            rw [Finset.sum_union hdisj_pm, Finset.sum_image (fun a _ b _ h => by omega),
              Finset.sum_image (fun a _ b _ h => by omega)]
        _ ≤ ∑ m ∈ Finset.Icc (H + 1) M, (1 / (Real.pi ^ 2 * h * (m : ℝ) ^ 2))
            + ∑ m ∈ Finset.Icc (H + 1) M, (1 / (Real.pi ^ 2 * h * (m : ℝ) ^ 2)) := by
            exact add_le_add
              (Finset.sum_le_sum fun m hm => by
                have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
                exact_mod_cast (hcs (m : ℤ) (by omega)).2)
              (Finset.sum_le_sum fun m hm => by
                have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
                have hb := (hcs (-(m : ℤ)) (by omega)).2
                simpa using hb)
        _ = (2 / (Real.pi ^ 2 * h)) * ∑ m ∈ Finset.Icc (H + 1) M, (1 : ℝ) / (m : ℝ) ^ 2 := by
            rw [← two_mul, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
        _ ≤ (2 / (Real.pi ^ 2 * h)) * (1 / (H : ℝ)) :=
            mul_le_mul_of_nonneg_left htele (by positivity)
        _ = 2 / (Real.pi ^ 2 * h * (H : ℝ)) := by ring
    calc ‖(taskTrap0 a b h u : ℂ) - ∑ s ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), c s * taskEFun ((s : ℝ) * u)‖
        ≤ ‖(taskTrap0 a b h u : ℂ) - ∑ s ∈ TM, c s * taskEFun ((s : ℝ) * u)‖
          + ‖∑ s ∈ TM, c s * taskEFun ((s : ℝ) * u)
              - ∑ s ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), c s * taskEFun ((s : ℝ) * u)‖ := by
          simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub
            (taskTrap0 a b h u : ℂ) (∑ s ∈ TM, c s * taskEFun ((s : ℝ) * u))
            (∑ s ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), c s * taskEFun ((s : ℝ) * u))
      _ < ε + 2 / (Real.pi ^ 2 * h * (H : ℝ)) := by
          rw [norm_sub_rev] at hT0M
          linarith
      _ = 2 / (Real.pi ^ 2 * h * (H : ℝ)) + ε := add_comm _ _

private theorem task_moebius_norm_le (q : ℕ) :
    ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ ≤ 1 := by
  by_cases hsq : Squarefree q
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

private theorem task_coprime_range_card_le {q : ℕ} (hq : 1 ≤ q) :
    ((Finset.range (q + 1)).filter (fun r => r.Coprime q)).card ≤ 2 * q.totient := by
  by_cases hq1 : q = 1
  · subst hq1
    decide
  · have hsub : (Finset.range (q + 1)).filter (fun r => r.Coprime q)
        ⊆ (Finset.range q).filter (fun r => q.Coprime r) := by
      intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr ⊢
      refine ⟨?_, hr.2.symm⟩
      by_contra! hge
      have hrq : r = q := by omega
      subst hrq
      have hr1 : r = 1 := (Nat.coprime_self r).mp hr.2
      omega
    have hcard : ((Finset.range q).filter (fun r => q.Coprime r)).card = q.totient := rfl
    calc ((Finset.range (q + 1)).filter (fun r => r.Coprime q)).card
        ≤ ((Finset.range q).filter (fun r => q.Coprime r)).card := Finset.card_le_card hsub
      _ = q.totient := hcard
      _ ≤ 2 * q.totient := by omega

private theorem task_intervalIntegrable_indicator {f : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b) (hs : MeasurableSet s) :
    IntervalIntegrable (s.indicator f) MeasureTheory.volume a b :=
  ⟨hf.1.indicator hs, hf.2.indicator hs⟩

private theorem task_arc_band_measurable (n L Q q r : ℕ) :
    MeasurableSet
      ({t : ℝ | |t - (r : ℝ) / q| ≤ (Q : ℝ) / (q * n)} ∩
       {t : ℝ | (1 / 2 : ℝ) < (∑ m ∈ Finset.range L, Real.cos (2 * Real.pi * 2 ^ (m + 1) * t)) / L}) := by
  have h1 : MeasurableSet {t : ℝ | |t - (r : ℝ) / q| ≤ (Q : ℝ) / (q * n)} :=
    (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet
  have hcont : Continuous (fun t : ℝ =>
      (∑ m ∈ Finset.range L, Real.cos (2 * Real.pi * 2 ^ (m + 1) * t)) / L) := by
    refine Continuous.div_const ?_ _
    refine task_continuous_finset_sum _ _ fun m _ => ?_
    exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have h2 : MeasurableSet
      {t : ℝ | (1 / 2 : ℝ) < (∑ m ∈ Finset.range L, Real.cos (2 * Real.pi * 2 ^ (m + 1) * t)) / L} :=
    (isOpen_lt continuous_const hcont).measurableSet
  exact h1.inter h2

private noncomputable def taskESum (N : ℕ) (f : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), f k * taskEFun (k * t)

private theorem taskESum_continuous (N : ℕ) (f : ℕ → ℂ) : Continuous (taskESum N f) := by
  unfold taskESum
  refine task_continuous_finset_sum _ _ fun k _ => ?_
  exact continuous_const.mul (taskEFun_continuous.comp (continuous_const.mul continuous_id))

private theorem taskESum_periodic (N : ℕ) (f : ℕ → ℂ) : Function.Periodic (taskESum N f) 1 := by
  intro t
  dsimp only [taskESum]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [mul_add, mul_one]
  nth_rw 2 [← mul_one (k : ℝ)]
  exact taskEFun_periodic.nat_mul k (k * t)

private theorem taskESum_add (N : ℕ) (f g : ℕ → ℂ) (t : ℝ) :
    taskESum N (fun k => f k + g k) t = taskESum N f t + taskESum N g t := by
  dsimp only [taskESum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private theorem taskESum_sum {ι : Type*} (s : Finset ι) (N : ℕ) (f : ι → ℕ → ℂ) (t : ℝ) :
    taskESum N (fun k => ∑ i ∈ s, f i k) t = ∑ i ∈ s, taskESum N (f i) t := by
  dsimp only [taskESum]
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

private theorem taskESum_smul (N : ℕ) (w : ℂ) (f : ℕ → ℂ) (t : ℝ) :
    taskESum N (fun k => w * f k) t = w * taskESum N f t := by
  dsimp only [taskESum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

private noncomputable def taskEDiff (N : ℕ) (A B : ℕ → ℂ) (q r : ℕ) (t : ℝ) : ℂ :=
  taskESum N A t -
    (↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) * taskESum N B (t - (r : ℝ) / q)

private theorem taskEDiff_continuous (N : ℕ) (A B : ℕ → ℂ) (q r : ℕ) :
    Continuous (taskEDiff N A B q r) := by
  unfold taskEDiff
  refine (taskESum_continuous N A).sub (continuous_const.mul ?_)
  exact (taskESum_continuous N B).comp (continuous_id.sub continuous_const)

private theorem taskEDiff_add (N : ℕ) (A1 A2 B1 B2 : ℕ → ℂ) (q r : ℕ) (t : ℝ) :
    taskEDiff N (fun k => A1 k + A2 k) (fun k => B1 k + B2 k) q r t
      = taskEDiff N A1 B1 q r t + taskEDiff N A2 B2 q r t := by
  dsimp only [taskEDiff]
  rw [taskESum_add, taskESum_add]
  ring

private theorem taskEDiff_sum {ι : Type*} (s : Finset ι) (N : ℕ) (A B : ι → ℕ → ℂ) (q r : ℕ) (t : ℝ) :
    taskEDiff N (fun k => ∑ i ∈ s, A i k) (fun k => ∑ i ∈ s, B i k) q r t
      = ∑ i ∈ s, taskEDiff N (A i) (B i) q r t := by
  dsimp only [taskEDiff]
  rw [taskESum_sum, taskESum_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]

private theorem taskEDiff_smul (N : ℕ) (w : ℂ) (A B : ℕ → ℂ) (q r : ℕ) (t : ℝ) :
    taskEDiff N (fun k => w * A k) (fun k => w * B k) q r t = w * taskEDiff N A B q r t := by
  dsimp only [taskEDiff]
  rw [taskESum_smul, taskESum_smul]
  ring

private noncomputable def taskArcEnergy (n N : ℕ) (A B : ℕ → ℂ) : ℝ :=
  let L := Max.max 1 (Nat.log 2 n / 2)
  let Q := ⌊(n : ℝ) ^ (2 / 7 : ℝ)⌋₊
  ∫ t in (0 : ℝ)..(1 : ℝ),
    ∑ q ∈ Finset.Icc 1 Q,
    ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
      ({t : ℝ | |t - (r : ℝ) / q| ≤ (Q : ℝ) / (q * n)} ∩
       {t : ℝ | (1 / 2 : ℝ) < (∑ m ∈ Finset.range L, Real.cos (2 * Real.pi * 2 ^ (m + 1) * t)) / L}).indicator
        (fun t => ‖taskEDiff N A B q r t‖ ^ 2) t

private theorem taskArcEnergy_intervalIntegrable (n N : ℕ) (A B : ℕ → ℂ) (q r : ℕ) :
    IntervalIntegrable
      (({t : ℝ | |t - (r : ℝ) / q| ≤ (⌊(n : ℝ) ^ (2 / 7 : ℝ)⌋₊ : ℝ) / (q * n)} ∩
        {t : ℝ | (1 / 2 : ℝ) < (∑ m ∈ Finset.range (Max.max 1 (Nat.log 2 n / 2)),
          Real.cos (2 * Real.pi * 2 ^ (m + 1) * t)) / (Max.max 1 (Nat.log 2 n / 2))}).indicator
        (fun t => ‖taskEDiff N A B q r t‖ ^ 2))
      MeasureTheory.volume (0 : ℝ) 1 := by
  refine task_intervalIntegrable_indicator ?_ (task_arc_band_measurable _ _ _ _ _)
  exact (((taskEDiff_continuous N A B q r).norm).pow 2).intervalIntegrable 0 1

private theorem taskArcEnergy_nonneg (n N : ℕ) (A B : ℕ → ℂ) : 0 ≤ taskArcEnergy n N A B := by
  dsimp only [taskArcEnergy]
  refine intervalIntegral.integral_nonneg (by norm_num) fun t _ => ?_
  refine Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun r _ => ?_
  exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) t

private theorem taskArcEnergy_weighted_sum_le {ι : Type*} (I : Finset ι) (w : ι → ℂ)
    (n N : ℕ) (A B : ι → ℕ → ℂ) :
    taskArcEnergy n N (fun k => ∑ i ∈ I, w i * A i k) (fun k => ∑ i ∈ I, w i * B i k)
      ≤ (∑ i ∈ I, ‖w i‖) * ∑ i ∈ I, ‖w i‖ * taskArcEnergy n N (A i) (B i) := by
  let L := Max.max 1 (Nat.log 2 n / 2)
  let Q := ⌊(n : ℝ) ^ (2 / 7 : ℝ)⌋₊
  let U := fun q r : ℕ =>
    {t : ℝ | |t - (r : ℝ) / q| ≤ (Q : ℝ) / (q * n)} ∩
    {t : ℝ | (1 / 2 : ℝ) < (∑ m ∈ Finset.range L, Real.cos (2 * Real.pi * 2 ^ (m + 1) * t)) / L}
  have hpt : ∀ q r : ℕ, ∀ t : ℝ,
      ‖taskEDiff N (fun k => ∑ i ∈ I, w i * A i k) (fun k => ∑ i ∈ I, w i * B i k) q r t‖ ^ 2
        ≤ (∑ i ∈ I, ‖w i‖) * ∑ i ∈ I, ‖w i‖ * ‖taskEDiff N (A i) (B i) q r t‖ ^ 2 := by
    intro q r t
    rw [taskEDiff_sum]
    have htr : ‖∑ i ∈ I, taskEDiff N (fun k => w i * A i k) (fun k => w i * B i k) q r t‖
        ≤ ∑ i ∈ I, Real.sqrt ‖w i‖ * (Real.sqrt ‖w i‖ * ‖taskEDiff N (A i) (B i) q r t‖) := by
      calc ‖∑ i ∈ I, taskEDiff N (fun k => w i * A i k) (fun k => w i * B i k) q r t‖
          ≤ ∑ i ∈ I, ‖taskEDiff N (fun k => w i * A i k) (fun k => w i * B i k) q r t‖ :=
            norm_sum_le _ _
        _ = ∑ i ∈ I, ‖w i * taskEDiff N (A i) (B i) q r t‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [taskEDiff_smul]
        _ = ∑ i ∈ I, Real.sqrt ‖w i‖ * (Real.sqrt ‖w i‖ * ‖taskEDiff N (A i) (B i) q r t‖) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have hsq1 : ‖∑ i ∈ I, taskEDiff N (fun k => w i * A i k) (fun k => w i * B i k) q r t‖ ^ 2
        ≤ (∑ i ∈ I, Real.sqrt ‖w i‖ * (Real.sqrt ‖w i‖ * ‖taskEDiff N (A i) (B i) q r t‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htr 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq I
      (fun i => Real.sqrt ‖w i‖)
      (fun i => Real.sqrt ‖w i‖ * ‖taskEDiff N (A i) (B i) q r t‖)
    have hlhs : ∑ i ∈ I, (Real.sqrt ‖w i‖) ^ 2 = ∑ i ∈ I, ‖w i‖ :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (norm_nonneg _)
    have hrhs : ∑ i ∈ I, (Real.sqrt ‖w i‖ * ‖taskEDiff N (A i) (B i) q r t‖) ^ 2
        = ∑ i ∈ I, ‖w i‖ * ‖taskEDiff N (A i) (B i) q r t‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    rw [hlhs, hrhs] at hcs
    exact hsq1.trans hcs
  have hintL : IntervalIntegrable
      (fun t => ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
        (U q r).indicator
          (fun t => ‖taskEDiff N (fun k => ∑ i ∈ I, w i * A i k)
            (fun k => ∑ i ∈ I, w i * B i k) q r t‖ ^ 2) t)
      MeasureTheory.volume 0 1 := by
    refine task_intervalIntegrable_sum _ _ 0 1 fun q _ => ?_
    exact task_intervalIntegrable_sum _ _ 0 1 fun r _ => taskArcEnergy_intervalIntegrable _ _ _ _ q r
  have hint_piece : ∀ i ∈ I, IntervalIntegrable
      (fun t => ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
        (U q r).indicator (fun t => ‖taskEDiff N (A i) (B i) q r t‖ ^ 2) t)
      MeasureTheory.volume 0 1 := by
    intro i _
    refine task_intervalIntegrable_sum _ _ 0 1 fun q _ => ?_
    exact task_intervalIntegrable_sum _ _ 0 1 fun r _ => taskArcEnergy_intervalIntegrable _ _ _ _ q r
  have hintR : IntervalIntegrable
      (fun t => (∑ i ∈ I, ‖w i‖) * ∑ i ∈ I, ‖w i‖ *
        (∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
          (U q r).indicator (fun t => ‖taskEDiff N (A i) (B i) q r t‖ ^ 2) t))
      MeasureTheory.volume 0 1 := by
    refine IntervalIntegrable.const_mul ?_ _
    exact task_intervalIntegrable_sum _ _ 0 1 fun i hi =>
      (hint_piece i hi).const_mul _
  have hmono : taskArcEnergy n N (fun k => ∑ i ∈ I, w i * A i k) (fun k => ∑ i ∈ I, w i * B i k)
      ≤ ∫ t in (0 : ℝ)..(1 : ℝ), (∑ i ∈ I, ‖w i‖) * ∑ i ∈ I, ‖w i‖ *
          (∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
            (U q r).indicator (fun t => ‖taskEDiff N (A i) (B i) q r t‖ ^ 2) t) := by
    refine intervalIntegral.integral_mono_on (by norm_num) hintL hintR fun t _ => ?_
    calc ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
          (U q r).indicator (fun t => ‖taskEDiff N (fun k => ∑ i ∈ I, w i * A i k)
            (fun k => ∑ i ∈ I, w i * B i k) q r t‖ ^ 2) t
        ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
            (U q r).indicator (fun t => (∑ i ∈ I, ‖w i‖) *
              ∑ i ∈ I, ‖w i‖ * ‖taskEDiff N (A i) (B i) q r t‖ ^ 2) t := by
          refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ => ?_
          by_cases ht : t ∈ U q r
          · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
            exact hpt q r t
          · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
      _ = (∑ i ∈ I, ‖w i‖) * ∑ i ∈ I, ‖w i‖ *
            (∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
              (U q r).indicator (fun t => ‖taskEDiff N (A i) (B i) q r t‖ ^ 2) t) := by
          simp_rw [Set.indicator_const_mul, ← Finset.mul_sum]
          have hind : ∀ q r : ℕ,
              (U q r).indicator (fun t => ∑ i ∈ I, ‖w i‖ * ‖taskEDiff N (A i) (B i) q r t‖ ^ 2) t
                = ∑ i ∈ I, ‖w i‖ * (U q r).indicator (fun t => ‖taskEDiff N (A i) (B i) q r t‖ ^ 2) t := by
            intro q r
            by_cases ht : t ∈ U q r
            · simp [Set.indicator_of_mem ht]
            · simp [Set.indicator_of_notMem ht]
          congr 1
          calc ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
                (U q r).indicator (fun t => ∑ i ∈ I, ‖w i‖ * ‖taskEDiff N (A i) (B i) q r t‖ ^ 2) t
              = ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
                  ∑ i ∈ I, ‖w i‖ * (U q r).indicator (fun t => ‖taskEDiff N (A i) (B i) q r t‖ ^ 2) t := by
                refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => hind q r
            _ = ∑ q ∈ Finset.Icc 1 Q, ∑ i ∈ I, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
                  ‖w i‖ * (U q r).indicator (fun t => ‖taskEDiff N (A i) (B i) q r t‖ ^ 2) t := by
                refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
            _ = ∑ i ∈ I, ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
                  ‖w i‖ * (U q r).indicator (fun t => ‖taskEDiff N (A i) (B i) q r t‖ ^ 2) t := Finset.sum_comm
            _ = ∑ i ∈ I, ‖w i‖ * ∑ q ∈ Finset.Icc 1 Q,
                  ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
                    (U q r).indicator (fun t => ‖taskEDiff N (A i) (B i) q r t‖ ^ 2) t := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun q _ => ?_
                rw [Finset.mul_sum]
  refine hmono.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, task_integral_finset_sum I _ 0 1 (fun i hi => (hint_piece i hi).const_mul _)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul]
  rfl

private theorem taskArcEnergy_sum4_le (n N : ℕ) (A1 A2 A3 A4 B1 B2 B3 B4 : ℕ → ℂ) :
    taskArcEnergy n N
        (fun k => A1 k + A2 k + A3 k + A4 k)
        (fun k => B1 k + B2 k + B3 k + B4 k)
      ≤ 4 * (taskArcEnergy n N A1 B1 + taskArcEnergy n N A2 B2
            + taskArcEnergy n N A3 B3 + taskArcEnergy n N A4 B4) := by
  let L := Max.max 1 (Nat.log 2 n / 2)
  let Q := ⌊(n : ℝ) ^ (2 / 7 : ℝ)⌋₊
  let U := fun q r : ℕ =>
    {t : ℝ | |t - (r : ℝ) / q| ≤ (Q : ℝ) / (q * n)} ∩
    {t : ℝ | (1 / 2 : ℝ) < (∑ m ∈ Finset.range L, Real.cos (2 * Real.pi * 2 ^ (m + 1) * t)) / L}
  have hpt : ∀ q r : ℕ, ∀ t : ℝ,
      ‖taskEDiff N (fun k => A1 k + A2 k + A3 k + A4 k)
          (fun k => B1 k + B2 k + B3 k + B4 k) q r t‖ ^ 2
        ≤ 4 * (‖taskEDiff N A1 B1 q r t‖ ^ 2 + ‖taskEDiff N A2 B2 q r t‖ ^ 2
              + ‖taskEDiff N A3 B3 q r t‖ ^ 2 + ‖taskEDiff N A4 B4 q r t‖ ^ 2) := by
    intro q r t
    rw [taskEDiff_add, taskEDiff_add, taskEDiff_add]
    have htri : ‖taskEDiff N A1 B1 q r t + taskEDiff N A2 B2 q r t
          + taskEDiff N A3 B3 q r t + taskEDiff N A4 B4 q r t‖
        ≤ ‖taskEDiff N A1 B1 q r t‖ + ‖taskEDiff N A2 B2 q r t‖
          + ‖taskEDiff N A3 B3 q r t‖ + ‖taskEDiff N A4 B4 q r t‖ := by
      have h123 := norm_add_le (taskEDiff N A1 B1 q r t + taskEDiff N A2 B2 q r t) (taskEDiff N A3 B3 q r t)
      have h12 := norm_add_le (taskEDiff N A1 B1 q r t) (taskEDiff N A2 B2 q r t)
      have h1234 := norm_add_le (taskEDiff N A1 B1 q r t + taskEDiff N A2 B2 q r t + taskEDiff N A3 B3 q r t)
        (taskEDiff N A4 B4 q r t)
      linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    refine hsq.trans ?_
    nlinarith [sq_nonneg (‖taskEDiff N A1 B1 q r t‖ - ‖taskEDiff N A2 B2 q r t‖),
      sq_nonneg (‖taskEDiff N A1 B1 q r t‖ - ‖taskEDiff N A3 B3 q r t‖),
      sq_nonneg (‖taskEDiff N A1 B1 q r t‖ - ‖taskEDiff N A4 B4 q r t‖),
      sq_nonneg (‖taskEDiff N A2 B2 q r t‖ - ‖taskEDiff N A3 B3 q r t‖),
      sq_nonneg (‖taskEDiff N A2 B2 q r t‖ - ‖taskEDiff N A4 B4 q r t‖),
      sq_nonneg (‖taskEDiff N A3 B3 q r t‖ - ‖taskEDiff N A4 B4 q r t‖)]
  have hint_one : ∀ A B : ℕ → ℂ, IntervalIntegrable
      (fun t => ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
        (U q r).indicator (fun t => ‖taskEDiff N A B q r t‖ ^ 2) t)
      MeasureTheory.volume 0 1 := by
    intro A B
    refine task_intervalIntegrable_sum _ _ 0 1 fun q _ => ?_
    exact task_intervalIntegrable_sum _ _ 0 1 fun r _ => taskArcEnergy_intervalIntegrable _ _ _ _ q r
  have hintR : IntervalIntegrable
      (fun t => 4 * (
        (∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
          (U q r).indicator (fun t => ‖taskEDiff N A1 B1 q r t‖ ^ 2) t)
        + (∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
          (U q r).indicator (fun t => ‖taskEDiff N A2 B2 q r t‖ ^ 2) t)
        + (∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
          (U q r).indicator (fun t => ‖taskEDiff N A3 B3 q r t‖ ^ 2) t)
        + (∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
          (U q r).indicator (fun t => ‖taskEDiff N A4 B4 q r t‖ ^ 2) t)))
      MeasureTheory.volume 0 1 :=
    (((hint_one A1 B1).add (hint_one A2 B2)).add (hint_one A3 B3)).add (hint_one A4 B4) |>.const_mul 4
  have hmono : taskArcEnergy n N (fun k => A1 k + A2 k + A3 k + A4 k) (fun k => B1 k + B2 k + B3 k + B4 k)
      ≤ ∫ t in (0 : ℝ)..(1 : ℝ), 4 * (
        (∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
          (U q r).indicator (fun t => ‖taskEDiff N A1 B1 q r t‖ ^ 2) t)
        + (∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
          (U q r).indicator (fun t => ‖taskEDiff N A2 B2 q r t‖ ^ 2) t)
        + (∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
          (U q r).indicator (fun t => ‖taskEDiff N A3 B3 q r t‖ ^ 2) t)
        + (∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
          (U q r).indicator (fun t => ‖taskEDiff N A4 B4 q r t‖ ^ 2) t)) := by
    refine intervalIntegral.integral_mono_on (by norm_num) (hint_one _ _) hintR fun t _ => ?_
    calc ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
          (U q r).indicator (fun t => ‖taskEDiff N (fun k => A1 k + A2 k + A3 k + A4 k)
            (fun k => B1 k + B2 k + B3 k + B4 k) q r t‖ ^ 2) t
        ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
            4 * ((U q r).indicator (fun t => ‖taskEDiff N A1 B1 q r t‖ ^ 2) t
              + (U q r).indicator (fun t => ‖taskEDiff N A2 B2 q r t‖ ^ 2) t
              + (U q r).indicator (fun t => ‖taskEDiff N A3 B3 q r t‖ ^ 2) t
              + (U q r).indicator (fun t => ‖taskEDiff N A4 B4 q r t‖ ^ 2) t) := by
          refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ => ?_
          by_cases ht : t ∈ U q r
          · simp only [Set.indicator_of_mem ht]
            exact hpt q r t
          · simp [Set.indicator_of_notMem ht]
      _ = _ := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
  refine hmono.trans_eq ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (((hint_one A1 B1).add (hint_one A2 B2)).add (hint_one A3 B3)) (hint_one A4 B4),
    intervalIntegral.integral_add ((hint_one A1 B1).add (hint_one A2 B2)) (hint_one A3 B3),
    intervalIntegral.integral_add (hint_one A1 B1) (hint_one A2 B2)]
  rfl

private theorem taskArcEnergy_norm_bound {n N : ℕ} (hn : 6 ≤ n) (A B : ℕ → ℂ) :
    taskArcEnergy n N A B ≤
      2 * (∑ k ∈ Finset.range (N + 1), ‖A k‖ ^ 2) +
      48 * (Real.log ⌊(n : ℝ) ^ (2 / 7 : ℝ)⌋₊ + 1) * (∑ k ∈ Finset.range (N + 1), ‖B k‖ ^ 2) := by
  let L := Max.max 1 (Nat.log 2 n / 2)
  let Q := ⌊(n : ℝ) ^ (2 / 7 : ℝ)⌋₊
  let U := fun q r : ℕ =>
    {t : ℝ | |t - (r : ℝ) / q| ≤ (Q : ℝ) / (q * n)} ∩
    {t : ℝ | (1 / 2 : ℝ) < (∑ m ∈ Finset.range L, Real.cos (2 * Real.pi * 2 ^ (m + 1) * t)) / L}
  have hintA_qr : ∀ q r : ℕ, IntervalIntegrable
      ((U q r).indicator (fun t => ‖taskESum N A t‖ ^ 2)) MeasureTheory.volume 0 1 := fun q r =>
    task_intervalIntegrable_indicator (((taskESum_continuous N A).norm.pow 2).intervalIntegrable 0 1)
      (task_arc_band_measurable _ _ _ _ _)
  have hintB_qr : ∀ q r : ℕ, IntervalIntegrable
      ((U q r).indicator (fun t => ‖(↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ)
        * taskESum N B (t - (r : ℝ) / q)‖ ^ 2)) MeasureTheory.volume 0 1 := fun q r =>
    task_intervalIntegrable_indicator
      ((continuous_const.mul ((taskESum_continuous N B).comp (continuous_id.sub continuous_const))).norm.pow 2 |>.intervalIntegrable 0 1)
      (task_arc_band_measurable _ _ _ _ _)
  have hintA_sum : IntervalIntegrable
      (fun t => ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
        (U q r).indicator (fun t => ‖taskESum N A t‖ ^ 2) t) MeasureTheory.volume 0 1 :=
    task_intervalIntegrable_sum _ _ 0 1 fun q _ => task_intervalIntegrable_sum _ _ 0 1 fun r _ => hintA_qr q r
  have hintB_sum : IntervalIntegrable
      (fun t => ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
        (U q r).indicator (fun t => ‖(↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ)
          * taskESum N B (t - (r : ℝ) / q)‖ ^ 2) t) MeasureTheory.volume 0 1 :=
    task_intervalIntegrable_sum _ _ 0 1 fun q _ => task_intervalIntegrable_sum _ _ 0 1 fun r _ => hintB_qr q r
  have hint_main : IntervalIntegrable
      (fun t => ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
        (U q r).indicator (fun t => ‖taskEDiff N A B q r t‖ ^ 2) t) MeasureTheory.volume 0 1 :=
    task_intervalIntegrable_sum _ _ 0 1 fun q _ =>
      task_intervalIntegrable_sum _ _ 0 1 fun r _ => taskArcEnergy_intervalIntegrable _ _ _ _ q r
  have hsplit : taskArcEnergy n N A B ≤
      2 * (∫ t in (0 : ℝ)..(1 : ℝ), ∑ q ∈ Finset.Icc 1 Q,
            ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
              (U q r).indicator (fun t => ‖taskESum N A t‖ ^ 2) t)
      + 2 * (∫ t in (0 : ℝ)..(1 : ℝ), ∑ q ∈ Finset.Icc 1 Q,
            ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
              (U q r).indicator (fun t => ‖(↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ)
                * taskESum N B (t - (r : ℝ) / q)‖ ^ 2) t) := by
    have hrhs : 2 * (∫ t in (0 : ℝ)..(1 : ℝ), ∑ q ∈ Finset.Icc 1 Q,
            ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
              (U q r).indicator (fun t => ‖taskESum N A t‖ ^ 2) t)
          + 2 * (∫ t in (0 : ℝ)..(1 : ℝ), ∑ q ∈ Finset.Icc 1 Q,
            ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
              (U q r).indicator (fun t => ‖(↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ)
                * taskESum N B (t - (r : ℝ) / q)‖ ^ 2) t)
        = ∫ t in (0 : ℝ)..(1 : ℝ), 2 *
          (∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
            (U q r).indicator (fun t => ‖taskESum N A t‖ ^ 2) t)
          + 2 * (∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
            (U q r).indicator (fun t => ‖(↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ)
              * taskESum N B (t - (r : ℝ) / q)‖ ^ 2) t) := by
      rw [intervalIntegral.integral_add (hintA_sum.const_mul 2) (hintB_sum.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hrhs]
    refine intervalIntegral.integral_mono_on (by norm_num) hint_main
      ((hintA_sum.const_mul 2).add (hintB_sum.const_mul 2)) fun t _ => ?_
    have hsum_pt : ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
          (U q r).indicator (fun t => ‖taskEDiff N A B q r t‖ ^ 2) t
        ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
            (2 * (U q r).indicator (fun t => ‖taskESum N A t‖ ^ 2) t
              + 2 * (U q r).indicator (fun t => ‖(↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ)
                * taskESum N B (t - (r : ℝ) / q)‖ ^ 2) t) := by
      refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ => ?_
      by_cases ht : t ∈ U q r
      · simp only [Set.indicator_of_mem ht]
        dsimp only [taskEDiff]
        have htri := norm_sub_le (taskESum N A t)
          ((↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) * taskESum N B (t - (r : ℝ) / q))
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        refine hsq.trans ?_
        nlinarith [sq_nonneg (‖taskESum N A t‖ -
          ‖(↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ) * taskESum N B (t - (r : ℝ) / q)‖)]
      · simp [Set.indicator_of_notMem ht]
    refine hsum_pt.trans_eq ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hpartA : ∫ t in (0 : ℝ)..(1 : ℝ), ∑ q ∈ Finset.Icc 1 Q,
      ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
        (U q r).indicator (fun t => ‖taskESum N A t‖ ^ 2) t
      ≤ ∑ k ∈ Finset.range (N + 1), ‖A k‖ ^ 2 := by
    let Sqr := (Finset.Icc 1 Q).sigma (fun q => (Finset.range (q + 1)).filter (fun r => r.Coprime q))
    have hdisj : ∀ p1 ∈ Sqr, ∀ p2 ∈ Sqr, p1 ≠ p2 → Disjoint (U p1.1 p1.2) (U p2.1 p2.2) := by
      intro ⟨q1, r1⟩ hp1 ⟨q2, r2⟩ hp2 hne
      obtain ⟨hq1, hr1⟩ := Finset.mem_sigma.mp hp1
      obtain ⟨hq2, hr2⟩ := Finset.mem_sigma.mp hp2
      have hpair_ne : (q1, r1) ≠ (q2, r2) := by
        intro h
        exact hne (by cases h; rfl)
      have hd := task_arc_disjoint n hn Q rfl q1 q2 r1 r2
        (Finset.mem_Icc.mp hq1) (Finset.mem_Icc.mp hq2)
        (Finset.mem_filter.mp hr1).2 (Finset.mem_filter.mp hr2).2 hpair_ne
      exact hd.inter_left _ |>.inter_right _
    have hmono : ∫ t in (0 : ℝ)..(1 : ℝ), ∑ q ∈ Finset.Icc 1 Q,
        ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
          (U q r).indicator (fun t => ‖taskESum N A t‖ ^ 2) t
        ≤ ∫ t in (0 : ℝ)..(1 : ℝ), ‖taskESum N A t‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on (by norm_num) hintA_sum
        (((taskESum_continuous N A).norm.pow 2).intervalIntegrable 0 1) fun t _ => ?_
      have hsig : ∑ q ∈ Finset.Icc 1 Q,
          ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
            (U q r).indicator (fun t => ‖taskESum N A t‖ ^ 2) t
          = ∑ p ∈ Sqr, (U p.1 p.2).indicator (fun t => ‖taskESum N A t‖ ^ 2) t := by
        exact Finset.sum_sigma' (Finset.Icc 1 Q)
          (fun q => (Finset.range (q + 1)).filter (fun r => r.Coprime q))
          (fun q r => (U q r).indicator (fun t => ‖taskESum N A t‖ ^ 2) t)
      rw [hsig]
      exact task_sum_disjoint_indicator_le Sqr (fun p => U p.1 p.2)
        (fun t => ‖taskESum N A t‖ ^ 2) (fun _ => sq_nonneg _) hdisj t
    refine hmono.trans_eq ?_
    exact task_parseval_complex N A
  have hpartB : ∫ t in (0 : ℝ)..(1 : ℝ), ∑ q ∈ Finset.Icc 1 Q,
      ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
        (U q r).indicator (fun t => ‖(↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ)
          * taskESum N B (t - (r : ℝ) / q)‖ ^ 2) t
      ≤ 24 * (Real.log Q + 1) * ∑ k ∈ Finset.range (N + 1), ‖B k‖ ^ 2 := by
    rw [task_integral_finset_sum (Finset.Icc 1 Q) _ 0 1
      (fun q _ => task_intervalIntegrable_sum _ _ 0 1 fun r _ => hintB_qr q r)]
    have hq_le : ∀ q ∈ Finset.Icc 1 Q,
        intervalIntegral (fun t => ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
          (U q r).indicator (fun t => ‖(↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ)
            * taskESum N B (t - (r : ℝ) / q)‖ ^ 2) t) 0 1 MeasureTheory.volume
          ≤ (2 / (q.totient : ℝ)) * ∑ k ∈ Finset.range (N + 1), ‖B k‖ ^ 2 := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      rw [task_integral_finset_sum _ _ 0 1 (fun r _ => hintB_qr q r)]
      have hr_le : ∀ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
          intervalIntegral ((U q r).indicator (fun t => ‖(↑(ArithmeticFunction.moebius q) : ℂ)
            / (↑q.totient : ℂ) * taskESum N B (t - (r : ℝ) / q)‖ ^ 2)) 0 1 MeasureTheory.volume
            ≤ (1 / (q.totient : ℝ) ^ 2) * ∑ k ∈ Finset.range (N + 1), ‖B k‖ ^ 2 := by
        intro r _
        have hint_full : IntervalIntegrable
            (fun t => ‖(↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ)
              * taskESum N B (t - (r : ℝ) / q)‖ ^ 2)
            MeasureTheory.volume 0 1 :=
          ((continuous_const.mul ((taskESum_continuous N B).comp (continuous_id.sub continuous_const))).norm.pow 2).intervalIntegrable 0 1
        have hdrop : intervalIntegral ((U q r).indicator (fun t => ‖(↑(ArithmeticFunction.moebius q) : ℂ)
            / (↑q.totient : ℂ) * taskESum N B (t - (r : ℝ) / q)‖ ^ 2)) 0 1 MeasureTheory.volume
            ≤ intervalIntegral (fun t => ‖(↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ)
              * taskESum N B (t - (r : ℝ) / q)‖ ^ 2) 0 1 MeasureTheory.volume :=
          intervalIntegral.integral_mono_on (by norm_num) (hintB_qr q r) hint_full fun t _ =>
            Set.indicator_le_self' (fun _ _ => sq_nonneg _) t
        refine hdrop.trans ?_
        have hfact : intervalIntegral (fun t => ‖(↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ)
            * taskESum N B (t - (r : ℝ) / q)‖ ^ 2) 0 1 MeasureTheory.volume
            = ‖(↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ)‖ ^ 2
              * intervalIntegral (fun t => ‖taskESum N B (t - (r : ℝ) / q)‖ ^ 2) 0 1 MeasureTheory.volume := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [norm_mul, mul_pow]
        rw [hfact, intervalIntegral.integral_comp_sub_right (fun x => ‖taskESum N B x‖ ^ 2) ((r : ℝ) / q)]
        have hper : Function.Periodic (fun x : ℝ => ‖taskESum N B x‖ ^ 2) 1 := by
          intro x
          dsimp only
          rw [taskESum_periodic N B x]
        have hshift := hper.intervalIntegral_add_eq (0 - (r : ℝ) / q) 0
        have heq1 : (0 - (r : ℝ) / q) + 1 = 1 - (r : ℝ) / q := by ring
        rw [heq1, zero_add] at hshift
        rw [hshift]
        unfold taskESum
        rw [task_parseval_complex N B]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hmu := task_moebius_norm_le q
        have hqt_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
        have hdiv : ‖(↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ)‖ ≤ 1 / (q.totient : ℝ) := by
          rw [norm_div, Complex.norm_natCast]
          exact div_le_div_of_nonneg_right hmu hqt_pos.le
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hdiv 2
        simpa [one_div_pow] using hsq
      calc ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
            intervalIntegral ((U q r).indicator (fun t => ‖(↑(ArithmeticFunction.moebius q) : ℂ)
              / (↑q.totient : ℂ) * taskESum N B (t - (r : ℝ) / q)‖ ^ 2)) 0 1 MeasureTheory.volume
          ≤ ∑ _r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
              ((1 / (q.totient : ℝ) ^ 2) * ∑ k ∈ Finset.range (N + 1), ‖B k‖ ^ 2) :=
            Finset.sum_le_sum hr_le
        _ = (((Finset.range (q + 1)).filter (fun r => r.Coprime q)).card : ℝ)
              * ((1 / (q.totient : ℝ) ^ 2) * ∑ k ∈ Finset.range (N + 1), ‖B k‖ ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (q.totient : ℝ)) * ((1 / (q.totient : ℝ) ^ 2) * ∑ k ∈ Finset.range (N + 1), ‖B k‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _))
            exact_mod_cast task_coprime_range_card_le hq1
        _ = (2 / (q.totient : ℝ)) * ∑ k ∈ Finset.range (N + 1), ‖B k‖ ^ 2 := by
            have hqt_ne : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq1).ne'
            field_simp [hqt_ne]
    calc ∑ q ∈ Finset.Icc 1 Q,
          intervalIntegral (fun t => ∑ r ∈ (Finset.range (q + 1)).filter (fun r => r.Coprime q),
            (U q r).indicator (fun t => ‖(↑(ArithmeticFunction.moebius q) : ℂ) / (↑q.totient : ℂ)
              * taskESum N B (t - (r : ℝ) / q)‖ ^ 2) t) 0 1 MeasureTheory.volume
        ≤ ∑ q ∈ Finset.Icc 1 Q, (2 / (q.totient : ℝ)) * ∑ k ∈ Finset.range (N + 1), ‖B k‖ ^ 2 :=
          Finset.sum_le_sum hq_le
      _ = 2 * (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)) * ∑ k ∈ Finset.range (N + 1), ‖B k‖ ^ 2 := by
          have hfact2 : ∑ q ∈ Finset.Icc 1 Q, (2 : ℝ) / (q.totient : ℝ)
              = 2 * ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
          rw [← Finset.sum_mul, hfact2]
      _ ≤ 2 * (12 * (Real.log Q + 1)) * ∑ k ∈ Finset.range (N + 1), ‖B k‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          exact mul_le_mul_of_nonneg_left (task_sum_inv_totient_le Q) (by norm_num)
      _ = 24 * (Real.log Q + 1) * ∑ k ∈ Finset.range (N + 1), ‖B k‖ ^ 2 := by ring
  linarith

private theorem task_nat_Ioc_card_le {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    ((Finset.Icc (⌊A⌋₊ + 1) ⌊B⌋₊).card : ℝ) ≤ B - A + 1 := by
  by_cases hle : ⌊A⌋₊ + 1 ≤ ⌊B⌋₊
  · have hcard : (Finset.Icc (⌊A⌋₊ + 1) ⌊B⌋₊).card = ⌊B⌋₊ - ⌊A⌋₊ := by
      rw [Nat.card_Icc]
      omega
    rw [hcard, Nat.cast_sub (Nat.floor_mono hAB)]
    have hB : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le (le_trans hA hAB)
    have hA' : A - 1 < (⌊A⌋₊ : ℝ) := Nat.sub_one_lt_floor A
    linarith
  · have hemp : Finset.Icc (⌊A⌋₊ + 1) ⌊B⌋₊ = ∅ := Finset.Icc_eq_empty hle
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    linarith

private theorem task_x1_eq_taskArcEnergy
    (n N : ℕ) (M : ℝ) (s : ℤ) (w1 w2 : ℕ → ℝ) (A B : ℕ → ℂ)
    (h1 : ∀ u : ℝ,
      ∑ k ∈ Finset.range (⌊M⌋₊ + 1),
          (↑(w1 k * w2 k) : ℂ) * Complex.exp (↑(2 * Real.pi * (k * (u + (s : ℝ) / M))) * Complex.I)
        = taskESum N A u)
    (h2 : ∀ u : ℝ,
      ∑ k ∈ Finset.range (⌊M⌋₊ + 1),
          (↑(w1 k) : ℂ) * Complex.exp (↑(2 * Real.pi * (k * (u + (s : ℝ) / M))) * Complex.I)
        = taskESum N B u) :
    (have x6 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) n / (2 : ℕ));
     have x7 : ℕ := ⌊(↑n : ℝ) ^ (2 / 7 : ℝ)⌋₊;
     have x8 : (ℕ → ℂ) → ℝ → ℂ := fun (x8 : ℕ → ℂ) (x9 : ℝ) =>
       ∑ x10 ∈ Finset.range (⌊M⌋₊ + (1 : ℕ)), x8 x10 * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x10 : ℝ) * x9)) : ℂ) * Complex.I);
     ∫ (x9 : ℝ) in (0 : ℝ)..(1 : ℝ),
       ∑ x10 ∈ Finset.Icc (1 : ℕ) x7,
       ∑ x11 ∈ Finset.range (x10 + (1 : ℕ)) with x11.Coprime x10,
         ({x12 : ℝ | |x12 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ (↑x7 : ℝ) / ((↑x10 : ℝ) * (↑n : ℝ))} ∩
          {x12 : ℝ | (1 / 2 : ℝ) < (∑ x13 ∈ Finset.range x6, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x13 + (1 : ℕ)) * x12)) / (↑x6 : ℝ)}).indicator
           (fun (x12 : ℝ) =>
             ‖x8 (fun (x13 : ℕ) => (↑(w1 x13 * w2 x13) : ℂ)) (x12 + (↑s : ℝ) / M) -
              (↑((ArithmeticFunction.moebius : ℕ → ℤ) x10) : ℂ) / (↑x10.totient : ℂ) *
                x8 (fun (x13 : ℕ) => (↑(w1 x13) : ℂ)) (x12 - (↑x11 : ℝ) / (↑x10 : ℝ) + (↑s : ℝ) / M)‖ ^ (2 : ℕ)) x9)
    = taskArcEnergy n N A B := by
  dsimp only [taskArcEnergy]
  refine intervalIntegral.integral_congr fun t _ => ?_
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  refine congrArg (fun f => Set.indicator _ f t) ?_
  ext u
  dsimp only [taskEDiff]
  rw [h1 u, h2 (u - (r : ℝ) / q)]

private theorem task_main_h2_bound
    (n : ℕ) (hn6 : 6 ≤ n) (hlog1 : 1 ≤ Real.log (n : ℝ))
    (φ : ℝ → ℝ) (hsupp : Function.support φ ⊆ Set.Ioo 0 1)
    (hflat : ∀ x ∈ Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ), φ x = 1)
    (hbd : ∀ x : ℝ, 0 ≤ φ x ∧ φ x ≤ 1)
    (H : ℕ) (hH_lower : (n : ℝ) ^ (1 / 500 : ℝ) / 2 ≤ (H : ℝ))
    (J : ℕ) (hJ_bound : (J : ℝ) ≤ 2 * (1 + Real.log (n : ℝ)))
    (c : ℤ → ℂ)
    (hc_app : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖(taskTrap0 (1 / 4) (1 / 2 - (n : ℝ) ^ (-(1 / 1000 : ℝ)) / 16)
          ((n : ℝ) ^ (-(1 / 1000 : ℝ)) / 16) u : ℂ)
        - ∑ s ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), c s * taskEFun ((s : ℝ) * u)‖
        ≤ 2 / (Real.pi ^ 2 * ((n : ℝ) ^ (-(1 / 1000 : ℝ)) / 16) * (H : ℝ))) :
    let h := (n : ℝ) ^ (-(1 / 1000 : ℝ)) / 16
    let N := 2 * n
    let M : ℕ → ℝ := fun j => 2 * (n : ℝ) / (2 : ℝ) ^ j
    let primeLog : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
    let trapW : ℕ → ℝ := fun k => ∑ j ∈ Finset.range J, taskTrap0 (1 / 4) (1 / 2 - h) h ((k : ℝ) / M j)
    let Wsm : ℕ → ℂ := fun k => ∑ j ∈ Finset.range J, ∑ s ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
      c s * (↑(φ ((k : ℝ) / M j)) * taskEFun ((s : ℝ) * ((k : ℝ) / M j)))
    let A2 : ℕ → ℂ := fun k => ((trapW k : ℂ) - Wsm k) * (primeLog k : ℂ)
    let B2 : ℕ → ℂ := fun k => (trapW k : ℂ) - Wsm k
    taskArcEnergy n N A2 B2 ≤ 100000 * (n : ℝ) ^ (998 / 1000 : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 := by
  intro h N M primeLog trapW Wsm A2 B2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < 1 + Real.log (n : ℝ) := by linarith
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hM_pos : ∀ j : ℕ, 0 < M j := fun j => by dsimp only [M]; positivity
  let Q : ℕ := ⌊(n : ℝ) ^ (2 / 7 : ℝ)⌋₊
  let δ : ℝ := 2 / (Real.pi ^ 2 * h * (H : ℝ))
  have hδ_le : δ ≤ 8 * (n : ℝ) ^ (-(1 / 1000 : ℝ)) := by
    have hden : (9 / 32 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) ≤ Real.pi ^ 2 * h * (H : ℝ) := by
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have hr_eq : (n : ℝ) ^ (-(1 / 1000 : ℝ)) * (n : ℝ) ^ (1 / 500 : ℝ) = (n : ℝ) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; congr 1; norm_num
      calc (9 / 32 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ)
          = 9 * ((n : ℝ) ^ (-(1 / 1000 : ℝ)) / 16) * ((n : ℝ) ^ (1 / 500 : ℝ) / 2) := by
            rw [← hr_eq]; ring
        _ ≤ Real.pi ^ 2 * h * (H : ℝ) :=
            mul_le_mul (mul_le_mul hpi2 le_rfl (by positivity) (by positivity)) hH_lower
              (by positivity) (by positivity)
    have hden_pos : 0 < Real.pi ^ 2 * h * (H : ℝ) := lt_of_lt_of_le (by positivity) hden
    dsimp only [δ]
    rw [div_le_iff₀ hden_pos]
    calc (2 : ℝ) ≤ (72 / 32 : ℝ) := by norm_num
      _ = (8 * (n : ℝ) ^ (-(1 / 1000 : ℝ))) * ((9 / 32 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ)) := by
          have hz : (n : ℝ) ^ (-(1 / 1000 : ℝ)) * (n : ℝ) ^ (1 / 1000 : ℝ) = 1 := by
            rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
          nlinarith
      _ ≤ (8 * (n : ℝ) ^ (-(1 / 1000 : ℝ))) * (Real.pi ^ 2 * h * (H : ℝ)) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
  have hB2_pt : ∀ k : ℕ, ‖B2 k‖ ≤ (J : ℝ) * δ := by
    intro k
    dsimp only [B2, trapW, Wsm]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ Finset.range J,
        ‖(taskTrap0 (1 / 4) (1 / 2 - h) h ((k : ℝ) / M j) : ℂ)
          - ∑ s ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
              c s * (↑(φ ((k : ℝ) / M j)) * taskEFun ((s : ℝ) * ((k : ℝ) / M j)))‖ ≤ δ := by
      intro j _
      let u : ℝ := (k : ℝ) / M j
      have hu_nonneg : 0 ≤ u := div_nonneg (Nat.cast_nonneg k) (hM_pos j).le
      by_cases hu1 : u ≤ 1
      · have hphi_trap : (taskTrap0 (1 / 4) (1 / 2 - h) h u : ℂ)
            = (φ u : ℂ) * (taskTrap0 (1 / 4) (1 / 2 - h) h u : ℂ) := by
          by_cases hz : taskTrap0 (1 / 4) (1 / 2 - h) h u = 0
          · rw [hz, Complex.ofReal_zero, mul_zero]
          · have hgt : 1 / 4 < u := by
              by_contra! hle
              exact hz (taskTrap0_left_zero hh_pos hle)
            have hlt : u < 1 / 2 := by
              by_contra! hge
              exact hz (taskTrap0_right_zero hh_pos (by linarith))
            have hfl : φ u = 1 := hflat u ⟨by linarith, by linarith⟩
            rw [hfl, Complex.ofReal_one, one_mul]
        have hrew : (taskTrap0 (1 / 4) (1 / 2 - h) h u : ℂ)
              - ∑ s ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), c s * (↑(φ u) * taskEFun ((s : ℝ) * u))
            = (φ u : ℂ) * ((taskTrap0 (1 / 4) (1 / 2 - h) h u : ℂ)
              - ∑ s ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), c s * taskEFun ((s : ℝ) * u)) := by
          conv_lhs => rw [hphi_trap]
          rw [mul_sub, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hbd u).1]
        calc φ u * ‖(taskTrap0 (1 / 4) (1 / 2 - h) h u : ℂ)
              - ∑ s ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), c s * taskEFun ((s : ℝ) * u)‖
            ≤ 1 * δ := mul_le_mul (hbd u).2 (hc_app u ⟨hu_nonneg, hu1⟩) (norm_nonneg _) zero_le_one
          _ = δ := one_mul δ
      · have hu_gt1 : 1 < u := lt_of_not_ge hu1
        have hnot : u ∉ Function.support φ := fun hs => (not_lt_of_gt hu_gt1) (hsupp hs).2
        have hphi0 : φ u = 0 := Function.notMem_support.mp hnot
        have hh_le : h ≤ 1 / 16 := by
          have hp : (n : ℝ) ^ (-(1 / 1000 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
          dsimp only [h]; linarith
        have htrap0 : taskTrap0 (1 / 4) (1 / 2 - h) h u = 0 :=
          taskTrap0_right_zero hh_pos (by linarith)
        change ‖(taskTrap0 (1 / 4) (1 / 2 - h) h u : ℂ)
            - ∑ s ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), c s * (↑(φ u) * taskEFun ((s : ℝ) * u))‖ ≤ δ
        rw [htrap0, hphi0, Complex.ofReal_zero, zero_sub]
        simp only [zero_mul, mul_zero, Finset.sum_const_zero, norm_neg, norm_zero]
        exact le_trans (norm_nonneg _) (hc_app 0 ⟨le_rfl, zero_le_one⟩)
    calc ∑ j ∈ Finset.range J,
          ‖(taskTrap0 (1 / 4) (1 / 2 - h) h ((k : ℝ) / M j) : ℂ)
            - ∑ s ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
                c s * (↑(φ ((k : ℝ) / M j)) * taskEFun ((s : ℝ) * ((k : ℝ) / M j)))‖
        ≤ ∑ _j ∈ Finset.range J, δ := Finset.sum_le_sum hterm
      _ = (J : ℝ) * δ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hprimeLog_le : ∀ k ∈ Finset.range (N + 1), |primeLog k| ≤ 1 + Real.log (n : ℝ) := by
    intro k hk
    dsimp only [primeLog]
    split_ifs with hpk
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hpk.pos
      have hkN : (k : ℝ) ≤ 2 * (n : ℝ) := by
        have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        dsimp only [N] at hk_le
        exact_mod_cast hk_le
      have hlogk : Real.log (k : ℝ) ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by exact_mod_cast hpk.pos) hkN
      rw [Real.log_mul (by norm_num) hn_pos.ne'] at hlogk
      have hlog2_le : Real.log 2 ≤ 1 := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
      rw [abs_of_nonneg (Real.log_nonneg hk1)]
      linarith
    · rw [abs_zero]
      linarith
  have hsumB2 : ∑ k ∈ Finset.range (N + 1), ‖B2 k‖ ^ 2
      ≤ 3 * (n : ℝ) * ((J : ℝ) * δ) ^ 2 := by
    have hcardR : ((Finset.range (N + 1)).card : ℝ) ≤ 3 * (n : ℝ) := by
      rw [Finset.card_range]
      dsimp only [N]
      have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      push_cast
      linarith
    calc ∑ k ∈ Finset.range (N + 1), ‖B2 k‖ ^ 2
        ≤ ∑ _k ∈ Finset.range (N + 1), ((J : ℝ) * δ) ^ 2 :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hB2_pt k) 2
      _ = ((Finset.range (N + 1)).card : ℝ) * ((J : ℝ) * δ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (n : ℝ) * ((J : ℝ) * δ) ^ 2 := mul_le_mul_of_nonneg_right hcardR (sq_nonneg _)
  have hsumA2 : ∑ k ∈ Finset.range (N + 1), ‖A2 k‖ ^ 2
      ≤ (1 + Real.log (n : ℝ)) ^ 2 * (3 * (n : ℝ) * ((J : ℝ) * δ) ^ 2) := by
    calc ∑ k ∈ Finset.range (N + 1), ‖A2 k‖ ^ 2
        = ∑ k ∈ Finset.range (N + 1), ‖B2 k‖ ^ 2 * |primeLog k| ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [A2, B2]
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ k ∈ Finset.range (N + 1), ‖B2 k‖ ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hprimeLog_le k hk) 2) (sq_nonneg _)
      _ = (1 + Real.log (n : ℝ)) ^ 2 * ∑ k ∈ Finset.range (N + 1), ‖B2 k‖ ^ 2 := by
          rw [← Finset.sum_mul]
          ring
      _ ≤ (1 + Real.log (n : ℝ)) ^ 2 * (3 * (n : ℝ) * ((J : ℝ) * δ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsumB2 (sq_nonneg _)
  have hlogQ_le : Real.log (Q : ℝ) + 1 ≤ 1 + Real.log (n : ℝ) := by
    by_cases hQ0 : Q = 0
    · rw [hQ0, Nat.cast_zero, Real.log_zero, zero_add]
      linarith
    · have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.pos_of_ne_zero hQ0
      have hQn : (Q : ℝ) ≤ n := by
        have hfl : (Q : ℝ) ≤ (n : ℝ) ^ (2 / 7 : ℝ) := Nat.floor_le (by positivity)
        have hr : (n : ℝ) ^ (2 / 7 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
        rw [Real.rpow_one] at hr
        exact hfl.trans hr
      linarith [Real.log_le_log (by linarith : (0 : ℝ) < Q) hQn]
  have hJd_sq : ((J : ℝ) * δ) ^ 2 ≤ 256 * (n : ℝ) ^ (-(1 / 500 : ℝ)) * (1 + Real.log (n : ℝ)) ^ 2 := by
    have hJd : (J : ℝ) * δ ≤ (2 * (1 + Real.log (n : ℝ))) * (8 * (n : ℝ) ^ (-(1 / 1000 : ℝ))) :=
      mul_le_mul hJ_bound hδ_le (le_trans (norm_nonneg _) (hc_app 0 ⟨le_rfl, zero_le_one⟩)) (by positivity)
    have hsq := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg J)
      (le_trans (norm_nonneg _) (hc_app 0 ⟨le_rfl, zero_le_one⟩))) hJd 2
    refine hsq.trans_eq ?_
    have hr : ((n : ℝ) ^ (-(1 / 1000 : ℝ))) ^ 2 = (n : ℝ) ^ (-(1 / 500 : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
      congr 1
      norm_num
    nlinarith [hr]
  have hnr : (n : ℝ) * (n : ℝ) ^ (-(1 / 500 : ℝ)) = (n : ℝ) ^ (998 / 1000 : ℝ) := by
    nth_rw 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]
    congr 1
    norm_num
  calc taskArcEnergy n N A2 B2
      ≤ 2 * ∑ k ∈ Finset.range (N + 1), ‖A2 k‖ ^ 2
        + 48 * (Real.log (Q : ℝ) + 1) * ∑ k ∈ Finset.range (N + 1), ‖B2 k‖ ^ 2 :=
        taskArcEnergy_norm_bound hn6 A2 B2
    _ ≤ 2 * ((1 + Real.log (n : ℝ)) ^ 2 * (3 * (n : ℝ) * ((J : ℝ) * δ) ^ 2))
        + 48 * (1 + Real.log (n : ℝ)) * (3 * (n : ℝ) * ((J : ℝ) * δ) ^ 2) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hsumA2 (by norm_num)) ?_
        refine mul_le_mul (mul_le_mul_of_nonneg_left hlogQ_le (by norm_num)) hsumB2
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ ≤ (6 * (1 + Real.log (n : ℝ)) ^ 2 + 144 * (1 + Real.log (n : ℝ))) * (n : ℝ)
          * (256 * (n : ℝ) ^ (-(1 / 500 : ℝ)) * (1 + Real.log (n : ℝ)) ^ 2) := by
        have hrew : 2 * ((1 + Real.log (n : ℝ)) ^ 2 * (3 * (n : ℝ) * ((J : ℝ) * δ) ^ 2))
            + 48 * (1 + Real.log (n : ℝ)) * (3 * (n : ℝ) * ((J : ℝ) * δ) ^ 2)
            = (6 * (1 + Real.log (n : ℝ)) ^ 2 + 144 * (1 + Real.log (n : ℝ))) * (n : ℝ) * ((J : ℝ) * δ) ^ 2 := by ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_left hJd_sq (by positivity)
    _ ≤ (150 * (1 + Real.log (n : ℝ)) ^ 2) * (n : ℝ)
          * (256 * (n : ℝ) ^ (-(1 / 500 : ℝ)) * (1 + Real.log (n : ℝ)) ^ 2) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hn_pos.le) (by positivity)
        have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
        nlinarith
    _ = 38400 * ((n : ℝ) * (n : ℝ) ^ (-(1 / 500 : ℝ))) * (1 + Real.log (n : ℝ)) ^ 4 := by ring
    _ ≤ 100000 * (n : ℝ) ^ (998 / 1000 : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 := by
        rw [hnr]
        nlinarith [Real.rpow_pos_of_pos hn_pos (998 / 1000 : ℝ), pow_nonneg hlog_pos.le 4]

private theorem task_main_h3_bound
    (n : ℕ) (hn6 : 6 ≤ n) (hlog1 : 1 ≤ Real.log (n : ℝ))
    (J : ℕ) (hJ_pos : 1 ≤ J) (hJ_bound : (J : ℝ) ≤ 2 * (1 + Real.log (n : ℝ)))
    (hMJ_last : 2 * (n : ℝ) / (2 : ℝ) ^ (J - 1) ≤ 4 * (n : ℝ) ^ (999 / 1000 : ℝ)) :
    let h := (n : ℝ) ^ (-(1 / 1000 : ℝ)) / 16
    let N := 2 * n
    let M : ℕ → ℝ := fun j => 2 * (n : ℝ) / (2 : ℝ) ^ j
    let primeLog : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
    let chiN : ℕ → ℝ := fun k => if k ≤ n then 1 else 0
    let trapW : ℕ → ℝ := fun k => ∑ j ∈ Finset.range J, taskTrap0 (1 / 4) (1 / 2 - h) h ((k : ℝ) / M j)
    let A3 : ℕ → ℂ := fun k => ↑((chiN k - trapW k) * primeLog k)
    let B3 : ℕ → ℂ := fun k => ↑(chiN k - trapW k)
    taskArcEnergy n N A3 B3 ≤ 1000 * (n : ℝ) ^ (999 / 1000 : ℝ) * (1 + Real.log (n : ℝ)) ^ 3 := by
  intro h N M primeLog chiN trapW A3 B3
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < 1 + Real.log (n : ℝ) := by linarith
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hh_le : h ≤ 1 / 16 := by
    have hpow_le : (n : ℝ) ^ (-(1 / 1000 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    dsimp only [h]; linarith
  have hM_pos : ∀ j : ℕ, 0 < M j := fun j => by dsimp only [M]; positivity
  have hM_le : ∀ j : ℕ, M j ≤ 2 * (n : ℝ) := by
    intro j; dsimp only [M]
    exact div_le_self (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  let Q : ℕ := ⌊(n : ℝ) ^ (2 / 7 : ℝ)⌋₊
  have hdisj_j : ∀ k : ℕ, ∀ j1 ∈ Finset.range J, ∀ j2 ∈ Finset.range J, j1 < j2 →
      taskTrap0 (1 / 4) (1 / 2 - h) h ((k : ℝ) / M j1) ≠ 0 →
      taskTrap0 (1 / 4) (1 / 2 - h) h ((k : ℝ) / M j2) = 0 := by
    intro k j1 _ j2 _ hlt hnz
    have hgt1 : 1 / 4 < (k : ℝ) / M j1 := by
      by_contra! hle
      exact hnz (taskTrap0_left_zero hh_pos hle)
    have hMj : 2 * M j2 ≤ M j1 := by
      dsimp only [M]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow : (2 : ℝ) ^ (j1 + 1) ≤ (2 : ℝ) ^ j2 :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      calc (2 : ℝ) * (2 * (n : ℝ)) * (2 : ℝ) ^ j1
          = 2 * (n : ℝ) * (2 : ℝ) ^ (j1 + 1) := by ring
        _ ≤ 2 * (n : ℝ) * (2 : ℝ) ^ j2 :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
    have hgt2 : 1 / 2 - h + h ≤ (k : ℝ) / M j2 := by
      have hhalf : (1 / 2 : ℝ) < (k : ℝ) / M j2 := by
        rw [lt_div_iff₀ (hM_pos j2)]
        have hk1 : M j1 / 4 < (k : ℝ) := (lt_div_iff₀ (hM_pos j1)).mp hgt1 |>.trans_eq' (by ring)
        linarith
      linarith
    exact taskTrap0_right_zero hh_pos hgt2
  have htrapW_01 : ∀ k : ℕ, 0 ≤ trapW k ∧ trapW k ≤ 1 := by
    intro k
    refine ⟨Finset.sum_nonneg fun j _ => (taskTrap0_bounds _).1, ?_⟩
    by_cases hex : ∃ j ∈ Finset.range J, taskTrap0 (1 / 4) (1 / 2 - h) h ((k : ℝ) / M j) ≠ 0
    · let j0 := Nat.find hex
      have hj0_spec := Nat.find_spec hex
      have hsingle : trapW k = taskTrap0 (1 / 4) (1 / 2 - h) h ((k : ℝ) / M j0) := by
        dsimp only [trapW]
        rw [Finset.sum_eq_single j0]
        · intro j hj hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · by_contra hnz
            exact Nat.find_min hex hlt ⟨hj, hnz⟩
          · exact hdisj_j k j0 hj0_spec.1 j hj hlt hj0_spec.2
        · intro hjnot
          exact absurd hj0_spec.1 hjnot
      rw [hsingle]
      exact (taskTrap0_bounds _).2
    · push_neg at hex
      dsimp only [trapW]
      rw [Finset.sum_eq_zero hex]
      norm_num
  have hB3_zero_gt : ∀ k : ℕ, n < k → B3 k = 0 ∧ A3 k = 0 := by
    intro k hk
    have hchi0 : chiN k = 0 := if_neg (by omega)
    have hW0 : trapW k = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      apply taskTrap0_right_zero hh_pos
      have hle : M j ≤ 2 * (n : ℝ) := hM_le j
      have hkR : (n : ℝ) < k := by exact_mod_cast hk
      have : 1 / 2 - h + h = 1 / 2 := by ring
      rw [this, le_div_iff₀ (hM_pos j)]
      linarith
    dsimp only [B3, A3]
    rw [hchi0, hW0, sub_self, zero_mul, Complex.ofReal_zero]
    exact ⟨rfl, rfl⟩
  let badLow : Finset ℕ := Finset.range (⌊(1 / 4 + h) * M (J - 1)⌋₊ + 1)
  let badGap : ℕ → Finset ℕ := fun j =>
    Finset.Icc (⌊(1 / 2 - h) * M j⌋₊ + 1) ⌊(1 / 2 + 2 * h) * M j⌋₊
  let badSet : Finset ℕ := badLow ∪ (Finset.range J).biUnion badGap
  have hsupp_bad : ∀ k ≤ n, chiN k - trapW k ≠ 0 → k ∈ badSet := by
    intro k hk_le hne
    have hchi1 : chiN k = 1 := if_pos hk_le
    rw [hchi1] at hne
    by_contra hnot
    rw [Finset.mem_union, not_or] at hnot
    have hnot_low : ¬ (k : ℝ) ≤ (1 / 4 + h) * M (J - 1) := by
      intro hle
      apply hnot.1
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.le_floor hle
    have hnot_gap : ∀ j ∈ Finset.range J,
        ¬ ((1 / 2 - h) * M j < (k : ℝ) ∧ (k : ℝ) ≤ (1 / 2 + 2 * h) * M j) := by
      intro j hj ⟨hlo, hhi⟩
      apply hnot.2
      rw [Finset.mem_biUnion]
      refine ⟨j, hj, Finset.mem_Icc.mpr ⟨?_, Nat.le_floor hhi⟩⟩
      by_contra! hlt
      have hle_fl : k ≤ ⌊(1 / 2 - h) * M j⌋₊ := by omega
      have hk_le : (k : ℝ) ≤ (1 / 2 - h) * M j :=
        (Nat.cast_le.mpr hle_fl).trans (Nat.floor_le (mul_nonneg (by linarith [hh_le]) (hM_pos j).le))
      linarith
    have htrap_eq1 : ∀ j0 ∈ Finset.range J,
        (1 / 4 + h) * M j0 ≤ (k : ℝ) → (k : ℝ) ≤ (1 / 2 - h) * M j0 → trapW k = 1 := by
      intro j0 hj0 hlo hhi
      have hm1 : taskTrap0 (1 / 4) (1 / 2 - h) h ((k : ℝ) / M j0) = 1 :=
        taskTrap0_mid_one hh_pos ((le_div_iff₀ (hM_pos j0)).mpr hlo)
          ((div_le_iff₀ (hM_pos j0)).mpr hhi)
      dsimp only [trapW]
      rw [Finset.sum_eq_single j0]
      · exact hm1
      · intro j hj hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · refine taskTrap0_left_zero hh_pos ?_
          have hM2 : 2 * M j0 ≤ M j := by
            dsimp only [M]
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ j0 :=
              pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
            calc (2 : ℝ) * (2 * (n : ℝ)) * (2 : ℝ) ^ j
                = 2 * (n : ℝ) * (2 : ℝ) ^ (j + 1) := by ring
              _ ≤ 2 * (n : ℝ) * (2 : ℝ) ^ j0 :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
          rw [div_le_iff₀ (hM_pos j)]
          linarith [mul_nonneg hh_pos.le (hM_pos j0).le]
        · exact hdisj_j k j0 hj0 j hj hlt (by rw [hm1]; norm_num)
      · intro hjnot
        exact absurd hj0 hjnot
    have hdown : ∀ j : ℕ, j ≤ J - 1 → (k : ℝ) ≤ (1 / 2 - h) * M j := by
      intro j
      induction j with
      | zero =>
        intro hj
        by_contra! hgt
        have hhi0 : (k : ℝ) ≤ (1 / 2 + 2 * h) * M 0 := by
          have hM0 : M 0 = 2 * (n : ℝ) := by simp [M]
          have hknR : (k : ℝ) ≤ n := by exact_mod_cast hk_le
          have h4h : 0 ≤ 4 * h * (n : ℝ) := by positivity
          linarith
        exact hnot_gap 0 (Finset.mem_range.mpr hJ_pos) ⟨hgt, hhi0⟩
      | succ j ih =>
        intro hj
        have hj_le : j ≤ J - 1 := by omega
        have hprev := ih hj_le
        have hjJ : j ∈ Finset.range J := Finset.mem_range.mpr (by omega)
        have hk_lt : (k : ℝ) < (1 / 4 + h) * M j := by
          by_contra! hge
          have hw1 := htrap_eq1 j hjJ hge hprev
          exact hne (by rw [hw1]; norm_num)
        have hM_half : M j = 2 * M (j + 1) := by
          dsimp only [M]
          rw [pow_succ']
          ring
        have hhi1 : (k : ℝ) ≤ (1 / 2 + 2 * h) * M (j + 1) := by
          rw [hM_half] at hk_lt
          linarith
        by_contra! hgt1
        exact hnot_gap (j + 1) (Finset.mem_range.mpr (by omega)) ⟨hgt1, hhi1⟩
    have hlast := hdown (J - 1) le_rfl
    have hge_last : (1 / 4 + h) * M (J - 1) ≤ (k : ℝ) := by
      by_contra! hlt
      exact hnot_low hlt.le
    have hw1 := htrap_eq1 (J - 1) (Finset.mem_range.mpr (by omega)) hge_last hlast
    exact hne (by rw [hw1]; norm_num)
  have hbad_card : (badSet.card : ℝ) ≤ 6 * (n : ℝ) ^ (999 / 1000 : ℝ) * (1 + Real.log (n : ℝ)) := by
    have hlow_card : (badLow.card : ℝ) ≤ 2 * (n : ℝ) ^ (999 / 1000 : ℝ) + 1 := by
      dsimp only [badLow]
      rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
      have hfl : (⌊(1 / 4 + h) * M (J - 1)⌋₊ : ℝ) ≤ (1 / 4 + h) * M (J - 1) :=
        Nat.floor_le (by positivity)
      have hmul : (1 / 4 + h) * M (J - 1) ≤ (5 / 16 : ℝ) * (4 * (n : ℝ) ^ (999 / 1000 : ℝ)) :=
        mul_le_mul (by linarith) hMJ_last (hM_pos _).le (by positivity)
      linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (999 / 1000 : ℝ) by positivity]
    have hgap_card : ∑ j ∈ Finset.range J, ((badGap j).card : ℝ)
        ≤ (n : ℝ) ^ (999 / 1000 : ℝ) + (J : ℝ) := by
      have hterm : ∀ j ∈ Finset.range J, ((badGap j).card : ℝ) ≤ 3 * h * M j + 1 := by
        intro j _
        dsimp only [badGap]
        have hle := task_nat_Ioc_card_le (A := (1 / 2 - h) * M j) (B := (1 / 2 + 2 * h) * M j)
          (mul_nonneg (by linarith) (hM_pos j).le)
          (mul_le_mul_of_nonneg_right (by linarith) (hM_pos j).le)
        linarith
      have hsumM : ∑ j ∈ Finset.range J, M j ≤ 4 * (n : ℝ) := by
        calc ∑ j ∈ Finset.range J, M j
            = (2 * (n : ℝ)) * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              dsimp only [M]
              rw [one_div_pow]
              ring
          _ ≤ (2 * (n : ℝ)) * 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) J]
              have hpow : 0 ≤ (1 / 2 : ℝ) ^ J := by positivity
              have : ((1 / 2 : ℝ) ^ J - 1) / ((1 / 2 : ℝ) - 1) = 2 - 2 * (1 / 2 : ℝ) ^ J := by ring
              rw [this]
              linarith
          _ = 4 * (n : ℝ) := by ring
      have hhn : h * (n : ℝ) = (n : ℝ) ^ (999 / 1000 : ℝ) / 16 := by
        dsimp only [h]
        rw [div_mul_eq_mul_div]
        congr 1
        nth_rw 2 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]
        congr 1
        norm_num
      calc ∑ j ∈ Finset.range J, ((badGap j).card : ℝ)
          ≤ ∑ j ∈ Finset.range J, (3 * h * M j + 1) := Finset.sum_le_sum hterm
        _ = 3 * h * (∑ j ∈ Finset.range J, M j) + (J : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
        _ ≤ 3 * h * (4 * (n : ℝ)) + (J : ℝ) := by
            exact add_le_add (mul_le_mul_of_nonneg_left hsumM (by positivity : 0 ≤ 3 * h)) le_rfl
        _ = (3 / 4 : ℝ) * (n : ℝ) ^ (999 / 1000 : ℝ) + (J : ℝ) := by
            have : 3 * h * (4 * (n : ℝ)) = 12 * (h * (n : ℝ)) := by ring
            rw [this, hhn]
            ring
        _ ≤ (n : ℝ) ^ (999 / 1000 : ℝ) + (J : ℝ) := by
            linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (999 / 1000 : ℝ) by positivity]
    have hunion : (badSet.card : ℝ) ≤ (badLow.card : ℝ) + ∑ j ∈ Finset.range J, ((badGap j).card : ℝ) := by
      dsimp only [badSet]
      have hnat : badSet.card ≤ badLow.card + ∑ j ∈ Finset.range J, (badGap j).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
      exact_mod_cast hnat
    have hr1 : (1 : ℝ) ≤ (n : ℝ) ^ (999 / 1000 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
    calc (badSet.card : ℝ)
        ≤ (2 * (n : ℝ) ^ (999 / 1000 : ℝ) + 1) + ((n : ℝ) ^ (999 / 1000 : ℝ) + (J : ℝ)) :=
          hunion.trans (add_le_add hlow_card hgap_card)
      _ ≤ 3 * (n : ℝ) ^ (999 / 1000 : ℝ) + 1 + 2 * (1 + Real.log (n : ℝ)) := by linarith
      _ ≤ 3 * (n : ℝ) ^ (999 / 1000 : ℝ) * (1 + Real.log (n : ℝ))
            + 1 * (n : ℝ) ^ (999 / 1000 : ℝ) * (1 + Real.log (n : ℝ))
            + 2 * (n : ℝ) ^ (999 / 1000 : ℝ) * (1 + Real.log (n : ℝ)) := by
          have h1 : 3 * (n : ℝ) ^ (999 / 1000 : ℝ) ≤ 3 * (n : ℝ) ^ (999 / 1000 : ℝ) * (1 + Real.log (n : ℝ)) :=
            le_mul_of_one_le_right (by positivity) h1log
          have h2 : (1 : ℝ) ≤ 1 * (n : ℝ) ^ (999 / 1000 : ℝ) * (1 + Real.log (n : ℝ)) := by nlinarith
          have h3 : 2 * (1 + Real.log (n : ℝ)) ≤ 2 * (n : ℝ) ^ (999 / 1000 : ℝ) * (1 + Real.log (n : ℝ)) := by
            nlinarith
          linarith
      _ = 6 * (n : ℝ) ^ (999 / 1000 : ℝ) * (1 + Real.log (n : ℝ)) := by ring
  have hsumB3 : ∑ k ∈ Finset.range (N + 1), ‖B3 k‖ ^ 2 ≤ (badSet.card : ℝ) := by
    have hterm : ∀ k ∈ Finset.range (N + 1),
        ‖B3 k‖ ^ 2 ≤ if k ∈ badSet then (1 : ℝ) else 0 := by
      intro k _
      by_cases hkn : k ≤ n
      · by_cases hmem : k ∈ badSet
        · rw [if_pos hmem]
          dsimp only [B3]
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
          have hchi1 : chiN k = 1 := if_pos hkn
          have h01 := htrapW_01 k
          rw [hchi1]
          nlinarith
        · rw [if_neg hmem]
          have hz : chiN k - trapW k = 0 := by
            by_contra hnz
            exact hmem (hsupp_bad k hkn hnz)
          dsimp only [B3]
          rw [hz, Complex.ofReal_zero, norm_zero, zero_pow (by decide)]
      · have hz := (hB3_zero_gt k (by omega)).1
        rw [hz, norm_zero, zero_pow (by decide)]
        split_ifs <;> norm_num
    calc ∑ k ∈ Finset.range (N + 1), ‖B3 k‖ ^ 2
        ≤ ∑ k ∈ Finset.range (N + 1), (if k ∈ badSet then (1 : ℝ) else 0) := Finset.sum_le_sum hterm
      _ ≤ ∑ k ∈ (Finset.range (N + 1) ∪ badSet), (if k ∈ badSet then (1 : ℝ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => by split_ifs <;> norm_num
      _ = (badSet.card : ℝ) := by
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range (N + 1) ∪ badSet).filter (fun k => k ∈ badSet) = badSet := by
            ext k; simp
          rw [hfilt]
          simp
  have hprimeLog_le3 : ∀ k ∈ Finset.range (N + 1), |primeLog k| ≤ 1 + Real.log (n : ℝ) := by
    intro k hk
    dsimp only [primeLog]
    split_ifs with hpk
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hpk.pos
      have hkN : (k : ℝ) ≤ 2 * (n : ℝ) := by
        have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        dsimp only [N] at hk_le
        exact_mod_cast hk_le
      have hlogk : Real.log (k : ℝ) ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by exact_mod_cast hpk.pos) hkN
      rw [Real.log_mul (by norm_num) hn_pos.ne'] at hlogk
      have hlog2_le : Real.log 2 ≤ 1 := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
      rw [abs_of_nonneg (Real.log_nonneg hk1)]
      linarith
    · rw [abs_zero]; linarith
  have hsumA3 : ∑ k ∈ Finset.range (N + 1), ‖A3 k‖ ^ 2
      ≤ (1 + Real.log (n : ℝ)) ^ 2 * (badSet.card : ℝ) := by
    calc ∑ k ∈ Finset.range (N + 1), ‖A3 k‖ ^ 2
        = ∑ k ∈ Finset.range (N + 1), ‖B3 k‖ ^ 2 * |primeLog k| ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [A3, B3]
          rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
      _ ≤ ∑ k ∈ Finset.range (N + 1), ‖B3 k‖ ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hprimeLog_le3 k hk) 2) (sq_nonneg _)
      _ = (1 + Real.log (n : ℝ)) ^ 2 * ∑ k ∈ Finset.range (N + 1), ‖B3 k‖ ^ 2 := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (1 + Real.log (n : ℝ)) ^ 2 * (badSet.card : ℝ) :=
          mul_le_mul_of_nonneg_left hsumB3 (sq_nonneg _)
  have hlogQ_le3 : Real.log (Q : ℝ) + 1 ≤ 1 + Real.log (n : ℝ) := by
    by_cases hQ0 : Q = 0
    · rw [hQ0, Nat.cast_zero, Real.log_zero, zero_add]; linarith
    · have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.pos_of_ne_zero hQ0
      have hQn : (Q : ℝ) ≤ n := by
        have hfl : (Q : ℝ) ≤ (n : ℝ) ^ (2 / 7 : ℝ) := Nat.floor_le (by positivity)
        have hr : (n : ℝ) ^ (2 / 7 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
        rw [Real.rpow_one] at hr
        exact hfl.trans hr
      linarith [Real.log_le_log (by linarith : (0 : ℝ) < Q) hQn]
  calc taskArcEnergy n N A3 B3
      ≤ 2 * ∑ k ∈ Finset.range (N + 1), ‖A3 k‖ ^ 2
        + 48 * (Real.log (Q : ℝ) + 1) * ∑ k ∈ Finset.range (N + 1), ‖B3 k‖ ^ 2 :=
        taskArcEnergy_norm_bound hn6 A3 B3
    _ ≤ 2 * ((1 + Real.log (n : ℝ)) ^ 2 * (badSet.card : ℝ))
        + 48 * (1 + Real.log (n : ℝ)) * (badSet.card : ℝ) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hsumA3 (by norm_num)) ?_
        refine mul_le_mul (mul_le_mul_of_nonneg_left hlogQ_le3 (by norm_num)) hsumB3
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = (2 * (1 + Real.log (n : ℝ)) ^ 2 + 48 * (1 + Real.log (n : ℝ))) * (badSet.card : ℝ) := by ring
    _ ≤ (50 * (1 + Real.log (n : ℝ)) ^ 2) * (6 * (n : ℝ) ^ (999 / 1000 : ℝ) * (1 + Real.log (n : ℝ))) := by
        refine mul_le_mul ?_ hbad_card (Nat.cast_nonneg _) (by positivity)
        have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
        nlinarith
    _ ≤ 1000 * (n : ℝ) ^ (999 / 1000 : ℝ) * (1 + Real.log (n : ℝ)) ^ 3 := by
        nlinarith [Real.rpow_pos_of_pos hn_pos (999 / 1000 : ℝ), pow_nonneg hlog_pos.le 3]

private theorem task_main_h4_bound
    (n : ℕ) (hn6 : 6 ≤ n) (hlog1 : 1 ≤ Real.log (n : ℝ)) :
    let N := 2 * n
    let primeLog : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
    let chiN : ℕ → ℝ := fun k => if k ≤ n then 1 else 0
    let A4 : ℕ → ℂ := fun k => ↑(chiN k * (ArithmeticFunction.vonMangoldt k - primeLog k))
    let B4 : ℕ → ℂ := fun _ => 0
    taskArcEnergy n N A4 B4 ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log (n : ℝ)) ^ 3 := by
  intro N primeLog chiN A4 B4
  let Q : ℕ := ⌊(n : ℝ) ^ (2 / 7 : ℝ)⌋₊
  let ppSet := (Finset.range (n + 1)).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)
  have hsumB4 : ∑ k ∈ Finset.range (N + 1), ‖B4 k‖ ^ 2 = 0 := by simp [B4]
  have htermA4 : ∀ k ∈ Finset.range (N + 1),
      ‖A4 k‖ ^ 2 ≤ if k ∈ ppSet then (1 + Real.log (n : ℝ)) ^ 2 else 0 := by
    intro k _
    by_cases hk_pp : k ∈ ppSet
    · rw [if_pos hk_pp]
      obtain ⟨hr, hpp, hnp⟩ := Finset.mem_filter.mp hk_pp
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      dsimp only [A4]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_pow]
      have hchi1 : |chiN k| ≤ 1 := by simp [chiN, hkn]
      have hpl0 : primeLog k = 0 := by simp [primeLog, hnp]
      have hlam : ArithmeticFunction.vonMangoldt k = Real.log (k.minFac : ℝ) := by
        rw [ArithmeticFunction.vonMangoldt_apply, if_pos hpp]
      have hmf_pos : 1 ≤ k.minFac := Nat.minFac_pos k
      have hmf_le : k.minFac ≤ n := (Nat.minFac_le hpp.pos).trans hkn
      have hlam_abs : |ArithmeticFunction.vonMangoldt k - primeLog k| ≤ 1 + Real.log (n : ℝ) := by
        rw [hpl0, sub_zero, hlam, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hmf_pos))]
        have hll := Real.log_le_log (by exact_mod_cast hmf_pos) (by exact_mod_cast hmf_le : (k.minFac : ℝ) ≤ n)
        linarith
      calc |chiN k| ^ 2 * |ArithmeticFunction.vonMangoldt k - primeLog k| ^ 2
          ≤ 1 ^ 2 * (1 + Real.log (n : ℝ)) ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hchi1 2)
              (pow_le_pow_left₀ (abs_nonneg _) hlam_abs 2) (sq_nonneg _) (by positivity)
        _ = (1 + Real.log (n : ℝ)) ^ 2 := by ring
    · rw [if_neg hk_pp]
      have hz : A4 k = 0 := by
        by_cases hkn : k ≤ n
        · have hnot : ¬ (IsPrimePow k ∧ ¬ k.Prime) := by
            intro h
            exact hk_pp (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkn), h⟩)
          have hdiff0 : ArithmeticFunction.vonMangoldt k - primeLog k = 0 := by
            by_cases hpp : IsPrimePow k
            · have hkp : k.Prime := by tauto
              dsimp only [primeLog]
              rw [ArithmeticFunction.vonMangoldt_apply, if_pos hpp, if_pos hkp, hkp.minFac_eq, sub_self]
            · have hknp : ¬ k.Prime := fun hp => hpp hp.isPrimePow
              dsimp only [primeLog]
              rw [ArithmeticFunction.vonMangoldt_apply, if_neg hpp, if_neg hknp, sub_self]
          dsimp only [A4]
          rw [hdiff0, mul_zero, Complex.ofReal_zero]
        · dsimp only [A4]
          rw [show chiN k = 0 from if_neg hkn, zero_mul, Complex.ofReal_zero]
      rw [hz, norm_zero, zero_pow (by decide)]
  have hcard_pp : (ppSet.card : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log (n : ℝ)) := by
    have hc := task_proper_prime_power_card n
    have hsqrt : (n.sqrt : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le n)
    have hnlog : (Nat.log 2 n : ℝ) ≤ 2 * (1 + Real.log (n : ℝ)) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ n := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      have hlogp := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlogp
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have : (Nat.log 2 n : ℝ) * (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
        nlinarith [(Nat.cast_nonneg (Nat.log 2 n) : (0 : ℝ) ≤ _)]
      linarith
    calc (ppSet.card : ℝ)
        ≤ (n.sqrt : ℝ) * (Nat.log 2 n : ℝ) := by exact_mod_cast hc
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (2 * (1 + Real.log (n : ℝ))) :=
          mul_le_mul hsqrt hnlog (Nat.cast_nonneg _) (by positivity)
      _ = 2 * (n : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log (n : ℝ)) := by ring
  have hsumA4 : ∑ k ∈ Finset.range (N + 1), ‖A4 k‖ ^ 2
      ≤ (ppSet.card : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 := by
    calc ∑ k ∈ Finset.range (N + 1), ‖A4 k‖ ^ 2
        ≤ ∑ k ∈ Finset.range (N + 1), (if k ∈ ppSet then (1 + Real.log (n : ℝ)) ^ 2 else 0) :=
          Finset.sum_le_sum htermA4
      _ ≤ ∑ k ∈ (Finset.range (N + 1) ∪ ppSet),
            (if k ∈ ppSet then (1 + Real.log (n : ℝ)) ^ 2 else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => by
            split_ifs <;> positivity
      _ = (ppSet.card : ℝ) * (1 + Real.log (n : ℝ)) ^ 2 := by
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range (N + 1) ∪ ppSet).filter (fun k => k ∈ ppSet) = ppSet := by
            ext k; simp
          rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  calc taskArcEnergy n N A4 B4
      ≤ 2 * ∑ k ∈ Finset.range (N + 1), ‖A4 k‖ ^ 2
        + 48 * (Real.log (Q : ℝ) + 1) * ∑ k ∈ Finset.range (N + 1), ‖B4 k‖ ^ 2 :=
        taskArcEnergy_norm_bound hn6 A4 B4
    _ = 2 * ∑ k ∈ Finset.range (N + 1), ‖A4 k‖ ^ 2 := by rw [hsumB4, mul_zero, add_zero]
    _ ≤ 2 * ((ppSet.card : ℝ) * (1 + Real.log (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsumA4 (by norm_num)
    _ ≤ 2 * ((2 * (n : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log (n : ℝ))) * (1 + Real.log (n : ℝ)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_pp (sq_nonneg _)) (by norm_num)
    _ = 4 * (n : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log (n : ℝ)) ^ 3 := by ring

theorem Conjectures.Cuts.Taskd12de998877c9b9fd69a36e0 : (have x1 : ℕ → ℝ → ℤ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun (x1 : ℕ) (x2 : ℝ) (x3 : ℤ) (x4 x5 : ℕ → ℝ) =>   have x6 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x1 / (2 : ℕ));   have x7 : ℕ := ⌊(↑x1 : ℝ) ^ (2 / 7 : ℝ)⌋₊;   have x8 : (ℕ → ℂ) → ℝ → ℂ := fun (x8 : ℕ → ℂ) (x9 : ℝ) => ∑ x10 ∈ Finset.range (⌊x2⌋₊ + (1 : ℕ)), x8 x10 * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x10 : ℝ) * x9)) : ℂ) * Complex.I);   ∫ (x9 : ℝ) in (0 : ℝ)..(1 : ℝ), ∑ x10 ∈ Finset.Icc (1 : ℕ) x7, ∑ x11 ∈ Finset.range (x10 + (1 : ℕ)) with x11.Coprime x10, ({x12 : ℝ | |x12 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ (↑x7 : ℝ) / ((↑x10 : ℝ) * (↑x1 : ℝ))} ∩ {x12 : ℝ | (1 / 2 : ℝ) < (∑ x13 ∈ Finset.range x6, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x13 + (1 : ℕ)) * x12)) / (↑x6 : ℝ)}).indicator (fun (x12 : ℝ) => ‖x8 (fun (x13 : ℕ) => (↑(x4 x13 * x5 x13) : ℂ)) (x12 + (↑x3 : ℝ) / x2) - (↑((ArithmeticFunction.moebius : ℕ → ℤ) x10) : ℂ) / (↑x10.totient : ℂ) * x8 (fun (x13 : ℕ) => (↑(x4 x13) : ℂ)) (x12 - (↑x11 : ℝ) / (↑x10 : ℝ) + (↑x3 : ℝ) / x2)‖ ^ (2 : ℕ)) x9; ∀ (x2 : ℝ → ℝ), ContDiff ℝ ⊤ x2 → Function.support x2 ⊆ Set.Ioo (0 : ℝ) (1 : ℝ) → (∀ x5 ∈ Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ), x2 x5 = (1 : ℝ)) → (∀ (x6 : ℝ), (0 : ℝ) ≤ x2 x6 ∧ x2 x6 ≤ (1 : ℝ)) → ∀ (x7 : ℝ), (0 : ℝ) < x7 → ∃ (x9 : ℕ), ∀ x10 ≥ x9, (∀ (x12 : ℝ), (↑x10 : ℝ) ^ (999 / 1000 : ℝ) / (16 : ℝ) ≤ x12 → x12 ≤ (4 : ℝ) * (↑x10 : ℝ) + (4 : ℝ) → ∀ (x15 : ℤ), |(↑x15 : ℝ)| ≤ (↑x10 : ℝ) ^ (1 / 500 : ℝ) → (x1 x10 x12 x15 (fun (x17 : ℕ) => x2 ((↑x17 : ℝ) / x12)) fun (x17 : ℕ) => if Nat.Prime x17 then Real.log (↑x17 : ℝ) else (0 : ℝ)) ≤ (↑x10 : ℝ) / ((1 : ℝ) + Real.log (↑x10 : ℝ)) ^ (10 : ℕ)) → x1 x10 (↑x10 : ℝ) (0 : ℤ) (fun (x13 : ℕ) => (1 : ℝ)) (⇑ArithmeticFunction.vonMangoldt : ℕ → ℝ) ≤ (↑x10 : ℝ) / (x7 * ((1 : ℝ) + Real.log (↑x10 : ℝ)) ^ (2 : ℕ))) := by
  intro x1 φ _ hsupp hflat hbd A hA
  have hlarge : ∀ᶠ n : ℕ in Filter.atTop,
      6 ≤ n ∧
      (2 : ℝ) ≤ (n : ℝ) ^ (1 / 500 : ℝ) ∧
      (1 : ℝ) ≤ Real.log (n : ℝ) ∧
      128 * A ≤ (1 + Real.log (n : ℝ)) ^ 4 ∧
      80000000 * A * (1 + Real.log (n : ℝ)) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by
    have hev6 : ∀ᶠ n : ℕ in Filter.atTop, 6 ≤ n := Filter.eventually_ge_atTop 6
    have hev_rpow : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ (n : ℝ) ^ (1 / 500 : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 500)).eventually_ge_atTop 2)
    have hev_log : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) ≤ Real.log (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)
    have hev_A : ∀ᶠ n : ℕ in Filter.atTop, 128 * A ≤ (1 + Real.log (n : ℝ)) ^ 4 := by
      have hlog4 := Real.tendsto_log_atTop.eventually_ge_atTop (128 * A + 1)
      filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog4] with n hn
      have h1 : 1 ≤ 1 + Real.log (n : ℝ) := by linarith [hA]
      have h2 : 128 * A ≤ 1 + Real.log (n : ℝ) := by linarith
      exact h2.trans (le_self_pow₀ h1 (by decide))
    have hev_lo : ∀ᶠ n : ℕ in Filter.atTop,
        80000000 * A * (1 + Real.log (n : ℝ)) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by
      have hlo : Real.log =o[Filter.atTop] fun x : ℝ => x ^ (1 / 12000 : ℝ) :=
        isLittleO_log_rpow_atTop (by norm_num)
      have hbound := hlo.bound (by norm_num : (0 : ℝ) < 1 / 2)
      have hev_c : ∀ᶠ x : ℝ in Filter.atTop, 80000000 * A ≤ x ^ (1 / 2000 : ℝ) :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2000)).eventually_ge_atTop (80000000 * A)
      filter_upwards [tendsto_natCast_atTop_atTop.eventually hbound,
        hev_log,
        tendsto_natCast_atTop_atTop.eventually hev_c] with n hb hlg hc
      have hn_gt1 : (1 : ℝ) < n := by
        by_contra! hle
        have hnp := Real.log_nonpos (by positivity) hle
        linarith
      have habs : Real.log (n : ℝ) ≤ (1 / 2) * (n : ℝ) ^ (1 / 12000 : ℝ) := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)] at hb
        exact hb
      have h16 : (1 + Real.log (n : ℝ)) ^ (6 : ℕ) ≤ ((n : ℝ) ^ (1 / 12000 : ℝ)) ^ (6 : ℕ) :=
        pow_le_pow_left₀ (by positivity) (by linarith) 6
      have hr6 : ((n : ℝ) ^ (1 / 12000 : ℝ)) ^ (6 : ℕ) = (n : ℝ) ^ (1 / 2000 : ℝ) := by
        rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]
        congr 1
        norm_num
      rw [hr6] at h16
      calc 80000000 * A * (1 + Real.log (n : ℝ)) ^ 6
          ≤ (n : ℝ) ^ (1 / 2000 : ℝ) * (n : ℝ) ^ (1 / 2000 : ℝ) := by
            exact mul_le_mul hc h16 (by positivity) (by positivity)
        _ = (n : ℝ) ^ (1 / 1000 : ℝ) := by
            rw [← Real.rpow_add (by positivity)]
            congr 1
            norm_num
    exact hev6.and (hev_rpow.and (hev_log.and (hev_A.and hev_lo)))
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hlarge
  refine ⟨N0, fun n hn0 hsmooth => ?_⟩
  obtain ⟨hn6, hrpow2, hlog1, hA_dom, hlo_dom⟩ := hN0 n hn0
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < 1 + Real.log (n : ℝ) := by linarith
  let N : ℕ := 2 * n
  let Q : ℕ := ⌊(n : ℝ) ^ (2 / 7 : ℝ)⌋₊
  let h : ℝ := (n : ℝ) ^ (-(1 / 1000 : ℝ)) / 16
  let H : ℕ := ⌊(n : ℝ) ^ (1 / 500 : ℝ)⌋₊
  have hh_pos : 0 < h := by positivity
  have hh_le : h ≤ 1 / 16 := by
    have hpow_le : (n : ℝ) ^ (-(1 / 1000 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    dsimp only [h]
    linarith
  have ha_ge : (1 / 8 : ℝ) ≤ 1 / 4 := by norm_num
  have hab_le : (1 / 4 : ℝ) + h ≤ 1 / 2 - h := by linarith
  have hbh_le : (1 / 2 : ℝ) - h + h ≤ 7 / 8 := by norm_num
  have hH_ge1 : 1 ≤ H := by
    dsimp only [H]
    exact Nat.le_floor (by linarith)
  have hH_lower : (n : ℝ) ^ (1 / 500 : ℝ) / 2 ≤ H := by
    have hlt := Nat.sub_one_lt_floor ((n : ℝ) ^ (1 / 500 : ℝ))
    dsimp only [H] at *
    linarith
  have hH_upper : (H : ℝ) ≤ (n : ℝ) ^ (1 / 500 : ℝ) := Nat.floor_le (by positivity)
  have hex_J : ∃ j : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ j * (n : ℝ) ^ (999 / 1000 : ℝ) := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (n : ℝ) (by norm_num : (1 : ℝ) < 2)
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (999 / 1000 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    refine ⟨j, ?_⟩
    calc (n : ℝ) ≤ (2 : ℝ) ^ j := hj.le
      _ = (2 : ℝ) ^ j * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ) ^ j * (n : ℝ) ^ (999 / 1000 : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
  let J : ℕ := Nat.find hex_J
  have hJ_spec : (n : ℝ) ≤ (2 : ℝ) ^ J * (n : ℝ) ^ (999 / 1000 : ℝ) := Nat.find_spec hex_J
  have hJ_min : ∀ j < J, (2 : ℝ) ^ j * (n : ℝ) ^ (999 / 1000 : ℝ) < n :=
    fun j hj => lt_of_not_ge (Nat.find_min hex_J hj)
  have hJ_pos : 1 ≤ J := by
    by_contra! h0
    have hJ0 : J = 0 := by omega
    rw [hJ0, pow_zero, one_mul] at hJ_spec
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hlt : (n : ℝ) ^ (999 / 1000 : ℝ) < (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hn1 (by norm_num)
    rw [Real.rpow_one] at hlt
    linarith
  have hJ_bound : (J : ℝ) ≤ 2 * (1 + Real.log (n : ℝ)) := by
    have hJ1 : J - 1 < J := by omega
    have hlt := hJ_min (J - 1) hJ1
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (999 / 1000 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    have hpow_le : (2 : ℝ) ^ (J - 1) ≤ n := by
      calc (2 : ℝ) ^ (J - 1) = (2 : ℝ) ^ (J - 1) * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ (J - 1) * (n : ℝ) ^ (999 / 1000 : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ n := hlt.le
    have hlog_pow := Real.log_le_log (by positivity) hpow_le
    rw [Real.log_pow] at hlog_pow
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hJ1R : ((J - 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have : ((J - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
        nlinarith [(Nat.cast_nonneg (J - 1) : (0 : ℝ) ≤ _)]
      linarith
    have hJ_cast : (J : ℝ) = ((J - 1 : ℕ) : ℝ) + 1 := by
      have : J = (J - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast
      ring
    linarith
  let M : ℕ → ℝ := fun j => 2 * (n : ℝ) / (2 : ℝ) ^ j
  have hM_pos : ∀ j : ℕ, 0 < M j := fun j => by dsimp only [M]; positivity
  have hM_le : ∀ j : ℕ, M j ≤ 2 * (n : ℝ) := by
    intro j
    dsimp only [M]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    exact div_le_self (by positivity) h1
  have hM_range : ∀ j < J,
      (n : ℝ) ^ (999 / 1000 : ℝ) / 16 ≤ M j ∧ M j ≤ 4 * (n : ℝ) + 4 := by
    intro j hj
    refine ⟨?_, ?_⟩
    · have hmin := hJ_min j hj
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have hge2 : 2 * (n : ℝ) ^ (999 / 1000 : ℝ) ≤ M j := by
        dsimp only [M]
        rw [le_div_iff₀ hpow_pos]
        linarith
      linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (999 / 1000 : ℝ) by positivity]
    · linarith [hM_le j]
  have hMJ_last : M (J - 1) ≤ 4 * (n : ℝ) ^ (999 / 1000 : ℝ) := by
    have hpow_eq : (2 : ℝ) ^ J = 2 * (2 : ℝ) ^ (J - 1) := by
      conv_lhs => rw [show J = (J - 1) + 1 by omega, pow_succ']
    rw [hpow_eq] at hJ_spec
    dsimp only [M]
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨c, hc_l1, hc_app⟩ :=
    taskTrap_fourier_approx hh_pos ha_ge hab_le hbh_le H hH_ge1
  let primeLog : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
  let chiN : ℕ → ℝ := fun k => if k ≤ n then 1 else 0
  let trapW : ℕ → ℝ := fun k => ∑ j ∈ Finset.range J, taskTrap0 (1 / 4) (1 / 2 - h) h ((k : ℝ) / M j)
  let Wsm : ℕ → ℂ := fun k =>
    ∑ j ∈ Finset.range J, ∑ s ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
      c s * (↑(φ ((k : ℝ) / M j)) * taskEFun ((s : ℝ) * ((k : ℝ) / M j)))
  let A1 : ℕ → ℂ := fun k => Wsm k * (primeLog k : ℂ)
  let B1 : ℕ → ℂ := Wsm
  let A2 : ℕ → ℂ := fun k => ((trapW k : ℂ) - Wsm k) * (primeLog k : ℂ)
  let B2 : ℕ → ℂ := fun k => (trapW k : ℂ) - Wsm k
  let A3 : ℕ → ℂ := fun k => ↑((chiN k - trapW k) * primeLog k)
  let B3 : ℕ → ℂ := fun k => ↑(chiN k - trapW k)
  let A4 : ℕ → ℂ := fun k => ↑(chiN k * (ArithmeticFunction.vonMangoldt k - primeLog k))
  let B4 : ℕ → ℂ := fun _ => 0
  have hx1_eq : x1 n (n : ℝ) (0 : ℤ) (fun _ => 1) (⇑ArithmeticFunction.vonMangoldt)
      = taskArcEnergy n N (fun k => A1 k + A2 k + A3 k + A4 k) (fun k => B1 k + B2 k + B3 k + B4 k) := by
    dsimp only [x1]
    refine task_x1_eq_taskArcEnergy n N (n : ℝ) (0 : ℤ) (fun _ => 1)
      (⇑ArithmeticFunction.vonMangoldt) (fun k => A1 k + A2 k + A3 k + A4 k)
      (fun k => B1 k + B2 k + B3 k + B4 k) (fun u => ?_) (fun u => ?_)
    · have hsum_A : ∀ k : ℕ, A1 k + A2 k + A3 k + A4 k = ↑(chiN k * ArithmeticFunction.vonMangoldt k) := by
        intro k
        dsimp only [A1, A2, A3, A4]
        push_cast
        ring
      dsimp only [taskESum]
      simp_rw [hsum_A]
      rw [Nat.floor_natCast]
      have hsub : Finset.range (n + 1) ⊆ Finset.range (N + 1) :=
        Finset.range_mono (by dsimp only [N]; omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp [chiN, hkn, taskEFun]
      · intro k _ hk_not
        have hkn : ¬ k ≤ n := by rw [Finset.mem_range] at hk_not; omega
        simp [chiN, hkn]
    · have hsum_B : ∀ k : ℕ, B1 k + B2 k + B3 k + B4 k = ↑(chiN k) := by
        intro k
        dsimp only [B1, B2, B3, B4]
        push_cast
        ring
      dsimp only [taskESum]
      simp_rw [hsum_B]
      rw [Nat.floor_natCast]
      have hsub : Finset.range (n + 1) ⊆ Finset.range (N + 1) :=
        Finset.range_mono (by dsimp only [N]; omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp [chiN, hkn, taskEFun]
      · intro k _ hk_not
        have hkn : ¬ k ≤ n := by rw [Finset.mem_range] at hk_not; omega
        simp [chiN, hkn]
  have h1_bound : taskArcEnergy n N A1 B1 ≤ 16 * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 6 := by
    let P := Finset.range J ×ˢ Finset.Icc (-(H : ℤ)) (H : ℤ)
    let wP : ℕ × ℤ → ℂ := fun p => c p.2
    let AP : (ℕ × ℤ) → ℕ → ℂ := fun p k => ↑(φ ((k : ℝ) / M p.1) * primeLog k) * taskEFun ((p.2 : ℝ) * ((k : ℝ) / M p.1))
    let BP : (ℕ × ℤ) → ℕ → ℂ := fun p k => ↑(φ ((k : ℝ) / M p.1)) * taskEFun ((p.2 : ℝ) * ((k : ℝ) / M p.1))
    have hA1_eq : A1 = fun k => ∑ p ∈ P, wP p * AP p k := by
      ext k
      dsimp only [A1, Wsm, P, wP, AP]
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      push_cast
      ring
    have hB1_eq : B1 = fun k => ∑ p ∈ P, wP p * BP p k := by
      ext k
      dsimp only [B1, Wsm, P, wP, BP]
      rw [Finset.sum_product]
    have hE_piece : ∀ p ∈ P, taskArcEnergy n N (AP p) (BP p)
        ≤ (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 10 := by
      intro ⟨j, s⟩ hp
      obtain ⟨hj, hs⟩ := Finset.mem_product.mp hp
      have hjJ : j < J := Finset.mem_range.mp hj
      have hsH : |(s : ℝ)| ≤ (n : ℝ) ^ (1 / 500 : ℝ) := by
        have hmem := Finset.mem_Icc.mp hs
        have hleH : |(s : ℝ)| ≤ (H : ℝ) := abs_le.mpr ⟨by exact_mod_cast hmem.1, by exact_mod_cast hmem.2⟩
        exact hleH.trans hH_upper
      have hMr := hM_range j hjJ
      have hsm := hsmooth (M j) hMr.1 hMr.2 s hsH
      have hpeq : x1 n (M j) s (fun k => φ ((k : ℝ) / M j)) primeLog
          = taskArcEnergy n N (AP (j, s)) (BP (j, s)) := by
        dsimp only [x1]
        refine task_x1_eq_taskArcEnergy n N (M j) s (fun k => φ ((k : ℝ) / M j)) primeLog
          (AP (j, s)) (BP (j, s)) (fun u => ?_) (fun u => ?_)
        · have hsub : Finset.range (⌊M j⌋₊ + 1) ⊆ Finset.range (N + 1) := by
            refine Finset.range_mono ?_
            have hfl : ⌊M j⌋₊ ≤ N := Nat.floor_le_of_le (by dsimp only [N]; exact_mod_cast hM_le j)
            omega
          dsimp only [taskESum, AP]
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun k _ => ?_
            have hexp : taskEFun ((s : ℝ) * ((k : ℝ) / M j)) * taskEFun ((k : ℝ) * u)
                = Complex.exp (↑(2 * Real.pi * ((k : ℝ) * (u + (s : ℝ) / M j))) * Complex.I) := by
              rw [← taskEFun_add]
              dsimp only [taskEFun]
              congr 1; congr 1; congr 1
              ring
            rw [mul_assoc (↑(φ ((k : ℝ) / M j) * primeLog k) : ℂ), hexp]
          · intro k _ hk_not
            rw [Finset.mem_range] at hk_not
            have hk_gt : M j < k := lt_of_lt_of_le (Nat.lt_floor_add_one (M j))
              (by exact_mod_cast (by omega : ⌊M j⌋₊ + 1 ≤ k))
            have hu_gt : 1 < (k : ℝ) / M j := (one_lt_div (hM_pos j)).mpr hk_gt
            have hnot : (k : ℝ) / M j ∉ Function.support φ := fun hs =>
              (not_lt_of_gt hu_gt) (hsupp hs).2
            rw [Function.notMem_support.mp hnot]
            simp
        · have hsub : Finset.range (⌊M j⌋₊ + 1) ⊆ Finset.range (N + 1) := by
            refine Finset.range_mono ?_
            have hfl : ⌊M j⌋₊ ≤ N := Nat.floor_le_of_le (by dsimp only [N]; exact_mod_cast hM_le j)
            omega
          dsimp only [taskESum, BP]
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun k _ => ?_
            have hexp : taskEFun ((s : ℝ) * ((k : ℝ) / M j)) * taskEFun ((k : ℝ) * u)
                = Complex.exp (↑(2 * Real.pi * ((k : ℝ) * (u + (s : ℝ) / M j))) * Complex.I) := by
              rw [← taskEFun_add]
              dsimp only [taskEFun]
              congr 1; congr 1; congr 1
              ring
            rw [mul_assoc (↑(φ ((k : ℝ) / M j)) : ℂ), hexp]
          · intro k _ hk_not
            rw [Finset.mem_range] at hk_not
            have hk_gt : M j < k := lt_of_lt_of_le (Nat.lt_floor_add_one (M j))
              (by exact_mod_cast (by omega : ⌊M j⌋₊ + 1 ≤ k))
            have hu_gt : 1 < (k : ℝ) / M j := (one_lt_div (hM_pos j)).mpr hk_gt
            have hnot : (k : ℝ) / M j ∉ Function.support φ := fun hs =>
              (not_lt_of_gt hu_gt) (hsupp hs).2
            rw [Function.notMem_support.mp hnot]
            simp
      rw [← hpeq]
      exact hsm
    have hw_sum : ∑ p ∈ P, ‖wP p‖ ≤ 4 * (1 + Real.log (n : ℝ)) ^ 2 := by
      have hlogH : Real.log (H : ℝ) ≤ Real.log (n : ℝ) := by
        refine Real.log_le_log (by exact_mod_cast hH_ge1) ?_
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        have hrle : (n : ℝ) ^ (1 / 500 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        rw [Real.rpow_one] at hrle
        exact hH_upper.trans hrle
      have hc2 : 1 + (2 / Real.pi) * (Real.log (H : ℝ) + 1) ≤ 2 * (1 + Real.log (n : ℝ)) := by
        have hpi : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
        have h0 : 0 ≤ Real.log (H : ℝ) + 1 := by
          have : (1 : ℝ) ≤ H := by exact_mod_cast hH_ge1
          linarith [Real.log_nonneg this]
        have hm := mul_le_mul_of_nonneg_right hpi h0
        linarith
      have hprod : ∑ p ∈ P, ‖wP p‖ = (J : ℝ) * ∑ s ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), ‖c s‖ := by
        dsimp only [P, wP]
        rw [Finset.sum_product]
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hprod]
      calc (J : ℝ) * ∑ s ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), ‖c s‖
          ≤ (2 * (1 + Real.log (n : ℝ))) * (2 * (1 + Real.log (n : ℝ))) :=
            mul_le_mul hJ_bound (hc_l1.trans hc2) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
        _ = 4 * (1 + Real.log (n : ℝ)) ^ 2 := by ring
    rw [hA1_eq, hB1_eq]
    calc taskArcEnergy n N (fun k => ∑ p ∈ P, wP p * AP p k) (fun k => ∑ p ∈ P, wP p * BP p k)
        ≤ (∑ p ∈ P, ‖wP p‖) * ∑ p ∈ P, ‖wP p‖ * taskArcEnergy n N (AP p) (BP p) :=
          taskArcEnergy_weighted_sum_le P wP n N AP BP
      _ ≤ (∑ p ∈ P, ‖wP p‖) * ∑ p ∈ P, ‖wP p‖ * ((n : ℝ) / (1 + Real.log (n : ℝ)) ^ 10) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_)
            (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          exact mul_le_mul_of_nonneg_left (hE_piece p hp) (norm_nonneg _)
      _ = (∑ p ∈ P, ‖wP p‖) ^ 2 * ((n : ℝ) / (1 + Real.log (n : ℝ)) ^ 10) := by
          rw [← Finset.sum_mul]
          ring
      _ ≤ (4 * (1 + Real.log (n : ℝ)) ^ 2) ^ 2 * ((n : ℝ) / (1 + Real.log (n : ℝ)) ^ 10) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hw_sum 2
      _ = 16 * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 6 := by
          have hne : 1 + Real.log (n : ℝ) ≠ 0 := hlog_pos.ne'
          field_simp [hne]
          ring
  have h2_bound : taskArcEnergy n N A2 B2
      ≤ 100000 * (n : ℝ) ^ (998 / 1000 : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 :=
    task_main_h2_bound n hn6 hlog1 φ hsupp hflat hbd H hH_lower J hJ_bound c hc_app
  have h3_bound : taskArcEnergy n N A3 B3
      ≤ 1000 * (n : ℝ) ^ (999 / 1000 : ℝ) * (1 + Real.log (n : ℝ)) ^ 3 :=
    task_main_h3_bound n hn6 hlog1 J hJ_pos hJ_bound hMJ_last
  have h4_bound : taskArcEnergy n N A4 B4
      ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log (n : ℝ)) ^ 3 :=
    task_main_h4_bound n hn6 hlog1
  have h1log : 1 ≤ 1 + Real.log (n : ℝ) := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hr998 : (n : ℝ) ^ (998 / 1000 : ℝ) ≤ (n : ℝ) ^ (999 / 1000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hr12 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (999 / 1000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have h2_dom : taskArcEnergy n N A2 B2
      ≤ 100000 * (n : ℝ) ^ (999 / 1000 : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 :=
    h2_bound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr998 (by norm_num)) (pow_nonneg hlog_pos.le 4))
  have h3_dom : taskArcEnergy n N A3 B3
      ≤ 1000 * (n : ℝ) ^ (999 / 1000 : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 := by
    have hp34 : (1 + Real.log (n : ℝ)) ^ 3 ≤ (1 + Real.log (n : ℝ)) ^ 4 :=
      pow_le_pow_right₀ h1log (by decide)
    exact h3_bound.trans (mul_le_mul_of_nonneg_left hp34 (by positivity))
  have h4_dom : taskArcEnergy n N A4 B4
      ≤ 4 * (n : ℝ) ^ (999 / 1000 : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 := by
    have hp34 : (1 + Real.log (n : ℝ)) ^ 3 ≤ (1 + Real.log (n : ℝ)) ^ 4 :=
      pow_le_pow_right₀ h1log (by decide)
    exact h4_bound.trans (mul_le_mul (mul_le_mul_of_nonneg_left hr12 (by norm_num)) hp34 (by positivity) (by positivity))
  have htotal : x1 n (n : ℝ) (0 : ℤ) (fun _ => 1) (⇑ArithmeticFunction.vonMangoldt)
      ≤ 64 * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 6
        + 404016 * (n : ℝ) ^ (999 / 1000 : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 := by
    rw [hx1_eq]
    calc taskArcEnergy n N (fun k => A1 k + A2 k + A3 k + A4 k) (fun k => B1 k + B2 k + B3 k + B4 k)
        ≤ 4 * (taskArcEnergy n N A1 B1 + taskArcEnergy n N A2 B2
              + taskArcEnergy n N A3 B3 + taskArcEnergy n N A4 B4) :=
          taskArcEnergy_sum4_le n N A1 A2 A3 A4 B1 B2 B3 B4
      _ ≤ 4 * (16 * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 6
            + 100000 * (n : ℝ) ^ (999 / 1000 : ℝ) * (1 + Real.log (n : ℝ)) ^ 4
            + 1000 * (n : ℝ) ^ (999 / 1000 : ℝ) * (1 + Real.log (n : ℝ)) ^ 4
            + 4 * (n : ℝ) ^ (999 / 1000 : ℝ) * (1 + Real.log (n : ℝ)) ^ 4) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact add_le_add (add_le_add (add_le_add h1_bound h2_dom) h3_dom) h4_dom
      _ = 64 * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 6
            + 404016 * (n : ℝ) ^ (999 / 1000 : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 := by ring
  have hmain_part : 64 * (n : ℝ) / (1 + Real.log (n : ℝ)) ^ 6
      ≤ ((n : ℝ) / (A * (1 + Real.log (n : ℝ)) ^ 2)) / 2 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (64 * (n : ℝ)) * (A * (1 + Real.log (n : ℝ)) ^ 2 * 2)
        = (n : ℝ) * (128 * A) * (1 + Real.log (n : ℝ)) ^ 2 := by ring
      _ ≤ (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 * (1 + Real.log (n : ℝ)) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_dom hn_pos.le) (by positivity)
      _ = (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 6 := by ring
  have htail_part : 404016 * (n : ℝ) ^ (999 / 1000 : ℝ) * (1 + Real.log (n : ℝ)) ^ 4
      ≤ ((n : ℝ) / (A * (1 + Real.log (n : ℝ)) ^ 2)) / 2 := by
    have hsplit_n : (n : ℝ) = (n : ℝ) ^ (999 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      congr 1
      norm_num
    rw [div_div, le_div_iff₀ (by positivity)]
    conv_rhs => rw [hsplit_n]
    have h1 : 808032 * A * (1 + Real.log (n : ℝ)) ^ 6 ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by
      linarith [show 0 ≤ A * (1 + Real.log (n : ℝ)) ^ 6 by positivity]
    calc (404016 * (n : ℝ) ^ (999 / 1000 : ℝ) * (1 + Real.log (n : ℝ)) ^ 4)
            * (A * (1 + Real.log (n : ℝ)) ^ 2 * 2)
        = (n : ℝ) ^ (999 / 1000 : ℝ) * (808032 * A * (1 + Real.log (n : ℝ)) ^ 6) := by ring
      _ ≤ (n : ℝ) ^ (999 / 1000 : ℝ) * (n : ℝ) ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

