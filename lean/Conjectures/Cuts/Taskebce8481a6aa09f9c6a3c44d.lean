import Mathlib

namespace Taskebce8481Work

open Finset MeasureTheory

-- Section 0: Small computable helpers

private lemma nat_div_add_mod (a b : ℕ) : b * (a / b) + Nat.mod a b = a :=
  Nat.div_add_mod a b

private lemma prime_ge_7_mem_or_ge_41 :
    ∀ p < 41, Nat.Prime p → 7 ≤ p → p ∈ ({7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ) := by
  decide

noncomputable section

-- Section 1: Basic exponential and geometric sum helpers

private def phase (t : ℝ) : ℂ :=
  Complex.exp (↑((2 : ℝ) * Real.pi * t) * Complex.I)

private lemma phase_zero : phase 0 = 1 := by
  simp [phase]

private lemma phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma phase_int (k : ℤ) : phase (k : ℝ) = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast
  ring

private lemma phase_nat (k : ℕ) : phase (k : ℝ) = 1 := by
  simpa using phase_int (k : ℤ)

private lemma phase_neg_nat (k : ℕ) : phase (-(k : ℝ)) = 1 := by
  simpa using phase_int (-(k : ℤ))

private lemma phase_pow (k : ℕ) (t : ℝ) : (phase t) ^ k = phase ((k : ℝ) * t) := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma norm_phase (t : ℝ) : ‖phase t‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

private lemma continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

private lemma norm_phase_sub_one (t : ℝ) :
    ‖phase t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  have h1 : phase t - 1 =
      Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) -
         Complex.exp (-(((Real.pi * t : ℝ) : ℂ) * Complex.I))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have ha : ((Real.pi * t : ℝ) : ℂ) * Complex.I + ((Real.pi * t : ℝ) : ℂ) * Complex.I =
        ↑((2 : ℝ) * Real.pi * t) * Complex.I := by push_cast; ring
    have hb : ((Real.pi * t : ℝ) : ℂ) * Complex.I + -(((Real.pi * t : ℝ) : ℂ) * Complex.I) = 0 := by ring
    rw [ha, hb, Complex.exp_zero]
    rfl
  have hsin : Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) -
      Complex.exp (-(((Real.pi * t : ℝ) : ℂ) * Complex.I)) =
      2 * Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hneg : -(((Real.pi * t : ℝ) : ℂ) * Complex.I) = -((Real.pi * t : ℝ) : ℂ) * Complex.I := by ring
    rw [hneg]
    have hi : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [hi]
    rw [Complex.I_sq]
    ring
  rw [h1, hsin, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

private lemma norm_range_phase_sum_le (L : ℕ) {t : ℝ} (hs : Real.sin (Real.pi * t) ≠ 0) :
    ‖∑ j ∈ Finset.range L, phase ((j : ℝ) * t)‖ ≤ 1 / |Real.sin (Real.pi * t)| := by
  have hne : phase t - 1 ≠ 0 := by
    intro h
    have h0 := norm_phase_sub_one t
    rw [h, norm_zero] at h0
    have habs : |Real.sin (Real.pi * t)| = 0 := by linarith
    exact hs (abs_eq_zero.mp habs)
  have hgeom : (∑ j ∈ Finset.range L, phase ((j : ℝ) * t)) * (phase t - 1) =
      phase ((L : ℝ) * t) - 1 := by
    simp_rw [← phase_pow]
    exact geom_sum_mul (phase t) L
  have hnorm : ‖∑ j ∈ Finset.range L, phase ((j : ℝ) * t)‖ * ‖phase t - 1‖ =
      ‖phase ((L : ℝ) * t) - 1‖ := by
    rw [← norm_mul, hgeom]
  have htop : ‖phase ((L : ℝ) * t) - 1‖ ≤ 2 := by
    calc ‖phase ((L : ℝ) * t) - 1‖
        ≤ ‖phase ((L : ℝ) * t)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_phase, norm_one]; norm_num
  have hbot : 0 < ‖phase t - 1‖ := norm_pos_iff.mpr hne
  have hle : ‖∑ j ∈ Finset.range L, phase ((j : ℝ) * t)‖ ≤ 2 / ‖phase t - 1‖ :=
    (le_div_iff₀ hbot).mpr (by linarith)
  rw [norm_phase_sub_one] at hle
  have hpos : 0 < |Real.sin (Real.pi * t)| := abs_pos.mpr hs
  calc ‖∑ j ∈ Finset.range L, phase ((j : ℝ) * t)‖
      ≤ 2 / (2 * |Real.sin (Real.pi * t)|) := hle
    _ = 1 / |Real.sin (Real.pi * t)| := by field_simp [hpos.ne']

private lemma norm_Icc_phase_sum_le (a b : ℕ) {t : ℝ} (hs : Real.sin (Real.pi * t) ≠ 0) :
    ‖∑ k ∈ Finset.Icc a b, phase ((k : ℝ) * t)‖ ≤ 1 / |Real.sin (Real.pi * t)| := by
  by_cases hab : a ≤ b
  · have hrew : ∑ k ∈ Finset.Icc a b, phase ((k : ℝ) * t) =
        phase ((a : ℝ) * t) * ∑ j ∈ Finset.range (b + 1 - a), phase ((j : ℝ) * t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun k => k - a) (fun j => a + j) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc]
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        omega
      · intro j _
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [← phase_add]
        congr 1
        have hka : (a : ℝ) + ((k - a : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Nat.add_sub_of_le hk.1
        rw [← hka]
        ring
    rw [hrew, norm_mul, norm_phase, one_mul]
    exact norm_range_phase_sum_le (b + 1 - a) hs
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity

private lemma integral_phase_int (k : ℤ) :
    (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), phase ((k : ℝ) * t)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, phase_zero, ↓reduceIte, intervalIntegral.integral_const]
    norm_num
  · simp only [hk, ↓reduceIte]
    let c : ℂ := (((2 : ℝ) * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hprod : ((2 : ℝ) * Real.pi * (k : ℝ) : ℝ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hk'
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hprod) Complex.I_ne_zero
    let F : ℝ → ℂ := fun t => phase ((k : ℝ) * t) / c
    have hderiv : ∀ t ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        HasDerivAt F (phase ((k : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => (2 : ℝ) * Real.pi * ((k : ℝ) * x))
          ((2 : ℝ) * Real.pi * (k : ℝ)) t := by
        have h0 := (hasDerivAt_id t).const_mul ((2 : ℝ) * Real.pi * (k : ℝ))
        simpa [id, mul_assoc, mul_one] using h0
      have hlin : HasDerivAt (fun x : ℝ => (((2 : ℝ) * Real.pi * ((k : ℝ) * x) : ℝ) : ℂ) * Complex.I)
          c t := by
        simpa [c] using (h1.ofReal_comp).mul_const Complex.I
      have hexp : HasDerivAt (fun x : ℝ => phase ((k : ℝ) * x)) (phase ((k : ℝ) * t) * c) t := by
        simpa [phase] using hlin.cexp
      have hdiv : HasDerivAt F (phase ((k : ℝ) * t) * c / c) t := hexp.div_const c
      rw [mul_div_cancel_right₀ _ hc] at hdiv
      exact hdiv
    have hcont : Continuous (fun t : ℝ => phase ((k : ℝ) * t)) :=
      continuous_phase.comp (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    dsimp [F]
    have heq : phase ((k : ℝ) * (1 / 2 : ℝ)) = phase ((k : ℝ) * (-1 / 2 : ℝ)) := by
      have hdiff : (k : ℝ) * (1 / 2 : ℝ) = (k : ℝ) * (-1 / 2 : ℝ) + (k : ℝ) := by ring
      rw [hdiff, phase_add, phase_int, mul_one]
    rw [heq, sub_self]

-- Section 2: Mid-interval and kernel integral W

private def midSet (n : ℕ) : Finset ℕ :=
  {k ∈ Finset.range (n + 1) | 3 * k ≤ 2 * n ∧ 2 * n ≤ 6 * k}

private lemma midSet_eq_Icc (n : ℕ) :
    midSet n = Finset.Icc ((n + 2) / 3) ((2 * n) / 3) := by
  ext k
  simp only [midSet, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  omega

private lemma midSet_card_bounds {n : ℕ} (hn : 10 ≤ n) :
    n - 1 ≤ 3 * (midSet n).card ∧ 3 * (midSet n).card ≤ n + 3 := by
  rw [midSet_eq_Icc, Nat.card_Icc]
  omega

private lemma midSet_mem_bounds {n m x : ℕ} (hn : 10 ≤ n) (hm1 : n - 2 ≤ m) (hm2 : m ≤ n + 2)
    (hx : x ∈ midSet n) : x ≤ m ∧ m - x < n + 3 := by
  rw [midSet_eq_Icc, Finset.mem_Icc] at hx
  omega

private def sumMid (n : ℕ) (t : ℝ) : ℂ :=
  ∑ x ∈ midSet n, phase ((x : ℝ) * t)

private def sumFull (n : ℕ) (t : ℝ) : ℂ :=
  ∑ y ∈ Finset.range (n + 3), phase ((y : ℝ) * t)

private def kernelW (n : ℕ) (δ : ℝ) (m : ℕ) : ℂ :=
  ∫ t in (-δ)..δ, sumMid n t * sumFull n t * phase (-(m : ℝ) * t)

private lemma continuous_sumMid (n : ℕ) : Continuous (sumMid n) := by
  unfold sumMid phase
  fun_prop

private lemma continuous_sumFull (n : ℕ) : Continuous (sumFull n) := by
  unfold sumFull phase
  fun_prop

private lemma kernelW_full_circle {n m : ℕ} (hn : 10 ≤ n) (hm1 : n - 2 ≤ m) (hm2 : m ≤ n + 2) :
    kernelW n (1 / 2) m = ((midSet n).card : ℂ) := by
  unfold kernelW sumMid sumFull
  have hexpand : ∀ t : ℝ,
      (∑ x ∈ midSet n, phase ((x : ℝ) * t)) *
        (∑ y ∈ Finset.range (n + 3), phase ((y : ℝ) * t)) * phase (-(m : ℝ) * t) =
      ∑ x ∈ midSet n, ∑ y ∈ Finset.range (n + 3),
        phase ((((x : ℤ) + (y : ℤ) - (m : ℤ) : ℤ) : ℝ) * t) := by
    intro t
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← phase_add, ← phase_add]
    congr 1
    push_cast
    ring
  simp_rw [hexpand]
  have hint1 : ∀ x ∈ midSet n,
      IntervalIntegrable (fun t : ℝ => ∑ y ∈ Finset.range (n + 3),
        phase ((((x : ℤ) + (y : ℤ) - (m : ℤ) : ℤ) : ℝ) * t)) volume (-1 / 2) (1 / 2) := by
    intro x _
    have hc : Continuous (fun t : ℝ => ∑ y ∈ Finset.range (n + 3),
        phase ((((x : ℤ) + (y : ℤ) - (m : ℤ) : ℤ) : ℝ) * t)) := by
      unfold phase
      fun_prop
    exact hc.intervalIntegrable _ _
  have hint2 : ∀ (x y : ℕ),
      IntervalIntegrable (fun t : ℝ =>
        phase ((((x : ℤ) + (y : ℤ) - (m : ℤ) : ℤ) : ℝ) * t)) volume (-1 / 2) (1 / 2) := by
    intro x y
    exact (continuous_phase.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [show (-(1 / 2 : ℝ)) = (-1 / 2 : ℝ) by ring]
  rw [intervalIntegral.integral_finsetSum hint1]
  have hinner : ∀ x ∈ midSet n,
      (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∑ y ∈ Finset.range (n + 3),
        phase ((((x : ℤ) + (y : ℤ) - (m : ℤ) : ℤ) : ℝ) * t)) = (1 : ℂ) := by
    intro x hx
    rw [intervalIntegral.integral_finsetSum (fun y _ => hint2 x y)]
    simp_rw [integral_phase_int]
    obtain ⟨hxm, hsub⟩ := midSet_mem_bounds hn hm1 hm2 hx
    rw [Finset.sum_eq_single (m - x)]
    · have hz : (x : ℤ) + ((m - x : ℕ) : ℤ) - (m : ℤ) = 0 := by omega
      simp [hz]
    · intro y _ hne
      have hnz : (x : ℤ) + (y : ℤ) - (m : ℤ) ≠ 0 := by omega
      simp [hnz]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr hsub)).elim
  rw [Finset.sum_congr rfl hinner]
  simp

private lemma sin_pi_mul_ge_three_mul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 10) :
    3 * t ≤ Real.sin (Real.pi * t) := by
  by_cases ht : t = 0
  · subst ht; simp
  · have htpos : 0 < t := lt_of_le_of_ne h0 (Ne.symm ht)
    have hpi1 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hpi2 : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
    have hx0 : 0 < Real.pi * t := by nlinarith
    have hx1 : Real.pi * t ≤ 0.315 := by nlinarith
    have hcube := Real.sin_gt_sub_cube hx0
    have hsq : (Real.pi * t) ^ 2 ≤ 0.1 := by nlinarith
    have hcb : (Real.pi * t) ^ 3 = (Real.pi * t) * (Real.pi * t) ^ 2 := by ring
    nlinarith

private lemma sin_pi_mul_ge_three_tenths {t : ℝ} (h0 : 1 / 10 ≤ t) (h1 : t ≤ 1 / 2) :
    (3 / 10 : ℝ) ≤ Real.sin (Real.pi * t) := by
  have hbase : (3 / 10 : ℝ) ≤ Real.sin (Real.pi * (1 / 10)) := by
    have := sin_pi_mul_ge_three_mul (by norm_num : (0 : ℝ) ≤ 1 / 10) le_rfl
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmono : Real.sin (Real.pi * (1 / 10)) ≤ Real.sin (Real.pi * t) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · nlinarith
    · nlinarith
    · nlinarith
  exact hbase.trans hmono

private lemma kernel_integrand_norm_le {n m : ℕ} {t : ℝ} (hs : Real.sin (Real.pi * t) ≠ 0) :
    ‖sumMid n t * sumFull n t * phase (-(m : ℝ) * t)‖ ≤ 1 / (Real.sin (Real.pi * t)) ^ 2 := by
  rw [norm_mul, norm_mul, norm_phase, mul_one]
  have h1 : ‖sumMid n t‖ ≤ 1 / |Real.sin (Real.pi * t)| := by
    unfold sumMid
    rw [midSet_eq_Icc]
    exact norm_Icc_phase_sum_le _ _ hs
  have h2 : ‖sumFull n t‖ ≤ 1 / |Real.sin (Real.pi * t)| := by
    unfold sumFull
    exact norm_range_phase_sum_le _ hs
  calc ‖sumMid n t‖ * ‖sumFull n t‖
      ≤ (1 / |Real.sin (Real.pi * t)|) * (1 / |Real.sin (Real.pi * t)|) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = 1 / (Real.sin (Real.pi * t)) ^ 2 := by
        rw [div_mul_div_comm, one_mul, ← sq, sq_abs]

private lemma tail_integral_bound {G : ℝ → ℂ} (hcont : Continuous G) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10)
    (hbd_all : ∀ t ∈ Set.Ioc δ (1 / 2 : ℝ), ‖G t‖ ≤ 1 / (Real.sin (Real.pi * t)) ^ 2) :
    ‖∫ t in δ..(1 / 2 : ℝ), G t‖ ≤ 1 / (9 * δ) + 5 := by
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) δ (1 / 10))
    (hcont.intervalIntegrable (μ := volume) (1 / 10) (1 / 2))).symm
  rw [hsplit]
  have hpart1 : ‖∫ t in δ..(1 / 10 : ℝ), G t‖ ≤ 1 / (9 * δ) := by
    have hgi : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (9 * t ^ 2)) volume δ (1 / 10) := by
      refine ContinuousOn.intervalIntegrable ?_
      intro t ht
      rw [Set.uIcc_of_le hδ1] at ht
      have htp : 0 < t := lt_of_lt_of_le hδ0 ht.1
      have hne : (9 : ℝ) * t ^ 2 ≠ 0 := by positivity
      exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) hne).continuousWithinAt
    have hbd : ∀ t ∈ Set.Ioc δ (1 / 10 : ℝ), ‖G t‖ ≤ 1 / (9 * t ^ 2) := by
      intro t ht
      have htp : 0 < t := lt_of_lt_of_le hδ0 ht.1.le
      have hsin : 3 * t ≤ Real.sin (Real.pi * t) := sin_pi_mul_ge_three_mul htp.le ht.2
      have hsinpos : 0 < Real.sin (Real.pi * t) := by linarith
      calc ‖G t‖ ≤ 1 / (Real.sin (Real.pi * t)) ^ 2 := hbd_all t ⟨ht.1, ht.2.trans (by norm_num)⟩
        _ ≤ 1 / (3 * t) ^ 2 := by
            apply one_div_le_one_div_of_le (by positivity)
            exact pow_le_pow_left₀ (by positivity) hsin 2
        _ = 1 / (9 * t ^ 2) := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le hδ1
      (Filter.Eventually.of_forall hbd) hgi
    have heval : (∫ t in δ..(1 / 10 : ℝ), (1 : ℝ) / (9 * t ^ 2)) =
        -(1 / (9 * (1 / 10 : ℝ))) - -(1 / (9 * δ)) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hgi
      intro t ht
      rw [Set.uIcc_of_le hδ1] at ht
      have htp : t ≠ 0 := (lt_of_lt_of_le hδ0 ht.1).ne'
      have hd1 : HasDerivAt (fun x : ℝ => (9 : ℝ) * x) 9 t := by
        simpa using (hasDerivAt_id t).const_mul (9 : ℝ)
      have h0 := (hd1.inv (mul_ne_zero (by norm_num) htp)).neg
      have hfun : (-(fun x : ℝ => (9 : ℝ) * x)⁻¹) = (fun x : ℝ => -(1 / (9 * x))) := by
        ext x; simp [Pi.neg_apply, one_div]
      have hval : -(-9 / (9 * t) ^ 2) = 1 / (9 * t ^ 2) := by field_simp [htp]
      rw [hfun, hval] at h0
      exact h0
    rw [heval] at hnorm
    linarith
  have hpart2 : ‖∫ t in (1 / 10 : ℝ)..(1 / 2 : ℝ), G t‖ ≤ 5 := by
    have hbd : ∀ t ∈ Set.Ioc (1 / 10 : ℝ) (1 / 2 : ℝ), ‖G t‖ ≤ 100 / 9 := by
      intro t ht
      have hsin : (3 / 10 : ℝ) ≤ Real.sin (Real.pi * t) := sin_pi_mul_ge_three_tenths ht.1.le ht.2
      have hsinpos : 0 < Real.sin (Real.pi * t) := by linarith
      calc ‖G t‖ ≤ 1 / (Real.sin (Real.pi * t)) ^ 2 :=
            hbd_all t ⟨lt_of_le_of_lt hδ1 ht.1, ht.2⟩
        _ ≤ 1 / (3 / 10 : ℝ) ^ 2 := by
            apply one_div_le_one_div_of_le (by positivity)
            exact pow_le_pow_left₀ (by positivity) hsin 2
        _ = 100 / 9 := by norm_num
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (by norm_num : (1 / 10 : ℝ) ≤ 1 / 2)
      (Filter.Eventually.of_forall hbd) intervalIntegrable_const
    rw [intervalIntegral.integral_const, smul_eq_mul] at hnorm
    linarith
  calc ‖(∫ t in δ..(1 / 10 : ℝ), G t) + ∫ t in (1 / 10 : ℝ)..(1 / 2 : ℝ), G t‖
      ≤ ‖∫ t in δ..(1 / 10 : ℝ), G t‖ + ‖∫ t in (1 / 10 : ℝ)..(1 / 2 : ℝ), G t‖ := norm_add_le _ _
    _ ≤ 1 / (9 * δ) + 5 := add_le_add hpart1 hpart2

private def kernelIntegrand (n m : ℕ) (t : ℝ) : ℂ :=
  sumMid n t * sumFull n t * phase (-(m : ℝ) * t)

private lemma continuous_kernelIntegrand (n m : ℕ) : Continuous (kernelIntegrand n m) :=
  ((continuous_sumMid n).mul (continuous_sumFull n)).mul
    (continuous_phase.comp (continuous_const.mul continuous_id))

private lemma kernelW_approx {n m : ℕ} {δ : ℝ} (hn : 10 ≤ n) (hm1 : n - 2 ≤ m) (hm2 : m ≤ n + 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) :
    |(kernelW n δ m).re - ((midSet n).card : ℝ)| ≤ 2 / (9 * δ) + 10 := by
  have hcont : Continuous (kernelIntegrand n m) := continuous_kernelIntegrand n m
  have hfull : kernelW n (1 / 2) m = ((midSet n).card : ℂ) := kernelW_full_circle hn hm1 hm2
  have hadd1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-1 / 2) (-δ))
    (hcont.intervalIntegrable (μ := volume) (-δ) δ)
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-1 / 2) δ)
    (hcont.intervalIntegrable (μ := volume) δ (1 / 2))
  have hdiff : ((midSet n).card : ℂ) - kernelW n δ m =
      (∫ t in (-1 / 2 : ℝ)..(-δ), kernelIntegrand n m t) +
        (∫ t in δ..(1 / 2 : ℝ), kernelIntegrand n m t) := by
    rw [← hfull]
    change (∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), kernelIntegrand n m t) -
      (∫ t in (-δ)..δ, kernelIntegrand n m t) = _
    rw [show (-(1 / 2 : ℝ)) = (-1 / 2 : ℝ) by ring]
    rw [← hadd2, ← hadd1]
    ring
  have hsin_ne : ∀ t ∈ Set.Ioc δ (1 / 2 : ℝ), Real.sin (Real.pi * t) ≠ 0 := by
    intro t ht
    have hpos : 0 < Real.sin (Real.pi * t) := by
      by_cases h10 : t ≤ 1 / 10
      · linarith [sin_pi_mul_ge_three_mul (lt_of_lt_of_le hδ0 ht.1.le).le h10,
          lt_of_lt_of_le hδ0 ht.1.le]
      · linarith [sin_pi_mul_ge_three_tenths (le_of_not_ge h10) ht.2]
    exact hpos.ne'
  have hpos_side : ‖∫ t in δ..(1 / 2 : ℝ), kernelIntegrand n m t‖ ≤ 1 / (9 * δ) + 5 :=
    tail_integral_bound hcont hδ0 hδ1 fun t ht => kernel_integrand_norm_le (hsin_ne t ht)
  have hneg_side : ‖∫ t in (-1 / 2 : ℝ)..(-δ), kernelIntegrand n m t‖ ≤ 1 / (9 * δ) + 5 := by
    have hcomp : (∫ t in (-1 / 2 : ℝ)..(-δ), kernelIntegrand n m t) =
        ∫ t in δ..(1 / 2 : ℝ), kernelIntegrand n m (-t) := by
      have h := intervalIntegral.integral_comp_neg (a := δ) (b := (1 / 2 : ℝ))
        (f := kernelIntegrand n m)
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring]
      exact h.symm
    rw [hcomp]
    have hcont_neg : Continuous (fun t : ℝ => kernelIntegrand n m (-t)) :=
      hcont.comp continuous_neg
    exact tail_integral_bound (G := fun t : ℝ => kernelIntegrand n m (-t))
      hcont_neg hδ0 hδ1 fun t ht => by
      have hne : Real.sin (Real.pi * (-t)) ≠ 0 := by
        rw [mul_neg, Real.sin_neg]
        exact neg_ne_zero.mpr (hsin_ne t ht)
      have hle := kernel_integrand_norm_le (n := n) (m := m) hne
      simpa only [kernelIntegrand, mul_neg, Real.sin_neg, neg_sq] using hle
  have hre : |(kernelW n δ m).re - ((midSet n).card : ℝ)| ≤
      ‖((midSet n).card : ℂ) - kernelW n δ m‖ := by
    have hsub : (((midSet n).card : ℂ) - kernelW n δ m).re =
        ((midSet n).card : ℝ) - (kernelW n δ m).re := by simp
    rw [abs_sub_comm, ← hsub]
    exact Complex.abs_re_le_norm _
  calc |(kernelW n δ m).re - ((midSet n).card : ℝ)|
      ≤ ‖((midSet n).card : ℂ) - kernelW n δ m‖ := hre
    _ = ‖(∫ t in (-1 / 2 : ℝ)..(-δ), kernelIntegrand n m t) +
          (∫ t in δ..(1 / 2 : ℝ), kernelIntegrand n m t)‖ := by rw [hdiff]
    _ ≤ ‖∫ t in (-1 / 2 : ℝ)..(-δ), kernelIntegrand n m t‖ +
          ‖∫ t in δ..(1 / 2 : ℝ), kernelIntegrand n m t‖ := norm_add_le _ _
    _ ≤ (1 / (9 * δ) + 5) + (1 / (9 * δ) + 5) := add_le_add hneg_side hpos_side
    _ = 2 / (9 * δ) + 10 := by ring

-- Section 3: Cutoff parameter bounds

private def cutoffQ (n : ℕ) : ℕ :=
  (Nat.log 2 (n + 2)) ^ 2

private def arcWidth (n q : ℕ) : ℝ :=
  (cutoffQ n : ℝ) / ((q : ℝ) * (n : ℝ))

private lemma pow_two_ge_ten_mul_sq (k : ℕ) (hk : 10 ≤ k) :
    10 * k ^ 2 + 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h2 : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
    rw [h2, pow_succ 2 m]
    nlinarith

private lemma cutoff_bounds {n : ℕ} (hn : 2 ^ 32 ≤ n) :
    1000 ≤ cutoffQ n ∧ 10 * cutoffQ n ≤ n := by
  have hlog : 32 ≤ Nat.log 2 (n + 2) := by
    apply Nat.le_log_of_pow_le (by norm_num : 1 < 2)
    omega
  constructor
  · unfold cutoffQ
    nlinarith
  · have hpow : 2 ^ (Nat.log 2 (n + 2)) ≤ n + 2 :=
      Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)
    have hten := pow_two_ge_ten_mul_sq (Nat.log 2 (n + 2)) (by omega)
    unfold cutoffQ
    omega

private lemma kernelW_arc_bounds {n m q : ℕ} (hn : 2 ^ 32 ≤ n) (hm1 : n - 2 ≤ m) (hm2 : m ≤ n + 2)
    (hq1 : 1 ≤ q) (hqQ : q ≤ cutoffQ n) :
    |(kernelW n (arcWidth n q) m).re - ((midSet n).card : ℝ)| ≤
      (2 / 3 : ℝ) * ((q : ℝ) / (cutoffQ n : ℝ)) * ((midSet n).card : ℝ) + 11 := by
  obtain ⟨hQ1000, h10Q⟩ := cutoff_bounds hn
  have hn10 : 10 ≤ n := by omega
  have hQpos : (0 : ℝ) < (cutoffQ n : ℝ) := by exact_mod_cast (by omega : 0 < cutoffQ n)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hδ0 : 0 < arcWidth n q := by unfold arcWidth; positivity
  have hδ1 : arcWidth n q ≤ 1 / 10 := by
    unfold arcWidth
    rw [div_le_div_iff₀ (mul_pos hqpos hnpos) (by norm_num : (0 : ℝ) < 10)]
    have h10Qr : 10 * (cutoffQ n : ℝ) ≤ (n : ℝ) := by exact_mod_cast h10Q
    have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    nlinarith
  have happ := kernelW_approx hn10 hm1 hm2 hδ0 hδ1
  have hcard := (midSet_card_bounds hn10).1
  have hnr : (n : ℝ) ≤ 3 * ((midSet n).card : ℝ) + 1 := by
    exact_mod_cast (by omega : n ≤ 3 * (midSet n).card + 1)
  have hdiv : 2 / (9 * arcWidth n q) = (2 / 9 : ℝ) * ((q : ℝ) / (cutoffQ n : ℝ)) * (n : ℝ) := by
    unfold arcWidth
    field_simp [hQpos.ne', hqpos.ne', hnpos.ne']
  have hratio : (q : ℝ) / (cutoffQ n : ℝ) ≤ 1 := (div_le_one hQpos).mpr (by exact_mod_cast hqQ)
  have hratio0 : 0 ≤ (q : ℝ) / (cutoffQ n : ℝ) := by positivity
  rw [hdiv] at happ
  nlinarith

-- Section 4: Arc-integral evaluation

private def ram (q m : ℕ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
    phase (-(m : ℝ) * ((a : ℝ) / (q : ℝ)))

private lemma indicator_Icc_integral {c δ : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hδ : 0 ≤ δ)
    (F : ℝ → ℂ) :
    (∫ t in (0 : ℝ)..1, if |t - c| ≤ δ then F t else 0) =
      ∫ β in (max (c - δ) 0 - c)..(min (c + δ) 1 - c), F (c + β) := by
  have hind : (fun t : ℝ => if |t - c| ≤ δ then F t else 0) =
      (Set.Icc (c - δ) (c + δ)).indicator F := by
    ext t
    by_cases h : |t - c| ≤ δ
    · have hm : t ∈ Set.Icc (c - δ) (c + δ) := by
        rw [abs_le] at h; exact ⟨by linarith, by linarith⟩
      simp [h, Set.indicator_of_mem hm]
    · have hm : t ∉ Set.Icc (c - δ) (c + δ) := by
        intro ht; apply h; rw [abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp [h, Set.indicator_of_notMem hm]
  rw [hind, intervalIntegral.integral_comp_add_left]
  simp only [add_sub_cancel]
  have hord : max (c - δ) 0 ≤ min (c + δ) 1 :=
    max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    Set.Icc_inter_Icc, intervalIntegral.integral_of_le hord, ← integral_Icc_eq_integral_Ioc]

private def majorIntegrand (n : ℕ) (t : ℝ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 (cutoffQ n),
    ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
      if |t - (a : ℝ) / (q : ℝ)| ≤ arcWidth n q then
        ((↑(ArithmeticFunction.moebius q) ^ (2 : ℕ) / ↑q.totient ^ (2 : ℕ) *
            sumMid n (t - (a : ℝ) / (q : ℝ))) *
          sumFull n (t - (a : ℝ) / (q : ℝ))) *
          ∑ j ∈ Finset.range 3, phase (-(↑(n + 2 * j - 2) * t))
      else 0

private lemma arc_integral_eval {n : ℕ} (hn : 2 ^ 32 ≤ n) :
    (∫ t in (0 : ℝ)..1, majorIntegrand n t) =
      ∑ j ∈ Finset.range 3, ∑ q ∈ Finset.Icc 1 (cutoffQ n),
        ((↑(ArithmeticFunction.moebius q) ^ (2 : ℕ) / ↑q.totient ^ (2 : ℕ)) *
          ram q (n + 2 * j - 2)) * kernelW n (arcWidth n q) (n + 2 * j - 2) := by
  obtain ⟨hQ1000, h10Q⟩ := cutoff_bounds hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let piece : ℕ → ℕ → ℝ → ℂ := fun q a t =>
    ((↑(ArithmeticFunction.moebius q) ^ (2 : ℕ) / ↑q.totient ^ (2 : ℕ) *
        sumMid n (t - (a : ℝ) / (q : ℝ))) *
      sumFull n (t - (a : ℝ) / (q : ℝ))) *
      ∑ j ∈ Finset.range 3, phase (-(↑(n + 2 * j - 2) * t))
  have hcont_piece : ∀ q a : ℕ, Continuous (piece q a) := by
    intro q a
    dsimp [piece]
    unfold sumMid sumFull phase
    fun_prop
  have hint_ind : ∀ q a : ℕ,
      IntervalIntegrable (fun t : ℝ => if |t - (a : ℝ) / (q : ℝ)| ≤ arcWidth n q then piece q a t else 0)
        volume 0 1 := by
    intro q a
    have hind : (fun t : ℝ => if |t - (a : ℝ) / (q : ℝ)| ≤ arcWidth n q then piece q a t else 0) =
        (Set.Icc ((a : ℝ) / (q : ℝ) - arcWidth n q) ((a : ℝ) / (q : ℝ) + arcWidth n q)).indicator
          (piece q a) := by
      ext t
      by_cases h : |t - (a : ℝ) / (q : ℝ)| ≤ arcWidth n q
      · have hm : t ∈ Set.Icc ((a : ℝ) / (q : ℝ) - arcWidth n q)
            ((a : ℝ) / (q : ℝ) + arcWidth n q) := by
          rw [abs_le] at h; exact ⟨by linarith, by linarith⟩
        simp [h, Set.indicator_of_mem hm]
      · have hm : t ∉ Set.Icc ((a : ℝ) / (q : ℝ) - arcWidth n q)
            ((a : ℝ) / (q : ℝ) + arcWidth n q) := by
          intro ht; apply h; rw [abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        simp [h, Set.indicator_of_notMem hm]
    rw [hind]
    have hi := (hcont_piece q a).intervalIntegrable (μ := volume) 0 1
    exact ⟨hi.1.indicator measurableSet_Icc, hi.2.indicator measurableSet_Icc⟩
  have hswap1 : (∫ t in (0 : ℝ)..1, majorIntegrand n t) =
      ∑ q ∈ Finset.Icc 1 (cutoffQ n),
        ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
          ∫ t in (0 : ℝ)..1,
            if |t - (a : ℝ) / (q : ℝ)| ≤ arcWidth n q then piece q a t else 0 := by
    unfold majorIntegrand
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun q _ => ?_
      exact intervalIntegral.integral_finsetSum (fun a _ => hint_ind q a)
    · intro q _
      exact ⟨integrable_finsetSum _ fun a _ => (hint_ind q a).1,
        integrable_finsetSum _ fun a _ => (hint_ind q a).2⟩
  rw [hswap1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hw0 : 0 ≤ arcWidth n q := by unfold arcWidth; positivity
  have hw_le : arcWidth n q ≤ 1 / (q : ℝ) := by
    unfold arcWidth
    rw [div_le_div_iff₀ (mul_pos hqpos hnpos) hqpos]
    have hQn : (cutoffQ n : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : cutoffQ n ≤ n)
    nlinarith
  have hpiece_eq : ∀ (a : ℕ) (β : ℝ),
      piece q a ((a : ℝ) / (q : ℝ) + β) =
        ∑ j ∈ Finset.range 3,
          (((↑(ArithmeticFunction.moebius q) ^ (2 : ℕ) / ↑q.totient ^ (2 : ℕ)) *
              phase (-(↑(n + 2 * j - 2) : ℝ) * ((a : ℝ) / (q : ℝ)))) *
            (sumMid n β * sumFull n β * phase (-(↑(n + 2 * j - 2) : ℝ) * β))) := by
    intro a β
    dsimp [piece]
    rw [add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp : phase (-(↑(n + 2 * j - 2) * ((a : ℝ) / (q : ℝ) + β))) =
        phase (-(↑(n + 2 * j - 2) : ℝ) * ((a : ℝ) / (q : ℝ))) *
          phase (-(↑(n + 2 * j - 2) : ℝ) * β) := by
      rw [← phase_add]
      congr 1; ring
    rw [hp]
    ring
  rcases eq_or_lt_of_le hq1 with rfl | hq2
  · have hfilt : (Finset.range (1 + 1)).filter (fun a => a.Coprime 1) = {0, 1} := by decide
    have hfilt0 : (Finset.range 1).filter (fun a => a.Coprime 1) = {0} := by decide
    have hw1 : arcWidth n 1 ≤ 1 := by simpa using hw_le
    rw [hfilt, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    rw [indicator_Icc_integral (by norm_num) (by norm_num) hw0,
      indicator_Icc_integral (by norm_num) (by norm_num) hw0]
    simp only [Nat.cast_zero, Nat.cast_one]
    have hlim0 : max ((0 : ℝ) / (1 : ℝ) - arcWidth n 1) 0 - (0 : ℝ) / (1 : ℝ) = 0 ∧
        min ((0 : ℝ) / (1 : ℝ) + arcWidth n 1) 1 - (0 : ℝ) / (1 : ℝ) = arcWidth n 1 := by
      simp only [zero_div, zero_sub, zero_add, sub_zero,
        max_eq_right (neg_nonpos.mpr hw0), min_eq_left hw1, and_self]
    have hlim1 : max ((1 : ℝ) / (1 : ℝ) - arcWidth n 1) 0 - (1 : ℝ) / (1 : ℝ) = -arcWidth n 1 ∧
        min ((1 : ℝ) / (1 : ℝ) + arcWidth n 1) 1 - (1 : ℝ) / (1 : ℝ) = 0 := by
      simp only [div_one]
      rw [max_eq_left (by linarith), min_eq_right (by linarith)]
      constructor <;> ring
    rw [hlim0.1, hlim0.2, hlim1.1, hlim1.2]
    have heq1 : ∀ β : ℝ, piece 1 1 ((1 : ℝ) / (1 : ℝ) + β) =
        piece 1 0 ((0 : ℝ) / (1 : ℝ) + β) := by
      intro β
      have h0 := hpiece_eq 0 β
      have h1 := hpiece_eq 1 β
      simp only [Nat.cast_zero, Nat.cast_one] at h0 h1
      rw [h0, h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [mul_zero, phase_zero, div_one, mul_one, phase_neg_nat]
    have hcont0 : Continuous (fun β : ℝ => piece 1 0 ((0 : ℝ) / (1 : ℝ) + β)) :=
      (hcont_piece 1 0).comp (continuous_const.add continuous_id)
    simp_rw [heq1]
    rw [add_comm, intervalIntegral.integral_add_adjacent_intervals
      (hcont0.intervalIntegrable (μ := volume) (-arcWidth n 1) 0)
      (hcont0.intervalIntegrable (μ := volume) 0 (arcWidth n 1))]
    have hp0 : ∀ β : ℝ, piece 1 0 ((0 : ℝ) / (1 : ℝ) + β) =
        ∑ j ∈ Finset.range 3,
          ((↑(ArithmeticFunction.moebius 1) ^ (2 : ℕ) / ↑(1 : ℕ).totient ^ (2 : ℕ)) *
            ram 1 (n + 2 * j - 2)) *
            (sumMid n β * sumFull n β * phase (-(↑(n + 2 * j - 2) : ℝ) * β)) := by
      intro β
      have h0 := hpiece_eq 0 β
      simp only [Nat.cast_zero, Nat.cast_one] at h0
      rw [h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold ram
      rw [hfilt0, Finset.sum_singleton]
      simp [phase_zero]
    simp_rw [hp0]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul]
      rfl
    · intro j _
      exact (continuous_const.mul (((continuous_sumMid n).mul (continuous_sumFull n)).mul
        (continuous_phase.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  · have hfilt : (Finset.range (q + 1)).filter (fun a => a.Coprime q) =
        (Finset.range q).filter (fun a => a.Coprime q) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨ha, hc⟩
        refine ⟨?_, hc⟩
        have hne : a ≠ q := by rintro rfl; simp [Nat.Coprime] at hc; omega
        omega
      · rintro ⟨ha, hc⟩
        exact ⟨by omega, hc⟩
    rw [hfilt]
    have hterm : ∀ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        (∫ t in (0 : ℝ)..1,
          if |t - (a : ℝ) / (q : ℝ)| ≤ arcWidth n q then piece q a t else 0) =
        ∑ j ∈ Finset.range 3,
          ((↑(ArithmeticFunction.moebius q) ^ (2 : ℕ) / ↑q.totient ^ (2 : ℕ)) *
            phase (-(↑(n + 2 * j - 2) : ℝ) * ((a : ℝ) / (q : ℝ)))) *
            kernelW n (arcWidth n q) (n + 2 * j - 2) := by
      intro a ha
      obtain ⟨har, hcop⟩ := Finset.mem_filter.mp ha
      have haq : a < q := Finset.mem_range.mp har
      have ha1 : 1 ≤ a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        subst ha0
        simp [Nat.Coprime] at hcop
        omega
      have hc0 : 0 ≤ (a : ℝ) / (q : ℝ) := by positivity
      have hc1 : (a : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hqpos).mpr (by exact_mod_cast haq.le)
      rw [indicator_Icc_integral hc0 hc1 hw0]
      have hleft : max ((a : ℝ) / (q : ℝ) - arcWidth n q) 0 - (a : ℝ) / (q : ℝ) = -arcWidth n q := by
        have hge : 1 / (q : ℝ) ≤ (a : ℝ) / (q : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast ha1) hqpos.le
        rw [max_eq_left (by linarith)]
        ring
      have hright : min ((a : ℝ) / (q : ℝ) + arcWidth n q) 1 - (a : ℝ) / (q : ℝ) = arcWidth n q := by
        have hle : (a : ℝ) / (q : ℝ) + 1 / (q : ℝ) ≤ 1 := by
          rw [← add_div, div_le_one hqpos]
          exact_mod_cast (by omega : a + 1 ≤ q)
        rw [min_eq_left (by linarith)]
        ring
      rw [hleft, hright]
      simp_rw [hpiece_eq a]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul]
        rfl
      · intro j _
        exact (continuous_const.mul (((continuous_sumMid n).mul (continuous_sumFull n)).mul
          (continuous_phase.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold ram
    rw [Finset.mul_sum, Finset.sum_mul]

-- Section 5: Ramanujan sums and Euler factor reindexing

private def localCoeff (p m : ℕ) : ℝ :=
  if p ∣ m then 1 / ((p : ℝ) - 1) else -1 / ((p : ℝ) - 1) ^ 2

private lemma ram_one (m : ℕ) : ram 1 m = 1 := by
  unfold ram
  have h : (Finset.range 1).filter (fun a => a.Coprime 1) = {0} := by decide
  rw [h, Finset.sum_singleton]
  simp [phase_zero]

private lemma ram_prime {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ram p m = if p ∣ m then ((p : ℂ) - 1) else -1 := by
  unfold ram
  have hfilt : (Finset.range p).filter (fun a => a.Coprime p) = Finset.Ico 1 p := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hap, hcop⟩
      refine ⟨?_, hap⟩
      by_contra h0
      have ha0 : a = 0 := by omega
      subst ha0
      simp [Nat.Coprime] at hcop
      exact hp.ne_one hcop
    · rintro ⟨ha1, hap⟩
      refine ⟨hap, ?_⟩
      exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hap)).symm
  rw [hfilt]
  by_cases hdvd : p ∣ m
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨k, rfl⟩ := hdvd
    have h1 : ∀ a ∈ Finset.Ico 1 p,
        phase (-(((p * k : ℕ) : ℝ)) * ((a : ℝ) / (p : ℝ))) = 1 := by
      intro a _
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hrew : -(((p * k : ℕ) : ℝ)) * ((a : ℝ) / (p : ℝ)) = -((k * a : ℕ) : ℝ) := by
        push_cast; field_simp [hp0]
      rw [hrew, phase_neg_nat]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    have hp1 : 1 ≤ p := hp.one_le
    rw [Nat.cast_sub hp1, Nat.cast_one]
  · simp only [hdvd, ↓reduceIte]
    have hsplit : ∑ a ∈ Finset.range p, phase (-(m : ℝ) * ((a : ℝ) / (p : ℝ))) =
        1 + ∑ a ∈ Finset.Ico 1 p, phase (-(m : ℝ) * ((a : ℝ) / (p : ℝ))) := by
      have h0 : Finset.range p = insert 0 (Finset.Ico 1 p) := by
        ext a
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        have := hp.pos
        omega
      rw [h0, Finset.sum_insert (by simp)]
      simp [phase_zero]
    let z : ℂ := phase (-(m : ℝ) / (p : ℝ))
    have hz_pow : ∀ a : ℕ, phase (-(m : ℝ) * ((a : ℝ) / (p : ℝ))) = z ^ a := by
      intro a
      rw [phase_pow]
      congr 1; ring
    have hz_p : z ^ p = 1 := by
      rw [phase_pow]
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hrew : (p : ℝ) * (-(m : ℝ) / (p : ℝ)) = -(m : ℝ) := by field_simp [hp0]
      rw [hrew, phase_neg_nat]
    have hz_ne : z ≠ 1 := by
      intro hz1
      have hsin := norm_phase_sub_one (-(m : ℝ) / (p : ℝ))
      change ‖z - 1‖ = _ at hsin
      rw [hz1, sub_self, norm_zero] at hsin
      have hsin0 : Real.sin (Real.pi * (-(m : ℝ) / (p : ℝ))) = 0 :=
        abs_eq_zero.mp (by linarith)
      rw [Real.sin_eq_zero_iff] at hsin0
      obtain ⟨k, hk⟩ := hsin0
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have heq : (k : ℝ) * (p : ℝ) = -(m : ℝ) := by
        have hk' : (k : ℝ) = -(m : ℝ) / (p : ℝ) :=
          mul_right_cancel₀ hpi (show (k : ℝ) * Real.pi = (-(m : ℝ) / (p : ℝ)) * Real.pi by linarith)
        rw [hk']; field_simp [hp0]
      have heqz : k * (p : ℤ) = -(m : ℤ) := by exact_mod_cast heq
      have hdvdz : (p : ℤ) ∣ (m : ℤ) := ⟨-k, by linarith⟩
      exact hdvd (Int.natCast_dvd_natCast.mp hdvdz)
    have hsum0 : ∑ a ∈ Finset.range p, phase (-(m : ℝ) * ((a : ℝ) / (p : ℝ))) = 0 := by
      simp_rw [hz_pow]
      have hg := geom_sum_mul z p
      rw [hz_p, sub_self] at hg
      exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hz_ne)
    linear_combination hsum0 - hsplit

private lemma ram_mul_coprime {q1 q2 : ℕ} (hq1 : 0 < q1) (hq2 : 0 < q2) (hcop : q1.Coprime q2)
    (m : ℕ) : ram (q1 * q2) m = ram q1 m * ram q2 m := by
  unfold ram
  rw [Finset.sum_mul_sum]
  let S1 := (Finset.range q1).filter (fun a => a.Coprime q1)
  let S2 := (Finset.range q2).filter (fun a => a.Coprime q2)
  let S12 := (Finset.range (q1 * q2)).filter (fun a => a.Coprime (q1 * q2))
  let f : ℕ × ℕ → ℕ := fun p => Nat.mod (p.1 * q2 + p.2 * q1) (q1 * q2)
  have hmem : ∀ p ∈ S1 ×ˢ S2, f p ∈ S12 := by
    rintro ⟨a1, a2⟩ hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    obtain ⟨_, hc1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, hc2⟩ := Finset.mem_filter.mp h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hq1 hq2)), ?_⟩
    have hcop_sum : (a1 * q2 + a2 * q1).Coprime (q1 * q2) := by
      apply Nat.Coprime.mul_right
      · rw [Nat.coprime_comm, show a1 * q2 + a2 * q1 = a1 * q2 + q1 * a2 by ring,
          Nat.coprime_add_mul_left_right]
        exact (hc1.mul_left hcop.symm).symm
      · rw [Nat.coprime_comm, show a1 * q2 + a2 * q1 = a2 * q1 + q2 * a1 by ring,
          Nat.coprime_add_mul_left_right]
        exact (hc2.mul_left hcop).symm
    have hg : (q1 * q2).gcd (a1 * q2 + a2 * q1) = (f (a1, a2)).gcd (q1 * q2) :=
      Nat.gcd_rec (q1 * q2) (a1 * q2 + a2 * q1)
    rw [Nat.Coprime, ← hg, Nat.gcd_comm]
    exact hcop_sum
  have hinj : Set.InjOn f ↑(S1 ×ˢ S2) := by
    rintro ⟨a1, a2⟩ hp ⟨b1, b2⟩ hq hfeq
    obtain ⟨h1a, h2a⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    obtain ⟨h1b, h2b⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hq)
    have ha1 : a1 < q1 := Finset.mem_range.mp (Finset.mem_filter.mp h1a).1
    have ha2 : a2 < q2 := Finset.mem_range.mp (Finset.mem_filter.mp h2a).1
    have hb1 : b1 < q1 := Finset.mem_range.mp (Finset.mem_filter.mp h1b).1
    have hb2 : b2 < q2 := Finset.mem_range.mp (Finset.mem_filter.mp h2b).1
    have hmod12 : a1 * q2 + a2 * q1 ≡ b1 * q2 + b2 * q1 [MOD q1 * q2] := hfeq
    have hmod1 : a1 * q2 ≡ b1 * q2 [MOD q1] := by
      have hm := hmod12.of_dvd (dvd_mul_right q1 q2)
      have ha : a1 * q2 + a2 * q1 ≡ a1 * q2 [MOD q1] := by simp [Nat.ModEq]
      have hb : b1 * q2 + b2 * q1 ≡ b1 * q2 [MOD q1] := by simp [Nat.ModEq]
      exact ha.symm.trans (hm.trans hb)
    have hmod2 : a2 * q1 ≡ b2 * q1 [MOD q2] := by
      have hm := hmod12.of_dvd (dvd_mul_left q2 q1)
      have ha : a1 * q2 + a2 * q1 ≡ a2 * q1 [MOD q2] := by simp [Nat.ModEq]
      have hb : b1 * q2 + b2 * q1 ≡ b2 * q1 [MOD q2] := by simp [Nat.ModEq]
      exact ha.symm.trans (hm.trans hb)
    have heq1 : a1 = b1 := by
      have hc := Nat.ModEq.cancel_right_of_coprime hcop hmod1
      rw [Nat.ModEq, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hc
      exact hc
    have heq2 : a2 = b2 := by
      have hc := Nat.ModEq.cancel_right_of_coprime hcop.symm hmod2
      rw [Nat.ModEq, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2] at hc
      exact hc
    exact Prod.ext heq1 heq2
  have hcard : (S1 ×ˢ S2).card = S12.card := by
    rw [Finset.card_product]
    have hc1 : S1.card = q1.totient := by simp [S1, Nat.totient, Nat.coprime_comm]
    have hc2 : S2.card = q2.totient := by simp [S2, Nat.totient, Nat.coprime_comm]
    have hc12 : S12.card = (q1 * q2).totient := by simp [S12, Nat.totient, Nat.coprime_comm]
    rw [hc1, hc2, hc12, Nat.totient_mul hcop]
  have himg : (S1 ×ˢ S2).image f = S12 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact hmem p hp
    · rw [Finset.card_image_of_injOn hinj, hcard]
  change ∑ a ∈ S12, phase (-(m : ℝ) * ((a : ℝ) / ((q1 * q2 : ℕ) : ℝ))) =
    ∑ i ∈ S1, ∑ j ∈ S2, phase (-(m : ℝ) * ((i : ℝ) / (q1 : ℝ))) *
      phase (-(m : ℝ) * ((j : ℝ) / (q2 : ℝ)))
  rw [← himg, Finset.sum_image hinj, Finset.sum_product]
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => ?_
  have hq1r : (q1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq1.ne'
  have hq2r : (q2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq2.ne'
  have hdiv : ((f (a1, a2) : ℕ) : ℝ) =
      ((a1 * q2 + a2 * q1 : ℕ) : ℝ) -
        ((q1 * q2 : ℕ) : ℝ) * (((a1 * q2 + a2 * q1) / (q1 * q2) : ℕ) : ℝ) := by
    have hdm := nat_div_add_mod (a1 * q2 + a2 * q1) (q1 * q2)
    have hdmr : ((q1 * q2 : ℕ) : ℝ) * (((a1 * q2 + a2 * q1) / (q1 * q2) : ℕ) : ℝ) +
        ((f (a1, a2) : ℕ) : ℝ) = ((a1 * q2 + a2 * q1 : ℕ) : ℝ) := by
      exact_mod_cast hdm
    linarith
  rw [hdiv, ← phase_add]
  have harg : -(m : ℝ) * ((((a1 * q2 + a2 * q1 : ℕ) : ℝ) -
      ((q1 * q2 : ℕ) : ℝ) * (((a1 * q2 + a2 * q1) / (q1 * q2) : ℕ) : ℝ)) /
        ((q1 * q2 : ℕ) : ℝ)) =
      (-(m : ℝ) * ((a1 : ℝ) / (q1 : ℝ)) + -(m : ℝ) * ((a2 : ℝ) / (q2 : ℝ))) +
        ((m * ((a1 * q2 + a2 * q1) / (q1 * q2)) : ℕ) : ℝ) := by
    push_cast
    field_simp [hq1r, hq2r]
    ring
  rw [harg, phase_add, phase_nat, mul_one]

private lemma sqf_term_eq_prod {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (m : ℕ) :
    ((↑(ArithmeticFunction.moebius (∏ p ∈ s, p)) ^ (2 : ℕ) /
        ↑(∏ p ∈ s, p).totient ^ (2 : ℕ)) * ram (∏ p ∈ s, p) m : ℂ) =
      ((∏ p ∈ s, localCoeff p m : ℝ) : ℂ) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [ram_one]
  | @insert p s hps ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r) :=
      Nat.coprime_prod_right_iff.mpr fun r hr =>
        (Nat.coprime_primes hp (hs' r hr)).mpr fun heq => hps (heq ▸ hr)
    have hprod_pos : 0 < ∏ r ∈ s, r := Finset.prod_pos fun r hr => (hs' r hr).pos
    rw [Finset.prod_insert hps, Finset.prod_insert hps]
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      Nat.totient_mul hcop, ram_mul_coprime hp.pos hprod_pos hcop]
    rw [Int.cast_mul, Nat.cast_mul, Complex.ofReal_mul]
    have hsplit : (((ArithmeticFunction.moebius p : ℂ) *
        (ArithmeticFunction.moebius (∏ r ∈ s, r) : ℂ)) ^ (2 : ℕ) /
        ((p.totient : ℂ) * ((∏ r ∈ s, r).totient : ℂ)) ^ (2 : ℕ)) *
        (ram p m * ram (∏ r ∈ s, r) m) =
      (((ArithmeticFunction.moebius p : ℂ) ^ (2 : ℕ) / (p.totient : ℂ) ^ (2 : ℕ)) * ram p m) *
      (((ArithmeticFunction.moebius (∏ r ∈ s, r) : ℂ) ^ (2 : ℕ) /
          ((∏ r ∈ s, r).totient : ℂ) ^ (2 : ℕ)) * ram (∏ r ∈ s, r) m) := by ring
    rw [hsplit, ih hs']
    congr 1
    rw [ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp, ram_prime hp]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hpne : ((p : ℂ) - 1) ≠ 0 := by
      have : ((p : ℝ) - 1 : ℝ) ≠ 0 := by linarith
      exact_mod_cast this
    have hcast : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    rw [hcast]
    unfold localCoeff
    by_cases hd : p ∣ m
    · simp only [hd, ↓reduceIte]
      push_cast
      field_simp [hpne]
    · simp only [hd, ↓reduceIte]
      push_cast
      field_simp [hpne]

private lemma reindex_sqf_sum (Q m : ℕ) (W : ℕ → ℝ) (hcut : ∀ q, Q < q → W q = 0) :
    (∑ q ∈ Finset.Icc 1 Q,
      (((↑(ArithmeticFunction.moebius q) ^ (2 : ℕ) / ↑q.totient ^ (2 : ℕ)) *
        ram q m : ℂ) * (W q : ℂ)).re) =
    ∑ t ∈ ((Finset.range (Q + 1)).filter Nat.Prime).powerset,
      (∏ p ∈ t, localCoeff p m) * W (∏ p ∈ t, p) := by
  let P := (Finset.range (Q + 1)).filter Nat.Prime
  have hprime : ∀ {t : Finset ℕ}, t ∈ P.powerset → ∀ p ∈ t, p.Prime := fun ht p hp =>
    (Finset.mem_filter.mp (Finset.mem_powerset.mp ht hp)).2
  symm
  apply Finset.sum_bij_ne_zero (fun t _ _ => ∏ p ∈ t, p)
  · intro t ht hnz
    refine Finset.mem_Icc.mpr ⟨Finset.prod_pos fun p hp => (hprime ht p hp).pos, ?_⟩
    by_contra hgt
    exact hnz (by rw [hcut _ (Nat.lt_of_not_ge hgt), mul_zero])
  · intro s hs _ t ht _ heq
    exact (Nat.primeFactors_prod (hprime hs)).symm.trans
      ((congrArg Nat.primeFactors heq).trans (Nat.primeFactors_prod (hprime ht)))
  · intro q hq hnz
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    have hsq : Squarefree q := by
      by_contra hnsq
      have hmu : ArithmeticFunction.moebius q = 0 :=
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq
      exact hnz (by simp [hmu])
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    have hsub : q.primeFactors ∈ P.powerset := by
      refine Finset.mem_powerset.mpr fun p hp => Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hqQ)),
          Nat.prime_of_mem_primeFactors hp⟩
    refine ⟨q.primeFactors, hsub, ?_, hprod⟩
    intro hz
    apply hnz
    have hcf := sqf_term_eq_prod (hprime hsub) m
    rw [hprod] at hcf hz
    rw [hcf, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact hz
  · intro t ht _
    rw [sqf_term_eq_prod (hprime ht) m, ← Complex.ofReal_mul, Complex.ofReal_re]

-- Section 6: Bad-factor product bounds, powerset splitting, and tight singular series lower bound

private def badFactor (p : ℕ) : ℝ :=
  1 / ((p : ℝ) - 1) ^ 2

private lemma badFactor_nonneg (p : ℕ) : 0 ≤ badFactor p := by
  unfold badFactor; positivity

private lemma prod_le_one_of_nonneg {α : Type*} [DecidableEq α] (s : Finset α) {f : α → ℝ}
    (h0 : ∀ x ∈ s, 0 ≤ f x) (h1 : ∀ x ∈ s, f x ≤ 1) : (∏ x ∈ s, f x) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => h0 x (Finset.mem_insert_of_mem hx)
    have hs1 : (∏ x ∈ s, f x) ≤ 1 := ih (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
      (fun x hx => h1 x (Finset.mem_insert_of_mem hx))
    nlinarith

private lemma prod_le_prod_of_subset_of_le_one {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hst : s ⊆ t) (h0 : ∀ x ∈ t, 0 ≤ f x) (h1 : ∀ x ∈ t, f x ≤ 1) :
    (∏ x ∈ t, f x) ≤ ∏ x ∈ s, f x := by
  rw [← Finset.prod_sdiff hst]
  have hs_nn : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => h0 x (hst hx)
  have hd_le : (∏ x ∈ t \ s, f x) ≤ 1 := prod_le_one_of_nonneg (t \ s)
    (fun x hx => h0 x (Finset.mem_sdiff.mp hx).1)
    (fun x hx => h1 x (Finset.mem_sdiff.mp hx).1)
  calc (∏ x ∈ t \ s, f x) * (∏ x ∈ s, f x)
      ≤ 1 * (∏ x ∈ s, f x) := mul_le_mul_of_nonneg_right hd_le hs_nn
    _ = ∏ x ∈ s, f x := one_mul _

private lemma odd_tail_telescope (k : ℕ) :
    (∏ j ∈ Finset.range (k + 5), if 5 ≤ j then 1 + 1 / (4 * (j : ℝ) ^ 2) else 1) ≤
      (18 / 17 : ℝ) * ((4 * ((k + 5 : ℕ) : ℝ) - 3) / (4 * ((k + 5 : ℕ) : ℝ) - 2)) := by
  induction k with
  | zero =>
    have h1 : (∏ j ∈ Finset.range 5, if 5 ≤ j then (1 : ℝ) + 1 / (4 * (j : ℝ) ^ 2) else 1) = 1 :=
      Finset.prod_eq_one fun j hj => ite_eq_right (Nat.not_le.mpr (Finset.mem_range.mp hj))
    rw [Nat.zero_add, h1]
    norm_num
  | succ k ih =>
    rw [show k + 1 + 5 = (k + 5) + 1 by omega, Finset.prod_range_succ,
      ite_eq_left (by omega : 5 ≤ k + 5)]
    have hstep_pos : (0 : ℝ) ≤ 1 + 1 / (4 * ((k + 5 : ℕ) : ℝ) ^ 2) := by positivity
    apply (mul_le_mul_of_nonneg_right ih hstep_pos).trans
    let x : ℝ := ((k + 5 : ℕ) : ℝ)
    have hx : (5 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast (by omega : 5 ≤ k + 5)
    have hx1 : ((k + 5 + 1 : ℕ) : ℝ) = x + 1 := by dsimp [x]; push_cast; ring
    rw [hx1]
    change (18 / 17 : ℝ) * ((4 * x - 3) / (4 * x - 2)) * (1 + 1 / (4 * x ^ 2)) ≤
      (18 / 17 : ℝ) * ((4 * (x + 1) - 3) / (4 * (x + 1) - 2))
    have hd1 : 0 < 4 * x - 2 := by linarith
    have hd2 : 0 < 4 * x ^ 2 := by positivity
    have hd3 : 0 < 4 * (x + 1) - 2 := by linarith
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [show 1 + 1 / (4 * x ^ 2) = (4 * x ^ 2 + 1) / (4 * x ^ 2) by field_simp [hd2.ne'],
      div_mul_div_comm, div_le_div_iff₀ (mul_pos hd1 hd2) hd3]
    nlinarith

private lemma odd_tail_telescope_1000 (k : ℕ) :
    (∏ j ∈ Finset.range (k + 1000), if 1000 ≤ j then 1 + 1 / (4 * (j : ℝ) ^ 2) else 1) ≤
      (3998 / 3997 : ℝ) * ((4 * ((k + 1000 : ℕ) : ℝ) - 3) / (4 * ((k + 1000 : ℕ) : ℝ) - 2)) := by
  induction k with
  | zero =>
    have h1 : (∏ j ∈ Finset.range 1000, if 1000 ≤ j then (1 : ℝ) + 1 / (4 * (j : ℝ) ^ 2) else 1) = 1 :=
      Finset.prod_eq_one fun j hj => ite_eq_right (Nat.not_le.mpr (Finset.mem_range.mp hj))
    rw [Nat.zero_add, h1]
    norm_num
  | succ k ih =>
    rw [show k + 1 + 1000 = (k + 1000) + 1 by omega, Finset.prod_range_succ,
      ite_eq_left (by omega : 1000 ≤ k + 1000)]
    have hstep_pos : (0 : ℝ) ≤ 1 + 1 / (4 * ((k + 1000 : ℕ) : ℝ) ^ 2) := by positivity
    apply (mul_le_mul_of_nonneg_right ih hstep_pos).trans
    let x : ℝ := ((k + 1000 : ℕ) : ℝ)
    have hx : (1000 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1000 ≤ k + 1000)
    have hx1 : ((k + 1000 + 1 : ℕ) : ℝ) = x + 1 := by dsimp [x]; push_cast; ring
    rw [hx1]
    change (3998 / 3997 : ℝ) * ((4 * x - 3) / (4 * x - 2)) * (1 + 1 / (4 * x ^ 2)) ≤
      (3998 / 3997 : ℝ) * ((4 * (x + 1) - 3) / (4 * (x + 1) - 2))
    have hd1 : 0 < 4 * x - 2 := by linarith
    have hd2 : 0 < 4 * x ^ 2 := by positivity
    have hd3 : 0 < 4 * (x + 1) - 2 := by linarith
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [show 1 + 1 / (4 * x ^ 2) = (4 * x ^ 2 + 1) / (4 * x ^ 2) by field_simp [hd2.ne'],
      div_mul_div_comm, div_le_div_iff₀ (mul_pos hd1 hd2) hd3]
    nlinarith

private lemma odd_lower_telescope_20 (k : ℕ) :
    (75 / 76 : ℝ) + 1 / (4 * ((k + 20 : ℕ) : ℝ) - 4) ≤
      ∏ j ∈ Finset.range (k + 20), if 20 ≤ j then 1 - 1 / (4 * (j : ℝ) ^ 2) else 1 := by
  induction k with
  | zero =>
    have h1 : (∏ j ∈ Finset.range 20, if 20 ≤ j then (1 : ℝ) - 1 / (4 * (j : ℝ) ^ 2) else 1) = 1 :=
      Finset.prod_eq_one fun j hj => ite_eq_right (Nat.not_le.mpr (Finset.mem_range.mp hj))
    rw [Nat.zero_add, h1]
    norm_num
  | succ k ih =>
    rw [show k + 1 + 20 = (k + 20) + 1 by omega, Finset.prod_range_succ,
      ite_eq_left (by omega : 20 ≤ k + 20)]
    let x : ℝ := ((k + 20 : ℕ) : ℝ)
    have hx : (20 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast (by omega : 20 ≤ k + 20)
    have hx1 : ((k + 20 + 1 : ℕ) : ℝ) = x + 1 := by dsimp [x]; push_cast; ring
    have hstep_nn : (0 : ℝ) ≤ 1 - 1 / (4 * x ^ 2) := by
      have h4x : (1 : ℝ) ≤ 4 * x ^ 2 := by nlinarith
      have hle : 1 / (4 * x ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr h4x
      linarith
    have hmul := mul_le_mul_of_nonneg_right ih hstep_nn
    refine le_trans ?_ hmul
    rw [hx1]
    change (75 / 76 : ℝ) + 1 / (4 * (x + 1) - 4) ≤
      ((75 / 76 : ℝ) + 1 / (4 * x - 4)) * (1 - 1 / (4 * x ^ 2))
    have hd1 : 0 < 4 * x - 4 := by linarith
    have hd2 : 0 < 4 * x ^ 2 := by positivity
    have hd3 : 0 < 4 * x := by linarith
    have hA1 : (75 / 76 : ℝ) + 1 / (4 * x - 4) ≤ 1 := by
      have h76 : (76 : ℝ) ≤ 4 * x - 4 := by linarith
      have hdiv : 1 / (4 * x - 4) ≤ 1 / 76 := one_div_le_one_div_of_le (by norm_num) h76
      linarith
    have hgap : 1 / (4 * x) + 1 / (4 * x ^ 2) ≤ 1 / (4 * x - 4) := by
      have h1 : 1 / (4 * x) + 1 / (4 * x ^ 2) = (x + 1) / (4 * x ^ 2) := by
        field_simp [hd3.ne', hd2.ne']
      rw [h1, div_le_div_iff₀ hd2 hd1]
      nlinarith
    have hinv_nn : 0 ≤ 1 / (4 * x ^ 2) := by positivity
    have hprod : ((75 / 76 : ℝ) + 1 / (4 * x - 4)) - 1 / (4 * x ^ 2) ≤
        ((75 / 76 : ℝ) + 1 / (4 * x - 4)) * (1 - 1 / (4 * x ^ 2)) := by
      nlinarith
    have h4x : 4 * (x + 1) - 4 = 4 * x := by ring
    rw [h4x]
    linarith

private lemma prod_badFactor_ge11_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 11 ≤ p) :
    (∏ p ∈ s, (1 + badFactor p)) ≤ 18 / 17 := by
  let M := s.sup id
  have hodd : ∀ p ∈ s, Odd p := fun p hp =>
    (hs p hp).1.odd_of_ne_two (by have := (hs p hp).2; omega)
  let half : ℕ → ℕ := fun p => (p - 1) / 2
  have hinj : Set.InjOn half ↑s := by
    intro p hp q hq heq
    obtain ⟨kp, hkp⟩ := hodd p (Finset.mem_coe.mp hp)
    obtain ⟨kq, hkq⟩ := hodd q (Finset.mem_coe.mp hq)
    dsimp [half] at heq
    omega
  have hsub : s.image half ⊆ Finset.range (M + 5) := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    have hle : p ≤ M := Finset.le_sup (f := id) hp
    rw [Finset.mem_range]
    dsimp [half]
    omega
  have heq : (∏ p ∈ s, (1 + badFactor p)) =
      ∏ j ∈ s.image half, if 5 ≤ j then 1 + 1 / (4 * (j : ℝ) ^ 2) else 1 := by
    rw [Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨kp, hkp⟩ := hodd p hp
    have hge := (hs p hp).2
    have hj5 : 5 ≤ half p := by dsimp [half]; omega
    rw [ite_eq_left hj5]
    unfold badFactor
    have hcast : ((p : ℝ) - 1) = 2 * ((half p : ℕ) : ℝ) := by
      have hnat : p - 1 = 2 * half p := by dsimp [half]; omega
      have h1 : 1 ≤ p := by omega
      rw [← Nat.cast_one, ← Nat.cast_sub h1, hnat]
      push_cast; ring
    rw [hcast]
    ring
  rw [heq]
  calc (∏ j ∈ s.image half, if 5 ≤ j then 1 + 1 / (4 * (j : ℝ) ^ 2) else 1)
      ≤ ∏ j ∈ Finset.range (M + 5), if 5 ≤ j then 1 + 1 / (4 * (j : ℝ) ^ 2) else 1 := by
        refine Finset.prod_le_prod_of_subset_of_one_le₀ hsub ?_ ?_
        · intro j _; split_ifs <;> positivity
        · intro j _ _; split_ifs <;> [exact le_add_of_nonneg_right (by positivity); exact le_rfl]
    _ ≤ (18 / 17 : ℝ) * ((4 * ((M + 5 : ℕ) : ℝ) - 3) / (4 * ((M + 5 : ℕ) : ℝ) - 2)) :=
        odd_tail_telescope M
    _ ≤ 18 / 17 := by
        have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        have hpos : 0 < 4 * ((M + 5 : ℕ) : ℝ) - 2 := by push_cast; linarith
        have hfrac : (4 * ((M + 5 : ℕ) : ℝ) - 3) / (4 * ((M + 5 : ℕ) : ℝ) - 2) ≤ 1 :=
          (div_le_one hpos).mpr (by linarith)
        nlinarith

private lemma prod_badFactor_ge7_le {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime ∧ 7 ≤ p) :
    (∏ p ∈ B, (1 + badFactor p)) ≤ 37 / 34 := by
  have hrest : ∀ p ∈ B.erase 7, p.Prime ∧ 11 ≤ p := by
    intro p hp
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpr, hge⟩ := hB p hmem
    refine ⟨hpr, ?_⟩
    by_contra hlt
    have hcases : p = 8 ∨ p = 9 ∨ p = 10 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact (by decide : ¬ Nat.Prime 8) hpr
    · exact (by decide : ¬ Nat.Prime 9) hpr
    · exact (by decide : ¬ Nat.Prime 10) hpr
  have hsub : B ⊆ insert 7 (B.erase 7) := by
    intro p hp
    by_cases h7 : p = 7
    · subst h7; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h7, hp⟩)
  calc (∏ p ∈ B, (1 + badFactor p))
      ≤ ∏ p ∈ insert 7 (B.erase 7), (1 + badFactor p) :=
        Finset.prod_le_prod_of_subset_of_one_le₀ hsub
          (fun p _ => by linarith [badFactor_nonneg p])
          (fun p _ _ => by linarith [badFactor_nonneg p])
    _ = (37 / 36 : ℝ) * ∏ p ∈ B.erase 7, (1 + badFactor p) := by
        rw [Finset.prod_insert (Finset.notMem_erase 7 B)]
        congr 1; unfold badFactor; norm_num
    _ ≤ (37 / 36 : ℝ) * (18 / 17 : ℝ) :=
        mul_le_mul_of_nonneg_left (prod_badFactor_ge11_le hrest) (by norm_num)
    _ = 37 / 34 := by norm_num

private lemma prod_badFactor_gt2000_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 2001 ≤ p) :
    (∏ p ∈ s, (1 + badFactor p)) ≤ 3998 / 3997 := by
  let M := s.sup id
  have hodd : ∀ p ∈ s, Odd p := fun p hp =>
    (hs p hp).1.odd_of_ne_two (by have := (hs p hp).2; omega)
  let half : ℕ → ℕ := fun p => (p - 1) / 2
  have hinj : Set.InjOn half ↑s := by
    intro p hp q hq heq
    obtain ⟨kp, hkp⟩ := hodd p (Finset.mem_coe.mp hp)
    obtain ⟨kq, hkq⟩ := hodd q (Finset.mem_coe.mp hq)
    dsimp [half] at heq
    omega
  have hsub : s.image half ⊆ Finset.range (M + 1000) := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    have hle : p ≤ M := Finset.le_sup (f := id) hp
    rw [Finset.mem_range]
    dsimp [half]
    omega
  have heq : (∏ p ∈ s, (1 + badFactor p)) =
      ∏ j ∈ s.image half, if 1000 ≤ j then 1 + 1 / (4 * (j : ℝ) ^ 2) else 1 := by
    rw [Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨kp, hkp⟩ := hodd p hp
    have hge := (hs p hp).2
    have hj1000 : 1000 ≤ half p := by dsimp [half]; omega
    rw [ite_eq_left hj1000]
    unfold badFactor
    have hcast : ((p : ℝ) - 1) = 2 * ((half p : ℕ) : ℝ) := by
      have hnat : p - 1 = 2 * half p := by dsimp [half]; omega
      have h1 : 1 ≤ p := by omega
      rw [← Nat.cast_one, ← Nat.cast_sub h1, hnat]
      push_cast; ring
    rw [hcast]
    ring
  rw [heq]
  calc (∏ j ∈ s.image half, if 1000 ≤ j then 1 + 1 / (4 * (j : ℝ) ^ 2) else 1)
      ≤ ∏ j ∈ Finset.range (M + 1000), if 1000 ≤ j then 1 + 1 / (4 * (j : ℝ) ^ 2) else 1 := by
        refine Finset.prod_le_prod_of_subset_of_one_le₀ hsub ?_ ?_
        · intro j _; split_ifs <;> positivity
        · intro j _ _; split_ifs <;> [exact le_add_of_nonneg_right (by positivity); exact le_rfl]
    _ ≤ (3998 / 3997 : ℝ) * ((4 * ((M + 1000 : ℕ) : ℝ) - 3) / (4 * ((M + 1000 : ℕ) : ℝ) - 2)) :=
        odd_tail_telescope_1000 M
    _ ≤ 3998 / 3997 := by
        have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        have hpos : 0 < 4 * ((M + 1000 : ℕ) : ℝ) - 2 := by push_cast; linarith
        have hfrac : (4 * ((M + 1000 : ℕ) : ℝ) - 3) / (4 * ((M + 1000 : ℕ) : ℝ) - 2) ≤ 1 :=
          (div_le_one hpos).mpr (by linarith)
        nlinarith

private lemma sum_powerset_erase_empty_badFactor_le {B : Finset ℕ}
    (hB : ∀ p ∈ B, p.Prime ∧ 7 ≤ p) :
    (∑ b ∈ B.powerset.erase ∅, ∏ p ∈ b, badFactor p) ≤ 3 / 34 := by
  have hprod := Finset.prod_one_add (f := badFactor) B
  have hemp : ∅ ∈ B.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [← Finset.sum_erase_add _ _ hemp] at hprod
  simp only [Finset.prod_empty] at hprod
  have hle := prod_badFactor_ge7_le hB
  linarith

private lemma sum_powerset_erase_empty_badFactor_gt2000_le {B : Finset ℕ}
    (hB : ∀ p ∈ B, p.Prime ∧ 2001 ≤ p) :
    (∑ b ∈ B.powerset.erase ∅, ∏ p ∈ b, badFactor p) ≤ 1 / 3997 := by
  have hprod := Finset.prod_one_add (f := badFactor) B
  have hemp : ∅ ∈ B.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [← Finset.sum_erase_add _ _ hemp] at hprod
  simp only [Finset.prod_empty] at hprod
  have hle := prod_badFactor_gt2000_le hB
  linarith

private lemma prod_one_sub_badFactor_ge41_ge {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 41 ≤ p) :
    (75 / 76 : ℝ) ≤ ∏ p ∈ s, (1 - badFactor p) := by
  let M := s.sup id
  have hodd : ∀ p ∈ s, Odd p := fun p hp =>
    (hs p hp).1.odd_of_ne_two (by have := (hs p hp).2; omega)
  let half : ℕ → ℕ := fun p => (p - 1) / 2
  have hinj : Set.InjOn half ↑s := by
    intro p hp q hq heq
    obtain ⟨kp, hkp⟩ := hodd p (Finset.mem_coe.mp hp)
    obtain ⟨kq, hkq⟩ := hodd q (Finset.mem_coe.mp hq)
    dsimp [half] at heq
    omega
  have hsub : s.image half ⊆ Finset.range (M + 20) := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    have hle : p ≤ M := Finset.le_sup (f := id) hp
    rw [Finset.mem_range]
    dsimp [half]
    omega
  have heq : (∏ p ∈ s, (1 - badFactor p)) =
      ∏ j ∈ s.image half, if 20 ≤ j then 1 - 1 / (4 * (j : ℝ) ^ 2) else 1 := by
    rw [Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨kp, hkp⟩ := hodd p hp
    have hge := (hs p hp).2
    have hj20 : 20 ≤ half p := by dsimp [half]; omega
    rw [ite_eq_left hj20]
    unfold badFactor
    have hcast : ((p : ℝ) - 1) = 2 * ((half p : ℕ) : ℝ) := by
      have hnat : p - 1 = 2 * half p := by dsimp [half]; omega
      have h1 : 1 ≤ p := by omega
      rw [← Nat.cast_one, ← Nat.cast_sub h1, hnat]
      push_cast; ring
    rw [hcast]
    ring
  rw [heq]
  have htele := odd_lower_telescope_20 M
  have hpos_term : (0 : ℝ) ≤ 1 / (4 * ((M + 20 : ℕ) : ℝ) - 4) := by
    have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hd : (0 : ℝ) < 4 * ((M + 20 : ℕ) : ℝ) - 4 := by push_cast; linarith
    positivity
  calc (75 / 76 : ℝ)
      ≤ (75 / 76 : ℝ) + 1 / (4 * ((M + 20 : ℕ) : ℝ) - 4) := by linarith
    _ ≤ ∏ j ∈ Finset.range (M + 20), if 20 ≤ j then 1 - 1 / (4 * (j : ℝ) ^ 2) else 1 := htele
    _ ≤ ∏ j ∈ s.image half, if 20 ≤ j then 1 - 1 / (4 * (j : ℝ) ^ 2) else 1 := by
        apply prod_le_prod_of_subset_of_le_one hsub
        · intro j _
          split_ifs with hj
          · have hjr : (20 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
            have h4j : (1 : ℝ) ≤ 4 * (j : ℝ) ^ 2 := by nlinarith
            have hdiv : 1 / (4 * (j : ℝ) ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr h4j
            linarith
          · norm_num
        · intro j _
          split_ifs
          · have : (0 : ℝ) ≤ 1 / (4 * (j : ℝ) ^ 2) := by positivity
            linarith
          · exact le_rfl

private lemma prod_one_sub_badFactor_ge7_ge {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 7 ≤ p) :
    (931 / 1000 : ℝ) ≤ ∏ p ∈ s, (1 - badFactor p) := by
  let P9 : Finset ℕ := {7, 11, 13, 17, 19, 23, 29, 31, 37}
  have hsub : s ⊆ P9 ∪ (s \ P9) := by
    intro p hp
    by_cases h9 : p ∈ P9
    · exact Finset.mem_union_left _ h9
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, h9⟩)
  have hge7_all : ∀ p ∈ P9 ∪ (s \ P9), 7 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with h9 | hsd
    · fin_cases h9 <;> norm_num
    · exact (hs p (Finset.mem_sdiff.mp hsd).1).2
  have hhi : ∀ p ∈ s \ P9, p.Prime ∧ 41 ≤ p := by
    intro p hp
    obtain ⟨hps, hpnot⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpr, h7⟩ := hs p hps
    refine ⟨hpr, ?_⟩
    by_contra hlt
    exact hpnot (prime_ge_7_mem_or_ge_41 p (by omega) hpr h7)
  have hle_sub : (∏ p ∈ P9 ∪ (s \ P9), (1 - badFactor p)) ≤ ∏ p ∈ s, (1 - badFactor p) := by
    apply prod_le_prod_of_subset_of_le_one hsub
    · intro p hp
      have h7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hge7_all p hp
      unfold badFactor
      have hsq : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hsq
      linarith
    · intro p _
      linarith [badFactor_nonneg p]
  have hP9_eval : (∏ p ∈ P9, (1 - badFactor p)) =
      (35 / 36 : ℝ) * (99 / 100) * (143 / 144) * (255 / 256) * (323 / 324) *
        (483 / 484) * (783 / 784) * (899 / 900) * (1295 / 1296) := by
    dsimp [P9]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton]
    unfold badFactor
    norm_num
  have hdisj : Disjoint P9 (s \ P9) := disjoint_sdiff_self_right
  rw [Finset.prod_union hdisj, hP9_eval] at hle_sub
  have htail := prod_one_sub_badFactor_ge41_ge hhi
  calc (931 / 1000 : ℝ)
      ≤ ((35 / 36 : ℝ) * (99 / 100) * (143 / 144) * (255 / 256) * (323 / 324) *
          (483 / 484) * (783 / 784) * (899 / 900) * (1295 / 1296)) * (75 / 76) := by norm_num
    _ ≤ ((35 / 36 : ℝ) * (99 / 100) * (143 / 144) * (255 / 256) * (323 / 324) *
          (483 / 484) * (783 / 784) * (899 / 900) * (1295 / 1296)) *
          ∏ p ∈ s \ P9, (1 - badFactor p) :=
        mul_le_mul_of_nonneg_left htail (by norm_num)
    _ ≤ ∏ p ∈ s, (1 - badFactor p) := hle_sub

private lemma sum_powerset_union_disjoint {α : Type*} [DecidableEq α] {A B : Finset α}
    (hdisj : Disjoint A B) (F : Finset α → ℝ) :
    (∑ t ∈ (A ∪ B).powerset, F t) =
      ∑ a ∈ A.powerset, ∑ b ∈ B.powerset, F (a ∪ b) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun t => (t ∩ A, t ∩ B)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro t _
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    exact Finset.mem_powerset.mpr (Finset.union_subset_union
      (Finset.mem_powerset.mp ha) (Finset.mem_powerset.mp hb))
  · intro t ht
    have hsub := Finset.mem_powerset.mp ht
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
  · rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    have ha' := Finset.mem_powerset.mp ha
    have hb' := Finset.mem_powerset.mp hb
    have hba : b ∩ A = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right hb').symm
    have hab : a ∩ B = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left ha')
    apply Prod.ext
    · change (a ∪ b) ∩ A = a
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr ha', hba, Finset.union_empty]
    · change (a ∪ b) ∩ B = b
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hb', hab, Finset.empty_union]
  · intro t ht
    have hsub := Finset.mem_powerset.mp ht
    congr 1
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]

private def L30 (m : ℕ) : ℝ :=
  (if 2 ∣ m then (2 : ℝ) else 0) *
    (if 3 ∣ m then (3 / 2 : ℝ) else 3 / 4) *
    (if 5 ∣ m then (5 / 4 : ℝ) else 15 / 16)

private lemma L30_ge_one {m : ℕ} (hm : Even m) : (1 : ℝ) ≤ L30 m := by
  have h2 : 2 ∣ m := even_iff_two_dvd.mp hm
  unfold L30
  simp only [h2, ↓reduceIte]
  split_ifs <;> norm_num

private lemma P0_sum_eq_L30 {m : ℕ} (hm : Even m) :
    (∑ s0 ∈ ({2, 3, 5} : Finset ℕ).powerset, ∏ p ∈ s0, localCoeff p m) = L30 m := by
  have h2 : 2 ∣ m := even_iff_two_dvd.mp hm
  rw [← Finset.prod_one_add]
  rw [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 5} : Finset ℕ)),
    Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5} : Finset ℕ)),
    Finset.prod_singleton]
  unfold localCoeff L30
  simp only [h2, ↓reduceIte]
  split_ifs <;> norm_num

private lemma P0_prod_eq_L30 {m : ℕ} (hm : Even m) :
    (∏ p ∈ ({2, 3, 5} : Finset ℕ), (1 + localCoeff p m)) = L30 m := by
  rw [Finset.prod_one_add]
  exact P0_sum_eq_L30 hm

private lemma P0_abs_sum_bounds {m : ℕ} (hm : Even m) :
    (∑ s0 ∈ ({2, 3, 5} : Finset ℕ).powerset, |∏ p ∈ s0, localCoeff p m|) ≤ 15 / 4 ∧
    (∑ s0 ∈ ({2, 3, 5} : Finset ℕ).powerset, |∏ p ∈ s0, localCoeff p m|) ≤ (17 / 9 : ℝ) * L30 m := by
  have h2 : 2 ∣ m := even_iff_two_dvd.mp hm
  have hrew : (∑ s0 ∈ ({2, 3, 5} : Finset ℕ).powerset, |∏ p ∈ s0, localCoeff p m|) =
      ∏ p ∈ ({2, 3, 5} : Finset ℕ), (1 + |localCoeff p m|) := by
    simp_rw [Finset.abs_prod]
    exact (Finset.prod_one_add (f := fun p => |localCoeff p m|) {2, 3, 5}).symm
  rw [hrew, Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 5} : Finset ℕ)),
    Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5} : Finset ℕ)),
    Finset.prod_singleton]
  unfold localCoeff L30
  simp only [h2, ↓reduceIte]
  split_ifs <;> norm_num

private lemma P0_powerset_eq :
    ({2, 3, 5} : Finset ℕ).powerset =
      {∅, {2}, {3}, {5}, {2, 3}, {2, 5}, {3, 5}, {2, 3, 5}} := by
  decide

private lemma P0_neg_tail_bound {m : ℕ} (hm : Even m) :
    -(5 / 8 : ℝ) ≤
      ∑ s0 ∈ ({({3} : Finset ℕ), {5}, {2, 3}, {2, 5}, {3, 5}, {2, 3, 5}} : Finset (Finset ℕ)),
        min (∏ p ∈ s0, localCoeff p m) 0 := by
  have h2 : 2 ∣ m := even_iff_two_dvd.mp hm
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [Finset.prod_singleton, Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  unfold localCoeff
  simp only [h2, ↓reduceIte]
  split_ifs <;> norm_num

private lemma inner_sum_nonneg {n m Q d : ℕ} (hn : 2 ^ 32 ≤ n) (hm_even : Even m)
    (hm1 : n - 2 ≤ m) (hm2 : m ≤ n + 2) (hQeq : Q = cutoffQ n)
    (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime ∧ 7 ≤ p ∧ ¬ p ∣ m) (hd : 1 ≤ d) :
    let Wt : ℕ → ℝ := fun q => if q ≤ Q then (kernelW n (arcWidth n q) m).re else 0
    (0 : ℝ) ≤ ∑ s0 ∈ ({2, 3, 5} : Finset ℕ).powerset,
      ∑ b ∈ B.powerset,
        (∏ p ∈ s0, localCoeff p m) * (∏ p ∈ b, localCoeff p m) *
          Wt (d * (∏ p ∈ s0, p) * (∏ p ∈ b, p)) := by
  intro Wt
  subst hQeq
  obtain ⟨hQ1000, h10Q⟩ := cutoff_bounds hn
  have hn10 : 10 ≤ n := by omega
  let M : ℝ := ((midSet n).card : ℝ)
  have hcard_ge : (3300 : ℝ) ≤ M := by
    have h1 := (midSet_card_bounds hn10).1
    have h2 : 3300 ≤ (midSet n).card := by omega
    dsimp [M]
    exact_mod_cast h2
  have hMpos : (0 : ℝ) < M := by linarith only [hcard_ge]
  have h11 : (11 : ℝ) ≤ (1 / 300 : ℝ) * M := by linarith
  have hWt_bounds : ∀ q : ℕ, 1 ≤ q → q ≤ cutoffQ n →
      (299 / 300 - (2 / 3) * ((q : ℝ) / (cutoffQ n : ℝ))) * M ≤ Wt q ∧
      Wt q ≤ (17 / 10 : ℝ) * M := by
    intro q hq1 hqQ
    have h := kernelW_arc_bounds hn hm1 hm2 hq1 hqQ
    have hQpos : (0 : ℝ) < (cutoffQ n : ℝ) := by exact_mod_cast (by omega : 0 < cutoffQ n)
    have hrat : (q : ℝ) / (cutoffQ n : ℝ) ≤ 1 := (div_le_one hQpos).mpr (by exact_mod_cast hqQ)
    rw [abs_le] at h
    dsimp [Wt]
    rw [ite_eq_left hqQ]
    constructor <;> nlinarith
  have hWt_nonneg : ∀ q : ℕ, 1 ≤ q → 0 ≤ Wt q := by
    intro q hq1
    by_cases hqQ : q ≤ cutoffQ n
    · have h1 := (hWt_bounds q hq1 hqQ).1
      have hQpos : (0 : ℝ) < (cutoffQ n : ℝ) := by exact_mod_cast (by omega : 0 < cutoffQ n)
      have hrat : (q : ℝ) / (cutoffQ n : ℝ) ≤ 1 := (div_le_one hQpos).mpr (by exact_mod_cast hqQ)
      nlinarith
    · dsimp [Wt]; rw [ite_eq_right hqQ]
  have hWt_upper : ∀ q : ℕ, 1 ≤ q → Wt q ≤ (17 / 10 : ℝ) * M := by
    intro q hq1
    by_cases hqQ : q ≤ cutoffQ n
    · exact (hWt_bounds q hq1 hqQ).2
    · dsimp [Wt]; rw [ite_eq_right hqQ]; positivity
  have hprod_s0_pos : ∀ s0 ∈ ({2, 3, 5} : Finset ℕ).powerset, 1 ≤ ∏ p ∈ s0, p := by
    intro s0 hs0
    exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp => by
      have hmem := Finset.mem_powerset.mp hs0 hp
      fin_cases hmem <;> norm_num)
  have hprod_b_pos : ∀ b ∈ B.powerset, 1 ≤ ∏ p ∈ b, p := by
    intro b hb
    exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (hB p (Finset.mem_powerset.mp hb hp)).1.pos)
  have hprod_b_ge7 : ∀ b ∈ B.powerset.erase ∅, 7 ≤ ∏ p ∈ b, p := by
    intro b hb
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hb
    obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have h7 : 7 ≤ p0 := (hB p0 (Finset.mem_powerset.mp hmem hp0)).2.1
    have hpos : 1 ≤ ∏ p ∈ b.erase p0, p :=
      Nat.succ_le_of_lt (Finset.prod_pos fun p hp =>
        (hB p (Finset.mem_powerset.mp hmem (Finset.mem_of_mem_erase hp))).1.pos)
    rw [← Finset.mul_prod_erase b (fun p => p) hp0]
    exact h7.trans (Nat.le_mul_of_pos_right p0 hpos)
  have h2m : 2 ∣ m := even_iff_two_dvd.mp hm_even
  have hlc2 : localCoeff 2 m = 1 := by unfold localCoeff; rw [ite_eq_left h2m]; norm_num
  have hlc3 : -(1 / 4 : ℝ) ≤ localCoeff 3 m := by unfold localCoeff; split_ifs <;> norm_num
  have hlc5 : -(1 / 16 : ℝ) ≤ localCoeff 5 m := by unfold localCoeff; split_ifs <;> norm_num
  have hterm_ge_min : ∀ (c : ℝ) (q : ℕ), 1 ≤ q → min c 0 * ((17 / 10 : ℝ) * M) ≤ c * Wt q := by
    intro c q hq1
    have h0 := hWt_nonneg q hq1
    have hu := hWt_upper q hq1
    by_cases hc : 0 ≤ c
    · rw [min_eq_right hc, zero_mul]
      exact mul_nonneg hc h0
    · rw [min_eq_left (le_of_not_ge hc)]
      nlinarith
  by_cases hdQ : cutoffQ n < d
  · apply Finset.sum_nonneg; intro s0 hs0
    apply Finset.sum_nonneg; intro b hb
    have hgt : cutoffQ n < d * (∏ p ∈ s0, p) * (∏ p ∈ b, p) := by
      have h1 := hprod_s0_pos s0 hs0
      have h2 := hprod_b_pos b hb
      have : d ≤ d * (∏ p ∈ s0, p) * (∏ p ∈ b, p) :=
        (Nat.le_mul_of_pos_right d h1).trans (Nat.le_mul_of_pos_right _ h2)
      omega
    dsimp [Wt]; rw [ite_eq_right (not_le.mpr hgt), mul_zero]
  have hdQ' : d ≤ cutoffQ n := Nat.le_of_not_lt hdQ
  have hQpos : (0 : ℝ) < (cutoffQ n : ℝ) := by exact_mod_cast (by omega : 0 < cutoffQ n)
  by_cases h7d : 7 * d ≤ cutoffQ n
  · have hb_split : ∀ s0 ∈ ({2, 3, 5} : Finset ℕ).powerset,
        (∑ b ∈ B.powerset,
          (∏ p ∈ s0, localCoeff p m) * (∏ p ∈ b, localCoeff p m) *
            Wt (d * (∏ p ∈ s0, p) * (∏ p ∈ b, p))) =
        (∏ p ∈ s0, localCoeff p m) * Wt (d * (∏ p ∈ s0, p)) +
        ∑ b ∈ B.powerset.erase ∅,
          (∏ p ∈ s0, localCoeff p m) * (∏ p ∈ b, localCoeff p m) *
            Wt (d * (∏ p ∈ s0, p) * (∏ p ∈ b, p)) := by
      intro s0 _
      have hemp : ∅ ∈ B.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
      rw [← Finset.sum_erase_add _ _ hemp]
      simp [add_comm]
    rw [Finset.sum_congr rfl hb_split, Finset.sum_add_distrib]
    have htail_ge : -(9 / 16 : ℝ) * M ≤
        ∑ s0 ∈ ({2, 3, 5} : Finset ℕ).powerset,
          ∑ b ∈ B.powerset.erase ∅,
            (∏ p ∈ s0, localCoeff p m) * (∏ p ∈ b, localCoeff p m) *
              Wt (d * (∏ p ∈ s0, p) * (∏ p ∈ b, p)) := by
      have h1 : ∀ s0 ∈ ({2, 3, 5} : Finset ℕ).powerset,
          ∀ b ∈ B.powerset.erase ∅,
          -(|∏ p ∈ s0, localCoeff p m| * (∏ p ∈ b, badFactor p) * ((17 / 10 : ℝ) * M)) ≤
            (∏ p ∈ s0, localCoeff p m) * (∏ p ∈ b, localCoeff p m) *
              Wt (d * (∏ p ∈ s0, p) * (∏ p ∈ b, p)) := by
        intro s0 hs0 b hb
        have hq1 : 1 ≤ d * (∏ p ∈ s0, p) * (∏ p ∈ b, p) :=
          Nat.mul_pos (Nat.mul_pos hd (hprod_s0_pos s0 hs0))
            (hprod_b_pos b (Finset.mem_of_mem_erase hb))
        have habs_b : |∏ p ∈ b, localCoeff p m| = ∏ p ∈ b, badFactor p := by
          rw [Finset.abs_prod]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hnd : ¬ p ∣ m := (hB p (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hb) hp)).2.2
          unfold localCoeff badFactor
          simp only [hnd, ↓reduceIte, neg_div, abs_neg]
          exact abs_of_nonneg (by positivity)
        have hle := neg_abs_le ((∏ p ∈ s0, localCoeff p m) * (∏ p ∈ b, localCoeff p m) *
          Wt (d * (∏ p ∈ s0, p) * (∏ p ∈ b, p)))
        rw [abs_mul, abs_mul, habs_b, abs_of_nonneg (hWt_nonneg _ hq1)] at hle
        have hu := hWt_upper _ hq1
        have hp0 : 0 ≤ |∏ p ∈ s0, localCoeff p m| * ∏ p ∈ b, badFactor p :=
          mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => badFactor_nonneg _)
        nlinarith
      have hsum := Finset.sum_le_sum fun s0 hs0 => Finset.sum_le_sum fun b hb => h1 s0 hs0 b hb
      simp only [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
      have hP0 := (P0_abs_sum_bounds hm_even).1
      have hB_le := sum_powerset_erase_empty_badFactor_le
        (fun p hp => ⟨(hB p hp).1, (hB p hp).2.1⟩)
      have hP0_nn : 0 ≤ ∑ s0 ∈ ({2, 3, 5} : Finset ℕ).powerset, |∏ p ∈ s0, localCoeff p m| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hB_nn : 0 ≤ ∑ b ∈ B.powerset.erase ∅, ∏ p ∈ b, badFactor p :=
        Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => badFactor_nonneg _
      have hprod_le : (∑ s0 ∈ ({2, 3, 5} : Finset ℕ).powerset, |∏ p ∈ s0, localCoeff p m|) *
          (∑ b ∈ B.powerset.erase ∅, ∏ p ∈ b, badFactor p) ≤ (15 / 4 : ℝ) * (3 / 34 : ℝ) :=
        mul_le_mul hP0 hB_le hB_nn (by norm_num)
      nlinarith only [hsum, hprod_le, hMpos]
    have hmain_ge : (299 / 150 - 2 / 7 - 17 / 16 : ℝ) * M ≤
        ∑ s0 ∈ ({2, 3, 5} : Finset ℕ).powerset, (∏ p ∈ s0, localCoeff p m) * Wt (d * (∏ p ∈ s0, p)) := by
      rw [P0_powerset_eq]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide)]
      simp only [Finset.prod_empty, one_mul, mul_one, Finset.prod_singleton, hlc2]
      have hd1_ratio : (d : ℝ) / (cutoffQ n : ℝ) ≤ 1 / 7 := by
        rw [div_le_div_iff₀ hQpos (by norm_num : (0 : ℝ) < 7)]
        exact_mod_cast (by omega : d * 7 ≤ 1 * cutoffQ n)
      have h2d_ratio : ((d * 2 : ℕ) : ℝ) / (cutoffQ n : ℝ) ≤ 2 / 7 := by
        rw [div_le_div_iff₀ hQpos (by norm_num : (0 : ℝ) < 7)]
        exact_mod_cast (by omega : d * 2 * 7 ≤ 2 * cutoffQ n)
      have hw1 := (hWt_bounds d hd hdQ').1
      have hw2 := (hWt_bounds (d * 2) (by omega) (by omega)).1
      have hrest : -(17 / 16 : ℝ) * M ≤
          ∑ s0 ∈ ({({3} : Finset ℕ), {5}, {2, 3}, {2, 5}, {3, 5}, {2, 3, 5}} : Finset (Finset ℕ)),
            (∏ p ∈ s0, localCoeff p m) * Wt (d * (∏ p ∈ s0, p)) := by
        have hstep : ∀ s0 ∈ ({({3} : Finset ℕ), {5}, {2, 3}, {2, 5}, {3, 5}, {2, 3, 5}} :
            Finset (Finset ℕ)),
            min (∏ p ∈ s0, localCoeff p m) 0 * ((17 / 10 : ℝ) * M) ≤
              (∏ p ∈ s0, localCoeff p m) * Wt (d * (∏ p ∈ s0, p)) := by
          intro s0 hs0
          apply hterm_ge_min
          have hpos : 1 ≤ ∏ p ∈ s0, p := by
            fin_cases hs0 <;> norm_num
          exact Nat.mul_pos hd hpos
        have hs := Finset.sum_le_sum hstep
        rw [← Finset.sum_mul] at hs
        have hneg := P0_neg_tail_bound hm_even
        nlinarith only [hs, hneg, hMpos]
      nlinarith only [hw1, hw2, hd1_ratio, h2d_ratio, hrest, hMpos]
    nlinarith only [htail_ge, hmain_ge, hMpos]
  · have hb_only_empty : ∀ s0 ∈ ({2, 3, 5} : Finset ℕ).powerset,
        (∑ b ∈ B.powerset,
          (∏ p ∈ s0, localCoeff p m) * (∏ p ∈ b, localCoeff p m) *
            Wt (d * (∏ p ∈ s0, p) * (∏ p ∈ b, p))) =
        (∏ p ∈ s0, localCoeff p m) * Wt (d * (∏ p ∈ s0, p)) := by
      intro s0 hs0
      have hemp : ∅ ∈ B.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
      rw [← Finset.sum_erase_add _ _ hemp]
      have hzero : ∑ b ∈ B.powerset.erase ∅,
          (∏ p ∈ s0, localCoeff p m) * (∏ p ∈ b, localCoeff p m) *
            Wt (d * (∏ p ∈ s0, p) * (∏ p ∈ b, p)) = 0 := by
        apply Finset.sum_eq_zero
        intro b hb
        have hgt : cutoffQ n < d * (∏ p ∈ s0, p) * (∏ p ∈ b, p) := by
          have h1 := hprod_s0_pos s0 hs0
          have h7 := hprod_b_ge7 b hb
          have hmul : 7 * d ≤ d * (∏ p ∈ s0, p) * (∏ p ∈ b, p) := by
            calc 7 * d = d * 1 * 7 := by ring
              _ ≤ d * (∏ p ∈ s0, p) * (∏ p ∈ b, p) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left d h1) h7
          omega
        dsimp [Wt]; rw [ite_eq_right (not_le.mpr hgt), mul_zero]
      rw [hzero, zero_add]
      simp
    rw [Finset.sum_congr rfl hb_only_empty, P0_powerset_eq]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [Finset.prod_empty, Finset.prod_empty,
      Finset.prod_singleton, Finset.prod_singleton,
      Finset.prod_singleton, Finset.prod_singleton,
      Finset.prod_singleton, Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [one_mul, mul_one, hlc2]
    have hgt10 : cutoffQ n < d * (2 * 5) := by omega
    have hgt15 : cutoffQ n < d * (3 * 5) := by omega
    have hgt30 : cutoffQ n < d * (2 * (3 * 5)) := by omega
    have hz10 : Wt (d * (2 * 5)) = 0 := by dsimp [Wt]; rw [ite_eq_right (not_le.mpr hgt10)]
    have hz15 : Wt (d * (3 * 5)) = 0 := by dsimp [Wt]; rw [ite_eq_right (not_le.mpr hgt15)]
    have hz30 : Wt (d * (2 * (3 * 5))) = 0 := by dsimp [Wt]; rw [ite_eq_right (not_le.mpr hgt30)]
    simp only [hz10, hz15, hz30, mul_zero, add_zero]
    by_cases h2d : 2 * d ≤ cutoffQ n
    · by_cases h3d : 3 * d ≤ cutoffQ n
      · by_cases h6d : 6 * d ≤ cutoffQ n
        · have hd_r : (d : ℝ) / (cutoffQ n : ℝ) ≤ 1 / 6 := by
            rw [div_le_div_iff₀ hQpos (by norm_num : (0 : ℝ) < 6)]
            exact_mod_cast (by omega : d * 6 ≤ 1 * cutoffQ n)
          have h2d_r : ((d * 2 : ℕ) : ℝ) / (cutoffQ n : ℝ) ≤ 2 / 6 := by
            rw [div_le_div_iff₀ hQpos (by norm_num : (0 : ℝ) < 6)]
            exact_mod_cast (by omega : d * 2 * 6 ≤ 2 * cutoffQ n)
          have hw1 : (299 / 300 - 1 / 9 : ℝ) * M ≤ Wt d := by
            have h := (hWt_bounds d hd hdQ').1
            have hle : (299 / 300 - 1 / 9 : ℝ) ≤ 299 / 300 - 2 / 3 * ((d : ℝ) / (cutoffQ n : ℝ)) := by
              linarith only [hd_r]
            exact (mul_le_mul_of_nonneg_right hle hMpos.le).trans h
          have hw2 : (299 / 300 - 2 / 9 : ℝ) * M ≤ Wt (d * 2) := by
            have h := (hWt_bounds (d * 2) (by omega) (by omega)).1
            have hle : (299 / 300 - 2 / 9 : ℝ) ≤ 299 / 300 - 2 / 3 * (((d * 2 : ℕ) : ℝ) / (cutoffQ n : ℝ)) := by
              linarith only [h2d_r]
            exact (mul_le_mul_of_nonneg_right hle hMpos.le).trans h
          have ht3 : -(17 / 40 : ℝ) * M ≤ localCoeff 3 m * Wt (d * 3) := by
            have hge := hterm_ge_min (localCoeff 3 m) (d * 3) (by omega)
            have hmin : -(1 / 4 : ℝ) ≤ min (localCoeff 3 m) 0 := le_min hlc3 (by norm_num)
            have hmul := mul_le_mul_of_nonneg_right hmin (show (0 : ℝ) ≤ (17 / 10 : ℝ) * M by linarith only [hMpos])
            have heq : -(17 / 40 : ℝ) * M = -(1 / 4 : ℝ) * ((17 / 10 : ℝ) * M) := by ring
            rw [heq]; exact hmul.trans hge
          have ht5 : -(17 / 160 : ℝ) * M ≤ localCoeff 5 m * Wt (d * 5) := by
            have hge := hterm_ge_min (localCoeff 5 m) (d * 5) (by omega)
            have hmin : -(1 / 16 : ℝ) ≤ min (localCoeff 5 m) 0 := le_min hlc5 (by norm_num)
            have hmul := mul_le_mul_of_nonneg_right hmin (show (0 : ℝ) ≤ (17 / 10 : ℝ) * M by linarith only [hMpos])
            have heq : -(17 / 160 : ℝ) * M = -(1 / 16 : ℝ) * ((17 / 10 : ℝ) * M) := by ring
            rw [heq]; exact hmul.trans hge
          have ht6 : -(17 / 40 : ℝ) * M ≤ localCoeff 3 m * Wt (d * (2 * 3)) := by
            have hge := hterm_ge_min (localCoeff 3 m) (d * (2 * 3)) (by omega)
            have hmin : -(1 / 4 : ℝ) ≤ min (localCoeff 3 m) 0 := le_min hlc3 (by norm_num)
            have hmul := mul_le_mul_of_nonneg_right hmin (show (0 : ℝ) ≤ (17 / 10 : ℝ) * M by linarith only [hMpos])
            have heq : -(17 / 40 : ℝ) * M = -(1 / 4 : ℝ) * ((17 / 10 : ℝ) * M) := by ring
            rw [heq]; exact hmul.trans hge
          calc (0 : ℝ)
              ≤ ((299 / 300 - 1 / 9 : ℝ) + (299 / 300 - 2 / 9) - 17 / 40 - 17 / 160 - 17 / 40) * M :=
                mul_nonneg (by norm_num) hMpos.le
            _ = (299 / 300 - 1 / 9) * M + ((299 / 300 - 2 / 9) * M +
                  (-(17 / 40) * M + (-(17 / 160) * M + -(17 / 40) * M))) := by ring
            _ ≤ _ := add_le_add hw1 (add_le_add hw2 (add_le_add ht3 (add_le_add ht5 ht6)))
        · have hz6 : Wt (d * (2 * 3)) = 0 := by dsimp [Wt]; rw [ite_eq_right (by omega)]
          rw [hz6, mul_zero, add_zero]
          have hd_r : (d : ℝ) / (cutoffQ n : ℝ) ≤ 1 / 3 := by
            rw [div_le_div_iff₀ hQpos (by norm_num : (0 : ℝ) < 3)]
            exact_mod_cast (by omega : d * 3 ≤ 1 * cutoffQ n)
          have h2d_r : ((d * 2 : ℕ) : ℝ) / (cutoffQ n : ℝ) ≤ 2 / 3 := by
            rw [div_le_div_iff₀ hQpos (by norm_num : (0 : ℝ) < 3)]
            exact_mod_cast (by omega : d * 2 * 3 ≤ 2 * cutoffQ n)
          have hw1 : (299 / 300 - 2 / 9 : ℝ) * M ≤ Wt d := by
            have h := (hWt_bounds d hd hdQ').1
            have hle : (299 / 300 - 2 / 9 : ℝ) ≤ 299 / 300 - 2 / 3 * ((d : ℝ) / (cutoffQ n : ℝ)) := by
              linarith only [hd_r]
            exact (mul_le_mul_of_nonneg_right hle hMpos.le).trans h
          have hw2 : (299 / 300 - 4 / 9 : ℝ) * M ≤ Wt (d * 2) := by
            have h := (hWt_bounds (d * 2) (by omega) (by omega)).1
            have hle : (299 / 300 - 4 / 9 : ℝ) ≤ 299 / 300 - 2 / 3 * (((d * 2 : ℕ) : ℝ) / (cutoffQ n : ℝ)) := by
              linarith only [h2d_r]
            exact (mul_le_mul_of_nonneg_right hle hMpos.le).trans h
          have ht3 : -(17 / 40 : ℝ) * M ≤ localCoeff 3 m * Wt (d * 3) := by
            have hge := hterm_ge_min (localCoeff 3 m) (d * 3) (by omega)
            have hmin : -(1 / 4 : ℝ) ≤ min (localCoeff 3 m) 0 := le_min hlc3 (by norm_num)
            have hmul := mul_le_mul_of_nonneg_right hmin (show (0 : ℝ) ≤ (17 / 10 : ℝ) * M by linarith only [hMpos])
            have heq : -(17 / 40 : ℝ) * M = -(1 / 4 : ℝ) * ((17 / 10 : ℝ) * M) := by ring
            rw [heq]; exact hmul.trans hge
          have ht5 : -(17 / 160 : ℝ) * M ≤ localCoeff 5 m * Wt (d * 5) := by
            have hge := hterm_ge_min (localCoeff 5 m) (d * 5) (by omega)
            have hmin : -(1 / 16 : ℝ) ≤ min (localCoeff 5 m) 0 := le_min hlc5 (by norm_num)
            have hmul := mul_le_mul_of_nonneg_right hmin (show (0 : ℝ) ≤ (17 / 10 : ℝ) * M by linarith only [hMpos])
            have heq : -(17 / 160 : ℝ) * M = -(1 / 16 : ℝ) * ((17 / 10 : ℝ) * M) := by ring
            rw [heq]; exact hmul.trans hge
          calc (0 : ℝ)
              ≤ ((299 / 300 - 2 / 9 : ℝ) + (299 / 300 - 4 / 9) - 17 / 40 - 17 / 160) * M :=
                mul_nonneg (by norm_num) hMpos.le
            _ = (299 / 300 - 2 / 9) * M + ((299 / 300 - 4 / 9) * M +
                  (-(17 / 40) * M + -(17 / 160) * M)) := by ring
            _ ≤ _ := add_le_add hw1 (add_le_add hw2 (add_le_add ht3 ht5))
      · have hz3 : Wt (d * 3) = 0 := by dsimp [Wt]; rw [ite_eq_right (by omega)]
        have hz5 : Wt (d * 5) = 0 := by dsimp [Wt]; rw [ite_eq_right (by omega)]
        have hz6 : Wt (d * (2 * 3)) = 0 := by dsimp [Wt]; rw [ite_eq_right (by omega)]
        simp only [hz3, hz5, hz6, mul_zero, add_zero]
        exact add_nonneg (hWt_nonneg d hd) (hWt_nonneg (d * 2) (by omega))
    · have hz2 : Wt (d * 2) = 0 := by dsimp [Wt]; rw [ite_eq_right (by omega)]
      have hz3 : Wt (d * 3) = 0 := by dsimp [Wt]; rw [ite_eq_right (by omega)]
      have hz5 : Wt (d * 5) = 0 := by dsimp [Wt]; rw [ite_eq_right (by omega)]
      have hz6 : Wt (d * (2 * 3)) = 0 := by dsimp [Wt]; rw [ite_eq_right (by omega)]
      simp only [hz2, hz3, hz5, hz6, mul_zero, add_zero]
      exact hWt_nonneg d hd

private lemma exists_large_threshold :
    ∃ (N R : ℕ), 2 ^ 32 ≤ N ∧ (∀ a : Finset ℕ, (∀ p ∈ a, 1 ≤ p ∧ p ≤ 2000) → (∏ p ∈ a, p) ≤ R) ∧
      ∀ n : ℕ, N ≤ n → 10000 * R ≤ cutoffQ n := by
  let R : ℕ := ∏ p ∈ Finset.Icc 1 2000, p
  let K : ℕ := 10000 * R
  have hR1 : 1 ≤ R := Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Finset.mem_Icc.mp hp).1)
  have hK32 : 32 ≤ K := le_trans (by decide : 32 ≤ 10000 * 1) (Nat.mul_le_mul_left 10000 hR1)
  refine ⟨2 ^ K, R, Nat.pow_le_pow_right (by decide : 0 < 2) hK32, ?_, ?_⟩
  · intro a ha
    have hsub : a ⊆ Finset.Icc 1 2000 := fun p hp => Finset.mem_Icc.mpr (ha p hp)
    exact Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => (Finset.mem_Icc.mp hp).1
  · intro n hn
    have hlog : K ≤ Nat.log 2 (n + 2) :=
      Nat.le_log_of_pow_le (by decide : 1 < 2) (hn.trans (Nat.le_add_right n 2))
    have hK_le_sq : K ≤ K ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) K
    have hsq : K ^ 2 ≤ (Nat.log 2 (n + 2)) ^ 2 := Nat.pow_le_pow_left hlog 2
    exact hK_le_sq.trans hsq

private lemma singular_series_lower_tight {n m R : ℕ} (hn : 2 ^ 32 ≤ n)
    (hR : ∀ a : Finset ℕ, (∀ p ∈ a, 1 ≤ p ∧ p ≤ 2000) → (∏ p ∈ a, p) ≤ R)
    (hQK : 10000 * R ≤ cutoffQ n) (hm_even : Even m)
    (hm1 : n - 2 ≤ m) (hm2 : m ≤ n + 2) :
    (931 / 1000 : ℝ) * L30 m * ((midSet n).card : ℝ) -
      (1 / 300 : ℝ) * ((midSet n).card : ℝ) - 55 ≤
    ∑ q ∈ Finset.Icc 1 (cutoffQ n),
      (((↑(ArithmeticFunction.moebius q) ^ (2 : ℕ) / ↑q.totient ^ (2 : ℕ)) *
        ram q m : ℂ) * kernelW n (arcWidth n q) m).re := by
  classical
  obtain ⟨hQ1000, h10Q⟩ := cutoff_bounds hn
  have hn10 : 10 ≤ n := by omega
  let Wt : ℕ → ℝ := fun q => if q ≤ cutoffQ n then (kernelW n (arcWidth n q) m).re else 0
  have hre_eq : (∑ q ∈ Finset.Icc 1 (cutoffQ n),
      (((↑(ArithmeticFunction.moebius q) ^ (2 : ℕ) / ↑q.totient ^ (2 : ℕ)) *
        ram q m : ℂ) * kernelW n (arcWidth n q) m).re) =
      ∑ q ∈ Finset.Icc 1 (cutoffQ n),
        (((↑(ArithmeticFunction.moebius q) ^ (2 : ℕ) / ↑q.totient ^ (2 : ℕ)) *
          ram q m : ℂ) * (Wt q : ℂ)).re := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqQ : q ≤ cutoffQ n := (Finset.mem_Icc.mp hq).2
    by_cases hsq : Squarefree q
    · have hprod := Nat.prod_primeFactors_of_squarefree hsq
      have hpr : ∀ p ∈ q.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
      have hreal := sqf_term_eq_prod hpr m
      rw [hprod] at hreal
      rw [hreal]
      dsimp [Wt]
      rw [ite_eq_left hqQ]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    · have hmu : ArithmeticFunction.moebius q = 0 :=
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
      simp [hmu]
  rw [hre_eq, reindex_sqf_sum (cutoffQ n) m Wt
    (fun q hq => by dsimp [Wt]; rw [ite_eq_right (not_le.mpr hq)])]
  let P := (Finset.range (cutoffQ n + 1)).filter Nat.Prime
  let P0 : Finset ℕ := {2, 3, 5}
  let G := (P \ P0).filter (fun p => p ∣ m)
  let B := (P \ P0).filter (fun p => ¬ p ∣ m)
  have hP0_sub : P0 ⊆ P := by
    intro p hp
    fin_cases hp <;> exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide⟩
  have hP_eq : P = G ∪ (P0 ∪ B) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, G, B]
    constructor
    · intro hp
      by_cases h0 : p ∈ P0
      · exact Or.inr (Or.inl h0)
      · by_cases hd : p ∣ m
        · exact Or.inl ⟨⟨hp, h0⟩, hd⟩
        · exact Or.inr (Or.inr ⟨⟨hp, h0⟩, hd⟩)
    · rintro (⟨⟨hp, _⟩, _⟩ | h0 | ⟨⟨hp, _⟩, _⟩)
      · exact hp
      · exact hP0_sub h0
      · exact hp
  have hdisj_G : Disjoint G (P0 ∪ B) := by
    rw [Finset.disjoint_left]
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_sdiff, G] at hp
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, B]
    tauto
  have hdisj_P0B : Disjoint P0 B := by
    rw [Finset.disjoint_left]
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_sdiff, B]
    tauto
  have hB_prop : ∀ p ∈ B, p.Prime ∧ 7 ≤ p ∧ ¬ p ∣ m := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_sdiff, P, P0, B] at hp
    obtain ⟨⟨⟨_, hpr⟩, hnot⟩, hnd⟩ := hp
    refine ⟨hpr, ?_, hnd⟩
    have h2 : p ≠ 2 := fun h => hnot (by simp [h])
    have h3 : p ≠ 3 := fun h => hnot (by simp [h])
    have h5 : p ≠ 5 := fun h => hnot (by simp [h])
    have h4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hpr)
    have h6 : p ≠ 6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ hpr)
    have := hpr.two_le
    omega
  change _ ≤ ∑ t ∈ P.powerset, (∏ p ∈ t, localCoeff p m) * Wt (∏ p ∈ t, p)
  rw [hP_eq, sum_powerset_union_disjoint hdisj_G]
  have hempG : ∅ ∈ G.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [← Finset.sum_erase_add _ _ hempG]
  have hother_nonneg : (0 : ℝ) ≤ ∑ g ∈ G.powerset.erase ∅,
      ∑ u ∈ (P0 ∪ B).powerset,
        (∏ p ∈ g ∪ u, localCoeff p m) * Wt (∏ p ∈ g ∪ u, p) := by
    apply Finset.sum_nonneg
    intro g hg
    have hg_sub := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hg)
    have hfactor : (∑ u ∈ (P0 ∪ B).powerset,
          (∏ p ∈ g ∪ u, localCoeff p m) * Wt (∏ p ∈ g ∪ u, p)) =
        (∏ p ∈ g, localCoeff p m) *
          ∑ s0 ∈ P0.powerset, ∑ b ∈ B.powerset,
            (∏ p ∈ s0, localCoeff p m) * (∏ p ∈ b, localCoeff p m) *
              Wt ((∏ p ∈ g, p) * (∏ p ∈ s0, p) * (∏ p ∈ b, p)) := by
      rw [sum_powerset_union_disjoint hdisj_P0B, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s0 hs0 => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hdg_s0b : Disjoint g (s0 ∪ b) :=
        hdisj_G.mono hg_sub
          (Finset.union_subset_union (Finset.mem_powerset.mp hs0) (Finset.mem_powerset.mp hb))
      have hds0_b : Disjoint s0 b :=
        hdisj_P0B.mono (Finset.mem_powerset.mp hs0) (Finset.mem_powerset.mp hb)
      rw [Finset.prod_union hdg_s0b, Finset.prod_union hds0_b,
        Finset.prod_union hdg_s0b, Finset.prod_union hds0_b, ← mul_assoc (∏ p ∈ g, p)]
      ring
    rw [hfactor]
    have hcoeff_nn : 0 ≤ ∏ p ∈ g, localCoeff p m := by
      apply Finset.prod_nonneg
      intro p hp
      have hpG := hg_sub hp
      simp only [Finset.mem_filter, Finset.mem_sdiff, P, G] at hpG
      unfold localCoeff
      rw [ite_eq_left hpG.2]
      have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpG.1.1.2.one_lt
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    have hd_pos : 1 ≤ ∏ p ∈ g, p := by
      apply Nat.succ_le_of_lt
      apply Finset.prod_pos
      intro p hp
      have hpG := hg_sub hp
      simp only [Finset.mem_filter, Finset.mem_sdiff, P, G] at hpG
      exact hpG.1.1.2.pos
    exact mul_nonneg hcoeff_nn (inner_sum_nonneg hn hm_even hm1 hm2 rfl B hB_prop hd_pos)
  simp only [Finset.empty_union]
  -- Now split P0 ∪ B into U_small = P0 ∪ B_small and B_big
  let B_small := B.filter (fun p => p ≤ 2000)
  let B_big := B.filter (fun p => 2000 < p)
  let U_small := P0 ∪ B_small
  have hBsm_prop : ∀ p ∈ B_small, p.Prime ∧ 7 ≤ p ∧ ¬ p ∣ m ∧ p ≤ 2000 := by
    intro p hp
    obtain ⟨hpB, hpY⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, h7, hnd⟩ := hB_prop p hpB
    exact ⟨hpr, h7, hnd, hpY⟩
  have hBbig_prop : ∀ p ∈ B_big, p.Prime ∧ 2001 ≤ p ∧ ¬ p ∣ m := by
    intro p hp
    obtain ⟨hpB, hpY⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, _, hnd⟩ := hB_prop p hpB
    exact ⟨hpr, by omega, hnd⟩
  have hUsm_prop : ∀ p ∈ U_small, p.Prime ∧ p ≤ 2000 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp0 | hpsm
    · fin_cases hp0 <;> exact ⟨by decide, by omega⟩
    · exact ⟨(hBsm_prop p hpsm).1, (hBsm_prop p hpsm).2.2.2⟩
  have hP0B_eq : P0 ∪ B = U_small ∪ B_big := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, U_small, B_small, B_big]
    constructor
    · rintro (h0 | hB)
      · exact Or.inl (Or.inl h0)
      · by_cases hle : p ≤ 2000
        · exact Or.inl (Or.inr ⟨hB, hle⟩)
        · exact Or.inr ⟨hB, Nat.lt_of_not_ge hle⟩
    · rintro ((h0 | ⟨hB, _⟩) | ⟨hB, _⟩)
      · exact Or.inl h0
      · exact Or.inr hB
      · exact Or.inr hB
  have hdisj_UB : Disjoint U_small B_big := by
    rw [Finset.disjoint_left]
    intro p hpU hpbig
    have hle : p ≤ 2000 := (hUsm_prop p hpU).2
    have hgt : 2000 < p := (Finset.mem_filter.mp hpbig).2
    omega
  have hdisj_P0Bsm : Disjoint P0 B_small :=
    hdisj_P0B.mono_right (Finset.filter_subset _ B)
  have hUsm_abs_sum : (∑ a ∈ U_small.powerset, |∏ p ∈ a, localCoeff p m|) ≤ 5 := by
    have hrew : (∑ a ∈ U_small.powerset, |∏ p ∈ a, localCoeff p m|) =
        ∏ p ∈ U_small, (1 + |localCoeff p m|) := by
      simp_rw [Finset.abs_prod]
      exact (Finset.prod_one_add (f := fun p => |localCoeff p m|) U_small).symm
    rw [hrew, Finset.prod_union hdisj_P0Bsm]
    have hP0_part : (∏ p ∈ P0, (1 + |localCoeff p m|)) ≤ 15 / 4 := by
      rw [Finset.prod_one_add]
      simp_rw [← Finset.abs_prod]
      exact (P0_abs_sum_bounds hm_even).1
    have hBsm_part : (∏ p ∈ B_small, (1 + |localCoeff p m|)) ≤ 37 / 34 := by
      have hcongr : (∏ p ∈ B_small, (1 + |localCoeff p m|)) =
          ∏ p ∈ B_small, (1 + badFactor p) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hnd := (hBsm_prop p hp).2.2.1
        unfold localCoeff badFactor
        simp only [hnd, ↓reduceIte, neg_div, abs_neg]
        rw [abs_of_nonneg (by positivity)]
      rw [hcongr]
      exact prod_badFactor_ge7_le (fun p hp => ⟨(hBsm_prop p hp).1, (hBsm_prop p hp).2.1⟩)
    have hBsm_nn : 0 ≤ ∏ p ∈ B_small, (1 + |localCoeff p m|) :=
      Finset.prod_nonneg fun p _ => by linarith [abs_nonneg (localCoeff p m)]
    calc (∏ p ∈ P0, (1 + |localCoeff p m|)) * (∏ p ∈ B_small, (1 + |localCoeff p m|))
        ≤ (15 / 4 : ℝ) * (37 / 34 : ℝ) := mul_le_mul hP0_part hBsm_part hBsm_nn (by norm_num)
      _ ≤ 5 := by norm_num
  let M : ℝ := ((midSet n).card : ℝ)
  have hcard_ge : (3300 : ℝ) ≤ M := by
    have h1 := (midSet_card_bounds hn10).1
    dsimp [M]
    exact_mod_cast (by omega : 3300 ≤ (midSet n).card)
  have hMnn : 0 ≤ M := by linarith only [hcard_ge]
  have hQpos : (0 : ℝ) < (cutoffQ n : ℝ) := by exact_mod_cast (by omega : 0 < cutoffQ n)
  rw [hP0B_eq, sum_powerset_union_disjoint hdisj_UB]
  have hc_split : ∀ a ∈ U_small.powerset,
      (∑ c ∈ B_big.powerset,
        (∏ p ∈ a ∪ c, localCoeff p m) * Wt (∏ p ∈ a ∪ c, p)) =
      (∏ p ∈ a, localCoeff p m) * Wt (∏ p ∈ a, p) +
      ∑ c ∈ B_big.powerset.erase ∅,
        (∏ p ∈ a, localCoeff p m) * (∏ p ∈ c, localCoeff p m) *
          Wt ((∏ p ∈ a, p) * (∏ p ∈ c, p)) := by
    intro a ha
    have hemp : ∅ ∈ B_big.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
    rw [← Finset.sum_erase_add _ _ hemp, add_comm]
    simp only [Finset.union_empty]
    apply congrArg ((∏ p ∈ a, localCoeff p m) * Wt (∏ p ∈ a, p) + ·)
    refine Finset.sum_congr rfl fun c hc => ?_
    have hdac : Disjoint a c :=
      hdisj_UB.mono (Finset.mem_powerset.mp ha)
        (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hc))
    rw [Finset.prod_union hdac, Finset.prod_union hdac]
  rw [Finset.sum_congr rfl hc_split, Finset.sum_add_distrib]
  have hmain : (931 / 1000 : ℝ) * L30 m * M - (1 / 3000 : ℝ) * M - 55 ≤
      ∑ a ∈ U_small.powerset, (∏ p ∈ a, localCoeff p m) * Wt (∏ p ∈ a, p) := by
    have hdiff : ∀ a ∈ U_small.powerset,
        (∏ p ∈ a, localCoeff p m) * M -
          |∏ p ∈ a, localCoeff p m| * ((1 / 15000 : ℝ) * M + 11) ≤
        (∏ p ∈ a, localCoeff p m) * Wt (∏ p ∈ a, p) := by
      intro a ha
      have ha_sub := Finset.mem_powerset.mp ha
      have hq1 : 1 ≤ ∏ p ∈ a, p :=
        Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (hUsm_prop p (ha_sub hp)).1.pos)
      have hqR : ∏ p ∈ a, p ≤ R := hR a fun p hp =>
        ⟨(hUsm_prop p (ha_sub hp)).1.one_le, (hUsm_prop p (ha_sub hp)).2⟩
      have hqQ : ∏ p ∈ a, p ≤ cutoffQ n := by
        have hR_le : R ≤ 10000 * R := Nat.le_mul_of_pos_left R (by norm_num)
        exact hqR.trans (hR_le.trans hQK)
      have happ := kernelW_arc_bounds hn hm1 hm2 hq1 hqQ
      have hrat : ((∏ p ∈ a, p : ℕ) : ℝ) / (cutoffQ n : ℝ) ≤ 1 / 10000 := by
        rw [div_le_div_iff₀ hQpos (by norm_num : (0 : ℝ) < 10000)]
        have hnat : (∏ p ∈ a, p) * 10000 ≤ cutoffQ n := by
          calc (∏ p ∈ a, p) * 10000 ≤ R * 10000 := Nat.mul_le_mul_right 10000 hqR
            _ = 10000 * R := mul_comm _ _
            _ ≤ cutoffQ n := hQK
        have hreal : (((∏ p ∈ a, p) * 10000 : ℕ) : ℝ) ≤ (cutoffQ n : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_ofNat] at hreal
        linarith
      have hbd : (2 / 3 : ℝ) * (((∏ p ∈ a, p : ℕ) : ℝ) / (cutoffQ n : ℝ)) * M + 11 ≤
          (1 / 15000 : ℝ) * M + 11 := by
        have hmul := mul_le_mul_of_nonneg_right hrat hMnn
        nlinarith only [hmul]
      dsimp [Wt]
      rw [ite_eq_left hqQ]
      have hneg := neg_abs_le ((∏ p ∈ a, localCoeff p m) *
        ((kernelW n (arcWidth n (∏ p ∈ a, p)) m).re - M))
      rw [abs_mul] at hneg
      have hmul := mul_le_mul_of_nonneg_left (happ.trans hbd) (abs_nonneg (∏ p ∈ a, localCoeff p m))
      linarith only [hneg, hmul]
    have hsum := Finset.sum_le_sum hdiff
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum
    have hexact : (∑ a ∈ U_small.powerset, ∏ p ∈ a, localCoeff p m) =
        L30 m * ∏ p ∈ B_small, (1 - badFactor p) := by
      rw [← Finset.prod_one_add, Finset.prod_union hdisj_P0Bsm, P0_prod_eq_L30 hm_even]
      apply congrArg (L30 m * ·)
      refine Finset.prod_congr rfl fun p hp => ?_
      have hnd := (hBsm_prop p hp).2.2.1
      unfold localCoeff badFactor
      simp only [hnd, ↓reduceIte]
      ring
    have hB_lower : (931 / 1000 : ℝ) ≤ ∏ p ∈ B_small, (1 - badFactor p) :=
      prod_one_sub_badFactor_ge7_ge (fun p hp => ⟨(hBsm_prop p hp).1, (hBsm_prop p hp).2.1⟩)
    have hL_nn : 0 ≤ L30 m := by linarith only [L30_ge_one hm_even]
    have hmain_prod : (931 / 1000 : ℝ) * L30 m * M ≤
        (∑ a ∈ U_small.powerset, ∏ p ∈ a, localCoeff p m) * M := by
      rw [hexact]
      have h1 : (931 / 1000 : ℝ) * L30 m ≤ L30 m * ∏ p ∈ B_small, (1 - badFactor p) := by
        nlinarith only [hB_lower, hL_nn]
      exact mul_le_mul_of_nonneg_right h1 hMnn
    have herr_nn : 0 ≤ (1 / 15000 : ℝ) * M + 11 := by linarith only [hMnn]
    have herr_mul : (∑ a ∈ U_small.powerset, |∏ p ∈ a, localCoeff p m|) *
        ((1 / 15000 : ℝ) * M + 11) ≤ 5 * ((1 / 15000 : ℝ) * M + 11) :=
      mul_le_mul_of_nonneg_right hUsm_abs_sum herr_nn
    linarith only [hsum, hmain_prod, herr_mul]
  have htail : -(1 / 400 : ℝ) * M ≤
      ∑ a ∈ U_small.powerset, ∑ c ∈ B_big.powerset.erase ∅,
        (∏ p ∈ a, localCoeff p m) * (∏ p ∈ c, localCoeff p m) *
          Wt ((∏ p ∈ a, p) * (∏ p ∈ c, p)) := by
    have hWt_abs : ∀ q : ℕ, 1 ≤ q → |Wt q| ≤ (17 / 10 : ℝ) * M := by
      intro q hq1
      by_cases hqQ : q ≤ cutoffQ n
      · have h := kernelW_arc_bounds hn hm1 hm2 hq1 hqQ
        have hrat : (q : ℝ) / (cutoffQ n : ℝ) ≤ 1 := (div_le_one hQpos).mpr (by exact_mod_cast hqQ)
        rw [abs_le] at h
        dsimp [Wt]; rw [ite_eq_left hqQ]
        rw [abs_le]
        constructor <;> nlinarith only [h.1, h.2, hrat, hcard_ge]
      · dsimp [Wt]; rw [ite_eq_right hqQ, abs_zero]
        exact mul_nonneg (by norm_num) hMnn
    have h1 : ∀ a ∈ U_small.powerset, ∀ c ∈ B_big.powerset.erase ∅,
        -(|∏ p ∈ a, localCoeff p m| * (∏ p ∈ c, badFactor p) * ((17 / 10 : ℝ) * M)) ≤
          (∏ p ∈ a, localCoeff p m) * (∏ p ∈ c, localCoeff p m) *
            Wt ((∏ p ∈ a, p) * (∏ p ∈ c, p)) := by
      intro a ha c hc
      have hq1 : 1 ≤ (∏ p ∈ a, p) * (∏ p ∈ c, p) := by
        apply Nat.mul_pos
        · exact Finset.prod_pos fun p hp => (hUsm_prop p (Finset.mem_powerset.mp ha hp)).1.pos
        · exact Finset.prod_pos fun p hp =>
            (hBbig_prop p (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hc) hp)).1.pos
      have habs_c : |∏ p ∈ c, localCoeff p m| = ∏ p ∈ c, badFactor p := by
        rw [Finset.abs_prod]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hnd := (hBbig_prop p (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hc) hp)).2.2
        unfold localCoeff badFactor
        simp only [hnd, ↓reduceIte, neg_div, abs_neg]
        exact abs_of_nonneg (by positivity)
      have hle := neg_abs_le ((∏ p ∈ a, localCoeff p m) * (∏ p ∈ c, localCoeff p m) *
        Wt ((∏ p ∈ a, p) * (∏ p ∈ c, p)))
      rw [abs_mul, abs_mul, habs_c] at hle
      have hu := hWt_abs _ hq1
      have hp0 : 0 ≤ |∏ p ∈ a, localCoeff p m| * ∏ p ∈ c, badFactor p :=
        mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => badFactor_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hu hp0
      linarith only [hle, hmul]
    have hsum := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun c hc => h1 a ha c hc
    simp only [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
    have hBbig_le := sum_powerset_erase_empty_badFactor_gt2000_le
      (fun p hp => ⟨(hBbig_prop p hp).1, (hBbig_prop p hp).2.1⟩)
    have hBbig_nn : 0 ≤ ∑ c ∈ B_big.powerset.erase ∅, ∏ p ∈ c, badFactor p :=
      Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => badFactor_nonneg _
    have hprod_le : (∑ a ∈ U_small.powerset, |∏ p ∈ a, localCoeff p m|) *
        (∑ c ∈ B_big.powerset.erase ∅, ∏ p ∈ c, badFactor p) ≤ 5 * (1 / 3997 : ℝ) :=
      mul_le_mul hUsm_abs_sum hBbig_le hBbig_nn (by norm_num)
    have hmulM := mul_le_mul_of_nonneg_right hprod_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 10) hMnn)
    nlinarith only [hsum, hmulM, hMnn]
  rw [hP0B_eq] at hother_nonneg
  nlinarith only [hother_nonneg, hmain, htail, hMnn]

private lemma L30_lower_even {m : ℕ} (hm : Even m) :
    (45 / 32 : ℝ) ≤ L30 m := by
  have h2 : 2 ∣ m := even_iff_two_dvd.mp hm
  unfold L30
  simp only [h2, ↓reduceIte]
  split_ifs <;> norm_num

private lemma L30_lower_even_three {m : ℕ} (hm : Even m) (h3 : 3 ∣ m) :
    (45 / 16 : ℝ) ≤ L30 m := by
  have h2 : 2 ∣ m := even_iff_two_dvd.mp hm
  unfold L30
  simp only [h2, h3, ↓reduceIte]
  split_ifs <;> norm_num

private lemma L30_triple_sum_ge {n : ℕ} (hn : 10 ≤ n) (hn_even : Even n) :
    (45 / 8 : ℝ) ≤ ∑ j ∈ Finset.range 3, L30 (n + 2 * j - 2) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have heq0 : n + 2 * 0 - 2 = n - 2 := by omega
  have heq1 : n + 2 * 1 - 2 = n := by omega
  have heq2 : n + 2 * 2 - 2 = n + 2 := by omega
  rw [heq0, heq1, heq2]
  obtain ⟨k, hk⟩ := hn_even
  have he0 : Even (n - 2) := ⟨k - 1, by omega⟩
  have he1 : Even n := ⟨k, hk⟩
  have he2 : Even (n + 2) := ⟨k + 1, by omega⟩
  have h0 := L30_lower_even he0
  have h1 := L30_lower_even he1
  have h2 := L30_lower_even he2
  have hdm := nat_div_add_mod n 3
  have hlt := Nat.mod_lt n (by decide : 0 < 3)
  have hcases : Nat.mod n 3 = 0 ∨ Nat.mod n 3 = 1 ∨ Nat.mod n 3 = 2 := by omega
  rcases hcases with hm0 | hm1 | hm2
  · have h3 := L30_lower_even_three he1 ⟨n / 3, by omega⟩
    linarith
  · have h3 := L30_lower_even_three he2 ⟨n / 3 + 1, by omega⟩
    linarith
  · have h3 := L30_lower_even_three he0 ⟨n / 3, by omega⟩
    linarith

-- Section 7: Elementary Chebyshev upper bound on LHS

private def thetaWeight (p : ℕ) : ℝ :=
  if Nat.Prime p then Real.log (p : ℝ) else 0

private def w30 (k : ℕ) : ℝ :=
  if k.Coprime 30 then (15 / 4 : ℝ) else 0

private lemma thetaWeight_nonneg (p : ℕ) : 0 ≤ thetaWeight p := by
  unfold thetaWeight
  split_ifs with hp
  · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    exact Real.log_nonneg hp1
  · exact le_rfl

private lemma not_coprime_30_of_three_dvd {k : ℕ} (h : 3 ∣ k) : ¬ k.Coprime 30 := by
  intro hcop
  have h3 : 3 ∣ Nat.gcd k 30 := Nat.dvd_gcd h (by decide : 3 ∣ 30)
  rw [hcop.gcd_eq_one] at h3
  omega

private lemma sum_w30_triple_le (a : ℕ) :
    w30 a + w30 (a + 2) + w30 (a + 4) ≤ 15 / 2 := by
  have hdm := nat_div_add_mod a 3
  have hlt := Nat.mod_lt a (by decide : 0 < 3)
  have hle : ∀ k, w30 k ≤ 15 / 4 := fun k => by unfold w30; split_ifs <;> norm_num
  have hcases : Nat.mod a 3 = 0 ∨ Nat.mod a 3 = 1 ∨ Nat.mod a 3 = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hnd : ¬ a.Coprime 30 := not_coprime_30_of_three_dvd ⟨a / 3, by omega⟩
    have hz : w30 a = 0 := by unfold w30; simp [hnd]
    linarith [hle (a + 2), hle (a + 4)]
  · have hnd : ¬ (a + 2).Coprime 30 := not_coprime_30_of_three_dvd ⟨a / 3 + 1, by omega⟩
    have hz : w30 (a + 2) = 0 := by unfold w30; simp [hnd]
    linarith [hle a, hle (a + 4)]
  · have hnd : ¬ (a + 4).Coprime 30 := not_coprime_30_of_three_dvd ⟨a / 3 + 2, by omega⟩
    have hz : w30 (a + 4) = 0 := by unfold w30; simp [hnd]
    linarith [hle a, hle (a + 2)]

private lemma sum_Ioc_primes_log_le (m : ℕ) :
    (∑ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, Real.log (p : ℝ)) ≤
      (2 * m : ℝ) * Real.log 2 := by
  let S := (Finset.Ioc m (2 * m)).filter Nat.Prime
  have hS_dvd : ∀ p ∈ S, p ∣ (2 * m).choose m := by
    intro p hp
    obtain ⟨hmem, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hmem
    have hfac := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    rw [show 2 * m - m = m by omega] at hfac
    have hdvd_top : p ∣ (2 * m).factorial := Nat.dvd_factorial hpr.pos hle
    have hndvd_bot : ¬ p ∣ m.factorial := by
      rw [hpr.dvd_factorial]
      omega
    rw [← hfac] at hdvd_top
    rcases hpr.dvd_mul.mp hdvd_top with h1 | h2
    · rcases hpr.dvd_mul.mp h1 with hc | hm
      · exact hc
      · exact (hndvd_bot hm).elim
    · exact (hndvd_bot h2).elim
  have hprod_dvd_gen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ (2 * m).choose m) →
      (∏ p ∈ s, p) ∣ (2 * m).choose m := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert p s hps ih =>
      intro h
      rw [Finset.prod_insert hps]
      have hp := (h p (Finset.mem_insert_self p s)).1
      have hpdvd := (h p (Finset.mem_insert_self p s)).2
      have hsdvd := ih fun q hq => h q (Finset.mem_insert_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ s, q) :=
        Nat.coprime_prod_right_iff.mpr fun q hq =>
          (Nat.coprime_primes hp (h q (Finset.mem_insert_of_mem hq)).1).mpr
            (fun heq => hps (heq ▸ hq))
      exact hcop.mul_dvd_of_dvd_of_dvd hpdvd hsdvd
  have hprod_dvd : (∏ p ∈ S, p) ∣ (2 * m).choose m :=
    hprod_dvd_gen S fun p hp => ⟨(Finset.mem_filter.mp hp).2, hS_dvd p hp⟩
  have hprod_le_choose : (∏ p ∈ S, p) ≤ (2 * m).choose m :=
    Nat.le_of_dvd (Nat.choose_pos (by omega : m ≤ 2 * m)) hprod_dvd
  have hchoose_le_pow : (2 * m).choose m ≤ 2 ^ (2 * m) := by
    have hsum := Nat.sum_range_choose (2 * m)
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hprod_le_pow : (∏ p ∈ S, p) ≤ 2 ^ (2 * m) := hprod_le_choose.trans hchoose_le_pow
  have hprod_pos_nat : 0 < ∏ p ∈ S, p :=
    Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by exact_mod_cast hprod_pos_nat
  have hlog_eq : (∑ p ∈ S, Real.log (p : ℝ)) = Real.log ((∏ p ∈ S, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
  have hle_r : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
    exact_mod_cast hprod_le_pow
  rw [hlog_eq]
  calc Real.log ((∏ p ∈ S, p : ℕ) : ℝ)
      ≤ Real.log ((2 : ℝ) ^ (2 * m)) := Real.log_le_log hprod_pos hle_r
    _ = ((2 * m : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (2 * m)
    _ = (2 * m : ℝ) * Real.log 2 := by push_cast; ring

private lemma sum_insert_le_add {α : Type*} [DecidableEq α] (a : α) (s : Finset α)
    {f : α → ℝ} (ha : 0 ≤ f a) :
    (∑ x ∈ insert a s, f x) ≤ f a + ∑ x ∈ s, f x := by
  by_cases h : a ∈ s
  · rw [Finset.insert_eq_of_mem h]; linarith
  · rw [Finset.sum_insert h]

private lemma lhs_cheb_upper {n : ℕ} (hn : 10 ≤ n) :
    (∑ p ∈ midSet n, ∑ j ∈ Finset.range 3, thetaWeight p * w30 (n + 2 * j - 2 - p)) ≤
      (5 * Real.log 2) * (n : ℝ) + 15 * Real.log ((n : ℝ) + 1) := by
  have hinner : ∀ p ∈ midSet n,
      (∑ j ∈ Finset.range 3, thetaWeight p * w30 (n + 2 * j - 2 - p)) ≤
        (15 / 2 : ℝ) * thetaWeight p := by
    intro p hp
    rw [← Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hp_le : p ≤ n - 2 := by
      rw [midSet_eq_Icc, Finset.mem_Icc] at hp
      omega
    have heq0 : n + 2 * 0 - 2 - p = n - 2 - p := by omega
    have heq1 : n + 2 * 1 - 2 - p = (n - 2 - p) + 2 := by omega
    have heq2 : n + 2 * 2 - 2 - p = (n - 2 - p) + 4 := by omega
    rw [heq0, heq1, heq2]
    have htri := sum_w30_triple_le (n - 2 - p)
    have hnn := thetaWeight_nonneg p
    nlinarith
  have h1 : (∑ p ∈ midSet n, ∑ j ∈ Finset.range 3, thetaWeight p * w30 (n + 2 * j - 2 - p)) ≤
      (15 / 2 : ℝ) * ∑ p ∈ midSet n, thetaWeight p := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hinner
  let m := n / 3
  have hsub : midSet n ⊆ insert m (insert (2 * m + 1) (Finset.Ioc m (2 * m))) := by
    intro p hp
    rw [midSet_eq_Icc, Finset.mem_Icc] at hp
    simp only [Finset.mem_insert, Finset.mem_Ioc]
    by_cases hm1 : p = m
    · exact Or.inl hm1
    · by_cases hm2 : p = 2 * m + 1
      · exact Or.inr (Or.inl hm2)
      · exact Or.inr (Or.inr ⟨by dsimp [m] at *; omega, by dsimp [m] at *; omega⟩)
  have htheta_sum : (∑ p ∈ midSet n, thetaWeight p) ≤
      (∑ p ∈ Finset.Ioc m (2 * m), thetaWeight p) + thetaWeight m + thetaWeight (2 * m + 1) := by
    have hle1 : (∑ p ∈ midSet n, thetaWeight p) ≤
        ∑ p ∈ insert m (insert (2 * m + 1) (Finset.Ioc m (2 * m))), thetaWeight p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => thetaWeight_nonneg p)
    have hle2 : (∑ p ∈ insert m (insert (2 * m + 1) (Finset.Ioc m (2 * m))), thetaWeight p) ≤
        thetaWeight m + ∑ p ∈ insert (2 * m + 1) (Finset.Ioc m (2 * m)), thetaWeight p :=
      sum_insert_le_add _ _ (thetaWeight_nonneg m)
    have hle3 : (∑ p ∈ insert (2 * m + 1) (Finset.Ioc m (2 * m)), thetaWeight p) ≤
        thetaWeight (2 * m + 1) + ∑ p ∈ Finset.Ioc m (2 * m), thetaWeight p :=
      sum_insert_le_add _ _ (thetaWeight_nonneg (2 * m + 1))
    linarith
  have hIoc_eq : (∑ p ∈ Finset.Ioc m (2 * m), thetaWeight p) =
      ∑ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, Real.log (p : ℝ) := by
    unfold thetaWeight
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have htheta_le_log : ∀ k : ℕ, k ≤ n + 1 → thetaWeight k ≤ Real.log ((n : ℝ) + 1) := by
    intro k hk
    unfold thetaWeight
    split_ifs with hpr
    · apply Real.log_le_log (by exact_mod_cast hpr.pos)
      exact_mod_cast hk
    · apply Real.log_nonneg
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ n + 1)
      exact this
  have htm : thetaWeight m ≤ Real.log ((n : ℝ) + 1) := htheta_le_log m (by dsimp [m]; omega)
  have ht2m : thetaWeight (2 * m + 1) ≤ Real.log ((n : ℝ) + 1) :=
    htheta_le_log (2 * m + 1) (by dsimp [m]; omega)
  have hcheb := sum_Ioc_primes_log_le m
  have h3m : (3 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by dsimp [m]; omega : 3 * m ≤ n)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [hIoc_eq] at htheta_sum
  nlinarith

-- Section 8: Final assembly

private lemma log_add_one_linear_bound (n : ℕ) :
    Real.log ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) / 10000 + 10000 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < ((n : ℝ) + 1) / 10000 := by positivity
  have hsplit : Real.log ((n : ℝ) + 1) =
      Real.log (((n : ℝ) + 1) / 10000) + Real.log 10000 := by
    rw [← Real.log_mul hpos2.ne' (by norm_num : (10000 : ℝ) ≠ 0)]
    congr 1
    ring
  have h1 : Real.log (((n : ℝ) + 1) / 10000) ≤ ((n : ℝ) + 1) / 10000 - 1 :=
    Real.log_le_sub_one_of_pos hpos2
  have h2 : Real.log 10000 ≤ 10000 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  linarith

private lemma main_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      (∑ p ∈ midSet n, ∑ j ∈ Finset.range 3,
        thetaWeight p * w30 (n + 2 * j - 2 - p)) ≤
      (2 : ℝ) * (∫ t in (0 : ℝ)..(1 : ℝ), majorIntegrand n t).re + ε * (n : ℝ) := by
  obtain ⟨N, R, hN32, hR, hNQ⟩ := exists_large_threshold
  refine ⟨N, ?_⟩
  intro n hn hn_even
  have hn32 : 2 ^ 32 ≤ n := hN32.trans hn
  have hQK : 10000 * R ≤ cutoffQ n := hNQ n hn
  have hn10 : 10 ≤ n := by omega
  let M : ℝ := ((midSet n).card : ℝ)
  have hM_large : (10 ^ 9 : ℝ) ≤ M := by
    have h1 := (midSet_card_bounds hn10).1
    dsimp [M]
    exact_mod_cast (by omega : 10 ^ 9 ≤ (midSet n).card)
  have hnr : (n : ℝ) ≤ 3 * M + 1 := by
    have h1 := (midSet_card_bounds hn10).1
    dsimp [M]
    exact_mod_cast (by omega : n ≤ 3 * (midSet n).card + 1)
  have hM_nn : 0 ≤ M := by linarith only [hM_large]
  -- RHS lower bound
  have hrhs_single : ∀ j ∈ Finset.range 3,
      (931 / 1000 : ℝ) * L30 (n + 2 * j - 2) * M - (1 / 300 : ℝ) * M - 55 ≤
      (∑ q ∈ Finset.Icc 1 (cutoffQ n),
        ((↑(ArithmeticFunction.moebius q) ^ (2 : ℕ) / ↑q.totient ^ (2 : ℕ)) *
          ram q (n + 2 * j - 2) * kernelW n (arcWidth n q) (n + 2 * j - 2))).re := by
    intro j hj
    have hj3 : j < 3 := Finset.mem_range.mp hj
    have hm1 : n - 2 ≤ n + 2 * j - 2 := by omega
    have hm2 : n + 2 * j - 2 ≤ n + 2 := by omega
    have hm_even : Even (n + 2 * j - 2) := by
      obtain ⟨k, hk⟩ := hn_even
      refine ⟨k + j - 1, ?_⟩
      omega
    rw [Complex.re_sum]
    exact singular_series_lower_tight hn32 hR hQK hm_even hm1 hm2
  have hrhs_sum := Finset.sum_le_sum hrhs_single
  rw [arc_integral_eval hn32, Complex.re_sum]
  have hsum_simp : (∑ j ∈ Finset.range 3,
      ((931 / 1000 : ℝ) * L30 (n + 2 * j - 2) * M - (1 / 300 : ℝ) * M - 55)) =
      (931 / 1000 : ℝ) * (∑ j ∈ Finset.range 3, L30 (n + 2 * j - 2)) * M -
        (1 / 100 : ℝ) * M - 165 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [hsum_simp] at hrhs_sum
  have hL30_tri := L30_triple_sum_ge hn10 hn_even
  have hrhs_final : (931 / 1000 : ℝ) * (45 / 8) * M - (1 / 100 : ℝ) * M - 165 ≤
      ∑ j ∈ Finset.range 3, (∑ q ∈ Finset.Icc 1 (cutoffQ n),
        ((↑(ArithmeticFunction.moebius q) ^ (2 : ℕ) / ↑q.totient ^ (2 : ℕ)) *
          ram q (n + 2 * j - 2) * kernelW n (arcWidth n q) (n + 2 * j - 2))).re := by
    nlinarith only [hrhs_sum, hL30_tri, hM_nn]
  -- LHS upper bound
  have hlhs := lhs_cheb_upper hn10
  have hlog2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlogn := log_add_one_linear_bound n
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have heps_nn : 0 ≤ ε * (n : ℝ) := mul_nonneg hε.le hn_nn
  have hlhs_num : (5 * Real.log 2) * (n : ℝ) + 15 * Real.log ((n : ℝ) + 1) ≤
      (10.402 : ℝ) * M + 150005 := by
    have h5 : (5 * Real.log 2) * (n : ℝ) ≤ (3.4658 : ℝ) * (n : ℝ) := by
      have : 5 * Real.log 2 ≤ 3.4658 := by linarith only [hlog2]
      exact mul_le_mul_of_nonneg_right this hn_nn
    nlinarith only [h5, hlogn, hnr]
  -- Compare: 2 * ((931/1000)*(45/8) - 1/100) = 10.45375 > 10.402
  nlinarith only [hlhs, hlhs_num, hrhs_final, hM_large, heps_nn]

end

end Taskebce8481Work

theorem Conjectures.Cuts.Taskebce8481a6aa09f9c6a3c44d :
  ∀ (x1 : ℝ),
    (0 : ℝ) < x1 →
      ∃ (x3 : ℕ),
        ∀ (x4 : ℕ),
          x3 ≤ x4 →
            Even x4 →
              have x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ);
              have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x8) * Complex.I);
              have x9 : Finset ℕ := {x9 ∈ Finset.range (x4 + (1 : ℕ)) | (3 : ℕ) * x9 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x9};
              have x10 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);
              have x11 : ℝ → ℂ := fun (x11 : ℝ) => ∑ x12 ∈ Finset.Icc (1 : ℕ) x10, ∑ x13 ∈ Finset.range (x12 + (1 : ℕ)) with x13.Coprime x12, if |x11 - ↑x13 / ↑x12| ≤ ↑x10 / (↑x12 * ↑x4) then ((↑(ArithmeticFunction.moebius x12) ^ (2 : ℕ) / ↑x12.totient ^ (2 : ℕ) * ∑ x14 ∈ x9, x8 (↑x14 * (x11 - ↑x13 / ↑x12))) * ∑ x14 ∈ Finset.range (x4 + (3 : ℕ)), x8 (↑x14 * (x11 - ↑x13 / ↑x12))) * ∑ x14 ∈ Finset.range (3 : ℕ), x8 (-(↑(x4 + (2 : ℕ) * x14 - (2 : ℕ)) * x11)) else (0 : ℂ);
              (∑ x12 ∈ x9, ∑ x13 ∈ Finset.range (3 : ℕ), x7 x12 * if (x4 + (2 : ℕ) * x13 - (2 : ℕ) - x12).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ (2 : ℝ) * (∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), x11 x12).re + x1 * ↑x4 := by
  intro x1 hx1
  obtain ⟨N, hN⟩ := Taskebce8481Work.main_bound hx1
  refine ⟨N, fun x4 hx4 heven => ?_⟩
  exact hN x4 hx4 heven
