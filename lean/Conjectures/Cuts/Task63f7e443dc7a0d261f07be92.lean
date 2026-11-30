import Mathlib

namespace Task63f7e443Work

open Finset MeasureTheory

-- Section 0: Computable mod-30 Nat check (before noncomputable section)

private def w30N (k : ℕ) : ℕ :=
  if Nat.gcd k 30 = 1 then 15 else 0

private def L30N (m : ℕ) : ℕ :=
  (if Nat.mod m 2 = 0 then 2 else 0) *
    (if Nat.mod m 3 = 0 then 6 else 3) *
    (if Nat.mod m 5 = 0 then 20 else 15)

private lemma mod30_block_sum_nat :
    ∀ r0 ∈ Finset.range 30,
      (∑ s ∈ Finset.range 30, 4 * (w30N s * w30N (Nat.mod (r0 + 30 - s) 30))) = 30 * L30N r0 := by
  decide

private lemma nat_div_add_mod (a b : ℕ) : b * (a / b) + Nat.mod a b = a :=
  Nat.div_add_mod a b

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

-- Section 6: Bad-factor product bound, powerset splitting, and singular series lower bound

private def badFactor (p : ℕ) : ℝ :=
  1 / ((p : ℝ) - 1) ^ 2

private lemma badFactor_nonneg (p : ℕ) : 0 ≤ badFactor p := by
  unfold badFactor; positivity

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

private lemma sum_powerset_erase_empty_badFactor_le {B : Finset ℕ}
    (hB : ∀ p ∈ B, p.Prime ∧ 7 ≤ p) :
    (∑ b ∈ B.powerset.erase ∅, ∏ p ∈ b, badFactor p) ≤ 3 / 34 := by
  have hprod := Finset.prod_one_add (f := badFactor) B
  have hemp : ∅ ∈ B.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [← Finset.sum_erase_add _ _ hemp] at hprod
  simp only [Finset.prod_empty] at hprod
  have hle := prod_badFactor_ge7_le hB
  linarith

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

private lemma singular_series_lower {n m : ℕ} (hn : 2 ^ 32 ≤ n) (hm_even : Even m)
    (hm1 : n - 2 ≤ m) (hm2 : m ≤ n + 2) :
    (43 / 60 : ℝ) * L30 m * ((midSet n).card : ℝ) -
      (75 / (cutoffQ n : ℝ)) * ((midSet n).card : ℝ) - 42 ≤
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
  have hfactor : ∀ g ∈ G.powerset,
      (∑ u ∈ (P0 ∪ B).powerset,
        (∏ p ∈ g ∪ u, localCoeff p m) * Wt (∏ p ∈ g ∪ u, p)) =
      (∏ p ∈ g, localCoeff p m) *
        ∑ s0 ∈ P0.powerset, ∑ b ∈ B.powerset,
          (∏ p ∈ s0, localCoeff p m) * (∏ p ∈ b, localCoeff p m) *
            Wt ((∏ p ∈ g, p) * (∏ p ∈ s0, p) * (∏ p ∈ b, p)) := by
    intro g hg
    rw [sum_powerset_union_disjoint hdisj_P0B, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s0 hs0 => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hdg_s0b : Disjoint g (s0 ∪ b) :=
      hdisj_G.mono (Finset.mem_powerset.mp hg)
        (Finset.union_subset_union (Finset.mem_powerset.mp hs0) (Finset.mem_powerset.mp hb))
    have hds0_b : Disjoint s0 b :=
      hdisj_P0B.mono (Finset.mem_powerset.mp hs0) (Finset.mem_powerset.mp hb)
    rw [Finset.prod_union hdg_s0b, Finset.prod_union hds0_b,
      Finset.prod_union hdg_s0b, Finset.prod_union hds0_b]
    ring
  rw [Finset.sum_congr rfl hfactor]
  have hempG : ∅ ∈ G.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [← Finset.sum_erase_add _ _ hempG]
  have hother_nonneg : (0 : ℝ) ≤ ∑ g ∈ G.powerset.erase ∅,
      (∏ p ∈ g, localCoeff p m) *
        ∑ s0 ∈ P0.powerset, ∑ b ∈ B.powerset,
          (∏ p ∈ s0, localCoeff p m) * (∏ p ∈ b, localCoeff p m) *
            Wt ((∏ p ∈ g, p) * (∏ p ∈ s0, p) * (∏ p ∈ b, p)) := by
    apply Finset.sum_nonneg
    intro g hg
    have hg_sub := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hg)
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
  simp only [Finset.prod_empty, one_mul]
  let M : ℝ := ((midSet n).card : ℝ)
  have hcard_ge : (3300 : ℝ) ≤ M := by
    have h1 := (midSet_card_bounds hn10).1
    dsimp [M]
    exact_mod_cast (by omega : 3300 ≤ (midSet n).card)
  have hMnn : 0 ≤ M := by linarith only [hcard_ge]
  have hQpos : (0 : ℝ) < (cutoffQ n : ℝ) := by exact_mod_cast (by omega : 0 < cutoffQ n)
  have hb_split : ∀ s0 ∈ P0.powerset,
      (∑ b ∈ B.powerset,
        (∏ p ∈ s0, localCoeff p m) * (∏ p ∈ b, localCoeff p m) *
          Wt ((∏ p ∈ s0, p) * (∏ p ∈ b, p))) =
      (∏ p ∈ s0, localCoeff p m) * Wt (∏ p ∈ s0, p) +
      ∑ b ∈ B.powerset.erase ∅,
        (∏ p ∈ s0, localCoeff p m) * (∏ p ∈ b, localCoeff p m) *
          Wt ((∏ p ∈ s0, p) * (∏ p ∈ b, p)) := by
    intro s0 _
    have hemp : ∅ ∈ B.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
    rw [← Finset.sum_erase_add _ _ hemp]
    simp [add_comm]
  rw [Finset.sum_congr rfl hb_split, Finset.sum_add_distrib]
  have hP0_main : L30 m * M - (75 / (cutoffQ n : ℝ)) * M - 42 ≤
      ∑ s0 ∈ P0.powerset, (∏ p ∈ s0, localCoeff p m) * Wt (∏ p ∈ s0, p) := by
    have hdiff : ∀ s0 ∈ P0.powerset,
        (∏ p ∈ s0, localCoeff p m) * M -
          |∏ p ∈ s0, localCoeff p m| * ((20 / (cutoffQ n : ℝ)) * M + 11) ≤
        (∏ p ∈ s0, localCoeff p m) * Wt (∏ p ∈ s0, p) := by
      intro s0 hs0
      have hq1 : 1 ≤ ∏ p ∈ s0, p := Nat.succ_le_of_lt (Finset.prod_pos fun p hp => by
        have hmem := Finset.mem_powerset.mp hs0 hp
        fin_cases hmem <;> norm_num)
      have hq30 : ∏ p ∈ s0, p ≤ 30 := by
        have hsub := Finset.mem_powerset.mp hs0
        calc ∏ p ∈ s0, p ≤ ∏ p ∈ P0, p :=
              Finset.prod_le_prod_of_subset_of_one_le hsub (fun p hp _ => by fin_cases hp <;> norm_num)
          _ = 30 := by decide
      have hqQ : ∏ p ∈ s0, p ≤ cutoffQ n := by omega
      have happ := kernelW_arc_bounds hn hm1 hm2 hq1 hqQ
      have h30 : (2 / 3 : ℝ) * (((∏ p ∈ s0, p : ℕ) : ℝ) / (cutoffQ n : ℝ)) * M + 11 ≤
          (20 / (cutoffQ n : ℝ)) * M + 11 := by
        have h30r : ((∏ p ∈ s0, p : ℕ) : ℝ) ≤ 30 := by exact_mod_cast hq30
        have hdiv : ((∏ p ∈ s0, p : ℕ) : ℝ) / (cutoffQ n : ℝ) ≤ 30 / (cutoffQ n : ℝ) :=
          div_le_div_of_nonneg_right h30r hQpos.le
        have hmul := mul_le_mul_of_nonneg_right hdiv hMnn
        have h20 : (2 / 3 : ℝ) * (30 / (cutoffQ n : ℝ)) * M = (20 / (cutoffQ n : ℝ)) * M := by ring
        nlinarith only [hmul, h20]
      dsimp [Wt]
      rw [ite_eq_left hqQ]
      have hneg := neg_abs_le ((∏ p ∈ s0, localCoeff p m) *
        ((kernelW n (arcWidth n (∏ p ∈ s0, p)) m).re - M))
      rw [abs_mul] at hneg
      have hbound : -(|∏ p ∈ s0, localCoeff p m| * ((20 / (cutoffQ n : ℝ)) * M + 11)) ≤
          (∏ p ∈ s0, localCoeff p m) * ((kernelW n (arcWidth n (∏ p ∈ s0, p)) m).re - M) := by
        have hmul := mul_le_mul_of_nonneg_left (happ.trans h30) (abs_nonneg (∏ p ∈ s0, localCoeff p m))
        linarith only [hneg, hmul]
      linarith only [hbound]
    have hsum := Finset.sum_le_sum hdiff
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, P0_sum_eq_L30 hm_even] at hsum
    have h15 := (P0_abs_sum_bounds hm_even).1
    have herr_nn : 0 ≤ (20 / (cutoffQ n : ℝ)) * M + 11 :=
      (add_nonneg (mul_nonneg (div_nonneg (by norm_num) hQpos.le) hMnn) (by norm_num))
    have hmul : (∑ s0 ∈ P0.powerset, |∏ p ∈ s0, localCoeff p m|) *
        ((20 / (cutoffQ n : ℝ)) * M + 11) ≤ (15 / 4 : ℝ) * ((20 / (cutoffQ n : ℝ)) * M + 11) :=
      mul_le_mul_of_nonneg_right h15 herr_nn
    have h75 : (15 / 4 : ℝ) * ((20 / (cutoffQ n : ℝ)) * M + 11) ≤
        (75 / (cutoffQ n : ℝ)) * M + 42 := by
      have heq2 : (15 / 4 : ℝ) * ((20 / (cutoffQ n : ℝ)) * M + 11) =
          (75 / (cutoffQ n : ℝ)) * M + 165 / 4 := by ring
      linarith only [heq2]
    linarith only [hsum, hmul, h75]
  have hB_tail : -(17 / 60 : ℝ) * L30 m * M ≤
      ∑ s0 ∈ P0.powerset, ∑ b ∈ B.powerset.erase ∅,
        (∏ p ∈ s0, localCoeff p m) * (∏ p ∈ b, localCoeff p m) *
          Wt ((∏ p ∈ s0, p) * (∏ p ∈ b, p)) := by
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
    have h1 : ∀ s0 ∈ P0.powerset, ∀ b ∈ B.powerset.erase ∅,
        -(|∏ p ∈ s0, localCoeff p m| * (∏ p ∈ b, badFactor p) * ((17 / 10 : ℝ) * M)) ≤
          (∏ p ∈ s0, localCoeff p m) * (∏ p ∈ b, localCoeff p m) *
            Wt ((∏ p ∈ s0, p) * (∏ p ∈ b, p)) := by
      intro s0 hs0 b hb
      have hq1 : 1 ≤ (∏ p ∈ s0, p) * (∏ p ∈ b, p) := by
        apply Nat.mul_pos
        · exact Finset.prod_pos fun p hp => by have hmem := Finset.mem_powerset.mp hs0 hp; fin_cases hmem <;> norm_num
        · exact Finset.prod_pos fun p hp => (hB_prop p (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hb) hp)).1.pos
      have habs_b : |∏ p ∈ b, localCoeff p m| = ∏ p ∈ b, badFactor p := by
        rw [Finset.abs_prod]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hnd := (hB_prop p (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hb) hp)).2.2
        unfold localCoeff badFactor
        simp only [hnd, ↓reduceIte, neg_div, abs_neg]
        exact abs_of_nonneg (by positivity)
      have hle := neg_abs_le ((∏ p ∈ s0, localCoeff p m) * (∏ p ∈ b, localCoeff p m) *
        Wt ((∏ p ∈ s0, p) * (∏ p ∈ b, p)))
      rw [abs_mul, abs_mul, habs_b] at hle
      have hu := hWt_abs _ hq1
      have hp0 : 0 ≤ |∏ p ∈ s0, localCoeff p m| * ∏ p ∈ b, badFactor p :=
        mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => badFactor_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hu hp0
      linarith only [hle, hmul]
    have hsum := Finset.sum_le_sum fun s0 hs0 => Finset.sum_le_sum fun b hb => h1 s0 hs0 b hb
    simp only [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
    have hP0_le := (P0_abs_sum_bounds hm_even).2
    have hB_le := sum_powerset_erase_empty_badFactor_le
      (fun p hp => ⟨(hB_prop p hp).1, (hB_prop p hp).2.1⟩)
    have hB_nn : 0 ≤ ∑ b ∈ B.powerset.erase ∅, ∏ p ∈ b, badFactor p :=
      Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => badFactor_nonneg _
    have hL_nn : 0 ≤ L30 m := by linarith only [L30_ge_one hm_even]
    have hprod_le : (∑ s0 ∈ P0.powerset, |∏ p ∈ s0, localCoeff p m|) *
        (∑ b ∈ B.powerset.erase ∅, ∏ p ∈ b, badFactor p) ≤ ((17 / 9 : ℝ) * L30 m) * (3 / 34 : ℝ) :=
      mul_le_mul hP0_le hB_le hB_nn (mul_nonneg (by norm_num) hL_nn)
    have hmulM := mul_le_mul_of_nonneg_right hprod_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 10) hMnn)
    have hconst : ((17 / 9 : ℝ) * L30 m) * (3 / 34 : ℝ) * ((17 / 10 : ℝ) * M) =
        (17 / 60 : ℝ) * L30 m * M := by ring
    linarith only [hsum, hmulM, hconst]
  linarith only [hother_nonneg, hP0_main, hB_tail]

-- Section 7: Mod-30 upper bound on LHS

private def w30 (k : ℕ) : ℝ :=
  if k.Coprime 30 then (15 / 4 : ℝ) else 0

private lemma w30_eq_nat (k : ℕ) : w30 k = ((w30N k : ℕ) : ℝ) / 4 := by
  unfold w30 w30N Nat.Coprime
  split_ifs <;> norm_num

private lemma L30_eq_nat (m : ℕ) : L30 m = ((L30N m : ℕ) : ℝ) / 64 := by
  unfold L30 L30N
  have h2 : (2 ∣ m) ↔ Nat.mod m 2 = 0 := Nat.dvd_iff_mod_eq_zero
  have h3 : (3 ∣ m) ↔ Nat.mod m 3 = 0 := Nat.dvd_iff_mod_eq_zero
  have h5 : (5 ∣ m) ↔ Nat.mod m 5 = 0 := Nat.dvd_iff_mod_eq_zero
  simp only [h2, h3, h5]
  split_ifs <;> norm_num

private lemma w30_mod (k : ℕ) : w30 k = w30 (Nat.mod k 30) := by
  unfold w30
  have hg : Nat.gcd 30 k = Nat.gcd (Nat.mod k 30) 30 := Nat.gcd_rec 30 k
  have hiff : k.Coprime 30 ↔ (Nat.mod k 30).Coprime 30 := by
    rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm k 30, hg]
  simp [hiff]

private lemma L30_mod (m : ℕ) : L30 m = L30 (Nat.mod m 30) := by
  unfold L30
  have hdm := nat_div_add_mod m 30
  have h2 : (2 ∣ m) ↔ (2 ∣ Nat.mod m 30) := by
    constructor <;> rintro ⟨k, hk⟩
    · exact ⟨k - 15 * (m / 30), by omega⟩
    · exact ⟨15 * (m / 30) + k, by omega⟩
  have h3 : (3 ∣ m) ↔ (3 ∣ Nat.mod m 30) := by
    constructor <;> rintro ⟨k, hk⟩
    · exact ⟨k - 10 * (m / 30), by omega⟩
    · exact ⟨10 * (m / 30) + k, by omega⟩
  have h5 : (5 ∣ m) ↔ (5 ∣ Nat.mod m 30) := by
    constructor <;> rintro ⟨k, hk⟩
    · exact ⟨k - 6 * (m / 30), by omega⟩
    · exact ⟨6 * (m / 30) + k, by omega⟩
  simp [h2, h3, h5]

private lemma mod30_block_sum (a m : ℕ) (hbound : ∀ t < 30, a + t ≤ m) :
    (∑ t ∈ Finset.range 30, w30 (a + t) * w30 (m - (a + t))) = 30 * L30 m := by
  have hrew : ∀ t ∈ Finset.range 30,
      w30 (a + t) * w30 (m - (a + t)) =
      w30 (Nat.mod (a + t) 30) * w30 (Nat.mod (Nat.mod m 30 + 30 - Nat.mod (a + t) 30) 30) := by
    intro t ht
    have ht30 : t < 30 := Finset.mem_range.mp ht
    have hle : a + t ≤ m := hbound t ht30
    rw [w30_mod (a + t), w30_mod (m - (a + t))]
    congr 2
    have h1 := nat_div_add_mod m 30
    have h1lt := Nat.mod_lt m (by decide : 0 < 30)
    have h2 := nat_div_add_mod (a + t) 30
    have h2lt := Nat.mod_lt (a + t) (by decide : 0 < 30)
    have h3 := nat_div_add_mod (m - (a + t)) 30
    have h3lt := Nat.mod_lt (m - (a + t)) (by decide : 0 < 30)
    have h4 := nat_div_add_mod (Nat.mod m 30 + 30 - Nat.mod (a + t) 30) 30
    have h4lt := Nat.mod_lt (Nat.mod m 30 + 30 - Nat.mod (a + t) 30) (by decide : 0 < 30)
    omega
  rw [Finset.sum_congr rfl hrew]
  let f : ℕ → ℕ := fun t => Nat.mod (a + t) 30
  let g : ℕ → ℕ := fun s => Nat.mod (s + 30 - Nat.mod a 30) 30
  have hbij : (∑ t ∈ Finset.range 30,
      w30 (f t) * w30 (Nat.mod (Nat.mod m 30 + 30 - f t) 30)) =
      ∑ s ∈ Finset.range 30,
        w30 s * w30 (Nat.mod (Nat.mod m 30 + 30 - s) 30) := by
    refine Finset.sum_nbij' f g ?_ ?_ ?_ ?_ ?_
    · intro t _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
    · intro s _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
    · intro t ht
      have ht30 := Finset.mem_range.mp ht
      dsimp [f, g]
      have h1 := nat_div_add_mod a 30
      have h1lt := Nat.mod_lt a (by decide : 0 < 30)
      have h2 := nat_div_add_mod (a + t) 30
      have h2lt := Nat.mod_lt (a + t) (by decide : 0 < 30)
      have h3 := nat_div_add_mod (Nat.mod (a + t) 30 + 30 - Nat.mod a 30) 30
      have h3lt := Nat.mod_lt (Nat.mod (a + t) 30 + 30 - Nat.mod a 30) (by decide : 0 < 30)
      omega
    · intro s hs
      have hs30 := Finset.mem_range.mp hs
      dsimp [f, g]
      have h1 := nat_div_add_mod a 30
      have h1lt := Nat.mod_lt a (by decide : 0 < 30)
      have h2 := nat_div_add_mod (s + 30 - Nat.mod a 30) 30
      have h2lt := Nat.mod_lt (s + 30 - Nat.mod a 30) (by decide : 0 < 30)
      have h3 := nat_div_add_mod (a + Nat.mod (s + 30 - Nat.mod a 30) 30) 30
      have h3lt := Nat.mod_lt (a + Nat.mod (s + 30 - Nat.mod a 30) 30) (by decide : 0 < 30)
      omega
    · intro t _; rfl
  rw [hbij, L30_mod m]
  have hnat := mod30_block_sum_nat (Nat.mod m 30) (Finset.mem_range.mpr (Nat.mod_lt m (by decide)))
  have hcast : ((∑ s ∈ Finset.range 30, 4 * (w30N s * w30N (Nat.mod (Nat.mod m 30 + 30 - s) 30)) : ℕ) : ℝ) =
      ((30 * L30N (Nat.mod m 30) : ℕ) : ℝ) := by exact_mod_cast hnat
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] at hcast
  simp_rw [w30_eq_nat]
  rw [L30_eq_nat]
  have hdiv64 : (∑ s ∈ Finset.range 30, ((w30N s : ℝ) / 4) *
      ((w30N (Nat.mod (Nat.mod m 30 + 30 - s) 30) : ℝ) / 4)) =
      (∑ s ∈ Finset.range 30, 4 * ((w30N s : ℝ) * (w30N (Nat.mod (Nat.mod m 30 + 30 - s) 30) : ℝ))) / 64 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [hdiv64, hcast]
  ring

private lemma lhs_single_le {n m : ℕ} (hn : 10 ≤ n) (hm1 : n - 2 ≤ m)
    (hm_even : Even m) :
    (∑ x ∈ midSet n, w30 x * w30 (m - x)) ≤ ((midSet n).card : ℝ) * L30 m + 450 := by
  let a := (n + 2) / 3
  let b := (2 * n) / 3
  have hset : midSet n = Finset.Icc a b := midSet_eq_Icc n
  have hab : a ≤ b := by dsimp [a, b]; omega
  let L := b + 1 - a
  have hL : (midSet n).card = L := by rw [hset, Nat.card_Icc]
  have hrew : (∑ x ∈ midSet n, w30 x * w30 (m - x)) =
      ∑ i ∈ Finset.range L, w30 (a + i) * w30 (m - (a + i)) := by
    rw [hset]
    refine Finset.sum_nbij' (fun x => x - a) (fun i => a + i) ?_ ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_Icc] at hx; rw [Finset.mem_range]; omega
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
    · intro x hx; rw [Finset.mem_Icc] at hx; omega
    · intro i _; omega
    · intro x hx
      rw [Finset.mem_Icc] at hx
      have : a + (x - a) = x := by omega
      rw [this]
  rw [hrew, hL]
  let q := L / 30
  let r := Nat.mod L 30
  have hL_eq : L = 30 * q + r := (nat_div_add_mod L 30).symm
  rw [hL_eq, Finset.sum_range_add]
  have hblocks : (∑ i ∈ Finset.range (30 * q), w30 (a + i) * w30 (m - (a + i))) =
      ((30 * q : ℕ) : ℝ) * L30 m := by
    have hsplit : ∀ k : ℕ, (∑ i ∈ Finset.range (30 * k), w30 (a + i) * w30 (m - (a + i))) =
        ∑ j ∈ Finset.range k, ∑ t ∈ Finset.range 30,
          w30 (a + (30 * j + t)) * w30 (m - (a + (30 * j + t))) := by
      intro k
      induction k with
      | zero => simp
      | succ k' ih =>
        rw [show 30 * (k' + 1) = 30 * k' + 30 by ring, Finset.sum_range_add, ih]
        conv_rhs => rw [Finset.sum_range_succ]
    rw [hsplit q]
    have hterm : ∀ k ∈ Finset.range q,
        (∑ t ∈ Finset.range 30, w30 (a + (30 * k + t)) * w30 (m - (a + (30 * k + t)))) =
          30 * L30 m := by
      intro k hk
      have hk' : k < q := Finset.mem_range.mp hk
      have hconv : ∀ t ∈ Finset.range 30,
          w30 (a + (30 * k + t)) * w30 (m - (a + (30 * k + t))) =
          w30 ((a + 30 * k) + t) * w30 (m - ((a + 30 * k) + t)) := by
        intro t _; congr 1 <;> congr 1 <;> omega
      rw [Finset.sum_congr rfl hconv]
      apply mod30_block_sum
      intro t ht
      have hxb : (a + 30 * k) + t ≤ b := by omega
      have hbm : b ≤ m := by dsimp [b]; omega
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  have hrem : (∑ j ∈ Finset.range r, w30 (a + (30 * q + j)) * w30 (m - (a + (30 * q + j)))) ≤ 450 := by
    have h15 : ∀ k : ℕ, w30 k ≤ 15 / 4 := by
      intro k; unfold w30; split_ifs <;> norm_num
    have hnn : ∀ k : ℕ, 0 ≤ w30 k := by
      intro k; unfold w30; split_ifs <;> norm_num
    have hstep : ∀ j ∈ Finset.range r,
        w30 (a + (30 * q + j)) * w30 (m - (a + (30 * q + j))) ≤ 15 := by
      intro j _
      calc w30 (a + (30 * q + j)) * w30 (m - (a + (30 * q + j)))
          ≤ (15 / 4 : ℝ) * (15 / 4 : ℝ) := mul_le_mul (h15 _) (h15 _) (hnn _) (by norm_num)
        _ ≤ 15 := by norm_num
    calc (∑ j ∈ Finset.range r, w30 (a + (30 * q + j)) * w30 (m - (a + (30 * q + j))))
        ≤ ∑ _j ∈ Finset.range r, (15 : ℝ) := Finset.sum_le_sum hstep
      _ = (r : ℝ) * 15 := by simp
      _ ≤ 30 * 15 := by
          have hr : (r : ℝ) ≤ 30 := by exact_mod_cast (Nat.mod_lt L (by decide : 0 < 30)).le
          linarith
      _ = 450 := by norm_num
  have hL_nn : 0 ≤ L30 m := by linarith [L30_ge_one hm_even]
  have hqL : ((30 * q : ℕ) : ℝ) ≤ ((30 * q + r : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 30 * q ≤ 30 * q + r)
  rw [hblocks]
  nlinarith

-- Final theorem assembly

private lemma main_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      (∑ x ∈ midSet n, ∑ j ∈ Finset.range 3,
        w30 x * w30 (n + 2 * j - 2 - x)) ≤
      (2 : ℝ) * (∫ t in (0 : ℝ)..(1 : ℝ), majorIntegrand n t).re + ε * (n : ℝ) := by
  refine ⟨2 ^ 32, ?_⟩
  intro n hn hn_even
  obtain ⟨hQ1000, h10Q⟩ := cutoff_bounds hn
  have hn10 : 10 ≤ n := by omega
  have hcard_ge : (3300 : ℝ) ≤ ((midSet n).card : ℝ) := by
    have h1 := (midSet_card_bounds hn10).1
    exact_mod_cast (by omega : 3300 ≤ (midSet n).card)
  have hQ_ge : (1000 : ℝ) ≤ (cutoffQ n : ℝ) := by exact_mod_cast hQ1000
  rw [arc_integral_eval hn, Complex.re_sum, Finset.sum_comm]
  have hterm : ∀ j ∈ Finset.range 3,
      (∑ x ∈ midSet n, w30 x * w30 (n + 2 * j - 2 - x)) ≤
      2 * (∑ q ∈ Finset.Icc 1 (cutoffQ n),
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
    have hlhs := lhs_single_le hn10 hm1 hm_even
    have hrhs := singular_series_lower hn hm_even hm1 hm2
    rw [Complex.re_sum]
    have hL1 : (1 : ℝ) ≤ L30 (n + 2 * j - 2) := L30_ge_one hm_even
    have hQinv : (150 : ℝ) / (cutoffQ n : ℝ) ≤ 3 / 20 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 20)]
      linarith
    have hMnn : (0 : ℝ) ≤ ((midSet n).card : ℝ) := by linarith
    have hQmul : (150 / (cutoffQ n : ℝ)) * ((midSet n).card : ℝ) ≤ (3 / 20 : ℝ) * ((midSet n).card : ℝ) :=
      mul_le_mul_of_nonneg_right hQinv hMnn
    have hre_mul : 2 * (75 / (cutoffQ n : ℝ)) * ((midSet n).card : ℝ) =
        (150 / (cutoffQ n : ℝ)) * ((midSet n).card : ℝ) := by ring
    nlinarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have heps_nn : 0 ≤ ε * (n : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg n)
  linarith

end

end Task63f7e443Work

theorem Conjectures.Cuts.Task63f7e443dc7a0d261f07be92 :
    (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           Even x4 →             have x7 : ℝ → ℂ := fun (x7 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x7) * Complex.I);             have x8 : Finset ℕ := {x8 ∈ Finset.range (x4 + (1 : ℕ)) | (3 : ℕ) * x8 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x8};             have x9 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);             have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 ∈ Finset.Icc (1 : ℕ) x9, ∑ x12 ∈ Finset.range (x11 + (1 : ℕ)) with x12.Coprime x11, if |x10 - ↑x12 / ↑x11| ≤ ↑x9 / (↑x11 * ↑x4) then ((↑(ArithmeticFunction.moebius x11) ^ (2 : ℕ) / ↑x11.totient ^ (2 : ℕ) * ∑ x13 ∈ x8, x7 (↑x13 * (x10 - ↑x12 / ↑x11))) * ∑ x13 ∈ Finset.range (x4 + (3 : ℕ)), x7 (↑x13 * (x10 - ↑x12 / ↑x11))) * ∑ x13 ∈ Finset.range (3 : ℕ), x7 (-(↑(x4 + (2 : ℕ) * x13 - (2 : ℕ)) * x10)) else (0 : ℂ);             (∑ x11 ∈ x8, ∑ x12 ∈ Finset.range (3 : ℕ), (if x11.Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) * if (x4 + (2 : ℕ) * x12 - (2 : ℕ) - x11).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ (2 : ℝ) * (∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), x10 x11).re + x1 * ↑x4) := by
  intro x1 hx1
  obtain ⟨N, hN⟩ := Task63f7e443Work.main_bound hx1
  refine ⟨N, fun x4 hx4 heven => ?_⟩
  exact hN x4 hx4 heven
