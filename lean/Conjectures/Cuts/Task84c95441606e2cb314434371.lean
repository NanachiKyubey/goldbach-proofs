import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FunProp

namespace GoldbachAmplitudeRotation

noncomputable section

def phase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

def sum (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt k : ℂ) * phase ((k : ℝ) * t)

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem E_div3 (k : ℕ) :
    phase ((k : ℝ) / 3) = 1 ↔ 3 ∣ k := by
  unfold phase
  rw [show (((2 * Real.pi * ((k : ℝ) / 3) : ℝ) : ℂ) * Complex.I) =
    2 * (Real.pi : ℂ) * Complex.I * k / (3 : ℕ) by push_cast; ring]
  exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by decide : (3 : ℕ) ≠ 0)

theorem phase_int (k : ℤ) : phase k = 1 := by
  unfold phase
  exact Complex.exp_eq_one_iff.mpr ⟨k, by push_cast; ring⟩

-- The sum over three rotations projects onto frequencies divisible by 3.
private theorem root_filter (k : ℕ) :
    1 + phase ((k : ℝ) / 3) + phase ((k : ℝ) / 3) ^ 2 = if 3 ∣ k then (3 : ℂ) else 0 := by
  have hcube : phase ((k : ℝ) / 3) ^ 3 = 1 := by
    rw [pow_succ, pow_two, ← phase_add, ← phase_add]
    rw [show (k : ℝ) / 3 + (k : ℝ) / 3 + (k : ℝ) / 3 = (k : ℝ) by ring]
    exact_mod_cast phase_int k
  by_cases hk : 3 ∣ k
  · simp [hk, (E_div3 k).mpr hk]
    norm_num
  · have hne := mt (E_div3 k).mp hk
    rw [ite_eq_right hk]
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hne)
    linear_combination hcube

-- Every nonzero term here is supported on a power of 3.
private theorem vonMangoldt_three_mass (n : ℕ) (hn : n ≠ 0) :
    (∑ k ∈ (Finset.Icc 1 n).filter (fun k => 3 ∣ k), ArithmeticFunction.vonMangoldt k) ≤ Real.log n := by
  let support := (Finset.Icc 1 n).filter (fun k => 3 ∣ k ∧ ArithmeticFunction.vonMangoldt k ≠ 0)
  have heq : (∑ k ∈ (Finset.Icc 1 n).filter (fun k => 3 ∣ k), ArithmeticFunction.vonMangoldt k) =
      ∑ k ∈ support, ArithmeticFunction.vonMangoldt k := by
    simp only [support, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hd : 3 ∣ k <;> by_cases hz : ArithmeticFunction.vonMangoldt k = 0 <;> simp [hd, hz]
  rw [heq]
  have hsub : support ⊆ ((3 : ℕ) ^ Nat.log 3 n).divisors := by
    intro k hk
    obtain ⟨hkI, hk3, hΛ⟩ := Finset.mem_filter.mp hk
    obtain ⟨p, a, hp, _ha, rfl⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ
    have hp' : Nat.Prime p := Nat.prime_iff.mpr hp
    have hp3 := Nat.prime_three.dvd_of_dvd_pow hk3
    have hpEq : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp').mp hp3).symm
    subst p
    have haN := Nat.le_log_of_pow_le (by decide : 1 < (3 : ℕ)) (Finset.mem_Icc.mp hkI).2
    exact Nat.mem_divisors.mpr ⟨pow_dvd_pow 3 haN, by positivity⟩
  calc
    _ ≤ ∑ k ∈ ((3 : ℕ) ^ Nat.log 3 n).divisors, ArithmeticFunction.vonMangoldt k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log (((3 : ℕ) ^ Nat.log 3 n : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ ≤ Real.log n := Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 3 hn)

private theorem rotation_sum (n : ℕ) (t : ℝ) :
    sum n t + sum n (t + 1 / 3) + sum n (t + 2 / 3) =
      3 * ∑ k ∈ (Finset.Icc 1 n).filter (fun k => 3 ∣ k), (ArithmeticFunction.vonMangoldt k : ℂ) * phase ((k : ℝ) * t) := by
  unfold sum
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  rw [show (k : ℝ) * (t + 1 / 3) = (k : ℝ) * t + (k : ℝ) / 3 by ring,
      show (k : ℝ) * (t + 2 / 3) = (k : ℝ) * t + ((k : ℝ) / 3 + (k : ℝ) / 3) by ring,
      phase_add, phase_add, phase_add]
  rw [show (ArithmeticFunction.vonMangoldt k : ℂ) * phase ((k : ℝ) * t) +
      (ArithmeticFunction.vonMangoldt k : ℂ) * (phase ((k : ℝ) * t) * phase ((k : ℝ) / 3)) +
      (ArithmeticFunction.vonMangoldt k : ℂ) * (phase ((k : ℝ) * t) * (phase ((k : ℝ) / 3) * phase ((k : ℝ) / 3))) =
      ((ArithmeticFunction.vonMangoldt k : ℂ) * phase ((k : ℝ) * t)) *
        (1 + phase ((k : ℝ) / 3) + phase ((k : ℝ) / 3) ^ 2) by ring, root_filter]
  by_cases h : 3 ∣ k
  · simp only [h, ite_true]
    ring
  · simp [h]

private theorem rotation_norm (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    ‖sum n t + sum n (t + 1 / 3) + sum n (t + 2 / 3)‖ ≤ 3 * Real.log n := by
  rw [rotation_sum]
  have h : ‖∑ k ∈ (Finset.Icc 1 n).filter (fun k => 3 ∣ k), (ArithmeticFunction.vonMangoldt k : ℂ) * phase ((k : ℝ) * t)‖ ≤
      Real.log n := by
    apply le_trans (norm_sum_le _ _)
    simp_rw [norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact vonMangoldt_three_mass n hn
  simpa [norm_mul] using mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 3 by norm_num)

def demod (n : ℕ) (t : ℝ) : ℂ := sum n t * phase (-(n : ℝ) * t / 2)

theorem demod_norm (n : ℕ) (t : ℝ) : ‖demod n t‖ = ‖sum n t‖ := by
  rw [demod, norm_mul, phase_norm, mul_one]

private theorem demod_orbit_rotate {n : ℕ} (hdiv : 30 ∣ n) (j : ℕ) (t : ℝ) :
    demod n (t + (j : ℝ) / 3) =
      sum n (t + (j : ℝ) / 3) * phase (-(n : ℝ) * t / 2) := by
  obtain ⟨m, hm⟩ := hdiv
  have he : -(n : ℝ) * (t + (j : ℝ) / 3) / 2 =
      -(n : ℝ) * t / 2 + (((-(5 : ℤ) * (m : ℤ) * (j : ℤ)) : ℤ) : ℝ) := by
    rw [hm]
    push_cast
    ring
  rw [demod, he, phase_add, phase_int, mul_one]

private theorem rotation_demod_norm {n : ℕ} (hn : n ≠ 0) (hdiv : 30 ∣ n) (t : ℝ) :
    ‖demod n t + demod n (t + 1 / 3) + demod n (t + 2 / 3)‖ ≤ 3 * Real.log n := by
  rw [show demod n (t + 1 / 3) = sum n (t + 1 / 3) * phase (-(n : ℝ) * t / 2) by
      simpa using demod_orbit_rotate hdiv 1 t,
    show demod n (t + 2 / 3) = sum n (t + 2 / 3) * phase (-(n : ℝ) * t / 2) by
      simpa using demod_orbit_rotate hdiv 2 t]
  rw [demod, ← add_mul, ← add_mul, norm_mul, phase_norm, mul_one]
  exact rotation_norm n hn t

private theorem log_sqrt_bound {n : ℕ} (hn : 4000000000000000000 < n) :
    3 * Real.log n ≤ Real.sqrt (n : ℝ) / 10 := by
  have hnR : (4000000000000000000 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  let u := (n : ℝ) ^ (1 / 4 : ℝ)
  have hlog := Real.log_le_rpow_div (x := (n : ℝ)) (ε := 1 / 4) hn0.le (by norm_num)
  change Real.log (n : ℝ) ≤ u / (1 / 4 : ℝ) at hlog
  have hu120 : 120 ≤ u := by
    change 120 ≤ (n : ℝ) ^ (1 / 4 : ℝ)
    calc
      120 = ((120 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 120)]
        norm_num
      _ ≤ _ := by
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
        norm_num
        linarith
  have husq : Real.sqrt (n : ℝ) = u ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast]
    unfold u
    rw [← Real.rpow_mul hn0.le]
    norm_num
  have hprod := mul_nonneg (show 0 ≤ u by linarith) (show 0 ≤ u - 120 by linarith)
  rw [husq]
  nlinarith

theorem orbit_im_bound_tenth {n : ℕ} (hn : 4000000000000000000 < n) (hdiv : 30 ∣ n) (t : ℝ) :
    |(demod n t + demod n (t + 1 / 3) + demod n (t + 2 / 3)).im| ≤ Real.sqrt (n : ℝ) / 10 := by
  calc
    _ ≤ ‖demod n t + demod n (t + 1 / 3) + demod n (t + 2 / 3)‖ := Complex.abs_im_le_norm _
    _ ≤ 3 * Real.log n := rotation_demod_norm (by omega) hdiv t
    _ ≤ _ := log_sqrt_bound hn

theorem orbit_im_bound {n : ℕ} (hn : 4000000000000000000 < n) (hdiv : 30 ∣ n) (t : ℝ) :
    |(demod n t + demod n (t + 1 / 3) + demod n (t + 2 / 3)).im| ≤ Real.sqrt (n : ℝ) / 2 := by
  refine (orbit_im_bound_tenth hn hdiv t).trans ?_
  have h := Real.sqrt_nonneg (n : ℝ)
  linarith

end

end GoldbachAmplitudeRotation

private theorem threeImaginarySquares (x y z R : ℝ)
    (hx : |x| ≤ R) (hy : |y| ≤ R) (hz : |z| ≤ R)
    (hs : |x + y + z| ≤ R / 2) :
    x ^ 2 + y ^ 2 + z ^ 2 ≤ (9 / 4 : ℝ) * R ^ 2 := by
  let SameSign (a b : ℝ) := (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)
  have core (a b c : ℝ) (hab : SameSign a b) (ha : |a| ≤ R) (hb : |b| ≤ R)
      (hc : |c| ≤ R) (ht : |a + b + c| ≤ R / 2) :
      a ^ 2 + b ^ 2 + c ^ 2 ≤ (9 / 4 : ℝ) * R ^ 2 := by
    have habAbs : |a + b| = |a| + |b| := by
      rcases hab with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
      · rw [abs_of_nonneg (add_nonneg ha' hb'), abs_of_nonneg ha', abs_of_nonneg hb']
      · rw [abs_of_nonpos (add_nonpos ha' hb'), abs_of_nonpos ha', abs_of_nonpos hb']
        ring
    have habs : |a| + |b| ≤ 3 / 2 * R := calc
      |a| + |b| = |(a + b + c) + (-c)| := by rw [← habAbs]; congr 1; ring
      _ ≤ |a + b + c| + |-c| := abs_add_le _ _
      _ ≤ 3 / 2 * R := by rw [abs_neg]; linarith
    have hc2 := pow_le_pow_left₀ (abs_nonneg _) hc 2
    rw [sq_abs] at hc2
    by_cases h : |a| + |b| ≤ R
    · have hsum2 := pow_le_pow_left₀ (add_nonneg (abs_nonneg a) (abs_nonneg b)) h 2
      have habNonneg := mul_nonneg (abs_nonneg a) (abs_nonneg b)
      nlinarith only [hsum2, hc2, habNonneg, sq_abs a, sq_abs b, sq_nonneg R]
    · have hlow : 0 ≤ |a| + |b| - R := by linarith
      have hhigh : |a| + |b| - R ≤ R / 2 := by linarith
      have hrem := pow_le_pow_left₀ hlow hhigh 2
      have hprod := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
      nlinarith only [hrem, hc2, hprod, sq_abs a, sq_abs b]
  have hpair : SameSign x y ∨ SameSign x z ∨ SameSign y z := by
    rcases le_total 0 x with hx' | hx' <;>
      rcases le_total 0 y with hy' | hy' <;>
      rcases le_total 0 z with hz' | hz' <;>
      first
      | exact Or.inl (Or.inl ⟨hx', hy'⟩)
      | exact Or.inl (Or.inr ⟨hx', hy'⟩)
      | exact Or.inr (Or.inl (Or.inl ⟨hx', hz'⟩))
      | exact Or.inr (Or.inl (Or.inr ⟨hx', hz'⟩))
      | exact Or.inr (Or.inr (Or.inl ⟨hy', hz'⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨hy', hz'⟩))
  rcases hpair with h | h | h
  · exact core x y z h hx hy hz hs
  · have ht : |x + z + y| ≤ R / 2 := by rwa [show x + z + y = x + y + z by ring]
    linarith only [core x z y h hx hz hy ht]
  · have ht : |y + z + x| ≤ R / 2 := by rwa [show y + z + x = x + y + z by ring]
    linarith only [core y z x h hy hz hx ht]

private theorem threeMaskedSquares (R : ℝ) (u v w : ℂ)
    (P Q S : Prop) [Decidable P] [Decidable Q] [Decidable S]
    (hR : 0 ≤ R) (hu : P → ‖u‖ ^ 2 ≤ R ^ 2)
    (hv : Q → ‖v‖ ^ 2 ≤ R ^ 2) (hw : S → ‖w‖ ^ 2 ≤ R ^ 2)
    (hs : |(u + v + w).im| ≤ R / 2) :
    -(27 / 10 : ℝ) * R ^ 2 ≤
      (if P then (u ^ 2).re else 0) +
      (if Q then (v ^ 2).re else 0) +
      (if S then (w ^ 2).re else 0) := by
  have him (a : ℂ) (ha : ‖a‖ ^ 2 ≤ R ^ 2) : |a.im| ≤ R :=
    (Complex.abs_im_le_norm a).trans ((sq_le_sq₀ (norm_nonneg _) hR).mp ha)
  have hre (a : ℂ) : -(a.im ^ 2) ≤ (a ^ 2).re := by
    rw [pow_two a, Complex.mul_re]
    nlinarith only [sq_nonneg a.re]
  have floorMask (T : Prop) [Decidable T] (a : ℂ)
      (ha : T → ‖a‖ ^ 2 ≤ R ^ 2) : -R ^ 2 ≤ if T then (a ^ 2).re else 0 := by
    by_cases h : T
    · rw [ite_eq_left h]
      have hi2 := pow_le_pow_left₀ (abs_nonneg _) (him a (ha h)) 2
      rw [sq_abs] at hi2
      linarith only [hi2, hre a]
    · rw [ite_eq_right h]
      exact neg_nonpos.mpr (sq_nonneg R)
  have hu' := floorMask P u hu
  have hv' := floorMask Q v hv
  have hw' := floorMask S w hw
  have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hS : S
  all_goals simp only [hP, hQ, hS, ite_true, ite_false, zero_add, add_zero] at hu' hv' hw' ⊢
  · have hi := threeImaginarySquares u.im v.im w.im R
      (him u (hu hP)) (him v (hv hQ)) (him w (hw hS))
      (by simpa only [Complex.add_im] using hs)
    linarith only [hi, hre u, hre v, hre w, hR2]
  all_goals linarith only [hu', hv', hw', hR2]

open MeasureTheory

namespace GoldbachAmplitudeIntegration

theorem integral_thirds_lower (f : ℝ → ℝ)
    (hi : ∀ a b, IntervalIntegrable f volume a b) (B : ℝ)
    (h : ∀ t ∈ Set.Icc 0 (1/3), B ≤ f t + f (t+1/3) + f (t+2/3)) :
    B/3 ≤ ∫ t in (0:ℝ)..1, f t := by
  let a : ℝ := 1/3
  let b : ℝ := 2/3
  have h0 := hi 0 a
  have h1 : IntervalIntegrable (fun t => f (t+a)) volume 0 a :=
    (IntervalIntegrable.comp_add_right_iff (c := a)).2 (hi _ _)
  have h2 : IntervalIntegrable (fun t => f (t+b)) volume 0 a :=
    (IntervalIntegrable.comp_add_right_iff (c := b)).2 (hi _ _)
  have h_a : a + a = b := by norm_num [a, b]
  have h_b : a + b = 1 := by norm_num [a, b]
  have hshift1 :
      (∫ t in (0:ℝ)..a, f (t+a)) = ∫ t in a..b, f t := by
    simpa only [zero_add, h_a] using
      (intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := a) f a)
  have hshift2 :
      (∫ t in (0:ℝ)..a, f (t+b)) = ∫ t in b..(1:ℝ), f t := by
    simpa only [zero_add, h_b] using
      (intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := a) f b)
  calc
    B/3 = ∫ t in (0:ℝ)..a, B := by
      simp only [intervalIntegral.integral_const, a, sub_zero, smul_eq_mul,
        div_eq_mul_inv, one_mul, mul_comm]
    _ ≤ ∫ t in (0:ℝ)..a, f t + f (t+a) + f (t+b) :=
      intervalIntegral.integral_mono_on (by norm_num [a]) intervalIntegrable_const
        ((h0.add h1).add h2) h
    _ = ∫ t in (0:ℝ)..1, f t := by
      rw [intervalIntegral.integral_add (h0.add h1) h2,
        intervalIntegral.integral_add h0 h1, hshift1, hshift2,
        intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b),
        intervalIntegral.integral_add_adjacent_intervals (hi 0 b) (hi b 1)]

end GoldbachAmplitudeIntegration

open MeasureTheory

namespace GoldbachAmplitudeSetup

theorem measurable_arcs (n : ℕ) :
    MeasurableSet {t : ℝ | ∃ (q a : ℕ) (j : ℤ),
      1 ≤ q ∧ q ≤ 105 ∧ a < q ∧ a.Coprime q ∧
        |t - ((a : ℝ) / q + j)| ≤ 105 / ((q : ℝ) * n)} := by
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.iUnion
  intro a
  apply MeasurableSet.iUnion
  intro j
  by_cases h : 1 ≤ q ∧ q ≤ 105 ∧ a < q ∧ a.Coprime q
  · have hcont : Continuous (fun t : ℝ => |t - ((a : ℝ) / q + j)|) := by fun_prop
    convert measurableSet_le hcont.measurable measurable_const using 1
    ext t
    exact ⟨fun ht => ht.2.2.2.2, fun ht => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ht⟩⟩
  · convert MeasurableSet.empty (α := ℝ) using 1
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hq, hQ, ha, hcop, _⟩
    exact h ⟨hq, hQ, ha, hcop⟩

theorem intervalIntegrable_indicator_continuous (F : ℝ → ℝ) (hF : Continuous F)
    {A : Set ℝ} (hA : MeasurableSet A) (a b : ℝ) :
    IntervalIntegrable (A.indicator F) volume a b :=
  ⟨(hF.intervalIntegrable a b).1.indicator hA, (hF.intervalIntegrable a b).2.indicator hA⟩

theorem real_mask_integral (F : ℝ → ℂ) (hF : Continuous F)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (∫ t in Set.Icc (0 : ℝ) 1 ∩ A, F t).re =
      ∫ t in (0 : ℝ)..1, A.indicator (fun t => (F t).re) t := by
  have hi : IntervalIntegrable (A.indicator F) volume (0 : ℝ) 1 :=
    ⟨(hF.intervalIntegrable (0 : ℝ) 1).1.indicator hA,
      (hF.intervalIntegrable (0 : ℝ) 1).2.indicator hA⟩
  have pointwise (t : ℝ) : A.indicator (fun x => (F x).re) t = (A.indicator F t).re := by
    by_cases ht : t ∈ A <;> simp [ht]
  simp_rw [pointwise]
  change RCLike.re (∫ t in Set.Icc (0 : ℝ) 1 ∩ A, F t) =
    ∫ t in (0 : ℝ)..1, RCLike.re (A.indicator F t)
  rw [intervalIntegral.intervalIntegral_re hi, intervalIntegral.integral_of_le (by norm_num),
    ← integral_Icc_eq_integral_Ioc, setIntegral_indicator hA]

end GoldbachAmplitudeSetup

theorem Conjectures.Cuts.Task84c95441606e2cb314434371 : (
have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, ↑(ArithmeticFunction.vonMangoldt x4) * x1 (↑x4 * x3); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℤ), (1 : ℕ) ≤ x5 ∧ x5 ≤ (105 : ℕ) ∧ x6 < x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 / ↑x5 + ↑x7)| ≤ (105 : ℝ) / (↑x5 * ↑x3)}; ∀ (x4 : ℕ), (4000000000000000000 : ℕ) < x4 → (30 : ℕ) ∣ x4 → ↑x4 < Real.exp (Real.exp (19 / 5 : ℝ)) → (10 : ℕ) ^ (19 : ℕ) < x4 → -(9 / 10 : ℝ) * ↑x4 ≤ (∫ (x9 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) \ x3 x4 ∩ {x9 : ℝ | ‖x2 x4 x9‖ ^ (2 : ℕ) ≤ ↑x4}, x2 x4 x9 ^ (2 : ℕ) * x1 (-↑x4 * x9)).re
) := by
  classical
  intro E S arcs n hn hdiv _hupper _hlower
  let A : Set ℝ := (arcs n)ᶜ ∩ {t : ℝ | ‖S n t‖ ^ 2 ≤ (n : ℝ)}
  let F : ℝ → ℂ := fun t => (S n t) ^ 2 * E (-(n : ℝ) * t)
  let f : ℝ → ℝ := A.indicator (fun t => (F t).re)
  let z : ℝ → ℂ := GoldbachAmplitudeRotation.demod n
  let R : ℝ := Real.sqrt (n : ℝ)
  have hS : Continuous (S n) := by
    dsimp only [S, E]
    fun_prop
  have hF : Continuous F := (hS.pow 2).mul (by dsimp only [E]; fun_prop)
  have hArc : MeasurableSet (arcs n) := GoldbachAmplitudeSetup.measurable_arcs n
  have hA : MeasurableSet A :=
    hArc.compl.inter (measurableSet_le (hS.norm.pow 2).measurable measurable_const)
  have hR : R ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hnorm (t : ℝ) : ‖z t‖ = ‖S n t‖ := GoldbachAmplitudeRotation.demod_norm n t
  have hsq (t : ℝ) : (z t) ^ 2 = F t := by
    change (S n t * GoldbachAmplitudeRotation.phase (-(n : ℝ) * t / 2)) ^ 2 =
      (S n t) ^ 2 * GoldbachAmplitudeRotation.phase (-(n : ℝ) * t)
    rw [mul_pow, pow_two (GoldbachAmplitudeRotation.phase _),
      ← GoldbachAmplitudeRotation.phase_add]
    rw [show -(n : ℝ) * t / 2 + -(n : ℝ) * t / 2 = -(n : ℝ) * t by ring]
  have hf (t : ℝ) : f t = if t ∈ A then ((z t) ^ 2).re else 0 := by
    by_cases ht : t ∈ A <;> simp [f, ht, hsq]
  have hmask (t : ℝ) (ht : t ∈ A) : ‖z t‖ ^ 2 ≤ R ^ 2 := by
    rw [hnorm, hR]
    exact ht.2
  have horbit (t : ℝ) : -(27 / 10 : ℝ) * (n : ℝ) ≤
      f t + f (t + 1 / 3) + f (t + 2 / 3) := by
    rw [hf t, hf (t + 1 / 3), hf (t + 2 / 3)]
    have h := threeMaskedSquares R (z t) (z (t + 1 / 3)) (z (t + 2 / 3))
      (t ∈ A) (t + 1 / 3 ∈ A) (t + 2 / 3 ∈ A)
      (Real.sqrt_nonneg _) (hmask t) (hmask (t + 1 / 3)) (hmask (t + 2 / 3))
      (GoldbachAmplitudeRotation.orbit_im_bound hn hdiv t)
    simpa only [hR] using h
  have hdomain : (Set.Icc (0 : ℝ) 1 \ arcs n) ∩ {t : ℝ | ‖S n t‖ ^ 2 ≤ (n : ℝ)} =
      Set.Icc (0 : ℝ) 1 ∩ A := by
    ext t
    simp [A, and_assoc]
  change -(9 / 10 : ℝ) * (n : ℝ) ≤
    (∫ t in (Set.Icc (0 : ℝ) 1 \ arcs n) ∩ {t : ℝ | ‖S n t‖ ^ 2 ≤ (n : ℝ)}, F t).re
  rw [hdomain, GoldbachAmplitudeSetup.real_mask_integral F hF hA]
  change -(9 / 10 : ℝ) * (n : ℝ) ≤ ∫ t in (0 : ℝ)..1, f t
  have hi : ∀ a b, IntervalIntegrable f volume a b :=
    GoldbachAmplitudeSetup.intervalIntegrable_indicator_continuous _ (Complex.continuous_re.comp hF) hA
  convert GoldbachAmplitudeIntegration.integral_thirds_lower f hi (-(27 / 10 : ℝ) * n)
    (fun t _ => horbit t) using 1
  ring
