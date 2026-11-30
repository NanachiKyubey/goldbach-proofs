import Mathlib

/-!
Uniform positive linear lower bound for the real part of the major-arc Fourier
coefficients of the squared smoothed rational model on (X/2, X] for even targets.

Credit: Ramanujan-sum multiplicativity and signed powerset Euler-factor floor
are adapted from Conjectures.Goldbach.ExplicitModeledMajorFloor, and AddCircle
fourierCoeffOn integral reduction from Conjectures.Cuts.Task5e00c655f5c8615ed0a3bd15
(goldbach-proofs, Apache-2.0).
-/

open scoped BigOperators
open Finset MeasureTheory

namespace TaskA23481f38c73408b76b235d2Aux

noncomputable def Efn (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

lemma Efn_zero : Efn 0 = 1 := by
  simp [Efn]

lemma Efn_add (x y : ℝ) : Efn (x + y) = Efn x * Efn y := by
  unfold Efn
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma Efn_sub (x y : ℝ) : Efn (x - y) = Efn x * Efn (-y) := by
  rw [sub_eq_add_neg, Efn_add]

lemma Efn_nat_mul (k : ℕ) (x : ℝ) : Efn ((k : ℝ) * x) = (Efn x) ^ k := by
  unfold Efn
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma Efn_int (k : ℤ) : Efn (k : ℝ) = 1 := by
  unfold Efn
  have h : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma norm_Efn (x : ℝ) : ‖Efn x‖ = 1 := by
  unfold Efn
  exact Complex.norm_exp_ofReal_mul_I _

lemma conj_Efn (x : ℝ) : (starRingEnd ℂ) (Efn x) = Efn (-x) := by
  unfold Efn
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma fourier_one_eq_Efn (k : ℤ) (t : ℝ) :
    (fourier k : AddCircle (1 : ℝ) → ℂ) (↑t : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) =
      Efn ((k : ℝ) * t) := by
  change (fourier k : AddCircle (1 : ℝ) → ℂ) (t : AddCircle (1 : ℝ)) = Efn ((k : ℝ) * t)
  rw [fourier_coe_apply]
  unfold Efn
  congr 1
  push_cast
  ring

lemma fourier_one_sub_zero_eq_Efn (k : ℤ) (t : ℝ) :
    (fourier k : AddCircle ((1 : ℝ) - (0 : ℝ)) → ℂ) (t : AddCircle ((1 : ℝ) - (0 : ℝ))) =
      Efn ((k : ℝ) * t) := by
  rw [fourier_coe_apply]
  simp only [sub_zero, Complex.ofReal_one, div_one]
  unfold Efn
  congr 1
  push_cast
  ring

/-! ### Section 1: Smooth Cutoff Window and Bounded Total Variation -/

noncomputable def wL (X m : ℕ) : ℝ :=
  Real.smoothTransition ((16 : ℝ) * ((m : ℝ) / (X : ℝ)) - 1)

noncomputable def wR (X m : ℕ) : ℝ :=
  Real.smoothTransition ((15 : ℝ) - (16 : ℝ) * ((m : ℝ) / (X : ℝ)))

noncomputable def wX (X m : ℕ) : ℝ :=
  wL X m * wR X m

noncomputable def VX (X : ℕ) (b : ℝ) : ℂ :=
  ∑ m ∈ Finset.range (X + 1), (wX X m : ℂ) * Efn ((m : ℝ) * b)

lemma wL_nonneg (X m : ℕ) : 0 ≤ wL X m := Real.smoothTransition.nonneg _
lemma wL_le_one (X m : ℕ) : wL X m ≤ 1 := Real.smoothTransition.le_one _
lemma wR_nonneg (X m : ℕ) : 0 ≤ wR X m := Real.smoothTransition.nonneg _
lemma wR_le_one (X m : ℕ) : wR X m ≤ 1 := Real.smoothTransition.le_one _

lemma wX_nonneg (X m : ℕ) : 0 ≤ wX X m :=
  mul_nonneg (wL_nonneg X m) (wR_nonneg X m)

lemma wX_le_one (X m : ℕ) : wX X m ≤ 1 := by
  calc
    wX X m = wL X m * wR X m := rfl
    _ ≤ 1 * 1 := mul_le_mul (wL_le_one X m) (wR_le_one X m) (wR_nonneg X m) zero_le_one
    _ = 1 := one_mul 1

lemma wX_zero (X : ℕ) : wX X 0 = 0 := by
  unfold wX wL
  have h : (16 : ℝ) * (((0 : ℕ) : ℝ) / (X : ℝ)) - 1 ≤ 0 := by norm_num
  rw [Real.smoothTransition.zero_of_nonpos h, zero_mul]

lemma wX_self {X : ℕ} (hX : 1 ≤ X) : wX X X = 0 := by
  unfold wX wR
  have hX0 : (X : ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
  have h : (15 : ℝ) - (16 : ℝ) * ((X : ℝ) / (X : ℝ)) ≤ 0 := by
    rw [div_self hX0]
    norm_num
  rw [Real.smoothTransition.zero_of_nonpos h, mul_zero]

lemma wL_mono {X m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) : wL X m₁ ≤ wL X m₂ := by
  apply Real.smoothTransition.monotone
  have hmR : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm
  have hdiv : (m₁ : ℝ) / (X : ℝ) ≤ (m₂ : ℝ) / (X : ℝ) :=
    div_le_div_of_nonneg_right hmR (Nat.cast_nonneg X)
  linarith

lemma wR_anti {X m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) : wR X m₂ ≤ wR X m₁ := by
  apply Real.smoothTransition.monotone
  have hmR : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm
  have hdiv : (m₁ : ℝ) / (X : ℝ) ≤ (m₂ : ℝ) / (X : ℝ) :=
    div_le_div_of_nonneg_right hmR (Nat.cast_nonneg X)
  linarith

lemma wX_step_abs (X m : ℕ) :
    |wX X (m + 1) - wX X m| ≤ (wL X (m + 1) - wL X m) + (wR X m - wR X (m + 1)) := by
  have hL : 0 ≤ wL X (m + 1) - wL X m := sub_nonneg.mpr (wL_mono (Nat.le_succ m))
  have hR : 0 ≤ wR X m - wR X (m + 1) := sub_nonneg.mpr (wR_anti (Nat.le_succ m))
  have hid : wX X (m + 1) - wX X m =
      (wL X (m + 1) - wL X m) * wR X (m + 1) + wL X m * (wR X (m + 1) - wR X m) := by
    unfold wX
    ring
  rw [hid]
  calc
    |(wL X (m + 1) - wL X m) * wR X (m + 1) + wL X m * (wR X (m + 1) - wR X m)|
        ≤ |(wL X (m + 1) - wL X m) * wR X (m + 1)| + |wL X m * (wR X (m + 1) - wR X m)| :=
          abs_add_le _ _
    _ = (wL X (m + 1) - wL X m) * wR X (m + 1) + wL X m * (wR X m - wR X (m + 1)) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hL, abs_of_nonneg (wR_nonneg X (m + 1)),
            abs_of_nonneg (wL_nonneg X m),
            show |wR X (m + 1) - wR X m| = wR X m - wR X (m + 1) by
              rw [← abs_neg, neg_sub, abs_of_nonneg hR]]
    _ ≤ (wL X (m + 1) - wL X m) * 1 + 1 * (wR X m - wR X (m + 1)) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left (wR_le_one X (m + 1)) hL)
            (mul_le_mul_of_nonneg_right (wL_le_one X m) hR)
    _ = (wL X (m + 1) - wL X m) + (wR X m - wR X (m + 1)) := by ring

lemma wX_total_variation (X : ℕ) :
    ∑ m ∈ Finset.range X, |wX X (m + 1) - wX X m| ≤ 2 := by
  calc
    ∑ m ∈ Finset.range X, |wX X (m + 1) - wX X m|
        ≤ ∑ m ∈ Finset.range X, ((wL X (m + 1) - wL X m) + (wR X m - wR X (m + 1))) :=
          Finset.sum_le_sum fun m _ => wX_step_abs X m
    _ = (∑ m ∈ Finset.range X, (wL X (m + 1) - wL X m)) +
          ∑ m ∈ Finset.range X, (wR X m - wR X (m + 1)) := Finset.sum_add_distrib
    _ = (wL X X - wL X 0) + (wR X 0 - wR X X) := by
          rw [Finset.sum_range_sub (wL X), Finset.sum_range_sub' (wR X)]
    _ ≤ (1 - 0) + (1 - 0) := by
          have h1 := wL_le_one X X
          have h2 := wL_nonneg X 0
          have h3 := wR_le_one X 0
          have h4 := wR_nonneg X X
          linarith
    _ = 2 := by norm_num

lemma wX_eq_one {X m : ℕ} (hX : 1 ≤ X) (hlo : X ≤ 8 * m) (hhi : 8 * m ≤ 7 * X) :
    wX X m = 1 := by
  have hXR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hloR : (X : ℝ) ≤ 8 * (m : ℝ) := by exact_mod_cast hlo
  have hhiR : 8 * (m : ℝ) ≤ 7 * (X : ℝ) := by exact_mod_cast hhi
  have h1 : 1 ≤ (16 : ℝ) * ((m : ℝ) / (X : ℝ)) - 1 := by
    rw [le_sub_iff_add_le, show (1 : ℝ) + 1 = 2 by norm_num]
    rw [show (16 : ℝ) * ((m : ℝ) / (X : ℝ)) = (16 * (m : ℝ)) / (X : ℝ) by ring]
    rw [le_div_iff₀ hXR]
    linarith
  have h2 : 1 ≤ (15 : ℝ) - (16 : ℝ) * ((m : ℝ) / (X : ℝ)) := by
    rw [show (16 : ℝ) * ((m : ℝ) / (X : ℝ)) = (16 * (m : ℝ)) / (X : ℝ) by ring]
    have hdiv : (16 * (m : ℝ)) / (X : ℝ) ≤ 14 := by
      rw [div_le_iff₀ hXR]
      linarith
    linarith
  unfold wX wL wR
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, one_mul]

/-! ### Section 2: Smoothed Kernel Full Integral and Tail Bound -/

lemma continuous_Efn_mul (c : ℝ) : Continuous (fun b : ℝ => Efn (c * b)) := by
  unfold Efn
  fun_prop

lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun b => ∑ i ∈ s, f i b) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuous_VX (X : ℕ) : Continuous (VX X) := by
  unfold VX
  exact continuous_sum_finset _ _ fun m _ => continuous_const.mul (continuous_Efn_mul (m : ℝ))

lemma hint_Efn_int (m : ℤ) :
    (∫ b in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Efn ((m : ℝ) * b)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [Efn]
    norm_num
  · set c : ℂ := ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
      have hpi : (2 * Real.pi * (m : ℝ) : ℝ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmR
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hpi) Complex.I_ne_zero
    let F : ℝ → ℂ := fun b => Complex.exp ((b : ℂ) * c) / c
    have hderiv : ∀ b ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        HasDerivAt F (Efn ((m : ℝ) * b)) b := by
      intro b _
      have hid : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 b := Complex.ofRealCLM.hasDerivAt
      have hmul : HasDerivAt (fun x : ℝ => (x : ℂ) * c) (1 * c) b := hid.mul_const c
      have hexp : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * c))
          (Complex.exp ((b : ℂ) * c) * (1 * c)) b := hmul.cexp
      have hdiv : HasDerivAt F (Complex.exp ((b : ℂ) * c) * (1 * c) / c) b := hexp.div_const c
      have hval : Complex.exp ((b : ℂ) * c) * (1 * c) / c = Efn ((m : ℝ) * b) := by
        rw [one_mul, mul_div_cancel_right₀ _ hc]
        simp only [Efn, c]
        congr 1
        push_cast
        ring
      rwa [hval] at hdiv
    have hint : IntervalIntegrable (fun b : ℝ => Efn ((m : ℝ) * b)) volume (-1 / 2) (1 / 2) :=
      (continuous_Efn_mul (m : ℝ)).intervalIntegrable _ _
    simp only [hm, ↓reduceIte]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hhalf : Complex.exp (((1 / 2 : ℝ) : ℂ) * c) =
        Complex.exp ((((-1 / 2 : ℝ) : ℂ) * c)) := by
      have hpos : ((1 / 2 : ℝ) : ℂ) * c = (((m : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
        simp only [c]; push_cast; ring
      have hneg : ((-1 / 2 : ℝ) : ℂ) * c = ((((-m : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
        simp only [c]; push_cast; ring
      rw [hpos, hneg, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
        Real.sin_int_mul_pi m, Real.sin_int_mul_pi (-m)]
      have hcos : Real.cos (((-m : ℤ) : ℝ) * Real.pi) = Real.cos ((m : ℝ) * Real.pi) := by
        push_cast
        rw [neg_mul, Real.cos_neg]
      rw [hcos]
    simp only [F, hhalf, sub_self]

noncomputable def fullIntegral (X n : ℕ) : ℝ :=
  (∫ b in (-1 / 2 : ℝ)..(1 / 2 : ℝ), VX X b ^ 2 * Efn (-(n : ℝ) * b)).re

noncomputable def truncIntegral (X n : ℕ) (W : ℝ) : ℝ :=
  (∫ b in (-W)..W, VX X b ^ 2 * Efn (-(n : ℝ) * b)).re

lemma fullIntegral_eq_conv {X n : ℕ} (hnX : n ≤ X) :
    fullIntegral X n = ∑ j ∈ Finset.range (n + 1), wX X j * wX X (n - j) := by
  let I := Finset.range (X + 1)
  let term : ℕ → ℕ → ℝ → ℂ := fun j k b =>
    ((wX X j * wX X k : ℝ) : ℂ) * Efn ((((j : ℤ) + (k : ℤ) - (n : ℤ) : ℤ) : ℝ) * b)
  have hcont_term : ∀ j k : ℕ, Continuous (term j k) := fun j k =>
    continuous_const.mul (continuous_Efn_mul _)
  have hexpand : ∀ b : ℝ, VX X b ^ 2 * Efn (-(n : ℝ) * b) =
      ∑ j ∈ I, ∑ k ∈ I, term j k b := by
    intro b
    unfold VX
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [term]
    have he : Efn ((j : ℝ) * b) * Efn ((k : ℝ) * b) * Efn (-(n : ℝ) * b) =
        Efn ((((j : ℤ) + (k : ℤ) - (n : ℤ) : ℤ) : ℝ) * b) := by
      rw [← Efn_add, ← Efn_add]
      congr 1
      push_cast
      ring
    have hring : (((wX X j : ℂ) * Efn ((j : ℝ) * b)) * ((wX X k : ℂ) * Efn ((k : ℝ) * b))) *
        Efn (-(n : ℝ) * b) =
        ((wX X j : ℂ) * (wX X k : ℂ)) *
          (Efn ((j : ℝ) * b) * Efn ((k : ℝ) * b) * Efn (-(n : ℝ) * b)) := by ring
    rw [hring, he, ← Complex.ofReal_mul]
  have hint_sum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℂ),
      (∀ m ∈ s, Continuous (f m)) →
      (∫ b in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∑ m ∈ s, f m b) =
        ∑ m ∈ s, ∫ b in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f m b := by
    intro s f hf
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have ha_i : IntervalIntegrable (f a) volume (-1 / 2) (1 / 2) :=
        (hf a (Finset.mem_insert_self _ _)).intervalIntegrable _ _
      have hs_i : IntervalIntegrable (fun b => ∑ m ∈ s, f m b) volume (-1 / 2) (1 / 2) :=
        (continuous_sum_finset s f fun m hm => hf m (Finset.mem_insert_of_mem hm)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add ha_i hs_i,
        ih fun m hm => hf m (Finset.mem_insert_of_mem hm)]
  have hcalc : (∫ b in (-1 / 2 : ℝ)..(1 / 2 : ℝ), VX X b ^ 2 * Efn (-(n : ℝ) * b)) =
      ((∑ j ∈ Finset.range (n + 1), wX X j * wX X (n - j) : ℝ) : ℂ) := by
    simp_rw [hexpand]
    rw [hint_sum I _ fun j _ => continuous_sum_finset I _ fun k _ => hcont_term j k]
    have hrow : ∀ j ∈ I,
        (∫ b in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∑ k ∈ I, term j k b) =
          if j ≤ n then ((wX X j * wX X (n - j) : ℝ) : ℂ) else 0 := by
      intro j _
      rw [hint_sum I _ fun k _ => hcont_term j k]
      have hterm : ∀ k ∈ I,
          (∫ b in (-1 / 2 : ℝ)..(1 / 2 : ℝ), term j k b) =
            if j + k = n then ((wX X j * wX X k : ℝ) : ℂ) else 0 := by
        intro k _
        dsimp only [term]
        rw [intervalIntegral.integral_const_mul, hint_Efn_int]
        have heq : (((j : ℤ) + (k : ℤ) - (n : ℤ) : ℤ) = 0) ↔ j + k = n := by omega
        by_cases hjk : j + k = n
        · rw [ite_eq_left (heq.mpr hjk), ite_eq_left hjk, mul_one]
        · rw [ite_eq_right (mt heq.mp hjk), ite_eq_right hjk, mul_zero]
      rw [Finset.sum_congr rfl hterm]
      by_cases hjn : j ≤ n
      · rw [ite_eq_left hjn]
        have hmem : n - j ∈ I := Finset.mem_range.mpr (by omega)
        have hrew : ∀ k ∈ I,
            (if j + k = n then ((wX X j * wX X k : ℝ) : ℂ) else 0) =
              if k = n - j then ((wX X j * wX X (n - j) : ℝ) : ℂ) else 0 := by
          intro k _
          by_cases hk : k = n - j
          · subst hk
            rw [ite_eq_left (by omega), ite_eq_left rfl]
          · rw [ite_eq_right (by omega), ite_eq_right hk]
        rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq' I (n - j)]
        simp [hmem]
      · rw [ite_eq_right hjn]
        apply Finset.sum_eq_zero
        intro k _
        rw [ite_eq_right (by omega)]
    rw [Finset.sum_congr rfl hrow]
    have hsub : Finset.range (n + 1) ⊆ I := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · push_cast
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ite_eq_left hjn]
    · intro j _ hnot
      have hgt : ¬ j ≤ n := fun hle => hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      rw [ite_eq_right hgt]
  unfold fullIntegral
  rw [hcalc, Complex.ofReal_re]

lemma fullIntegral_lower {X n : ℕ} (hX : 40 ≤ X) (hn : n ∈ Finset.Ioc (X / 2) X) :
    (X : ℝ) / 5 ≤ fullIntegral X n := by
  obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
  rw [fullIntegral_eq_conv hn2]
  let J := Finset.Icc (X / 8 + 1) (3 * X / 8)
  have hsub : J ⊆ Finset.range (n + 1) := by
    intro j hj
    have hj2 := (Finset.mem_Icc.mp hj).2
    exact Finset.mem_range.mpr (by omega)
  have hsum_le : ∑ j ∈ J, (1 : ℝ) ≤ ∑ j ∈ Finset.range (n + 1), wX X j * wX X (n - j) := by
    calc
      ∑ j ∈ J, (1 : ℝ) = ∑ j ∈ J, wX X j * wX X (n - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨hjlo, hjhi⟩ := Finset.mem_Icc.mp hj
        have hw1 : wX X j = 1 := wX_eq_one (by omega) (by omega) (by omega)
        have hw2 : wX X (n - j) = 1 := wX_eq_one (by omega) (by omega) (by omega)
        rw [hw1, hw2, one_mul]
      _ ≤ ∑ j ∈ Finset.range (n + 1), wX X j * wX X (n - j) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
          mul_nonneg (wX_nonneg X j) (wX_nonneg X (n - j))
  have hcard : X ≤ 5 * J.card := by
    dsimp only [J]
    rw [Nat.card_Icc]
    omega
  have hcardR : (X : ℝ) / 5 ≤ ∑ _j ∈ J, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, div_le_iff₀ (by norm_num : (0 : ℝ) < 5)]
    have hR : (X : ℝ) ≤ 5 * (J.card : ℝ) := by exact_mod_cast hcard
    linarith
  exact hcardR.trans hsum_le

lemma vx_abel_identity {X : ℕ} (hX : 1 ≤ X) (b : ℝ) :
    (1 - Efn b) * VX X b =
      ∑ m ∈ Finset.range X, ((wX X (m + 1) - wX X m : ℝ) : ℂ) * Efn (((m + 1 : ℕ) : ℝ) * b) := by
  have hs1 : ∑ m ∈ Finset.range X, (wX X (m + 1) : ℂ) * Efn (((m + 1 : ℕ) : ℝ) * b) = VX X b := by
    unfold VX
    rw [Finset.sum_range_succ' (fun m => (wX X m : ℂ) * Efn ((m : ℝ) * b)) X]
    rw [wX_zero X]
    simp
  have hs2 : ∑ m ∈ Finset.range X, (wX X m : ℂ) * Efn (((m + 1 : ℕ) : ℝ) * b) = Efn b * VX X b := by
    unfold VX
    rw [Finset.sum_range_succ (fun m => (wX X m : ℂ) * Efn ((m : ℝ) * b)) X]
    rw [wX_self hX]
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have he : Efn (((m + 1 : ℕ) : ℝ) * b) = Efn b * Efn ((m : ℝ) * b) := by
      rw [← Efn_add]
      congr 1
      push_cast
      ring
    rw [he]
    ring
  calc
    (1 - Efn b) * VX X b = 1 * VX X b - Efn b * VX X b := sub_mul 1 (Efn b) (VX X b)
    _ = VX X b - Efn b * VX X b := by rw [one_mul]
    _ = (∑ m ∈ Finset.range X, (wX X (m + 1) : ℂ) * Efn (((m + 1 : ℕ) : ℝ) * b)) -
          ∑ m ∈ Finset.range X, (wX X m : ℂ) * Efn (((m + 1 : ℕ) : ℝ) * b) := by
            rw [hs1, hs2]
    _ = ∑ m ∈ Finset.range X,
          ((wX X (m + 1) - wX X m : ℝ) : ℂ) * Efn (((m + 1 : ℕ) : ℝ) * b) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun m _ => ?_
            push_cast
            ring

lemma norm_one_sub_Efn_ge {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) :
    4 * b ≤ ‖1 - Efn b‖ := by
  have hsin_lb : 2 * b ≤ Real.sin (Real.pi * b) := by
    have h1 : 0 ≤ Real.pi * b := by positivity
    have h2 : Real.pi * b ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin h1 h2
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    calc
      2 * b = 2 / Real.pi * (Real.pi * b) := by field_simp [hpi_ne]
      _ ≤ Real.sin (Real.pi * b) := hsin
  have hnormSq : ‖1 - Efn b‖ ^ 2 = 4 * (Real.sin (Real.pi * b)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Efn, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      Complex.exp_ofReal_mul_I, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, mul_one, zero_add, zero_sub]
    have hcos2 : Real.cos (2 * Real.pi * b) = 1 - 2 * (Real.sin (Real.pi * b)) ^ 2 := by
      have h := Real.cos_two_mul (Real.pi * b)
      rw [show 2 * (Real.pi * b) = 2 * Real.pi * b by ring] at h
      have hcs := Real.cos_sq_add_sin_sq (Real.pi * b)
      linarith
    have hcs2 := Real.cos_sq_add_sin_sq (2 * Real.pi * b)
    nlinarith
  have hsq : (4 * b) ^ 2 ≤ ‖1 - Efn b‖ ^ 2 := by
    rw [hnormSq]
    nlinarith [sq_nonneg (Real.sin (Real.pi * b) - 2 * b)]
  nlinarith [norm_nonneg (1 - Efn b)]

lemma norm_VX_le {X : ℕ} (hX : 1 ≤ X) {b : ℝ} (hb0 : 0 < |b|) (hb : |b| ≤ 1 / 2) :
    ‖VX X b‖ ≤ 1 / (2 * |b|) := by
  have hden : 4 * |b| ≤ ‖1 - Efn b‖ := by
    rcases le_or_gt 0 b with hbp | hbn
    · rw [abs_of_nonneg hbp] at hb ⊢
      exact norm_one_sub_Efn_ge hbp hb
    · have hb_abs : |b| = -b := abs_of_neg hbn
      rw [hb_abs] at hb ⊢
      have hconj : ‖1 - Efn b‖ = ‖1 - Efn (-b)‖ := by
        have hc : (starRingEnd ℂ) (1 - Efn (-b)) = 1 - Efn b := by
          rw [map_sub, map_one, conj_Efn, neg_neg]
        rw [← hc, RingHomIsometric.norm_map]
      rw [hconj]
      exact norm_one_sub_Efn_ge (by linarith) hb
  have hnum : ‖(1 - Efn b) * VX X b‖ ≤ 2 := by
    rw [vx_abel_identity hX b]
    calc
      ‖∑ m ∈ Finset.range X, ((wX X (m + 1) - wX X m : ℝ) : ℂ) * Efn (((m + 1 : ℕ) : ℝ) * b)‖
          ≤ ∑ m ∈ Finset.range X,
              ‖((wX X (m + 1) - wX X m : ℝ) : ℂ) * Efn (((m + 1 : ℕ) : ℝ) * b)‖ :=
            norm_sum_le _ _
      _ = ∑ m ∈ Finset.range X, |wX X (m + 1) - wX X m| := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_Efn, mul_one]
      _ ≤ 2 := wX_total_variation X
  have hmul : 4 * |b| * ‖VX X b‖ ≤ 2 := by
    calc
      4 * |b| * ‖VX X b‖ ≤ ‖1 - Efn b‖ * ‖VX X b‖ :=
          mul_le_mul_of_nonneg_right hden (norm_nonneg _)
      _ = ‖(1 - Efn b) * VX X b‖ := (norm_mul _ _).symm
      _ ≤ 2 := hnum
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma truncIntegral_diff_le {X n : ℕ} (hX : 1 ≤ X) {W : ℝ} (hW0 : 0 < W) (hW : W ≤ 1 / 2) :
    |truncIntegral X n W - fullIntegral X n| ≤ 1 / (2 * W) := by
  let g : ℝ → ℂ := fun b => VX X b ^ 2 * Efn (-(n : ℝ) * b)
  have hg_cont : Continuous g := ((continuous_VX X).pow 2).mul (continuous_Efn_mul (-(n : ℝ)))
  have hg_int : ∀ a c : ℝ, IntervalIntegrable g volume a c :=
    fun a c => hg_cont.intervalIntegrable a c
  have hinv_int : IntervalIntegrable (fun b : ℝ => 1 / (4 * b ^ 2)) volume W (1 / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hW]
    refine continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2)) ?_
    intro b hb
    have hb_ne : b ≠ 0 := ne_of_gt (lt_of_lt_of_le hW0 hb.1)
    exact mul_ne_zero four_ne_zero (pow_ne_zero 2 hb_ne)
  have hinv_eval : (∫ b in W..(1 / 2 : ℝ), (1 / (4 * b ^ 2) : ℝ)) = 1 / (4 * W) - 1 / 2 := by
    let G : ℝ → ℝ := fun b => -(1 / (4 * b))
    have hGd : ∀ b ∈ Set.uIcc W (1 / 2 : ℝ), HasDerivAt G (1 / (4 * b ^ 2)) b := by
      intro b hb
      rw [Set.uIcc_of_le hW] at hb
      have hb_ne : b ≠ 0 := ne_of_gt (lt_of_lt_of_le hW0 hb.1)
      have hm : HasDerivAt (fun x : ℝ => 4 * x) 4 b := by
        simpa using (hasDerivAt_id b).const_mul (4 : ℝ)
      have h1 : HasDerivAt (fun x : ℝ => -(4 * x)⁻¹) (-(-4 / (4 * b) ^ 2)) b :=
        (hm.inv (mul_ne_zero four_ne_zero hb_ne)).neg
      have hGeq : G = fun x : ℝ => -(4 * x)⁻¹ := by ext x; simp [G, one_div]
      have hval : -(-4 / (4 * b) ^ 2) = 1 / (4 * b ^ 2) := by field_simp [hb_ne]
      rw [hGeq, ← hval]
      exact h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd hinv_int]
    have hW_ne : W ≠ 0 := ne_of_gt hW0
    simp only [G]
    field_simp [hW_ne]
    ring
  have hpt : ∀ b : ℝ, W ≤ |b| → |b| ≤ 1 / 2 → ‖g b‖ ≤ 1 / (4 * b ^ 2) := by
    intro b hb1 hb2
    have hb0 : 0 < |b| := lt_of_lt_of_le hW0 hb1
    have hv := norm_VX_le hX hb0 hb2
    have hsq : ‖VX X b‖ ^ 2 ≤ (1 / (2 * |b|)) ^ 2 := by nlinarith [norm_nonneg (VX X b)]
    dsimp only [g]
    rw [norm_mul, norm_pow, norm_Efn, mul_one]
    calc
      ‖VX X b‖ ^ 2 ≤ (1 / (2 * |b|)) ^ 2 := hsq
      _ = 1 / (4 * b ^ 2) := by
            rw [div_pow, mul_pow, sq_abs]
            ring
  have hright : ‖∫ b in W..(1 / 2 : ℝ), g b‖ ≤ 1 / (4 * W) := by
    have hn1 : ‖∫ b in W..(1 / 2 : ℝ), g b‖ ≤ ∫ b in W..(1 / 2 : ℝ), ‖g b‖ :=
      intervalIntegral.norm_integral_le_integral_norm hW
    have hn2 : (∫ b in W..(1 / 2 : ℝ), ‖g b‖) ≤ ∫ b in W..(1 / 2 : ℝ), (1 / (4 * b ^ 2) : ℝ) := by
      refine intervalIntegral.integral_mono_on hW (hg_cont.norm.intervalIntegrable _ _) hinv_int ?_
      intro b hb
      exact hpt b (by rw [abs_of_nonneg (le_trans hW0.le hb.1)]; exact hb.1)
        (by rw [abs_of_nonneg (le_trans hW0.le hb.1)]; exact hb.2)
    linarith [hn1, hn2, hinv_eval]
  have hleft : ‖∫ b in (-1 / 2 : ℝ)..(-W), g b‖ ≤ 1 / (4 * W) := by
    have hn1 : ‖∫ b in (-1 / 2 : ℝ)..(-W), g b‖ ≤ ∫ b in (-1 / 2 : ℝ)..(-W), ‖g b‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith)
    have hcomp : (∫ b in (-1 / 2 : ℝ)..(-W), ‖g b‖) = ∫ b in W..(1 / 2 : ℝ), ‖g (-b)‖ := by
      have hc := intervalIntegral.integral_comp_neg (fun b => ‖g (-b)‖) (a := -1 / 2) (b := -W)
      simp only [neg_neg] at hc
      rw [hc, show -(-1 / 2 : ℝ) = 1 / 2 by norm_num]
    have hn2 : (∫ b in W..(1 / 2 : ℝ), ‖g (-b)‖) ≤ ∫ b in W..(1 / 2 : ℝ), (1 / (4 * b ^ 2) : ℝ) := by
      refine intervalIntegral.integral_mono_on hW
        ((hg_cont.comp continuous_neg).norm.intervalIntegrable _ _) hinv_int ?_
      intro b hb
      have hb_pos : 0 ≤ b := le_trans hW0.le hb.1
      have hba : |-b| = b := by rw [abs_neg, abs_of_nonneg hb_pos]
      have hp := hpt (-b) (by rw [hba]; exact hb.1) (by rw [hba]; exact hb.2)
      simpa using hp
    linarith [hn1, hcomp, hn2, hinv_eval]
  have hsp1 : (∫ b in (-1 / 2 : ℝ)..(-W), g b) + (∫ b in (-W)..(1 / 2 : ℝ), g b) =
      ∫ b in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g b :=
    intervalIntegral.integral_add_adjacent_intervals (hg_int _ _) (hg_int _ _)
  have hsp2 : (∫ b in (-W)..W, g b) + (∫ b in W..(1 / 2 : ℝ), g b) =
      ∫ b in (-W)..(1 / 2 : ℝ), g b :=
    intervalIntegral.integral_add_adjacent_intervals (hg_int _ _) (hg_int _ _)
  have hdiff : (∫ b in (-W)..W, g b) - (∫ b in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g b) =
      -((∫ b in (-1 / 2 : ℝ)..(-W), g b) + (∫ b in W..(1 / 2 : ℝ), g b)) := by
    rw [← hsp1, ← hsp2]
    ring
  unfold truncIntegral fullIntegral
  have hre : ((∫ b in (-W)..W, g b).re - (∫ b in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g b).re) =
      ((∫ b in (-W)..W, g b) - (∫ b in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g b)).re :=
    (Complex.sub_re _ _).symm
  rw [hre, hdiff]
  calc
    |(-((∫ b in (-1 / 2 : ℝ)..(-W), g b) + (∫ b in W..(1 / 2 : ℝ), g b))).re|
        ≤ ‖-((∫ b in (-1 / 2 : ℝ)..(-W), g b) + (∫ b in W..(1 / 2 : ℝ), g b))‖ :=
          Complex.abs_re_le_norm _
    _ = ‖(∫ b in (-1 / 2 : ℝ)..(-W), g b) + (∫ b in W..(1 / 2 : ℝ), g b)‖ := norm_neg _
    _ ≤ ‖∫ b in (-1 / 2 : ℝ)..(-W), g b‖ + ‖∫ b in W..(1 / 2 : ℝ), g b‖ := norm_add_le _ _
    _ ≤ 1 / (4 * W) + 1 / (4 * W) := add_le_add hleft hright
    _ = 1 / (2 * W) := by ring

/-! ### Section 3: Ramanujan Sums, Multiplicative Singularity Floor, and Subpower Bounds -/

def unitsBelow (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun a => Nat.Coprime a m)

lemma unitsBelow_card (m : ℕ) : (unitsBelow m).card = m.totient := by
  unfold unitsBelow
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right (fun _ => Nat.coprime_comm)

noncomputable def ram (q h : ℕ) : ℂ :=
  ∑ a ∈ unitsBelow q, Efn ((h : ℝ) * (a : ℝ) / (q : ℝ))

noncomputable def phaseMod (m h a : ℕ) : ℂ :=
  Efn ((h : ℝ) * (a : ℝ) / (m : ℝ))

lemma phaseMod_char (m h a : ℕ) [NeZero m] :
    phaseMod m h a = ZMod.stdAddChar ((h : ZMod m) * (a : ZMod m)) := by
  have ch := ZMod.stdAddChar_coe (N := m) ((h * a : ℕ) : ℤ)
  push_cast at ch
  rw [ch]
  unfold phaseMod Efn
  push_cast
  congr 1
  ring

lemma phaseMod_mod (m h a : ℕ) [NeZero m] :
    phaseMod m h (Nat.mod a m) = phaseMod m h a := by
  change phaseMod m h (a % m) = phaseMod m h a
  simp only [phaseMod_char, ZMod.natCast_mod]

lemma phaseMod_pair (q r h a b : ℕ) (hq : 0 < q) (hr : 0 < r) :
    phaseMod (q * r) h (Nat.mod (r * a + q * b) (q * r)) =
      phaseMod q h a * phaseMod r h b := by
  have : NeZero (q * r) := ⟨Nat.ne_of_gt (Nat.mul_pos hq hr)⟩
  rw [phaseMod_mod]
  unfold phaseMod Efn
  rw [← Complex.exp_add]
  congr 1
  push_cast
  have qnz : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have rnz : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

lemma ram_mul {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hc : q.Coprime r) (h : ℕ) :
    ram (q * r) h = ram q h * ram r h := by
  unfold ram
  let combine (x : ℕ × ℕ) := Nat.mod (r * x.1 + q * x.2) (q * r)
  let pairs := unitsBelow q ×ˢ unitsBelow r
  have member {m a : ℕ} : a ∈ unitsBelow m ↔ a < m ∧ Nat.Coprime a m := by
    simp only [unitsBelow, Finset.mem_filter, Finset.mem_range]
  have maps : pairs.image combine ⊆ unitsBelow (q * r) := by
    intro z hz
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    apply member.mpr
    refine ⟨Nat.mod_lt _ (Nat.mul_pos hq hr), ?_⟩
    change Nat.gcd ((r * a + q * b) % (q * r)) (q * r) = 1
    rw [← Nat.gcd_rec]
    change Nat.Coprime (q * r) (r * a + q * b)
    apply Nat.coprime_mul_iff_left.mpr
    constructor
    · rw [Nat.coprime_add_mul_left_right]
      exact hc.mul_right (member.mp ha).2.symm
    · rw [add_comm, Nat.coprime_add_mul_left_right]
      exact hc.symm.mul_right (member.mp hb).2.symm
  have injective : Set.InjOn combine (↑pairs) := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hc1, hd⟩ := Finset.mem_product.mp hcd
    have congruence : r * a + q * b ≡ r * c + q * d [MOD q * r] := he
    apply Prod.ext
    · have hmod := congruence.of_dvd (dvd_mul_right q r)
      have reduced : r * a ≡ r * c [MOD q] := by
        simpa only [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod] using hmod
      exact (Nat.ModEq.cancel_left_of_coprime hc reduced).eq_of_lt_of_lt
        (member.mp ha).1 (member.mp hc1).1
    · have hmod := congruence.of_dvd (dvd_mul_left r q)
      have reduced : q * b ≡ q * d [MOD r] := by
        simpa only [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] using hmod
      exact (Nat.ModEq.cancel_left_of_coprime hc.symm reduced).eq_of_lt_of_lt
        (member.mp hb).1 (member.mp hd).1
  have covers : pairs.image combine = unitsBelow (q * r) := by
    apply Finset.eq_of_subset_of_card_le maps
    rw [Finset.card_image_of_injOn injective, unitsBelow_card, Nat.totient_mul hc]
    simp only [pairs, Finset.card_product, unitsBelow_card]
    exact le_rfl
  change ∑ a ∈ unitsBelow (q * r), phaseMod (q * r) h a =
    (∑ a ∈ unitsBelow q, phaseMod q h a) * (∑ b ∈ unitsBelow r, phaseMod r h b)
  rw [← covers, Finset.sum_image injective, Finset.sum_mul_sum, ← Finset.sum_product']
  exact Finset.sum_congr rfl fun x _ => phaseMod_pair q r h x.1 x.2 hq hr

lemma ram_primePower (p j h : ℕ) (hp : p.Prime) :
    ram (p ^ (j + 1)) h = (if p ^ (j + 1) ∣ h then ((p ^ (j + 1) : ℕ) : ℂ) else 0) -
      (if p ^ j ∣ h then ((p ^ j : ℕ) : ℂ) else 0) := by
  have full (q : ℕ) (hq : 0 < q) :
      ∑ a ∈ Finset.range q, Efn ((h : ℝ) * (a : ℝ) / (q : ℝ)) =
        if q ∣ h then (q : ℂ) else 0 := by
    have : NeZero q := ⟨hq.ne'⟩
    calc
      _ = ∑ x : ZMod q, ZMod.stdAddChar ((h : ZMod q) * x) := by
        apply Finset.sum_bij (fun (a : ℕ) _ => (a : ZMod q))
        · intro a _; exact Finset.mem_univ _
        · intro a ha b hb hab
          simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
            ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] using congrArg ZMod.val hab
        · intro x _
          exact ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
        · intro a _
          have cast_eq : (h : ZMod q) * a = ((h * a : ℕ) : ℤ) := by push_cast; rfl
          rw [cast_eq, ZMod.stdAddChar_coe]
          unfold Efn
          congr 1
          push_cast
          ring
      _ = _ := by
        by_cases hd : q ∣ h
        · have hz : (h : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff h q).mpr hd
          simp [hd, hz, ZMod.card]
        · have hz : (h : ZMod q) ≠ 0 := fun hz => hd ((ZMod.natCast_eq_zero_iff h q).mp hz)
          rw [ite_eq_right hd]
          exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hz)
  let m := p ^ j
  have hm : 0 < m := pow_pos hp.pos _
  let mult := (Finset.range m).image (fun b => p * b)
  have hsub : mult ⊆ Finset.range (p ^ (j + 1)) := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_range, pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hb) hp.pos
  have hfilter : unitsBelow (p ^ (j + 1)) = Finset.range (p ^ (j + 1)) \ mult := by
    unfold unitsBelow
    rw [Finset.sdiff_eq_filter]
    apply Finset.filter_congr
    intro a ha
    rw [Nat.coprime_pow_right_iff (Nat.succ_pos j), Nat.coprime_comm, hp.coprime_iff_not_dvd]
    apply not_congr
    constructor
    · rintro ⟨b, rfl⟩
      apply Finset.mem_image.mpr
      refine ⟨b, Finset.mem_range.mpr ?_, rfl⟩
      rw [Finset.mem_range, pow_succ'] at ha
      exact (Nat.mul_lt_mul_left hp.pos).mp ha
    · intro ha'
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha'
      exact dvd_mul_right _ _
  have removed : ∑ a ∈ mult, Efn ((h : ℝ) * (a : ℝ) / ((p ^ (j + 1) : ℕ) : ℝ)) =
      ∑ b ∈ Finset.range m, Efn ((h : ℝ) * (b : ℝ) / (m : ℝ)) := by
    rw [show mult = (Finset.range m).image (fun b => p * b) from rfl,
      Finset.sum_image (mul_right_injective₀ hp.ne_zero).injOn]
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    rw [pow_succ']
    push_cast
    dsimp [m]
    push_cast
    field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast hp.ne_zero]
  unfold ram
  rw [hfilter, ← full _ (pow_pos hp.pos (j + 1)), ← full _ hm, ← removed]
  exact eq_sub_of_add_eq (Finset.sum_sdiff hsub)

lemma ram_one (h : ℕ) : ram 1 h = 1 := by simp [ram, unitsBelow, Efn]

lemma ram_prime {p : ℕ} (hp : p.Prime) (h : ℕ) :
    ram p h = (if p ∣ h then (p : ℂ) else 0) - 1 := by
  simpa using ram_primePower p 0 h hp

lemma conj_ram_eq_neg_sum (q n : ℕ) :
    (starRingEnd ℂ) (ram q n) =
      ∑ a ∈ unitsBelow q, Efn (-(n : ℝ) * (a : ℝ) / (q : ℝ)) := by
  unfold ram
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [conj_Efn]
  congr 1
  ring

noncomputable def localCoeff (p n : ℕ) : ℝ :=
  if p ∣ n then 1 / ((p : ℝ) - 1) else -(1 / ((p : ℝ) - 1) ^ 2)

noncomputable def arithWeight (q n : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 2 * (starRingEnd ℂ) (ram q n)

lemma arithWeight_one (n : ℕ) : arithWeight 1 n = 1 := by
  simp [arithWeight, ram_one]

lemma arithWeight_mul {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hc : q.Coprime r) (n : ℕ) :
    arithWeight (q * r) n = arithWeight q n * arithWeight r n := by
  unfold arithWeight
  have hm : ArithmeticFunction.moebius (q * r) =
      ArithmeticFunction.moebius q * ArithmeticFunction.moebius r :=
    ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
      ArithmeticFunction.isMultiplicative_moebius hc
  rw [hm, ram_mul hq hr hc, Nat.totient_mul hc]
  push_cast
  rw [map_mul]
  ring

lemma arithWeight_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    arithWeight p n = (localCoeff p n : ℂ) := by
  unfold arithWeight
  rw [ArithmeticFunction.moebius_apply_prime hp, ram_prime hp,
    Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hne : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  by_cases hd : p ∣ n <;> simp [localCoeff, hd] <;> field_simp

lemma arithWeight_not_squarefree {q : ℕ} (n : ℕ) (hs : ¬ Squarefree q) :
    arithWeight q n = 0 := by
  unfold arithWeight
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
  simp

lemma arithWeight_prime_prod (n : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    arithWeight (∏ p ∈ s, p) n = ((∏ p ∈ s, localCoeff p n : ℝ) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [arithWeight_one]
  | @insert p s hp ih =>
    have hprime := hs p (Finset.mem_insert_self _ _)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hprime (hs' r hr)).mpr fun he => hp (he ▸ hr)
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      arithWeight_mul hprime.pos (Finset.prod_pos fun r hr => (hs' r hr).pos) hcop,
      arithWeight_prime hprime, ih hs', Complex.ofReal_mul]

lemma arithWeight_im_zero (q n : ℕ) : (arithWeight q n).im = 0 := by
  by_cases hsq : Squarefree q
  · have hprod := Nat.prod_primeFactors_of_squarefree hsq
    have hpr : ∀ p ∈ q.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hc := arithWeight_prime_prod n q.primeFactors hpr
    rw [hprod] at hc
    rw [hc, Complex.ofReal_im]
  · rw [arithWeight_not_squarefree n hsq, Complex.zero_im]

lemma arithWeight_eq_re (q n : ℕ) :
    arithWeight q n = ((arithWeight q n).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [arithWeight_im_zero q n]

noncomputable def badFactor (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1) ^ 2

lemma badFactor_nonneg (p : ℕ) : 0 ≤ badFactor p := by unfold badFactor; positivity

lemma tail_telescope (m : ℕ) :
    ∏ p ∈ Finset.range (m + 5), (if 5 ≤ p then 1 + badFactor p else 1) ≤
      4 * ((m : ℝ) + 3) / (3 * ((m : ℝ) + 4)) := by
  induction m with
  | zero =>
    have h : ∏ p ∈ Finset.range (0 + 5), (if 5 ≤ p then 1 + badFactor p else 1) = 1 :=
      Finset.prod_eq_one fun p hp => ite_eq_right (Nat.not_le.mpr (Finset.mem_range.mp hp))
    norm_num [h]
  | succ m ih =>
    rw [show m.succ + 5 = (m + 5) + 1 by omega, Finset.prod_range_succ,
      ite_eq_left (show 5 ≤ m + 5 by omega)]
    apply (mul_le_mul_of_nonneg_right ih (by linarith [badFactor_nonneg (m + 5)])).trans
    unfold badFactor
    push_cast
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 : 0 < (m : ℝ) + 4 := by linarith
    have h2 : 0 < (m : ℝ) + 1 + 4 := by linarith
    rw [show (m : ℝ) + 5 - 1 = m + 4 by ring]
    field_simp
    nlinarith only [hm]

lemma product_tail_le {s : Finset ℕ} (hs : ∀ p ∈ s, 5 ≤ p) :
    ∏ p ∈ s, (1 + badFactor p) ≤ 4 / 3 := by
  let m := s.sup id
  have hsub : s ⊆ Finset.range (m + 5) := by
    intro p hp
    have hp_le : p ≤ m := by simpa using Finset.le_sup (f := id) hp
    exact Finset.mem_range.mpr (by omega)
  calc
    _ = ∏ p ∈ s, (if 5 ≤ p then 1 + badFactor p else 1) :=
      Finset.prod_congr rfl fun p hp => (ite_eq_left (hs p hp)).symm
    _ ≤ ∏ p ∈ Finset.range (m + 5), (if 5 ≤ p then 1 + badFactor p else 1) := by
      refine Finset.prod_le_prod_of_subset_of_one_le₀ hsub ?_ ?_
      · intro i _; split_ifs <;> linarith [badFactor_nonneg i]
      · intro i _ _; split_ifs <;> linarith [badFactor_nonneg i]
    _ ≤ _ := tail_telescope m
    _ ≤ 4 / 3 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      linarith

lemma product_bad_factors {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) :
    ∏ p ∈ s, (1 + badFactor p) ≤ 5 / 3 := by
  have hrest : ∀ p ∈ s.erase 3, 5 ≤ p := by
    intro p hp
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    obtain ⟨hprime, hpos⟩ := hs p hmem
    have hfour : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hprime
    omega
  have hsub : s ⊆ insert 3 (s.erase 3) := by intro p hp; by_cases p = 3 <;> simp_all
  calc
    _ ≤ ∏ p ∈ insert 3 (s.erase 3), (1 + badFactor p) :=
      Finset.prod_le_prod_of_subset_of_one_le₀ hsub
        (fun p _ => by linarith [badFactor_nonneg p])
        (fun p _ _ => by linarith [badFactor_nonneg p])
    _ = (5 / 4) * ∏ p ∈ s.erase 3, (1 + badFactor p) := by
      rw [Finset.prod_insert (Finset.notMem_erase _ _)]
      congr 1
      norm_num [badFactor]
    _ ≤ (5 / 4) * (4 / 3) := mul_le_mul_of_nonneg_left (product_tail_le hrest) (by norm_num)
    _ = 5 / 3 := by norm_num

lemma negative_factors_lower {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 2 < p)
    (U : ℕ → ℝ) (hnonneg : ∀ k, 0 ≤ U k) (hmono : ∀ i j, 0 < i → i ≤ j → U j ≤ U i)
    {d : ℕ} (hd : 0 < d) :
    U d / 3 ≤ ∑ t ∈ s.powerset, (∏ p ∈ t, -badFactor p) * U (d * ∏ p ∈ t, p) := by
  let P := s.powerset.erase ∅
  have hempty : ∅ ∈ s.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have hrest : (∑ t ∈ P, ∏ p ∈ t, badFactor p) + 1 ≤ 5 / 3 := by
    have h := Finset.prod_one_add (f := badFactor) s
    rw [← Finset.sum_erase_add _ _ hempty] at h
    simp only [Finset.prod_empty] at h
    rw [← h]
    exact product_bad_factors hs
  have hterm (t : Finset ℕ) (ht : t ∈ P) :
      -(U d * ∏ p ∈ t, badFactor p) ≤ (∏ p ∈ t, -badFactor p) * U (d * ∏ p ∈ t, p) := by
    have ht' : t ⊆ s := Finset.mem_powerset.mp (Finset.mem_erase.mp ht).2
    have hprod : 0 < ∏ p ∈ t, p := Finset.prod_pos fun p hp => (hs p (ht' hp)).1.pos
    have hle := hmono d (d * ∏ p ∈ t, p) hd (Nat.le_mul_of_pos_right d hprod)
    apply (abs_le.mp ?_).1
    rw [abs_mul, abs_of_nonneg (hnonneg _), Finset.abs_prod]
    simp_rw [abs_neg, abs_of_nonneg (badFactor_nonneg _)]
    rw [mul_comm (U d)]
    exact mul_le_mul_of_nonneg_left hle (Finset.prod_nonneg fun _ _ => badFactor_nonneg _)
  have low := Finset.sum_le_sum hterm
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum] at low
  have cap := mul_le_mul_of_nonneg_left
    (show (∑ t ∈ P, ∏ p ∈ t, badFactor p) ≤ 2 / 3 by linarith) (hnonneg d)
  rw [← Finset.sum_erase_add _ _ hempty]
  simp only [Finset.prod_empty, mul_one, one_mul]
  dsimp only [P] at low cap
  linarith

lemma reindex_denominators (Q n : ℕ) (U : ℕ → ℝ) (hcut : ∀ q, Q < q → U q = 0) :
    (∑ q ∈ Finset.Icc 1 Q, (arithWeight q n).re * U q) =
      ∑ t ∈ ((Finset.range (Q + 1)).filter Nat.Prime).powerset,
        (∏ p ∈ t, localCoeff p n) * U (∏ p ∈ t, p) := by
  classical
  let P := (Finset.range (Q + 1)).filter Nat.Prime
  have hprime {t : Finset ℕ} (ht : t ∈ P.powerset) : ∀ p ∈ t, p.Prime :=
    fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp ht hp)).2
  symm
  apply Finset.sum_bij_ne_zero (fun t _ _ => ∏ p ∈ t, p)
  · intro t ht hnz
    exact Finset.mem_Icc.mpr ⟨Finset.prod_pos fun p hp => (hprime ht p hp).pos,
      le_of_not_gt fun h => hnz (by rw [hcut _ h, mul_zero])⟩
  · intro s hs _ t ht _ he
    exact (Nat.primeFactors_prod (hprime hs)).symm.trans
      ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (hprime ht)))
  · intro q hq hnz
    have hq' := Finset.mem_Icc.mp hq
    have hsq : Squarefree q := by
      by_contra hh
      exact hnz (by rw [arithWeight_not_squarefree n hh]; simp)
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    have hsub : q.primeFactors ∈ P.powerset := by
      apply Finset.mem_powerset.mpr
      intro p hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hq'.2)),
          Nat.prime_of_mem_primeFactors hp⟩
    have hc := arithWeight_prime_prod n q.primeFactors (hprime hsub)
    rw [hprod] at hc
    exact ⟨q.primeFactors, hsub,
      fun hh => hnz (by rw [hprod] at hh; simpa only [hc, Complex.ofReal_re] using hh), hprod⟩
  · intro t ht _
    rw [arithWeight_prime_prod n t (hprime ht), Complex.ofReal_re]

lemma signed_powerset_floor (n : ℕ) (U : ℕ → ℝ) (hnonneg : ∀ k, 0 ≤ U k)
    (hmono : ∀ i j, 0 < i → i ≤ j → U j ≤ U i)
    (B G : Finset ℕ) (hB : ∀ p ∈ B, (p.Prime ∧ 2 < p) ∧ ¬ p ∣ n)
    (hG : ∀ p ∈ G, p.Prime ∧ p ∣ n) (d : ℕ) (hd : 0 < d) :
    U d / 3 ≤ ∑ t ∈ (G ∪ B).powerset,
      (∏ p ∈ t, localCoeff p n) * U (d * ∏ p ∈ t, p) := by
  classical
  induction G using Finset.induction_on generalizing d with
  | empty =>
    rw [Finset.empty_union]
    apply (negative_factors_lower (fun p hp => (hB p hp).1) U hnonneg hmono hd).trans
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro t ht
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    simp [localCoeff, badFactor, (hB p (Finset.mem_powerset.mp ht hp)).2]
  | @insert p G hp ih =>
    have hp' := hG p (Finset.mem_insert_self _ _)
    have hG' : ∀ r ∈ G, r.Prime ∧ r ∣ n := fun r hr => hG _ (Finset.mem_insert_of_mem hr)
    have hpB : p ∉ B := fun h => (hB p h).2 hp'.2
    have hpGB : p ∉ G ∪ B := by simp [hp, hpB]
    have hsign : 0 ≤ localCoeff p n := by
      have h : (1 : ℝ) < p := by exact_mod_cast hp'.1.one_lt
      simp [localCoeff, hp'.2, le_of_lt h]
    rw [Finset.insert_union, Finset.sum_powerset_insert hpGB]
    have hsecond : 0 ≤ ∑ t ∈ (G ∪ B).powerset, (∏ r ∈ insert p t, localCoeff r n) *
        U (d * ∏ r ∈ insert p t, r) := by
      calc
        0 ≤ localCoeff p n * (∑ t ∈ (G ∪ B).powerset, (∏ r ∈ t, localCoeff r n) *
            U (d * p * ∏ r ∈ t, r)) :=
          mul_nonneg hsign ((div_nonneg (hnonneg _) (by norm_num)).trans
            (ih hG' _ (Nat.mul_pos hd hp'.1.pos)))
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t ht
          have hpt : p ∉ t := fun h => hpGB (Finset.mem_powerset.mp ht h)
          rw [Finset.prod_insert hpt, Finset.prod_insert hpt, ← mul_assoc d,
            mul_assoc (localCoeff p n)]
    linarith [ih hG' d hd]

lemma singular_sum_floor {Q n : ℕ} (hQ : 1 ≤ Q) (hn : Even n) :
    (1 / 3 : ℝ) ≤ ∑ q ∈ Finset.Icc 1 Q, (arithWeight q n).re := by
  classical
  let U : ℕ → ℝ := fun q => if q ≤ Q then 1 else 0
  have hnonneg : ∀ q, 0 ≤ U q := fun q => by dsimp [U]; split_ifs <;> norm_num
  have hmono : ∀ i j, 0 < i → i ≤ j → U j ≤ U i := by
    intro i j _ hij
    dsimp [U]
    by_cases hj : j ≤ Q
    · rw [ite_eq_left hj, ite_eq_left (hij.trans hj)]
    · rw [ite_eq_right hj]; split_ifs <;> norm_num
  have hcut : ∀ q, Q < q → U q = 0 := fun q hq => by dsimp [U]; exact ite_eq_right (not_le.mpr hq)
  let P := (Finset.range (Q + 1)).filter Nat.Prime
  let G := P.filter (fun p => p ∣ n)
  let B := P.filter (fun p => ¬ p ∣ n)
  have hGB : G ∪ B = P := by ext p; simp [G, B]; tauto
  have hB : ∀ p ∈ B, (p.Prime ∧ 2 < p) ∧ ¬ p ∣ n := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpr := (Finset.mem_filter.mp hp'.1).2
    have hne : p ≠ 2 := fun e => hp'.2 (e ▸ even_iff_two_dvd.mp hn)
    exact ⟨⟨hpr, lt_of_le_of_ne hpr.two_le (Ne.symm hne)⟩, hp'.2⟩
  have hG : ∀ p ∈ G, p.Prime ∧ p ∣ n := fun p hp =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2, (Finset.mem_filter.mp hp).2⟩
  have h := signed_powerset_floor n U hnonneg hmono B G hB hG 1 zero_lt_one
  simp only [one_mul] at h
  rw [hGB, ← reindex_denominators Q n U hcut] at h
  have hU1 : U 1 = 1 := ite_eq_left hQ
  have hsum : ∑ q ∈ Finset.Icc 1 Q, (arithWeight q n).re * U q =
      ∑ q ∈ Finset.Icc 1 Q, (arithWeight q n).re := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
    dsimp [U]
    rw [ite_eq_left hqQ, mul_one]
  linarith [h, hU1, hsum]

/-! ### Elementary Subpower Bounds for Totient and Divisor Count -/

lemma prime_totient_rpow_lower {p : ℕ} (hp : p.Prime) :
    (if p < 5 then (1 / 2 : ℝ) else 1) * (p : ℝ) ^ (3 / 4 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
  have hp1 : 1 ≤ p := hp.one_le
  rw [Nat.cast_sub hp1, Nat.cast_one]
  by_cases hp5 : p < 5
  · rw [ite_eq_left hp5]
    have hp2 : 2 ≤ p := hp.two_le
    interval_cases p
    · norm_num
      have hpow : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = (2 : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      by_contra! hlt
      have h2gt : (2 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) := by linarith
      have h4 : (2 : ℝ) ^ (4 : ℕ) < ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) :=
        pow_lt_pow_left₀ h2gt (by norm_num) (by norm_num)
      rw [hpow] at h4
      norm_num at h4
    · norm_num
      have hpow : ((3 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = (3 : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      by_contra! hlt
      have h4gt : (4 : ℝ) < (3 : ℝ) ^ (3 / 4 : ℝ) := by linarith
      have h4 : (4 : ℝ) ^ (4 : ℕ) < ((3 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) :=
        pow_lt_pow_left₀ h4gt (by norm_num) (by norm_num)
      rw [hpow] at h4
      norm_num at h4
    · exfalso; exact (by decide : ¬ Nat.Prime 4) hp
  · rw [ite_eq_right hp5, one_mul]
    have hp5' : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hp5)
    have hpow : (((p : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ)) = (p : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    by_contra! hlt
    have h4 : ((p : ℝ) - 1) ^ (4 : ℕ) < ((p : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ hlt (by linarith) (by norm_num)
    rw [hpow] at h4
    have hu : 0 ≤ (p : ℝ) - 5 := by linarith
    have hid : ((p : ℝ) - 1) ^ (4 : ℕ) - (p : ℝ) ^ (3 : ℕ) =
        ((p : ℝ) - 5) ^ (4 : ℕ) + 15 * ((p : ℝ) - 5) ^ (3 : ℕ) +
          81 * ((p : ℝ) - 5) ^ (2 : ℕ) + 181 * ((p : ℝ) - 5) + 131 := by ring
    have hpos : 0 < ((p : ℝ) - 1) ^ (4 : ℕ) - (p : ℝ) ^ (3 : ℕ) := by
      rw [hid]
      positivity
    linarith

lemma squarefree_totient_lower {q : ℕ} (_hq : 1 ≤ q) (hsq : Squarefree q) :
    (1 / 4 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) ≤ (q.totient : ℝ) := by
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  have hpr : ∀ p ∈ q.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have htot : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (∏ p ∈ s, (if p < 5 then (1 / 2 : ℝ) else 1)) * ((∏ p ∈ s, p : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤
        ((∏ p ∈ s, p).totient : ℝ) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      have hpp := hs p (Finset.mem_insert_self _ _)
      have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
      have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
        (Nat.coprime_primes hpp (hs' r hr)).mpr fun he => hps (he ▸ hr)
      rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop,
        Nat.totient_prime hpp, Nat.cast_mul, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg _)]
      have hp_lb := prime_totient_rpow_lower hpp
      have hs_lb := ih hs'
      calc
        ((if p < 5 then (1 / 2 : ℝ) else 1) * ∏ x ∈ s, if x < 5 then (1 / 2 : ℝ) else 1) *
            ((p : ℝ) ^ (3 / 4 : ℝ) * ((∏ x ∈ s, x : ℕ) : ℝ) ^ (3 / 4 : ℝ))
            = ((if p < 5 then (1 / 2 : ℝ) else 1) * (p : ℝ) ^ (3 / 4 : ℝ)) *
                ((∏ x ∈ s, if x < 5 then (1 / 2 : ℝ) else 1) *
                  ((∏ x ∈ s, x : ℕ) : ℝ) ^ (3 / 4 : ℝ)) := by ring
        _ ≤ ((p - 1 : ℕ) : ℝ) * ((∏ x ∈ s, x).totient : ℝ) := by
              refine mul_le_mul hp_lb hs_lb ?_ (Nat.cast_nonneg _)
              exact mul_nonneg (Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num)
                (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hsmall : (1 / 4 : ℝ) ≤ ∏ p ∈ q.primeFactors, (if p < 5 then (1 / 2 : ℝ) else 1) := by
    let S5 := q.primeFactors.filter (· < 5)
    have hsub5 : S5 ⊆ ({2, 3} : Finset ℕ) := by
      intro p hp
      obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hp
      have hpp := hpr p hmem
      have hp2 := hpp.two_le
      have hp4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hpp
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hc5 : S5.card ≤ 2 := (Finset.card_le_card hsub5).trans (by decide)
    have hpeq : (∏ p ∈ q.primeFactors, (if p < 5 then (1 / 2 : ℝ) else 1)) =
        (1 / 2 : ℝ) ^ S5.card := by
      rw [← Finset.prod_filter_mul_prod_filter_not q.primeFactors (· < 5)]
      have h1 : ∏ p ∈ S5, (if p < 5 then (1 / 2 : ℝ) else 1) = (1 / 2 : ℝ) ^ S5.card := by
        calc
          _ = ∏ _p ∈ S5, (1 / 2 : ℝ) :=
            Finset.prod_congr rfl fun p hp => ite_eq_left (Finset.mem_filter.mp hp).2
          _ = (1 / 2 : ℝ) ^ S5.card := Finset.prod_const _
      have h2 : ∏ p ∈ q.primeFactors.filter (fun x => ¬ x < 5),
          (if p < 5 then (1 / 2 : ℝ) else 1) = 1 :=
        Finset.prod_eq_one fun p hp => ite_eq_right (Finset.mem_filter.mp hp).2
      dsimp only [S5] at h1
      rw [h1, h2, mul_one]
    rw [hpeq]
    interval_cases S5.card <;> norm_num
  have hmain := htot q.primeFactors hpr
  rw [hprod] at hmain
  calc
    (1 / 4 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ)
        ≤ (∏ p ∈ q.primeFactors, (if p < 5 then (1 / 2 : ℝ) else 1)) * (q : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg (Nat.cast_nonneg q) _)
    _ ≤ (q.totient : ℝ) := hmain

lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self _ _)
    have hle := hfg a (Finset.mem_insert_self _ _)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hle
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hs0 (ha0.trans hle)

lemma arithWeight_abs_le {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    |(arithWeight q n).re| ≤ 16 * (Nat.gcd q n : ℝ) / (q : ℝ) ^ (3 / 2 : ℝ) := by
  by_cases hsq : Squarefree q
  · have hprod := Nat.prod_primeFactors_of_squarefree hsq
    have hpr : ∀ p ∈ q.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hc := arithWeight_prime_prod n q.primeFactors hpr
    rw [hprod] at hc
    rw [hc, Complex.ofReal_re, Finset.abs_prod]
    have hloc : ∀ p ∈ q.primeFactors,
        |localCoeff p n| ≤ (if p ∣ n then (p : ℝ) else 1) / ((p - 1 : ℕ) : ℝ) ^ 2 := by
      intro p hp
      have hpp := hpr p hp
      have hp1 : 1 ≤ p := hpp.one_le
      unfold localCoeff
      by_cases hd : p ∣ n
      · rw [ite_eq_left hd, ite_eq_left hd, Nat.cast_sub hp1, Nat.cast_one]
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        have hpos : 0 < (p : ℝ) - 1 := by linarith
        rw [abs_of_pos (one_div_pos.mpr hpos)]
        rw [div_le_div_iff₀ hpos (pow_pos hpos 2)]
        nlinarith
      · rw [ite_eq_right hd, ite_eq_right hd, Nat.cast_sub hp1, Nat.cast_one, abs_neg]
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        have hpos : 0 < (p : ℝ) - 1 := by linarith
        rw [abs_of_pos (one_div_pos.mpr (pow_pos hpos 2))]
    have hnum_dvd : (∏ p ∈ q.primeFactors, if p ∣ n then p else 1) ∣ Nat.gcd q n := by
      apply Nat.dvd_gcd
      · have hdvd_self : ∀ s : Finset ℕ, (∏ p ∈ s, if p ∣ n then p else 1) ∣ ∏ p ∈ s, p := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert p s hps ih =>
            rw [Finset.prod_insert hps, Finset.prod_insert hps]
            refine mul_dvd_mul ?_ ih
            split_ifs <;> simp
        exact (hdvd_self q.primeFactors).trans (dvd_of_eq hprod)
      · have hcop_set : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
            (∏ p ∈ s, if p ∣ n then p else 1) ∣ n := by
          intro s hs
          induction s using Finset.induction_on with
          | empty => simp
          | @insert p s hps ih =>
            have hpp := hs p (Finset.mem_insert_self _ _)
            have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
            rw [Finset.prod_insert hps]
            by_cases hd : p ∣ n
            · rw [ite_eq_left hd]
              have hcop : p.Coprime (∏ r ∈ s, if r ∣ n then r else 1) := by
                refine Nat.coprime_prod_right_iff.mpr fun r hr => ?_
                split_ifs
                · exact (Nat.coprime_primes hpp (hs' r hr)).mpr fun he => hps (he ▸ hr)
                · exact Nat.coprime_one_right p
              exact hcop.mul_dvd_of_dvd_of_dvd hd (ih hs')
            · rw [ite_eq_right hd, one_mul]
              exact ih hs'
        exact hcop_set q.primeFactors hpr
    have hg_pos : 0 < Nat.gcd q n := Nat.gcd_pos_of_pos_right q hn
    have hnum_le : ((∏ p ∈ q.primeFactors, if p ∣ n then (p : ℝ) else 1) : ℝ) ≤ (Nat.gcd q n : ℝ) := by
      have hcast : (∏ p ∈ q.primeFactors, if p ∣ n then (p : ℝ) else 1) =
          ((∏ p ∈ q.primeFactors, if p ∣ n then p else 1 : ℕ) : ℝ) := by
        push_cast
        refine Finset.prod_congr rfl fun p _ => ?_
        split_ifs <;> simp
      rw [hcast]
      exact_mod_cast Nat.le_of_dvd hg_pos hnum_dvd
    have hden_eq : (∏ p ∈ q.primeFactors, ((p - 1 : ℕ) : ℝ) ^ 2) = (q.totient : ℝ) ^ 2 := by
      rw [Finset.prod_pow]
      congr 1
      have htot_prod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
          (∏ p ∈ s, ((p - 1 : ℕ) : ℝ)) = ((∏ p ∈ s, p).totient : ℝ) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert p s hps ih =>
          have hpp := hs p (Finset.mem_insert_self _ _)
          have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
          have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
            (Nat.coprime_primes hpp (hs' r hr)).mpr fun he => hps (he ▸ hr)
          rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop,
            Nat.totient_prime hpp, Nat.cast_mul, ih hs']
      have ht := htot_prod q.primeFactors hpr
      rwa [hprod] at ht
    have htot_lb := squarefree_totient_lower hq hsq
    have htot_sq : (1 / 16 : ℝ) * (q : ℝ) ^ (3 / 2 : ℝ) ≤ (q.totient : ℝ) ^ 2 := by
      have hr : ((q : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (q : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
        norm_num
      have h0 : 0 ≤ (1 / 4 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ) := by positivity
      have hsq2 : ((1 / 4 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ)) ^ 2 ≤ (q.totient : ℝ) ^ 2 :=
        pow_le_pow_left₀ h0 htot_lb 2
      calc
        (1 / 16 : ℝ) * (q : ℝ) ^ (3 / 2 : ℝ)
            = ((1 / 4 : ℝ) * (q : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by rw [mul_pow, hr]; norm_num
        _ ≤ (q.totient : ℝ) ^ 2 := hsq2
    have hq_pos : 0 < (q : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hq) _
    have htot_pos : 0 < (q.totient : ℝ) ^ 2 := lt_of_lt_of_le (by positivity) htot_sq
    calc
      ∏ p ∈ q.primeFactors, |localCoeff p n|
          ≤ ∏ p ∈ q.primeFactors, ((if p ∣ n then (p : ℝ) else 1) / ((p - 1 : ℕ) : ℝ) ^ 2) :=
            prod_le_prod_nonneg _ _ _ (fun _ _ => abs_nonneg _) hloc
      _ = (∏ p ∈ q.primeFactors, if p ∣ n then (p : ℝ) else 1) / (q.totient : ℝ) ^ 2 := by
            rw [Finset.prod_div_distrib, hden_eq]
      _ ≤ (Nat.gcd q n : ℝ) / (q.totient : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hnum_le (le_of_lt htot_pos)
      _ ≤ (Nat.gcd q n : ℝ) / ((1 / 16 : ℝ) * (q : ℝ) ^ (3 / 2 : ℝ)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) htot_sq
      _ = 16 * (Nat.gcd q n : ℝ) / (q : ℝ) ^ (3 / 2 : ℝ) := by ring
  · rw [arithWeight_not_squarefree n hsq, Complex.zero_re, abs_zero]
    positivity

lemma prime_pow_divisors_rpow_le {p k : ℕ} (hp : p.Prime) :
    ((k + 1 : ℕ) : ℝ) ≤ (if p < 256 then (64 : ℝ) else 1) * ((p ^ k : ℕ) : ℝ) ^ (1 / 8 : ℝ) := by
  have hrp : ((p ^ k : ℕ) : ℝ) ^ (1 / 8 : ℝ) = ((p : ℝ) ^ (1 / 8 : ℝ)) ^ k := by
    rw [Nat.cast_pow, ← Real.rpow_natCast ((p : ℝ) ^ (1 / 8 : ℝ)),
      ← Real.rpow_mul (Nat.cast_nonneg p), ← Real.rpow_natCast (p : ℝ),
      ← Real.rpow_mul (Nat.cast_nonneg p)]
    congr 1
    ring
  rw [hrp]
  by_cases hp256 : p < 256
  · rw [ite_eq_left hp256]
    have hp2 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ (p : ℝ) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp.two_le) (by norm_num)
    suffices h2 : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ≤ 64 * ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ m by
      exact (h2 k).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hp2 k) (by norm_num))
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : m < 63
      · have h1 : ((m + 1 : ℕ) : ℝ) ≤ 64 := by exact_mod_cast (by omega : m + 1 ≤ 64)
        have hbase : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 8 : ℝ) :=
          Real.one_le_rpow (by norm_num) (by norm_num)
        have hp1 : (1 : ℝ) ≤ ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ m := one_le_pow₀ hbase
        nlinarith
      · have hm8 : m - 8 < m := by omega
        have prev := ih (m - 8) hm8
        have hp8 : ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ 8 = 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hsplit : ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ m =
            ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ (m - 8) * 2 := by
          calc
            ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ m
                = ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ ((m - 8) + 8) := by rw [show m - 8 + 8 = m by omega]
            _ = ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ (m - 8) * ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ 8 := pow_add _ _ _
            _ = ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ (m - 8) * 2 := by rw [hp8]
        have hlin : ((m + 1 : ℕ) : ℝ) ≤ 2 * (((m - 8) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : m + 1 ≤ 2 * ((m - 8) + 1))
        rw [hsplit]
        linarith
  · rw [ite_eq_right hp256, one_mul]
    have hp256' : (256 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hp256)
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ (1 / 8 : ℝ) := by
      have h256 : (256 : ℝ) ^ (1 / 8 : ℝ) = 2 := by
        have : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
        rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [← h256]
      exact Real.rpow_le_rpow (by norm_num) hp256' (by norm_num)
    have hind : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih =>
        rw [pow_succ']
        have hm1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        push_cast at ih ⊢
        linarith
    exact (hind k).trans (pow_le_pow_left₀ (by norm_num) h2 k)

lemma divisors_card_subpower {n : ℕ} (hn : 1 ≤ n) :
    (n.divisors.card : ℝ) ≤ ((64 : ℝ) ^ 256) * (n : ℝ) ^ (1 / 8 : ℝ) := by
  have hmul : ∀ m : ℕ, 0 < m →
      (m.divisors.card : ℝ) ≤
        (∏ p ∈ m.primeFactors, (if p < 256 then (64 : ℝ) else 1)) * (m : ℝ) ^ (1 / 8 : ℝ) := by
    intro m hm
    induction m using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one => simp
    | prime_pow p k hp hk =>
      rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range,
        Nat.primeFactors_prime_pow hk.ne' hp, Finset.prod_singleton]
      exact prime_pow_divisors_rpow_le hp
    | coprime a b ha hb hab ia ib =>
      have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := by omega
      rw [hab.card_divisors_mul, Nat.cast_mul, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b),
        Nat.primeFactors_mul ha0 hb0, Finset.prod_union hab.disjoint_primeFactors]
      have h1 := ia (by omega)
      have h2 := ib (by omega)
      calc
        (a.divisors.card : ℝ) * (b.divisors.card : ℝ)
            ≤ ((∏ p ∈ a.primeFactors, if p < 256 then (64 : ℝ) else 1) * (a : ℝ) ^ (1 / 8 : ℝ)) *
                ((∏ p ∈ b.primeFactors, if p < 256 then (64 : ℝ) else 1) * (b : ℝ) ^ (1 / 8 : ℝ)) :=
              mul_le_mul h1 h2 (Nat.cast_nonneg _)
                (mul_nonneg (Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num)
                  (Real.rpow_nonneg (Nat.cast_nonneg a) _))
        _ = ((∏ p ∈ a.primeFactors, if p < 256 then (64 : ℝ) else 1) *
              (∏ p ∈ b.primeFactors, if p < 256 then (64 : ℝ) else 1)) *
              ((a : ℝ) ^ (1 / 8 : ℝ) * (b : ℝ) ^ (1 / 8 : ℝ)) := by ring
  let S := n.primeFactors.filter (· < 256)
  have hsub : S ⊆ Finset.range 256 := fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have hc : S.card ≤ 256 := (Finset.card_le_card hsub).trans (by simp)
  have hprod : (∏ p ∈ n.primeFactors, (if p < 256 then (64 : ℝ) else 1)) = (64 : ℝ) ^ S.card := by
    rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (· < 256)]
    have h1 : ∏ p ∈ S, (if p < 256 then (64 : ℝ) else 1) = (64 : ℝ) ^ S.card := by
      calc
        _ = ∏ _p ∈ S, (64 : ℝ) :=
          Finset.prod_congr rfl fun p hp => ite_eq_left (Finset.mem_filter.mp hp).2
        _ = (64 : ℝ) ^ S.card := Finset.prod_const _
    have h2 : ∏ p ∈ n.primeFactors.filter (fun x => ¬ x < 256),
        (if p < 256 then (64 : ℝ) else 1) = 1 :=
      Finset.prod_eq_one fun p hp => ite_eq_right (Finset.mem_filter.mp hp).2
    dsimp only [S] at h1
    rw [h1, h2, mul_one]
  have hpow : (64 : ℝ) ^ S.card ≤ (64 : ℝ) ^ 256 :=
    pow_le_pow_right₀ (by norm_num) hc
  calc
    (n.divisors.card : ℝ)
        ≤ (∏ p ∈ n.primeFactors, (if p < 256 then (64 : ℝ) else 1)) * (n : ℝ) ^ (1 / 8 : ℝ) :=
          hmul n hn
    _ = (64 : ℝ) ^ S.card * (n : ℝ) ^ (1 / 8 : ℝ) := by rw [hprod]
    _ ≤ (64 : ℝ) ^ 256 * (n : ℝ) ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (Nat.cast_nonneg n) _)

lemma exists_divisors_card_subpower :
    ∃ Cdiv : ℝ, 0 < Cdiv ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cdiv * (n : ℝ) ^ (1 / 8 : ℝ) :=
  ⟨(64 : ℝ) ^ 256, by positivity, fun _ hn => divisors_card_subpower hn⟩

lemma sum_inv_sqrt_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hmem : M + 1 ∉ Finset.Icc 1 M := by simp
    have hins : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hins, Finset.sum_insert hmem]
    have hpos : 0 < Real.sqrt ((M + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hstep : (1 : ℝ) / Real.sqrt ((M + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((M + 1 : ℕ) : ℝ) - Real.sqrt (M : ℝ)) := by
      rw [div_le_iff₀ hpos]
      have hsq1 : Real.sqrt ((M + 1 : ℕ) : ℝ) * Real.sqrt ((M + 1 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      have hsq2 : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      have hle : Real.sqrt (M : ℝ) ≤ Real.sqrt ((M + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ M)
      have hdiff : (Real.sqrt ((M + 1 : ℕ) : ℝ) - Real.sqrt (M : ℝ)) *
          (Real.sqrt ((M + 1 : ℕ) : ℝ) + Real.sqrt (M : ℝ)) = 1 := by
        calc
          (Real.sqrt ((M + 1 : ℕ) : ℝ) - Real.sqrt (M : ℝ)) *
              (Real.sqrt ((M + 1 : ℕ) : ℝ) + Real.sqrt (M : ℝ))
              = Real.sqrt ((M + 1 : ℕ) : ℝ) * Real.sqrt ((M + 1 : ℕ) : ℝ) -
                  Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) := by ring
          _ = ((M + 1 : ℕ) : ℝ) - (M : ℝ) := by rw [hsq1, hsq2]
          _ = 1 := by push_cast; ring
      nlinarith [Real.sqrt_nonneg (M : ℝ), hle, hdiff]
    linarith

lemma sum_gcd_div_sqrt_le {Q n : ℕ} (hn : 1 ≤ n) :
    ∑ q ∈ Finset.Icc 1 Q, (Nat.gcd q n : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) ≤
      2 * Real.sqrt (Q : ℝ) * (n.divisors.card : ℝ) := by
  have hterm_eq : ∀ q ∈ Finset.Icc 1 Q,
      (Nat.gcd q n : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) ≤
        ∑ d ∈ n.divisors, if d ∣ q then Real.sqrt (d : ℝ) / Real.sqrt ((q / d : ℕ) : ℝ) else 0 := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    let g := Nat.gcd q n
    have hg_mem : g ∈ n.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q n, by omega⟩
    have hg_dvd : g ∣ q := Nat.gcd_dvd_left q n
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right q hn
    have hnonneg : ∀ d ∈ n.divisors,
        0 ≤ (if d ∣ q then Real.sqrt (d : ℝ) / Real.sqrt ((q / d : ℕ) : ℝ) else 0) := by
      intro d _; split_ifs <;> positivity
    have hsingle := Finset.single_le_sum hnonneg hg_mem
    rw [ite_eq_left hg_dvd] at hsingle
    have hq_eq : q = g * (q / g) := (Nat.mul_div_cancel' hg_dvd).symm
    have hval : (g : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) =
        Real.sqrt (g : ℝ) / Real.sqrt ((q / g : ℕ) : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt (q : ℝ) = Real.sqrt (g : ℝ) * Real.sqrt ((q / g : ℕ) : ℝ) := by
        conv_lhs => rw [hq_eq]
        rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg g)]
      have hsg : (g : ℝ) = Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ) :=
        (Real.mul_self_sqrt (Nat.cast_nonneg g)).symm
      have hsg_ne : Real.sqrt (g : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hg_pos))
      rw [hsq]
      calc
        (g : ℝ) / (Real.sqrt (g : ℝ) * Real.sqrt ((q / g : ℕ) : ℝ))
            = (Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ)) /
                (Real.sqrt (g : ℝ) * Real.sqrt ((q / g : ℕ) : ℝ)) :=
              congrArg (· / (Real.sqrt (g : ℝ) * Real.sqrt ((q / g : ℕ) : ℝ))) hsg
        _ = Real.sqrt (g : ℝ) / Real.sqrt ((q / g : ℕ) : ℝ) :=
              mul_div_mul_left _ _ hsg_ne
    rwa [← hval] at hsingle
  calc
    ∑ q ∈ Finset.Icc 1 Q, (Nat.gcd q n : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ)
        ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ n.divisors,
            (if d ∣ q then Real.sqrt (d : ℝ) / Real.sqrt ((q / d : ℕ) : ℝ) else 0) :=
          Finset.sum_le_sum hterm_eq
    _ = ∑ d ∈ n.divisors, Real.sqrt (d : ℝ) *
          ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => d ∣ q), (1 : ℝ) / Real.sqrt ((q / d : ℕ) : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          split_ifs <;> ring
    _ ≤ ∑ d ∈ n.divisors, 2 * Real.sqrt (Q : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
          have himg : (Finset.Icc 1 Q).filter (fun q => d ∣ q) =
              (Finset.Icc 1 (Q / d)).image (fun m => d * m) := by
            ext q
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
            constructor
            · rintro ⟨⟨hq1, hqQ⟩, ⟨m, rfl⟩⟩
              refine ⟨m, ⟨?_, ?_⟩, rfl⟩
              · by_contra hm0
                have hm0' : m = 0 := by omega
                subst hm0'
                omega
              · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hqQ)
            · rintro ⟨m, ⟨hm1, hmQ⟩, rfl⟩
              refine ⟨⟨Nat.mul_pos hd_pos (by omega : 0 < m), ?_⟩, dvd_mul_right d m⟩
              have := (Nat.le_div_iff_mul_le hd_pos).mp hmQ
              rwa [mul_comm] at this
          have hinj : Set.InjOn (fun m : ℕ => d * m) ↑(Finset.Icc 1 (Q / d)) := by
            intro a _ b _ hab
            exact Nat.eq_of_mul_eq_mul_left hd_pos hab
          rw [himg, Finset.sum_image hinj]
          have hsimp : ∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / Real.sqrt ((d * m / d : ℕ) : ℝ) =
              ∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / Real.sqrt (m : ℝ) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Nat.mul_div_cancel_left m hd_pos]
          rw [hsimp]
          have h1 := sum_inv_sqrt_le (Q / d)
          have hprod_le : (d : ℝ) * ((Q / d : ℕ) : ℝ) ≤ (Q : ℝ) := by
            exact_mod_cast Nat.mul_div_le Q d
          have hsq_le : Real.sqrt (d : ℝ) * Real.sqrt ((Q / d : ℕ) : ℝ) ≤ Real.sqrt (Q : ℝ) := by
            rw [← Real.sqrt_mul (Nat.cast_nonneg d)]
            exact Real.sqrt_le_sqrt hprod_le
          calc
            Real.sqrt (d : ℝ) * ∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / Real.sqrt (m : ℝ)
                ≤ Real.sqrt (d : ℝ) * (2 * Real.sqrt ((Q / d : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
            _ = 2 * (Real.sqrt (d : ℝ) * Real.sqrt ((Q / d : ℕ) : ℝ)) := by ring
            _ ≤ 2 * Real.sqrt (Q : ℝ) := mul_le_mul_of_nonneg_left hsq_le (by norm_num)
    _ = 2 * Real.sqrt (Q : ℝ) * (n.divisors.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring

/-! ### Section 4: Major-Arc Disjointness and Integral Assembly -/

noncomputable def arcHalfWidth (α : ℝ) (X q : ℕ) : ℝ :=
  (X : ℝ) ^ α / ((q : ℝ) * (X : ℝ))

noncomputable def arcInterval (α : ℝ) (X q a : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / (q : ℝ) - arcHalfWidth α X q)
          ((a : ℝ) / (q : ℝ) + arcHalfWidth α X q)

noncomputable def majorUnion (α : ℝ) (X : ℕ) : Set ℝ :=
  ⋃ (q : ℕ), ⋃ (a : ℤ),
    if 1 ≤ q ∧ (q : ℝ) ≤ (X : ℝ) ^ α ∧ a.natAbs.Coprime q
    then Set.Icc ((a : ℝ) / (q : ℝ) - (X : ℝ) ^ α / ((q : ℝ) * (X : ℝ)))
                 ((a : ℝ) / (q : ℝ) + (X : ℝ) ^ α / ((q : ℝ) * (X : ℝ)))
    else ∅

lemma arcInterval_subset_majorUnion {α : ℝ} {X q a : ℕ}
    (hq1 : 1 ≤ q) (hqQ : q ≤ ⌊(X : ℝ) ^ α⌋₊) (hcop : a.Coprime q) :
    arcInterval α X q a ⊆ majorUnion α X := by
  intro t ht
  unfold majorUnion
  refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨(a : ℤ), ?_⟩⟩
  have hqR : (q : ℝ) ≤ (X : ℝ) ^ α :=
    (Nat.cast_le.mpr hqQ).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) α))
  have hcopZ : (a : ℤ).natAbs.Coprime q := by simpa using hcop
  rw [ite_eq_left ⟨hq1, hqR, hcopZ⟩]
  simpa [arcInterval, arcHalfWidth] using ht

lemma arcInterval_disjoint {α : ℝ} {X : ℕ} (hsep : 2 * (X : ℝ) ^ (2 * α - 1) < 1)
    (hXpos : 1 ≤ X)
    {q a q' a' : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ ⌊(X : ℝ) ^ α⌋₊) (hcop : a.Coprime q)
    (hq1' : 1 ≤ q') (hqQ' : q' ≤ ⌊(X : ℝ) ^ α⌋₊) (hcop' : a'.Coprime q')
    (hne : (q, a) ≠ (q', a')) :
    Disjoint (arcInterval α X q a) (arcInterval α X q' a') := by
  rw [Set.disjoint_left]
  intro t ht ht'
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq0' : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq1'
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hXpos
  have hne_mul : a * q' ≠ a' * q := by
    intro heq
    have hd1 : q ∣ q' := hcop.symm.dvd_of_dvd_mul_left ⟨a', by rw [heq, mul_comm]⟩
    have hd2 : q' ∣ q := hcop'.symm.dvd_of_dvd_mul_left ⟨a, by rw [← heq, mul_comm]⟩
    have hqq : q = q' := Nat.dvd_antisymm hd1 hd2
    subst hqq
    have haa : a = a' := Nat.mul_right_cancel hq1 heq
    exact hne (Prod.ext rfl haa)
  have hdiff_ge : 1 / ((q : ℝ) * (q' : ℝ)) ≤ |(a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)| := by
    set D : ℤ := (a : ℤ) * (q' : ℤ) - (a' : ℤ) * (q : ℤ)
    have hDne : D ≠ 0 := by
      intro h0
      apply hne_mul
      have hZ : (a : ℤ) * (q' : ℤ) = (a' : ℤ) * (q : ℤ) := by omega
      exact_mod_cast hZ
    have hD1 : (1 : ℝ) ≤ |(D : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hDne
    have hid : (a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ) = (D : ℝ) / ((q : ℝ) * (q' : ℝ)) := by
      dsimp [D]
      push_cast
      field_simp
    rw [hid, abs_div, abs_of_pos (mul_pos hq0 hq0')]
    exact div_le_div_of_nonneg_right hD1 (mul_pos hq0 hq0').le
  have hqR : (q : ℝ) ≤ (X : ℝ) ^ α :=
    (Nat.cast_le.mpr hqQ).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) α))
  have hqR' : (q' : ℝ) ≤ (X : ℝ) ^ α :=
    (Nat.cast_le.mpr hqQ').trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) α))
  have hw_sum : arcHalfWidth α X q + arcHalfWidth α X q' < 1 / ((q : ℝ) * (q' : ℝ)) := by
    unfold arcHalfWidth
    have hsum_eq : (X : ℝ) ^ α / ((q : ℝ) * (X : ℝ)) + (X : ℝ) ^ α / ((q' : ℝ) * (X : ℝ)) =
        ((X : ℝ) ^ α * ((q : ℝ) + (q' : ℝ)) / (X : ℝ)) / ((q : ℝ) * (q' : ℝ)) := by
      field_simp
      ring
    rw [hsum_eq]
    refine div_lt_div_of_pos_right ?_ (mul_pos hq0 hq0')
    have hqq_le : (q : ℝ) + (q' : ℝ) ≤ 2 * (X : ℝ) ^ α := by linarith
    have hrpow : (X : ℝ) ^ α * (2 * (X : ℝ) ^ α) / (X : ℝ) = 2 * (X : ℝ) ^ (2 * α - 1) := by
      have hp1 : (X : ℝ) ^ α * (X : ℝ) ^ α = (X : ℝ) ^ (2 * α) := by
        rw [← Real.rpow_add hX0]
        ring_nf
      have hp2 : (X : ℝ) ^ (2 * α) / (X : ℝ) = (X : ℝ) ^ (2 * α - 1) := by
        rw [Real.rpow_sub hX0, Real.rpow_one]
      calc
        (X : ℝ) ^ α * (2 * (X : ℝ) ^ α) / (X : ℝ)
            = 2 * ((X : ℝ) ^ α * (X : ℝ) ^ α / (X : ℝ)) := by ring
        _ = 2 * ((X : ℝ) ^ (2 * α) / (X : ℝ)) := by rw [hp1]
        _ = 2 * (X : ℝ) ^ (2 * α - 1) := by rw [hp2]
    calc
      (X : ℝ) ^ α * ((q : ℝ) + (q' : ℝ)) / (X : ℝ)
          ≤ (X : ℝ) ^ α * (2 * (X : ℝ) ^ α) / (X : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hX0.le
            exact mul_le_mul_of_nonneg_left hqq_le (Real.rpow_nonneg hX0.le α)
      _ = 2 * (X : ℝ) ^ (2 * α - 1) := hrpow
      _ < 1 := hsep
  obtain ⟨ht1, ht2⟩ := ht
  obtain ⟨ht1', ht2'⟩ := ht'
  have habs : |(a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)| ≤
      arcHalfWidth α X q + arcHalfWidth α X q' := by
    rw [abs_le]
    constructor <;> linarith
  linarith

lemma indicator_Icc_integral_inside {a b c d : ℝ} {f : ℝ → ℂ}
    (hf : Continuous f) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    (∫ t in a..b, (Set.Icc c d).indicator f t) = ∫ t in c..d, f t := by
  have hi : ∀ u v : ℝ, IntervalIntegrable ((Set.Icc c d).indicator f) volume u v := by
    intro u v
    rw [intervalIntegrable_iff]
    exact (hf.intervalIntegrable u v).def'.indicator measurableSet_Icc
  have h1 : (∫ t in a..c, (Set.Icc c d).indicator f t) = 0 := by
    rw [intervalIntegral.integral_of_le hac]
    have hzero : ∀ t ∈ Set.Ioo a c, (Set.Icc c d).indicator f t = 0 := by
      intro t ht
      exact Set.indicator_of_notMem (fun (hm : t ∈ Set.Icc c d) => not_lt.mpr hm.1 ht.2) f
    have hae : (Set.Icc c d).indicator f =ᵐ[volume.restrict (Set.Ioc a c)] 0 := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hzero)
    rw [integral_congr_ae hae]
    simp
  have h2 : (∫ t in c..d, (Set.Icc c d).indicator f t) = ∫ t in c..d, f t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hcd] at ht
    exact Set.indicator_of_mem ht f
  have h3 : (∫ t in d..b, (Set.Icc c d).indicator f t) = 0 := by
    rw [intervalIntegral.integral_of_le hdb]
    have hzero : ∀ t ∈ Set.Ioo d b, (Set.Icc c d).indicator f t = 0 := by
      intro t ht
      exact Set.indicator_of_notMem (fun (hm : t ∈ Set.Icc c d) => not_lt.mpr hm.2 ht.1) f
    have hae : (Set.Icc c d).indicator f =ᵐ[volume.restrict (Set.Ioc d b)] 0 := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hzero)
    rw [integral_congr_ae hae]
    simp
  have hs1 := (intervalIntegral.integral_add_adjacent_intervals (hi a c) (hi c b)).symm
  have hs2 := (intervalIntegral.integral_add_adjacent_intervals (hi c d) (hi d b)).symm
  rw [hs1, hs2, h1, h2, h3, zero_add, add_zero]

lemma indicator_Icc_left_cap {W : ℝ} {f : ℝ → ℂ} (hf : Continuous f) (hW0 : 0 ≤ W) (hW1 : W ≤ 1) :
    (∫ t in (0 : ℝ)..1, (Set.Icc (-W) W).indicator f t) = ∫ t in (0 : ℝ)..W, f t := by
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      (Set.Icc (-W) W).indicator f t = (Set.Icc 0 W).indicator f t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    by_cases htW : t ≤ W
    · have hm1 : t ∈ Set.Icc (-W) W := ⟨by linarith [ht.1], htW⟩
      have hm2 : t ∈ Set.Icc 0 W := ⟨ht.1, htW⟩
      rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
    · have hm1 : t ∉ Set.Icc (-W) W := fun h => htW h.2
      have hm2 : t ∉ Set.Icc 0 W := fun h => htW h.2
      rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
  rw [intervalIntegral.integral_congr hcongr]
  exact indicator_Icc_integral_inside hf le_rfl hW0 hW1

lemma indicator_Icc_right_cap {W : ℝ} {f : ℝ → ℂ} (hf : Continuous f) (hW0 : 0 ≤ W) (hW1 : W ≤ 1) :
    (∫ t in (0 : ℝ)..1, (Set.Icc (1 - W) (1 + W)).indicator f t) =
      ∫ t in (1 - W)..1, f t := by
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      (Set.Icc (1 - W) (1 + W)).indicator f t = (Set.Icc (1 - W) 1).indicator f t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    by_cases htW : 1 - W ≤ t
    · have hm1 : t ∈ Set.Icc (1 - W) (1 + W) := ⟨htW, by linarith [ht.2]⟩
      have hm2 : t ∈ Set.Icc (1 - W) 1 := ⟨htW, ht.2⟩
      rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
    · have hm1 : t ∉ Set.Icc (1 - W) (1 + W) := fun h => htW h.1
      have hm2 : t ∉ Set.Icc (1 - W) 1 := fun h => htW h.1
      rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
  rw [intervalIntegral.integral_congr hcongr]
  exact indicator_Icc_integral_inside hf (by linarith) (by linarith) le_rfl

lemma q_one_integral_sum {α : ℝ} {X n : ℕ}
    (hW0 : 0 ≤ arcHalfWidth α X 1) (hW1 : arcHalfWidth α X 1 ≤ 1 / 2) :
    (∑ a ∈ (Finset.range 2).filter (fun a => a.Coprime 1),
      ∫ t in (0 : ℝ)..1,
        Efn (-(n : ℝ) * t) *
          (arcInterval α X 1 a).indicator
            (fun u => (((ArithmeticFunction.moebius 1 : ℂ) / ((1 : ℕ).totient : ℂ)) ^ 2 *
              VX X (u - (a : ℝ) / (1 : ℝ)) ^ 2)) t) =
      ∫ b in (-arcHalfWidth α X 1)..(arcHalfWidth α X 1),
        VX X b ^ 2 * Efn (-(n : ℝ) * b) := by
  have hfilt : (Finset.range 2).filter (fun a => a.Coprime 1) = ({0, 1} : Finset ℕ) := by decide
  rw [hfilt, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  have hm1 : ((ArithmeticFunction.moebius 1 : ℂ) / ((1 : ℕ).totient : ℂ)) ^ 2 = 1 := by simp
  simp_rw [hm1, one_mul]
  have hind_mul : ∀ (S : Set ℝ) (g : ℝ → ℂ) (t : ℝ),
      Efn (-(n : ℝ) * t) * S.indicator g t = S.indicator (fun u => Efn (-(n : ℝ) * u) * g u) t := by
    intro S g t
    by_cases ht : t ∈ S <;> simp [ht]
  simp_rw [hind_mul]
  set W := arcHalfWidth α X 1
  have hI0 : arcInterval α X 1 0 = Set.Icc (-W) W := by
    unfold arcInterval
    simp [W]
  have hI1 : arcInterval α X 1 1 = Set.Icc (1 - W) (1 + W) := by
    unfold arcInterval
    simp [W]
  rw [hI0, hI1]
  simp only [Nat.cast_zero, Nat.cast_one, div_one, sub_zero]
  have hc0 : Continuous (fun u : ℝ => Efn (-(n : ℝ) * u) * VX X u ^ 2) :=
    (continuous_Efn_mul _).mul ((continuous_VX X).pow 2)
  have hc1 : Continuous (fun u : ℝ => Efn (-(n : ℝ) * u) * VX X (u - 1) ^ 2) :=
    (continuous_Efn_mul _).mul (((continuous_VX X).comp (continuous_id.sub continuous_const)).pow 2)
  rw [indicator_Icc_left_cap hc0 hW0 (by linarith),
    indicator_Icc_right_cap hc1 hW0 (by linarith)]
  have hs0 : (∫ t in (0 : ℝ)..W, Efn (-(n : ℝ) * t) * VX X t ^ 2) =
      ∫ b in (0 : ℝ)..W, VX X b ^ 2 * Efn (-(n : ℝ) * b) := by
    refine intervalIntegral.integral_congr fun b _ => ?_
    ring
  have hs1 : (∫ t in (1 - W)..1, Efn (-(n : ℝ) * t) * VX X (t - 1) ^ 2) =
      ∫ b in (-W)..0, VX X b ^ 2 * Efn (-(n : ℝ) * b) := by
    have hsh := intervalIntegral.integral_comp_add_right
      (fun u => Efn (-(n : ℝ) * u) * VX X (u - 1) ^ 2)
      (1 : ℝ) (a := -W) (b := 0)
    simp only [show -W + 1 = 1 - W by ring, zero_add] at hsh
    rw [← hsh]
    refine intervalIntegral.integral_congr fun b _ => ?_
    have he : Efn (-(n : ℝ) * (b + 1)) = Efn (-(n : ℝ) * b) := by
      have : -(n : ℝ) * (b + 1) = -(n : ℝ) * b + ((- (n : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [this, Efn_add, Efn_int, mul_one]
    rw [he, add_sub_cancel_right, mul_comm]
  rw [hs0, hs1, add_comm]
  have hg_cont : Continuous (fun b : ℝ => VX X b ^ 2 * Efn (-(n : ℝ) * b)) :=
    ((continuous_VX X).pow 2).mul (continuous_Efn_mul _)
  exact intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)

lemma q_ge_two_integral_sum {α : ℝ} {X q n : ℕ} (hq2 : 2 ≤ q)
    (hW0 : 0 ≤ arcHalfWidth α X q) (hWlt : arcHalfWidth α X 1 < 1) :
    (∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
      ∫ t in (0 : ℝ)..1,
        Efn (-(n : ℝ) * t) *
          (arcInterval α X q a).indicator
            (fun u => (((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 2 *
              VX X (u - (a : ℝ) / (q : ℝ)) ^ 2)) t) =
      arithWeight q n *
        ∫ b in (-arcHalfWidth α X q)..(arcHalfWidth α X q),
          VX X b ^ 2 * Efn (-(n : ℝ) * b) := by
  have hfilt : (Finset.range (q + 1)).filter (fun a => a.Coprime q) = unitsBelow q := by
    unfold unitsBelow
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hlt, hc⟩
      refine ⟨?_, hc⟩
      by_contra hge
      have haq : a = q := by omega
      subst haq
      rw [Nat.coprime_self] at hc
      omega
    · rintro ⟨hlt, hc⟩
      exact ⟨by omega, hc⟩
  rw [hfilt]
  have hterm : ∀ a ∈ unitsBelow q,
      (∫ t in (0 : ℝ)..1,
        Efn (-(n : ℝ) * t) *
          (arcInterval α X q a).indicator
            (fun u => (((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 2 *
              VX X (u - (a : ℝ) / (q : ℝ)) ^ 2)) t) =
        (((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 2 *
          Efn (-(n : ℝ) * (a : ℝ) / (q : ℝ))) *
          ∫ b in (-arcHalfWidth α X q)..(arcHalfWidth α X q),
            VX X b ^ 2 * Efn (-(n : ℝ) * b) := by
    intro a ha
    obtain ⟨haq, hcop⟩ := Finset.mem_filter.mp ha
    have ha_lt : a < q := Finset.mem_range.mp haq
    have ha_pos : 1 ≤ a := by
      by_contra ha0
      have ha0' : a = 0 := by omega
      subst ha0'
      rw [Nat.coprime_zero_left] at hcop
      omega
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hWq_lt : arcHalfWidth α X q < 1 / (q : ℝ) := by
      unfold arcHalfWidth at hWlt ⊢
      simp only [Nat.cast_one, one_mul] at hWlt
      calc
        (X : ℝ) ^ α / ((q : ℝ) * (X : ℝ)) = ((X : ℝ) ^ α / (X : ℝ)) / (q : ℝ) := by ring
        _ < 1 / (q : ℝ) := div_lt_div_of_pos_right hWlt hq0
    have hac : 0 ≤ (a : ℝ) / (q : ℝ) - arcHalfWidth α X q := by
      have ha1 : 1 / (q : ℝ) ≤ (a : ℝ) / (q : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast ha_pos) hq0.le
      linarith
    have hdb : (a : ℝ) / (q : ℝ) + arcHalfWidth α X q ≤ 1 := by
      have ha2 : (a : ℝ) / (q : ℝ) ≤ ((q : ℝ) - 1) / (q : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hq0.le
        have : (a : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast ha_lt
        linarith
      have h1q : ((q : ℝ) - 1) / (q : ℝ) + 1 / (q : ℝ) = 1 := by field_simp; ring
      linarith
    have hind : ∀ t : ℝ,
        Efn (-(n : ℝ) * t) *
          (arcInterval α X q a).indicator
            (fun u => (((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 2 *
              VX X (u - (a : ℝ) / (q : ℝ)) ^ 2)) t =
          (arcInterval α X q a).indicator
            (fun u => Efn (-(n : ℝ) * u) *
              (((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 2 *
                VX X (u - (a : ℝ) / (q : ℝ)) ^ 2)) t := by
      intro t
      by_cases ht : t ∈ arcInterval α X q a <;> simp [ht]
    simp_rw [hind]
    have hc : Continuous (fun u : ℝ => Efn (-(n : ℝ) * u) *
        (((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 2 *
          VX X (u - (a : ℝ) / (q : ℝ)) ^ 2)) :=
      (continuous_Efn_mul _).mul (continuous_const.mul
        (((continuous_VX X).comp (continuous_id.sub continuous_const)).pow 2))
    unfold arcInterval
    rw [indicator_Icc_integral_inside hc hac (by linarith) hdb]
    have hsh := intervalIntegral.integral_comp_add_right
      (fun u => Efn (-(n : ℝ) * u) *
        (((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 2 *
          VX X (u - (a : ℝ) / (q : ℝ)) ^ 2))
      ((a : ℝ) / (q : ℝ)) (a := -arcHalfWidth α X q) (b := arcHalfWidth α X q)
    simp only [show -arcHalfWidth α X q + (a : ℝ) / (q : ℝ) =
        (a : ℝ) / (q : ℝ) - arcHalfWidth α X q by ring,
      show arcHalfWidth α X q + (a : ℝ) / (q : ℝ) =
        (a : ℝ) / (q : ℝ) + arcHalfWidth α X q by ring] at hsh
    rw [← hsh, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun b _ => ?_
    have he : Efn (-(n : ℝ) * (b + (a : ℝ) / (q : ℝ))) =
        Efn (-(n : ℝ) * b) * Efn (-(n : ℝ) * (a : ℝ) / (q : ℝ)) := by
      rw [← Efn_add]
      congr 1
      ring
    rw [he, add_sub_cancel_right]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  unfold arithWeight
  rw [conj_ram_eq_neg_sum]

lemma intervalIntegral_sum_zero_one {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume 0 1 ∧
      (∫ t in (0 : ℝ)..1, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, f i t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self _ _)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, by rw [intervalIntegral.integral_add ha_int hs_int, hs_eq]⟩

lemma fourierCoeff_model_eq {α : ℝ} {X n : ℕ}
    (hX1 : 1 ≤ X) (hsep : 2 * (X : ℝ) ^ (2 * α - 1) < 1)
    (hW1_le : arcHalfWidth α X 1 ≤ 1 / 2) :
    (fourierCoeffOn zero_lt_one
      ((majorUnion α X).indicator fun t =>
        (∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ α⌋₊,
          ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
            (arcInterval α X q a).indicator
              (fun u => ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
                VX X (u - (a : ℝ) / (q : ℝ))) t) ^ 2)
      (n : ℤ)).re =
      ∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ α⌋₊,
        (arithWeight q n).re * truncIntegral X n (arcHalfWidth α X q) := by
  classical
  let Q := ⌊(X : ℝ) ^ α⌋₊
  let fib : ℕ → Finset ℕ := fun q => (Finset.range (q + 1)).filter (fun a => a.Coprime q)
  let S_pairs : Finset (Σ _q : ℕ, ℕ) := (Finset.Icc 1 Q).sigma fib
  let piece : (Σ _q : ℕ, ℕ) → ℝ → ℂ := fun p t =>
    (arcInterval α X p.1 p.2).indicator
      (fun u => ((ArithmeticFunction.moebius p.1 : ℂ) / (p.1.totient : ℂ)) *
        VX X (u - (p.2 : ℝ) / (p.1 : ℝ))) t
  let pieceSq : (Σ _q : ℕ, ℕ) → ℝ → ℂ := fun p t =>
    (arcInterval α X p.1 p.2).indicator
      (fun u => (((ArithmeticFunction.moebius p.1 : ℂ) / (p.1.totient : ℂ)) ^ 2 *
        VX X (u - (p.2 : ℝ) / (p.1 : ℝ)) ^ 2)) t
  have hdisj_pairs : ∀ p₁ ∈ S_pairs, ∀ p₂ ∈ S_pairs, p₁ ≠ p₂ →
      Disjoint (arcInterval α X p₁.1 p₁.2) (arcInterval α X p₂.1 p₂.2) := by
    intro p₁ hp₁ p₂ hp₂ hne
    obtain ⟨hq1, ha1⟩ := Finset.mem_sigma.mp hp₁
    obtain ⟨hq2, ha2⟩ := Finset.mem_sigma.mp hp₂
    have hne_prod : (p₁.1, p₁.2) ≠ (p₂.1, p₂.2) := by
      intro he
      apply hne
      rcases p₁ with ⟨q1, a1⟩
      rcases p₂ with ⟨q2, a2⟩
      cases he
      rfl
    exact arcInterval_disjoint hsep hX1
      (Finset.mem_Icc.mp hq1).1 (Finset.mem_Icc.mp hq1).2 (Finset.mem_filter.mp ha1).2
      (Finset.mem_Icc.mp hq2).1 (Finset.mem_Icc.mp hq2).2 (Finset.mem_filter.mp ha2).2
      hne_prod
  have hpointwise : ∀ t : ℝ,
      ((majorUnion α X).indicator (fun x14 =>
        (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ fib q, piece ⟨q, a⟩ x14) ^ 2) t) =
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ fib q, pieceSq ⟨q, a⟩ t := by
    intro t
    have hsigma1 : (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ fib q, piece ⟨q, a⟩ t) =
        ∑ p ∈ S_pairs, piece p t :=
      (Finset.sum_sigma (Finset.Icc 1 Q) fib fun p => piece p t).symm
    have hsigma2 : (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ fib q, pieceSq ⟨q, a⟩ t) =
        ∑ p ∈ S_pairs, pieceSq p t :=
      (Finset.sum_sigma (Finset.Icc 1 Q) fib fun p => pieceSq p t).symm
    rw [hsigma2]
    by_cases hex : ∃ p ∈ S_pairs, t ∈ arcInterval α X p.1 p.2
    · obtain ⟨p₀, hp₀, htp₀⟩ := hex
      obtain ⟨hq0, ha0⟩ := Finset.mem_sigma.mp hp₀
      have htmaj : t ∈ majorUnion α X :=
        arcInterval_subset_majorUnion (Finset.mem_Icc.mp hq0).1 (Finset.mem_Icc.mp hq0).2
          (Finset.mem_filter.mp ha0).2 htp₀
      rw [Set.indicator_of_mem htmaj, hsigma1]
      have hs1 : ∑ p ∈ S_pairs, piece p t = piece p₀ t := by
        refine Finset.sum_eq_single p₀ (fun p hp hne => ?_) (fun hnot => (hnot hp₀).elim)
        have hd := Set.disjoint_left.mp (hdisj_pairs p₀ hp₀ p hp (Ne.symm hne)) htp₀
        exact Set.indicator_of_notMem hd _
      have hs2 : ∑ p ∈ S_pairs, pieceSq p t = pieceSq p₀ t := by
        refine Finset.sum_eq_single p₀ (fun p hp hne => ?_) (fun hnot => (hnot hp₀).elim)
        have hd := Set.disjoint_left.mp (hdisj_pairs p₀ hp₀ p hp (Ne.symm hne)) htp₀
        exact Set.indicator_of_notMem hd _
      rw [hs1, hs2]
      dsimp only [piece, pieceSq]
      rw [Set.indicator_of_mem htp₀, Set.indicator_of_mem htp₀, mul_pow]
    · have hex' : ∀ p ∈ S_pairs, t ∉ arcInterval α X p.1 p.2 :=
        fun p hp htm => hex ⟨p, hp, htm⟩
      have hs1 : ∑ p ∈ S_pairs, piece p t = 0 :=
        Finset.sum_eq_zero fun p hp => Set.indicator_of_notMem (hex' p hp) _
      have hs2 : ∑ p ∈ S_pairs, pieceSq p t = 0 :=
        Finset.sum_eq_zero fun p hp => Set.indicator_of_notMem (hex' p hp) _
      rw [hs2]
      by_cases htm : t ∈ majorUnion α X
      · rw [Set.indicator_of_mem htm, hsigma1, hs1, zero_pow two_ne_zero]
      · rw [Set.indicator_of_notMem htm]
  rw [fourierCoeffOn_eq_integral]
  have h1 : (1 : ℝ) / ((1 : ℝ) - (0 : ℝ)) = 1 := by norm_num
  rw [h1, one_smul]
  have hcongr : (∫ t in (0 : ℝ)..1,
      (fourier (-(n : ℤ)) : AddCircle ((1 : ℝ) - (0 : ℝ)) → ℂ) (t : AddCircle ((1 : ℝ) - (0 : ℝ))) •
        ((majorUnion α X).indicator (fun u =>
          (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ fib q, piece ⟨q, a⟩ u) ^ 2) t)) =
      ∫ t in (0 : ℝ)..1,
        ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ fib q, Efn (-(n : ℝ) * t) * pieceSq ⟨q, a⟩ t := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [smul_eq_mul, fourier_one_sub_zero_eq_Efn, Int.cast_neg, Int.cast_natCast,
      hpointwise t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
  change (∫ t in (0 : ℝ)..1,
      (fourier (-(n : ℤ)) : AddCircle ((1 : ℝ) - (0 : ℝ)) → ℂ) (t : AddCircle ((1 : ℝ) - (0 : ℝ))) •
        ((majorUnion α X).indicator (fun u =>
          (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ fib q, piece ⟨q, a⟩ u) ^ 2) t)).re =
    ∑ q ∈ Finset.Icc 1 Q, (arithWeight q n).re * truncIntegral X n (arcHalfWidth α X q)
  rw [hcongr]
  have hpiece_int : ∀ (q a : ℕ),
      IntervalIntegrable (fun t => Efn (-(n : ℝ) * t) * pieceSq ⟨q, a⟩ t) volume 0 1 := by
    intro q a
    have hind : (fun t => Efn (-(n : ℝ) * t) * pieceSq ⟨q, a⟩ t) =
        (arcInterval α X q a).indicator
          (fun u => Efn (-(n : ℝ) * u) *
            (((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 2 *
              VX X (u - (a : ℝ) / (q : ℝ)) ^ 2)) := by
      ext t; by_cases ht : t ∈ arcInterval α X q a <;> simp [pieceSq, ht]
    rw [hind, intervalIntegrable_iff]
    have hc : Continuous (fun u : ℝ => Efn (-(n : ℝ) * u) *
        (((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 2 *
          VX X (u - (a : ℝ) / (q : ℝ)) ^ 2)) :=
      (continuous_Efn_mul _).mul (continuous_const.mul
        (((continuous_VX X).comp (continuous_id.sub continuous_const)).pow 2))
    exact (hc.intervalIntegrable 0 1).def'.indicator measurableSet_Icc
  have houter := (intervalIntegral_sum_zero_one (Finset.Icc 1 Q)
    (fun q t => ∑ a ∈ fib q, Efn (-(n : ℝ) * t) * pieceSq ⟨q, a⟩ t)
    (fun q _ => (intervalIntegral_sum_zero_one (fib q)
      (fun a t => Efn (-(n : ℝ) * t) * pieceSq ⟨q, a⟩ t)
      (fun a _ => hpiece_int q a)).1)).2
  rw [houter, Complex.re_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hinner := (intervalIntegral_sum_zero_one (fib q)
    (fun a t => Efn (-(n : ℝ) * t) * pieceSq ⟨q, a⟩ t)
    (fun a _ => hpiece_int q a)).2
  rw [hinner]
  have hWq0 : 0 ≤ arcHalfWidth α X q := by unfold arcHalfWidth; positivity
  by_cases hq_eq1 : q = 1
  · subst hq_eq1
    have h1 := q_one_integral_sum (n := n) (by unfold arcHalfWidth; positivity) hW1_le
    dsimp only [fib, pieceSq]
    simp only [show 1 + 1 = 2 from rfl, Nat.cast_one]
    rw [h1, arithWeight_one, Complex.one_re, one_mul]
    rfl
  · have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq2 : 2 ≤ q := by omega
    have h2 := q_ge_two_integral_sum (n := n) hq2 hWq0 (by linarith [hW1_le])
    dsimp only [fib, pieceSq]
    rw [h2, arithWeight_eq_re q n, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rfl

lemma tail_sum_bound {α Cdiv : ℝ} {X n : ℕ}
    (hX1 : 1 ≤ X) (hn1 : 1 ≤ n) (hnX : n ≤ X)
    (hW1_le : arcHalfWidth α X 1 ≤ 1 / 2)
    (hCdiv_pos : 0 < Cdiv)
    (hdiv_bound : ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ Cdiv * (m : ℝ) ^ (1 / 8 : ℝ)) :
    |∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ α⌋₊,
      (arithWeight q n).re * (truncIntegral X n (arcHalfWidth α X q) - fullIntegral X n)| ≤
      16 * Cdiv * (X : ℝ) ^ (1 - (α / 2 - 1 / 8)) := by
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  let Q := ⌊(X : ℝ) ^ α⌋₊
  have hterm_ub : ∀ q ∈ Finset.Icc 1 Q,
      |(arithWeight q n).re * (truncIntegral X n (arcHalfWidth α X q) - fullIntegral X n)| ≤
        8 * (X : ℝ) ^ (1 - α) * ((Nat.gcd q n : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ)) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hWq0 : 0 < arcHalfWidth α X q := by unfold arcHalfWidth; positivity
    have hWq_le : arcHalfWidth α X q ≤ 1 / 2 := by
      have hle1 : arcHalfWidth α X q ≤ arcHalfWidth α X 1 := by
        unfold arcHalfWidth
        simp only [Nat.cast_one, one_mul]
        have hqR1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        exact div_le_div_of_nonneg_left (by positivity) hX0 (by nlinarith)
      exact hle1.trans hW1_le
    have ha := arithWeight_abs_le hq1 hn1
    have ht := truncIntegral_diff_le (n := n) hX1 hWq0 hWq_le
    have hinv : 1 / (2 * arcHalfWidth α X q) = (q : ℝ) * (X : ℝ) ^ (1 - α) / 2 := by
      unfold arcHalfWidth
      have hp : (X : ℝ) / (X : ℝ) ^ α = (X : ℝ) ^ (1 - α) := by
        rw [Real.rpow_sub hX0, Real.rpow_one]
      have hpos : (X : ℝ) ^ α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hX0 α)
      calc
        1 / (2 * ((X : ℝ) ^ α / ((q : ℝ) * (X : ℝ))))
            = (q : ℝ) * ((X : ℝ) / (X : ℝ) ^ α) / 2 := by field_simp [hpos, hX0.ne']
        _ = (q : ℝ) * (X : ℝ) ^ (1 - α) / 2 := by rw [hp]
    rw [hinv] at ht
    have hrp : (q : ℝ) / (q : ℝ) ^ (3 / 2 : ℝ) = 1 / (q : ℝ) ^ (1 / 2 : ℝ) := by
      have hp : (q : ℝ) ^ (3 / 2 : ℝ) = (q : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hq0, Real.rpow_one]
      rw [hp]
      field_simp [hq0.ne', ne_of_gt (Real.rpow_pos_of_pos hq0 _)]
    rw [abs_mul]
    calc
      |(arithWeight q n).re| * |truncIntegral X n (arcHalfWidth α X q) - fullIntegral X n|
          ≤ (16 * (Nat.gcd q n : ℝ) / (q : ℝ) ^ (3 / 2 : ℝ)) *
              ((q : ℝ) * (X : ℝ) ^ (1 - α) / 2) :=
            mul_le_mul ha ht (abs_nonneg _) (by positivity)
      _ = 8 * (X : ℝ) ^ (1 - α) * (Nat.gcd q n : ℝ) * ((q : ℝ) / (q : ℝ) ^ (3 / 2 : ℝ)) := by ring
      _ = 8 * (X : ℝ) ^ (1 - α) * ((Nat.gcd q n : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ)) := by
            rw [hrp]; ring
  have hQ_le : Real.sqrt (Q : ℝ) ≤ (X : ℝ) ^ (α / 2) := by
    rw [Real.sqrt_eq_rpow]
    have hfl : (Q : ℝ) ≤ (X : ℝ) ^ α := Nat.floor_le (by positivity)
    calc
      (Q : ℝ) ^ (1 / 2 : ℝ) ≤ ((X : ℝ) ^ α) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg Q) hfl (by norm_num)
      _ = (X : ℝ) ^ (α / 2) := by
        rw [← Real.rpow_mul hX0.le]
        ring_nf
  have hdiv_le : (n.divisors.card : ℝ) ≤ Cdiv * (X : ℝ) ^ (1 / 8 : ℝ) := by
    have hd := hdiv_bound n hn1
    have hnR : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hnX
    exact hd.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg n) hnR (by norm_num)) hCdiv_pos.le)
  have hmul2 : Real.sqrt (Q : ℝ) * (n.divisors.card : ℝ) ≤
      (X : ℝ) ^ (α / 2) * (Cdiv * (X : ℝ) ^ (1 / 8 : ℝ)) :=
    mul_le_mul hQ_le hdiv_le (Nat.cast_nonneg _) (by positivity)
  calc
    |∑ q ∈ Finset.Icc 1 Q,
        (arithWeight q n).re * (truncIntegral X n (arcHalfWidth α X q) - fullIntegral X n)|
        ≤ ∑ q ∈ Finset.Icc 1 Q,
            |(arithWeight q n).re * (truncIntegral X n (arcHalfWidth α X q) - fullIntegral X n)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Finset.Icc 1 Q,
          8 * (X : ℝ) ^ (1 - α) * ((Nat.gcd q n : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ)) :=
          Finset.sum_le_sum hterm_ub
    _ = 8 * (X : ℝ) ^ (1 - α) *
          ∑ q ∈ Finset.Icc 1 Q, (Nat.gcd q n : ℝ) / (q : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Finset.mul_sum]
    _ ≤ 8 * (X : ℝ) ^ (1 - α) * (2 * Real.sqrt (Q : ℝ) * (n.divisors.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_gcd_div_sqrt_le hn1) (by positivity)
    _ = 16 * (X : ℝ) ^ (1 - α) * (Real.sqrt (Q : ℝ) * (n.divisors.card : ℝ)) := by ring
    _ ≤ 16 * (X : ℝ) ^ (1 - α) * ((X : ℝ) ^ (α / 2) * (Cdiv * (X : ℝ) ^ (1 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left hmul2 (by positivity)
    _ = 16 * Cdiv * ((X : ℝ) ^ (1 - α) * (X : ℝ) ^ (α / 2) * (X : ℝ) ^ (1 / 8 : ℝ)) := by ring
    _ = 16 * Cdiv * (X : ℝ) ^ (1 - (α / 2 - 1 / 8)) := by
          congr 1
          rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]
          congr 1
          ring

lemma main_bound_aux {α : ℝ} (hα_lo : (4 / 9 : ℝ) < α) (hα_hi : α < (9 / 20 : ℝ)) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ n ∈ Finset.Ioc (X / 2) X, Even n →
      (1 / 30 : ℝ) * (X : ℝ) ≤
        (fourierCoeffOn zero_lt_one
          ((majorUnion α X).indicator fun t =>
            (∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ α⌋₊,
              ∑ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q),
                (arcInterval α X q a).indicator
                  (fun u => ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
                    VX X (u - (a : ℝ) / (q : ℝ))) t) ^ 2)
          (n : ℤ)).re := by
  obtain ⟨Cdiv, hCdiv_pos, hdiv_bound⟩ := exists_divisors_card_subpower
  let η : ℝ := α / 2 - 1 / 8
  have hη_pos : 0 < η := by dsimp [η]; linarith
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((480 * Cdiv) ^ (1 / η))
  refine ⟨max 2048 N₁, ?_⟩
  intro X hX n hn heven
  have hX2048 : 2048 ≤ X := le_trans (le_max_left _ _) hX
  have hXN₁ : N₁ ≤ X := le_trans (le_max_right _ _) hX
  have hX1 : 1 ≤ X := by omega
  have hX40 : 40 ≤ X := by omega
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hn1 : 1 ≤ n := by
    have := (Finset.mem_Ioc.mp hn).1
    omega
  have hnX : n ≤ X := (Finset.mem_Ioc.mp hn).2
  have hsep : 2 * (X : ℝ) ^ (2 * α - 1) < 1 := by
    have hexp : 2 * α - 1 ≤ -(1 / 10 : ℝ) := by linarith
    have hle1 : (X : ℝ) ^ (2 * α - 1) ≤ (X : ℝ) ^ (-(1 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hX1R hexp
    have hgt2 : (2 : ℝ) < (X : ℝ) ^ (1 / 10 : ℝ) := by
      have h2048 : (2048 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2048
      have h1024 : (1024 : ℝ) < (X : ℝ) := by linarith
      have hr : (1024 : ℝ) ^ (1 / 10 : ℝ) = 2 := by
        have : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) := by norm_num
        rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [← hr]
      exact Real.rpow_lt_rpow (by norm_num) h1024 (by norm_num)
    have hinv : (X : ℝ) ^ (-(1 / 10 : ℝ)) = ((X : ℝ) ^ (1 / 10 : ℝ))⁻¹ :=
      Real.rpow_neg hX0.le (1 / 10 : ℝ)
    rw [hinv] at hle1
    have hlt_half : ((X : ℝ) ^ (1 / 10 : ℝ))⁻¹ < (1 / 2 : ℝ) := by
      rw [inv_lt_comm₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hQ_ge1 : 1 ≤ ⌊(X : ℝ) ^ α⌋₊ :=
    Nat.le_floor (by simpa using Real.one_le_rpow hX1R (by linarith : 0 ≤ α))
  have hW1_le : arcHalfWidth α X 1 ≤ 1 / 2 := by
    unfold arcHalfWidth
    simp only [Nat.cast_one, one_mul]
    have hle : (X : ℝ) ^ α / (X : ℝ) = (X : ℝ) ^ (α - 1) := by
      rw [Real.rpow_sub hX0, Real.rpow_one]
    rw [hle]
    have hexp : α - 1 ≤ 2 * α - 1 := by linarith
    have hr := Real.rpow_le_rpow_of_exponent_le hX1R hexp
    linarith [hsep, hr]
  rw [fourierCoeff_model_eq hX1 hsep hW1_le]
  let Q := ⌊(X : ℝ) ^ α⌋₊
  have hsplit_sum :
      ∑ q ∈ Finset.Icc 1 Q, (arithWeight q n).re * truncIntegral X n (arcHalfWidth α X q) =
        fullIntegral X n * (∑ q ∈ Finset.Icc 1 Q, (arithWeight q n).re) +
          ∑ q ∈ Finset.Icc 1 Q,
            (arithWeight q n).re * (truncIntegral X n (arcHalfWidth α X q) - fullIntegral X n) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  change (1 / 30 : ℝ) * (X : ℝ) ≤
    ∑ q ∈ Finset.Icc 1 Q, (arithWeight q n).re * truncIntegral X n (arcHalfWidth α X q)
  rw [hsplit_sum]
  have hf := fullIntegral_lower hX40 hn
  have hs := singular_sum_floor hQ_ge1 heven
  have hmain_lb : (1 / 15 : ℝ) * (X : ℝ) ≤
      fullIntegral X n * (∑ q ∈ Finset.Icc 1 Q, (arithWeight q n).re) := by
    have hf0 : 0 ≤ (X : ℝ) / 5 := by positivity
    calc
      (1 / 15 : ℝ) * (X : ℝ) = ((X : ℝ) / 5) * (1 / 3 : ℝ) := by ring
      _ ≤ fullIntegral X n * (∑ q ∈ Finset.Icc 1 Q, (arithWeight q n).re) :=
            mul_le_mul hf hs (by norm_num) (hf0.trans hf)
  have htail_ub :
      |∑ q ∈ Finset.Icc 1 Q,
        (arithWeight q n).re * (truncIntegral X n (arcHalfWidth α X q) - fullIntegral X n)| ≤
        16 * Cdiv * (X : ℝ) ^ (1 - η) :=
    tail_sum_bound hX1 hn1 hnX hW1_le hCdiv_pos hdiv_bound
  have htail_small : 16 * Cdiv * (X : ℝ) ^ (1 - η) ≤ (1 / 30 : ℝ) * (X : ℝ) := by
    have hX_gt : (480 * Cdiv) ^ (1 / η) < (X : ℝ) :=
      lt_of_lt_of_le hN₁ (by exact_mod_cast hXN₁)
    have hrpow_gt : 480 * Cdiv < (X : ℝ) ^ η := by
      have h1 := Real.rpow_lt_rpow (by positivity) hX_gt hη_pos
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη_pos.ne', Real.rpow_one] at h1
      exact h1
    have hsplit_pow : (X : ℝ) ^ (1 - η) * (X : ℝ) ^ η = (X : ℝ) := by
      rw [← Real.rpow_add hX0]
      norm_num
    have h1 : 480 * Cdiv * (X : ℝ) ^ (1 - η) ≤ (X : ℝ) ^ η * (X : ℝ) ^ (1 - η) :=
      mul_le_mul_of_nonneg_right hrpow_gt.le (Real.rpow_nonneg hX0.le _)
    rw [mul_comm ((X : ℝ) ^ η), hsplit_pow] at h1
    linarith
  have habs_neg : -(16 * Cdiv * (X : ℝ) ^ (1 - η)) ≤
      ∑ q ∈ Finset.Icc 1 Q,
        (arithWeight q n).re * (truncIntegral X n (arcHalfWidth α X q) - fullIntegral X n) :=
    neg_le_of_abs_le htail_ub
  linarith

end TaskA23481f38c73408b76b235d2Aux

open TaskA23481f38c73408b76b235d2Aux in
theorem Conjectures.Cuts.Taska23481f38c73408b76b235d2 : (have x1 : ℝ → ℕ → Set ℝ := fun (x1 : ℝ) (x2 : ℕ) => ⋃ (x3 : ℕ), ⋃ (x4 : ℤ), if (1 : ℕ) ≤ x3 ∧ (↑x3 : ℝ) ≤ (↑x2 : ℝ) ^ x1 ∧ x4.natAbs.Coprime x3 then Set.Icc ((↑x4 : ℝ) / (↑x3 : ℝ) - (↑x2 : ℝ) ^ x1 / ((↑x3 : ℝ) * (↑x2 : ℝ))) ((↑x4 : ℝ) / (↑x3 : ℝ) + (↑x2 : ℝ) ^ x1 / ((↑x3 : ℝ) * (↑x2 : ℝ))) else ∅; have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), (((16 : ℝ) * ((↑x4 : ℝ) / (↑x2 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x4 : ℝ) / (↑x2 : ℝ))).smoothTransition) • (fourier (↑x4 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x3 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); have x3 : ℝ → ℕ → ℝ → ℂ := fun (x3 : ℝ) (x4 : ℕ) (x5 : ℝ) => ∑ x6 ∈ Finset.Icc (1 : ℕ) ⌊(↑x4 : ℝ) ^ x3⌋₊, ∑ x7 ∈ Finset.range (x6 + (1 : ℕ)) with x7.Coprime x6, (Set.Icc ((↑x7 : ℝ) / (↑x6 : ℝ) - (↑x4 : ℝ) ^ x3 / ((↑x6 : ℝ) * (↑x4 : ℝ))) ((↑x7 : ℝ) / (↑x6 : ℝ) + (↑x4 : ℝ) ^ x3 / ((↑x6 : ℝ) * (↑x4 : ℝ)))).indicator (fun (x8 : ℝ) => (↑((ArithmeticFunction.moebius : ℕ → ℤ) x6) : ℂ) / (↑x6.totient : ℂ) * x2 x4 (x8 - (↑x7 : ℝ) / (↑x6 : ℝ))) x5; ∀ (x4 : ℝ), (4 / 9 : ℝ) < x4 → x4 < (9 / 20 : ℝ) → ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ ∃ (x8 : ℕ), ∀ x9 ≥ x8, ∀ x11 ∈ Finset.Ioc (x9 / (2 : ℕ)) x9, Even x11 → x7 * (↑x9 : ℝ) ≤ (fourierCoeffOn zero_lt_one ((x1 x4 x9).indicator fun (x14 : ℝ) => x3 x4 x9 x14 ^ (2 : ℕ)) (↑x11 : ℤ)).re) := by
  dsimp only
  intro α hα_lo hα_hi
  obtain ⟨X₀, hX₀⟩ := main_bound_aux hα_lo hα_hi
  refine ⟨1 / 30, by norm_num, X₀, ?_⟩
  intro X hX n hn heven
  have hx2_eq : ∀ u : ℝ,
      (∑ x4 ∈ Finset.range (X + 1),
        (((16 : ℝ) * ((↑x4 : ℝ) / (↑X : ℝ)) - 1).smoothTransition *
          ((15 : ℝ) - (16 : ℝ) * ((↑x4 : ℝ) / (↑X : ℝ))).smoothTransition) •
        (fourier (↑x4 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑u : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ))) =
      VX X u := by
    intro u
    unfold VX wX wL wR
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.real_smul, fourier_one_eq_Efn, Int.cast_natCast]
  simp_rw [hx2_eq]
  exact hX₀ X hX n hn heven
