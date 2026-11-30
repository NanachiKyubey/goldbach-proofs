import Conjectures.Goldbach.BinaryShiftExceptionUnion

open MeasureTheory

-- Phase orthogonality adapted from Conjectures.Cuts.Task51c90ad3e46ae7517e6a5b74.
private noncomputable def phase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private theorem star_phase (x : ℝ) :
    star (phase x) = Complex.exp (-(((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)) := by
  dsimp only [phase]
  change (starRingEnd ℂ) (Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)) =
    Complex.exp (-(((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

private theorem phase_mul_star (j k : ℕ) (t : ℝ) :
    phase ((j : ℝ) * t) * star (phase ((k : ℝ) * t)) =
      Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)) := by
  rw [star_phase]
  dsimp only [phase]
  rw [← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast,
    Int.cast_sub, Int.cast_natCast]
  ring

private theorem int_exp_zero_one (m : ℤ) :
    intervalIntegral
      (fun t : ℝ => Complex.exp ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)))
      (0 : ℝ) 1 MeasureTheory.volume = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · simp only [hm, ↓reduceIte]
    set c : ℂ := (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
    have hc : c ≠ 0 := by
      dsimp only [c]
      have hm0 : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
      have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero hm0 (mul_ne_zero (mul_ne_zero two_ne_zero hpi0) Complex.I_ne_zero)
    have hperiod : Complex.exp c = 1 := Complex.exp_int_mul_two_pi_mul_I m
    rw [integral_exp_mul_complex hc]
    simp [hperiod]

private lemma pairing (A B : Finset ℕ) :
    (∫ t in (0 : ℝ)..1, (∑ n ∈ A, phase (n*t)) *
      (starRingEnd ℂ) (∑ n ∈ B, phase (n*t))) = ((A ∩ B).card : ℂ) := by
  classical
  let wave (i j : ℕ) (t : ℝ) :=
    Complex.exp ((((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ))
  have hsum (t : ℝ) : (∑ n ∈ A, phase (n*t)) * (starRingEnd ℂ) (∑ n ∈ B, phase (n*t)) =
      ∑ i ∈ A, ∑ j ∈ B, wave i j t := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => phase_mul_star i j t
  simp_rw [hsum]
  rw [intervalIntegral.integral_finsetSum]
  · calc
      _ = ∑ i ∈ A, ∑ j ∈ B, (if (i : ℤ) - j = 0 then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · exact Finset.sum_congr rfl fun j _ => int_exp_zero_one _
        · intro j _
          apply Continuous.intervalIntegrable
          dsimp [wave]; fun_prop
      _ = _ := by
        simp [sub_eq_zero]
  · intro i _
    apply Continuous.intervalIntegrable
    dsimp [wave]; fun_prop

private lemma exception_pairing (A : Finset ℕ) (X : ℕ) (hA : A ⊆ Finset.range X)
    (P : ℕ → Prop) [DecidablePred P] :
    (∫ t in (0 : ℝ)..1, (∑ n ∈ A, phase (n*t)) * (starRingEnd ℂ)
      (∑ n ∈ (Finset.range X).filter P, phase (n*t))).re = ((A.filter P).card : ℝ) := by
  rw [pairing]
  have heq : A ∩ (Finset.range X).filter P = A.filter P := by
    ext n
    simp only [Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hA h.1,h.2⟩⟩
  simp [heq]

-- Parseval for a list of frequencies that may have repetitions.
private lemma frequency_energy {ι : Type*} (A : Finset ι) (f : ι → ℕ) (w : ι → ℝ) :
    (∫ t in (0 : ℝ)..1, ‖∑ i ∈ A, (w i : ℂ) * phase (f i * t)‖^2) =
      ∑ i ∈ A, ∑ j ∈ A, if f i = f j then w i * w j else 0 := by
  classical
  let wave (i j : ι) (t : ℝ) := Complex.exp
    ((((f i : ℤ) - (f j : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ))
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hpoint (t : ℝ) :
      ((‖∑ i ∈ A, (w i : ℂ) * phase (f i * t)‖^2 : ℝ) : ℂ) =
        ∑ i ∈ A, ∑ j ∈ A, ((w i : ℂ) * (w j : ℂ)) * wave i j t := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    rw [show wave i j t = phase (f i * t) * star (phase (f j * t)) from
      (phase_mul_star _ _ _).symm]
    rw [Complex.star_def]
    ring
  simp_rw [hpoint]
  push_cast
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul]
      dsimp only [wave]
      rw [int_exp_zero_one]
      by_cases h : f i = f j <;> simp [h, sub_eq_zero]
    · intro j _
      apply Continuous.intervalIntegrable
      dsimp [wave]
      fun_prop
  · intro i _
    apply Continuous.intervalIntegrable
    dsimp [wave]
    fun_prop

private lemma phase_tuple {ι : Type*} (A : Finset ι) (n : ι → ℕ) (t : ℝ) :
    (∏ i ∈ A, phase (n i * t)) = phase (((∑ i ∈ A, n i : ℕ) : ℝ) * t) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [phase]
  | insert i A hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

private lemma even_moment_formula (A : Finset ℕ) (w : ℕ → ℝ) (r : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖∑ n ∈ A, (w n : ℂ) * phase (n * t)‖^(2*r)) =
      let T := Fintype.piFinset (fun _ : Fin r => A)
      ∑ a ∈ T, ∑ b ∈ T,
        if (∑ i, a i) = ∑ i, b i then (∏ i, w (a i)) * ∏ i, w (b i) else 0 := by
  classical
  let T := Fintype.piFinset (fun _ : Fin r => A)
  let f (a : Fin r → ℕ) := ∑ i, a i
  let v (a : Fin r → ℕ) := ∏ i, w (a i)
  refine Eq.trans (intervalIntegral.integral_congr (g := fun t =>
    ‖∑ a ∈ T, (v a : ℂ) * phase (f a * t)‖^2) fun t _ => ?_) (frequency_energy T f v)
  rw [Nat.mul_comm, pow_mul, ← norm_pow, Finset.sum_pow']
  congr 2
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.prod_mul_distrib, phase_tuple]
  dsimp only [v, f]
  push_cast
  rfl

-- Real signs of absolute value at most one can be inserted in an even moment.
private lemma even_moment_majorization (A : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ n ∈ A, |w n| ≤ 1) (r : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖∑ n ∈ A, (w n : ℂ) * phase (n*t)‖ ^ (2*r)) ≤
      ∫ t in (0 : ℝ)..1, ‖∑ n ∈ A, phase (n*t)‖ ^ (2*r) := by
  classical
  have hone := even_moment_formula A (fun _ => 1) r
  simp only [Complex.ofReal_one, one_mul, Finset.prod_const_one] at hone
  rw [even_moment_formula, hone]
  apply Finset.sum_le_sum
  intro a ha
  apply Finset.sum_le_sum
  intro b hb
  split_ifs
  · have hprod (c : Fin r → ℕ) (hc : c ∈ Fintype.piFinset (fun _ : Fin r => A)) :
        |∏ i, w (c i)| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ =>
        hw _ (Fintype.mem_piFinset.mp hc i)
    apply (le_abs_self _).trans
    rw [abs_mul]
    calc
      _ ≤ 1 * |∏ i, w (b i)| := mul_le_mul_of_nonneg_right (hprod a ha) (abs_nonneg _)
      _ ≤ 1 := by simpa using hprod b hb
  · exact le_rfl

private lemma minor_holder {S K : ℝ → ℂ} (hS : Continuous S) (hK : Continuous K)
    {m : Set ℝ} (hm : MeasurableSet m) (hsub : m ⊆ Set.Ioc 0 1)
    {B p q : ℝ} (hB : 0 ≤ B) (hpq : p.HolderConjugate q)
    (hsup : ∀ t ∈ m, ‖S t‖ ≤ B) :
    (∫ t in m, ‖S t‖^2 * ‖K t‖) ≤
      B^(2/q) * (∫ t in (0:ℝ)..1, ‖S t‖^2)^(1/p) *
        (∫ t in (0:ℝ)..1, ‖K t‖^q)^(1/q) := by
  let I := Set.Ioc (0:ℝ) 1
  let F (t : ℝ) := ‖S t‖^(2/p)
  let G (t : ℝ) := ‖K t‖
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have hF : Continuous F := hS.norm.rpow_const (fun _ => Or.inr (by positivity))
  have hG : Continuous G := hK.norm
  have hint {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f I volume :=
    (hf.intervalIntegrable 0 1).1
  have hLp {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t) (r : ℝ) :
      MemLp f (ENNReal.ofReal r) (volume.restrict I) := by
    obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) hf.continuousOn
    apply memLp_of_bounded (a := 0) (b := f y) _ hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (s := I) measurableSet_Ioc] with t ht
    exact ⟨hf0 t, hy (Set.Ioc_subset_Icc_self ht)⟩
  have hf0 (t : ℝ) : 0 ≤ F t := Real.rpow_nonneg (norm_nonneg _) _
  have hg0 (t : ℝ) : 0 ≤ G t := norm_nonneg _
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0)
    (hLp hF hf0 p) (hLp hG hg0 q)
  have hFe (t : ℝ) : F t ^ p = ‖S t‖^2 := by
    dsimp only [F]
    rw [← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ hp.ne', Real.rpow_two]
  simp_rw [hFe] at H
  have hBK : Continuous (fun t => B^(2/q) * (F t * G t)) :=
    continuous_const.mul (hF.mul hG)
  have hsum : 2/q + 2/p = 2 := by
    have h := (Real.holderConjugate_iff.mp hpq).2
    simp only [div_eq_mul_inv]
    linarith
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  calc
    _ ≤ ∫ t in m, B^(2/q) * (F t * G t) := by
      apply setIntegral_mono_on ((hint ((hS.norm.pow 2).mul hG)).mono_set hsub)
        ((hint hBK).mono_set hsub) hm
      intro t ht
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (hg0 t)
      calc
        ‖S t‖^2 = ‖S t‖^(2/q) * ‖S t‖^(2/p) := by
          rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by positivity) (by positivity),
            hsum, Real.rpow_two]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hsup t ht) (by positivity)) (hf0 t)
    _ ≤ ∫ t in I, B^(2/q) * (F t * G t) := setIntegral_mono_set (hint hBK)
      (Filter.Eventually.of_forall fun t => mul_nonneg (Real.rpow_nonneg hB _)
        (mul_nonneg (hf0 t) (hg0 t))) (Filter.Eventually.of_forall hsub)
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hB _)

private noncomputable def waveSum (A : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) :=
  ∑ n ∈ A, (w n : ℂ) * phase (n*t)

private lemma continuous_waveSum (A : Finset ℕ) (w : ℕ → ℝ) : Continuous (waveSum A w) := by
  unfold waveSum phase
  fun_prop

private noncomputable def arcCoefficient (m : Set ℝ) (S : ℝ → ℂ) (n : ℕ) :=
  (∫ t in m, (S t)^2 * star (phase (n*t))).re

private lemma minor_first_moment (A : Finset ℕ) {S : ℝ → ℂ} (hS : Continuous S)
    {m : Set ℝ} (hm : MeasurableSet m) (hsub : m ⊆ Set.Ioc 0 1)
    {B : ℝ} (hB : 0 ≤ B) (hsup : ∀ t ∈ m, ‖S t‖ ≤ B) (r : ℕ) (hr : 0 < r) :
    let q : ℝ := 2*r
    (∑ n ∈ A, |arcCoefficient m S n|) ≤
      B^(2/q) * (∫ t in (0:ℝ)..1, ‖S t‖^2)^(1-1/q) *
        (∫ t in (0:ℝ)..1, ‖∑ n ∈ A, phase (n*t)‖^(2*r))^(1/q) := by
  intro q
  let p := q / (q-1)
  have hq : 1 < q := by dsimp [q]; exact_mod_cast (show 1 < 2*r by omega)
  have hpq : p.HolderConjugate q := ((Real.holderConjugate_iff_eq_conjExponent hq).mpr rfl).symm
  have hp : 1/p = 1-1/q := by
    simp only [one_div]
    linarith only [(Real.holderConjugate_iff.mp hpq).2]
  let w (n : ℕ) : ℝ := if 0 ≤ arcCoefficient m S n then 1 else -1
  have hw n : |w n| ≤ 1 := by dsimp [w]; split <;> norm_num
  let f (n : ℕ) (t : ℝ) := S t ^ 2 * star (phase (n*t))
  have hf (n : ℕ) : Continuous (f n) := by dsimp [f,phase]; fun_prop
  have hint (n : ℕ) : IntegrableOn (fun t => (w n : ℂ) * f n t) m volume :=
    (((hf n).const_mul (w n : ℂ)).intervalIntegrable 0 1).1.mono_set hsub
  have hpoint (t : ℝ) : (∑ n ∈ A, (w n : ℂ) * f n t) = S t^2 * star (waveSum A w t) := by
    unfold waveSum
    rw [star_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    simp only [f, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  have hsgn (n : ℕ) : |arcCoefficient m S n| = w n * arcCoefficient m S n := by
    by_cases h : 0 ≤ arcCoefficient m S n
    · simp [w,h,abs_of_nonneg h]
    · simp [w,h,abs_of_neg (lt_of_not_ge h)]
  have heq : (∑ n ∈ A, |arcCoefficient m S n|) =
      (∫ t in m, S t^2 * star (waveSum A w t)).re := by
    simp_rw [← hpoint]
    rw [integral_finsetSum _ (fun n _ => hint n), Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, Complex.re_ofReal_mul, hsgn]
    rfl
  have hK := continuous_waveSum A w
  have HH := minor_holder hS hK hm hsub hB hpq hsup
  rw [hp] at HH
  have hmoment : (∫ t in (0:ℝ)..1, ‖waveSum A w t‖^q) ≤
      ∫ t in (0:ℝ)..1, ‖∑ n ∈ A, phase (n*t)‖^(2*r) := by
    have hqn : q = ((2*r : ℕ) : ℝ) := by simp [q]
    simp only [hqn, Real.rpow_natCast, waveSum]
    exact even_moment_majorization A w (fun n _ => hw n) r
  calc
    _ = _ := heq
    _ ≤ ‖∫ t in m, S t^2 * star (waveSum A w t)‖ := Complex.re_le_norm _
    _ ≤ ∫ t in m, ‖S t‖^2 * ‖waveSum A w t‖ := by
      apply (norm_integral_le_integral_norm _).trans_eq
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by simp [norm_pow]
    _ ≤ _ := HH.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (intervalIntegral.integral_nonneg zero_le_one fun t _ =>
        Real.rpow_nonneg (norm_nonneg _) _) hmoment (by positivity)) (mul_nonneg (Real.rpow_nonneg hB _) (Real.rpow_nonneg
          (intervalIntegral.integral_nonneg zero_le_one (fun t _ => sq_nonneg _)) _)))

private lemma minor_tail_card (A : Finset ℕ) (m : Set ℝ) (S : ℝ → ℂ)
    {T U : ℝ} (hT : 0 < T) (hU : (∑ n ∈ A, |arcCoefficient m S n|) ≤ U) :
    ((A.filter (fun n => T ≤ |arcCoefficient m S n|)).card : ℝ) ≤ U / T := by
  classical
  let bad := A.filter (fun n => T ≤ |arcCoefficient m S n|)
  apply (le_div_iff₀ hT).mpr
  calc
    (bad.card : ℝ) * T = ∑ _n ∈ bad, T := by simp
    _ ≤ ∑ n ∈ bad, |arcCoefficient m S n| := Finset.sum_le_sum fun n hn =>
      (Finset.mem_filter.mp hn).2
    _ ≤ ∑ n ∈ A, |arcCoefficient m S n| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _ => abs_nonneg _)
    _ ≤ U := hU

private lemma mass_saving {M X δ : ℝ} (hM : 0 < M) (hX : M ≤ X) (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 1) : M * X^(-δ) ≤ (1+M)^(1-δ) := by
  calc
    _ ≤ M * M^(-δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hM hX (neg_nonpos.mpr hδ)) hM.le
    _ = M^(1-δ) := by rw [sub_eq_add_neg, Real.rpow_add hM, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow hM.le (by linarith) (sub_nonneg.mpr hδ')



private lemma scale_mass_saving {M Z F δ : ℝ} (hM : 0 < M) (hZ : 0 < Z)
    (hF : 1 ≤ F) (hMZ : M ≤ F*Z) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    M * Z^(-δ) ≤ F*(1+M)^(1-δ) := by
  have h := mass_saving hM hMZ hδ hδ1
  have hf : 0 < F := zero_lt_one.trans_le hF
  have he : F^δ * (F*Z)^(-δ) = Z^(-δ) := by
    rw [Real.mul_rpow hf.le hZ.le, ←mul_assoc, ← Real.rpow_add hf]
    simp
  calc
    _ = F^δ * (M*(F*Z)^(-δ)) := by calc
      _ = M*(F^δ * (F*Z)^(-δ)) := congrArg (M * ·) he.symm
      _ = _ := by ring
    _ ≤ F^δ * (1+M)^(1-δ) := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hf.le _)
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hF hδ1).trans_eq
      (Real.rpow_one _)) (Real.rpow_nonneg (by positivity) _)

-- Adapted from the verified BinaryShiftExceptionUnion signed-floor proof so the
-- exceptional modulus remains explicit for the thin-set divisor estimate.
namespace ThinSigned
open Finset Filter GoldbachSignedPairs GoldbachWeightedMajorResidual GoldbachWeightedException
open scoped Classical
private theorem norm_sub_triangle (a b c : ℂ) : ‖a-c‖ ≤ ‖a-b‖+‖b-c‖ := by
  rw [show a-c = (a-b)+(b-c) by ring]
  exact norm_add_le _ _
section
variable [GoldbachMajorCutoff]
private theorem floor_with_class {θ η L : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hSharp : FixedModulusClassBound θ) (hη : 0 < η) (hL : 0 ≤ L)
    (hSep : SeparatedSpectralCutoff η L)
    (hCapped : ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → Even m →
      ‖shortSmoothCoefficient X m-cappedSmoothCoefficient X m L‖ ≤
        ((1-θ)/40)*(X:ℝ)*globalOrdinarySingularSeries m) :
    ∃ (H : ℕ) (c : ℝ), 0<H ∧ 0<c ∧
      ∀ᶠ X : ℕ in atTop, ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
        (classModulus (cappedGlobalModes X L) globalLevel H m:ℝ) ≤ (X:ℝ)^(81/400:ℝ) →
        c*(X:ℝ) ≤ (shortSignedCoefficient X m).re := by
  let ε := (1-θ)/40
  have hε : 0 < ε := div_pos (sub_pos.mpr hθ₁) (by norm_num)
  obtain ⟨K,H,hK,hH,hSupport⟩ := eventually_norm_capped_sub_supported_le hε L
  obtain ⟨A,hA,hFull⟩ := eventually_norm_supportedSmooth_sub_full_le hη hSep (H:=H) hK
  obtain ⟨T,hT,hCompact⟩ := eventually_norm_supportedFull_sub_compact_le hε L K H
  obtain ⟨s,hs,hSing⟩ := globalOrdinarySingularSeries_pos_uniform
  have hSharp' := eventually_compact_class_mass_bound (K:=K) hθ hSharp hH hL
    (zero_le_one.trans hT)
  refine ⟨H,((1-θ)/8)*s,hH,mul_pos (by linarith only [hθ₁]) hs,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_norm_shortSigned_sub_smooth_le hε,
    hCapped,hSupport,hFull,hCompact,hSharp',
    eventually_const_mul_neg_power_le (div_pos hη (by norm_num : (0:ℝ)<16)) hε A,
    eventually_compactFullCoefficient_re_lower hK hH hL (zero_le_one.trans hT) hθ₁.le]
    with X hX hsmooth hcap hsupp hfull hcompact hsharp hSmall hP m hm he hMod
  obtain ⟨hm₁,hm₂⟩ := GoldbachCenterWindows.mem_centralWindow.mp hm
  have hm0 : 0 < m := by omega
  have hmX : m ≤ 4*X := by omega
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0<X from hX)
  have hLeft : (5/2:ℝ)*(X:ℝ) ≤ (m:ℝ) := by
    have h' : (5:ℝ)*(X:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hm₁
    linarith only [h']
  have hRight : (m:ℝ) ≤ (7/2:ℝ)*(X:ℝ) := by
    have h' : (2:ℝ)*(m:ℝ) ≤ 7*(X:ℝ) := by exact_mod_cast hm₂
    linarith only [h']
  let S := globalOrdinarySingularSeries m
  have hS : 0 ≤ S := (hs.trans (hSing m hm0 he)).le
  have a₁ := hsmooth m hm0 he
  have a₂ := hcap m hm0 he
  have a₃ := hsupp m hm0 he
  have a₄ : ‖supportedSmoothCoefficient X m L K H-supportedFullCoefficient X m L K H‖ ≤
      ε*(X:ℝ)*S := (hfull m hm0 hmX he hLeft hRight).trans (by
    change A*(X:ℝ)*S*(X:ℝ)^(-(η/16)) ≤ ε*(X:ℝ)*S
    calc
      _ = (A*(X:ℝ)^(-(η/16)))*((X:ℝ)*S) := by ring
      _ ≤ ε*((X:ℝ)*S) := mul_le_mul_of_nonneg_right hSmall (mul_nonneg hx.le hS)
      _ = _ := by ring)
  have a₅ := hcompact m hm0 hLeft hRight
  have hErr : ‖shortSignedCoefficient X m-compactFullCoefficient X m L T K H‖ ≤
      5*ε*(X:ℝ)*S := by
    calc
      _ ≤ ‖shortSignedCoefficient X m-shortSmoothCoefficient X m‖+
        ‖shortSmoothCoefficient X m-cappedSmoothCoefficient X m L‖+
        ‖cappedSmoothCoefficient X m L-supportedSmoothCoefficient X m L K H‖+
        ‖supportedSmoothCoefficient X m L K H-supportedFullCoefficient X m L K H‖+
        ‖supportedFullCoefficient X m L K H-compactFullCoefficient X m L T K H‖ := by
          have h₁ := norm_sub_triangle (shortSignedCoefficient X m) (supportedFullCoefficient X m L K H)
            (compactFullCoefficient X m L T K H)
          have h₂ := norm_sub_triangle (shortSignedCoefficient X m) (supportedSmoothCoefficient X m L K H)
            (supportedFullCoefficient X m L K H)
          have h₃ := norm_sub_triangle (shortSignedCoefficient X m) (cappedSmoothCoefficient X m L)
            (supportedSmoothCoefficient X m L K H)
          have h₄ := norm_sub_triangle (shortSignedCoefficient X m) (shortSmoothCoefficient X m)
            (cappedSmoothCoefficient X m L)
          linarith only [h₁,h₂,h₃,h₄]
      _ ≤ _ := by linarith only [a₁,a₂,a₃,a₄,a₅,
        show (1-θ)/40*(X:ℝ)*S = ε*(X:ℝ)*S by rfl]
  have hRe : (compactFullCoefficient X m L T K H).re-5*ε*(X:ℝ)*S ≤ (shortSignedCoefficient X m).re := by
    have hh := (neg_le_neg (Complex.abs_re_le_norm
      (shortSignedCoefficient X m-compactFullCoefficient X m L T K H))).trans
      (neg_abs_le (shortSignedCoefficient X m-compactFullCoefficient X m L T K H).re)
    rw [Complex.sub_re] at hh
    linarith only [hErr,hh]
  have hFloor := hP m hm0 he hLeft hRight (hsharp m hm0 hMod)
  calc
    _ ≤ ((1-θ)/8)*(X:ℝ)*S := by
      have hs' := (hSing m hm0 he).le
      have hfac : 0 ≤ ((1-θ)/8)*(X:ℝ) :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hθ₁.le) (by norm_num)) hx.le
      calc
        _ = ((1-θ)/8)*(X:ℝ)*s := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs' hfac
    _ ≤ _ := by
      have hr : ((1-θ)/8)*(X:ℝ)*S = (1-θ)*((X:ℝ)/4)*S-5*ε*(X:ℝ)*S := by
        dsimp only [ε]; ring
      linarith only [hFloor,hRe,hr]
end

private theorem portable_nominal_cutoff_bounds (X : ℕ) (hX : 2^200≤4*X) :
    let x := (((4*X:ℕ):ℝ))
    let y := x^(41/200:ℝ)
    x^(203/1000:ℝ)≤2*(⌊y⌋₊:ℝ) ∧ x^(1/5:ℝ)≤(⌊y⌋₊:ℝ) ∧ (⌊y⌋₊:ℝ)≤y := by
  intro x y
  have hXr : (2:ℝ)^200≤x := by
    change (2:ℝ)^200≤((4*X:ℕ):ℝ)
    exact_mod_cast hX
  have hx1 : 1≤x := (show (1:ℝ)≤(2:ℝ)^200 by norm_num).trans hXr
  have hx0 : 0<x := zero_lt_one.trans_le hx1
  have ha := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤(2:ℝ)^200) hXr
    (by norm_num : (0:ℝ)≤1/200)
  rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)] at ha
  norm_num at ha
  have hm : 2*x^(1/5:ℝ)≤y := calc
    _ ≤ x^(1/200:ℝ)*x^(1/5:ℝ) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = y := by rw [←Real.rpow_add hx0]; norm_num [y]
  have hy0 : 0≤y := Real.rpow_nonneg hx0.le _
  have h1 : 1≤x^(1/5:ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hfloor : y < (⌊y⌋₊:ℝ)+1 := Nat.lt_floor_add_one y
  have hpow : x^(203/1000:ℝ)≤y := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  refine ⟨hpow.trans ?_,?_,Nat.floor_le hy0⟩
  · linarith only [hfloor,hm,h1]
  · linarith only [hfloor,hm,h1]

noncomputable local instance : GoldbachMajorCutoff where
  value X := ⌊((4*X:ℕ):ℝ)^(41/200:ℝ)⌋₊
  lower X hX := (portable_nominal_cutoff_bounds X hX).1
  principalLower X hX := (portable_nominal_cutoff_bounds X hX).2.1
  upper X hX := (portable_nominal_cutoff_bounds X hX).2.2

private theorem spectrum_floor :
    ∃ (C : GoldbachMajorCutoff) (L c : ℝ) (H N : ℕ), 0<c ∧ 0<H ∧
      ∀ᶠ X : ℕ in atTop, (@cappedGlobalModes C X L).card ≤ N ∧
        ∀ m ∈ GoldbachCenterWindows.centralWindow X, Even m →
          (classModulus (@cappedGlobalModes C X L) globalLevel H m:ℝ) ≤ (X:ℝ)^(81/400:ℝ) →
          c*(X:ℝ) ≤ (@majorCoefficient C X m).re := by
  obtain ⟨θ,hθ,hθ₁,hClass⟩ := GoldbachSignedPairs.fixedModulusClassBound_via_public_square
  obtain ⟨L,hL,hBound⟩ := exists_uniform_gap_cap (div_pos (sub_pos.mpr hθ₁) (by norm_num : (0:ℝ)<40))
  obtain ⟨C,η,hη,hSep⟩ := exists_majorCutoff_separated L
  let : GoldbachMajorCutoff := C
  obtain ⟨H,c,hH,hc,hFloor⟩ := floor_with_class hθ hθ₁ hClass hη hL hSep (hBound.mono (fun X h => h C))
  obtain ⟨N,hN⟩ := eventually_capped_mode_card_bounded L
  refine ⟨C,L,c/2,H,N,by positivity,hH,?_⟩
  filter_upwards [hFloor,hN,signed_coefficient_error_le_eventually shortNearArcCorrection
      continuous_shortNearArcCorrection short_near_model_remainder_log_saving hc] with X hf hn herr
  refine ⟨hn,?_⟩
  intro m hm he hMod
  have hs := hf m hm he hMod
  have hd := herr m
  have hreal := (abs_le.mp (Complex.abs_re_le_norm
    (majorCoefficient X m - signedModelCoefficient shortNearArcCorrection X m))).1
  simp only [Complex.sub_re] at hreal
  change c*(X:ℝ) ≤ (signedModelCoefficient shortNearArcCorrection X m).re at hs
  linarith only [hs,hd,hreal]
end ThinSigned


open scoped Classical
private lemma divisor_family_count {ι : Type*} (S : Finset ι) (r : ι → ℕ) (H R : ℕ)
    (hH : 0 < H) (A : Finset ℕ) (hA : A ⊆ Finset.range R)
    {T a L : ℝ} (hT : 0<T) (ha : 0<a) (hL : 0≤L)
    (hcount : ∀ d : ℕ, 1 ≤ d → d ≤ R →
      ((A.filter (fun m => d ∣ m)).card:ℝ) ≤ L*A.card*(d:ℝ)^(-a)) :
    ((A.filter (fun m => 0 < m ∧ T < (((S.filter (fun i => r i ∣ H*m)).lcm r : ℕ):ℝ))).card:ℝ) ≤
      (2:ℝ)^S.card * (L*A.card*(T/H)^(-a)) := by
  classical
  let B (s : Finset ι) := A.filter (fun m => 0 < m ∧ T < ((s.lcm r : ℕ):ℝ) ∧ s.lcm r ∣ H*m)
  have hcover : A.filter (fun m => 0 < m ∧ T < (((S.filter (fun i => r i ∣ H*m)).lcm r : ℕ):ℝ)) ⊆
      S.powerset.biUnion B := by
    intro m hm
    obtain ⟨hmA,hm0,hlarge⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      Finset.mem_filter.mpr ⟨hmA,hm0,hlarge,Finset.lcm_dvd (fun i hi => (Finset.mem_filter.mp hi).2)⟩⟩
  have hpiece (s : Finset ι) : ((B s).card:ℝ) ≤ L*A.card*(T/H)^(-a) := by
    by_cases hb : (B s).Nonempty
    · obtain ⟨m,hm⟩ := hb
      let q := s.lcm r
      let d := q/(q.gcd H)
      have ⟨hmA,hm0,ht,hmq⟩ := Finset.mem_filter.mp hm
      have hq : 0<q := by exact_mod_cast hT.trans ht
      have hg : 0<q.gcd H := Nat.gcd_pos_of_pos_right q hH
      have hgd : d*(q.gcd H)=q := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
      have hd0 : 0<d := Nat.div_pos (Nat.gcd_le_left _ hq) hg
      have hdvd (m : ℕ) (hm : q ∣ H*m) : d ∣ m := by
        have hcop := Nat.coprime_div_gcd_div_gcd hg
        apply hcop.dvd_of_dvd_mul_left
        apply Nat.dvd_of_mul_dvd_mul_right hg
        change (q / q.gcd H)*q.gcd H ∣ (H/q.gcd H*m)*q.gcd H
        rw [Nat.div_mul_cancel (Nat.gcd_dvd_left ..),mul_right_comm,Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]
        exact hm
      have hdR : d≤R := (Nat.le_of_dvd hm0 (hdvd m hmq)).trans (Finset.mem_range.mp (hA hmA)).le
      have hTd : T/H ≤ d := by
        apply (div_le_iff₀ (by exact_mod_cast hH : (0:ℝ)<H)).mpr
        exact ht.le.trans (by exact_mod_cast (show q≤d*H by calc q = d*q.gcd H := hgd.symm
                                                                _ ≤ d*H := Nat.mul_le_mul_left _ (Nat.gcd_le_right _ hH)))
      have hsub : B s ⊆ A.filter (fun m => d ∣ m) := by
        intro z hz
        obtain ⟨hzA,_,_,hzq⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hzA,hdvd z hzq⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ((hcount d hd0 hdR).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (div_pos hT (by exact_mod_cast hH))
          hTd (neg_nonpos.mpr ha.le)) (by positivity)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hb]
      simp only [Finset.card_empty,Nat.cast_zero]
      positivity
  calc _ ≤ ∑ s ∈ S.powerset, ((B s).card:ℝ) := by exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
       _ ≤ ∑ _s ∈ S.powerset, L*A.card*(T/H)^(-a) := Finset.sum_le_sum (fun s _ => hpiece s)
       _ = _ := by simp [nsmul_eq_mul]



private lemma central_grid (b R n : ℕ) (hR : 200*b^2 ≤ R) (hb : 2≤b)
    (hn : n<R) (hsize : R ≤ b^2*n) :
    let h := R/(100*b^2)
    ∃ j ∈ Finset.Icc 1 (200*b^2), 5*(j*h)≤2*n ∧ 2*n≤7*(j*h) ∧ j*h≤R := by
  intro h
  have hb0 : 0<b^2 := by positivity
  have hh : 0<h := Nat.div_pos (by omega) (by positivity)
  have hlo : h*(100*b^2)≤R := Nat.div_mul_le_self .. 
  have hhi : R<(h+1)*(100*b^2) := by simpa [h,mul_comm] using Nat.lt_mul_div_succ R (show 0<100*b^2 by positivity)
  have hsep : 100*h ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ hb0
    calc 100*h*b^2 = h*(100*b^2) := by ring
         _ ≤ _ := (hlo.trans hsize).trans_eq (Nat.mul_comm ..)
  let j := n/(3*h)
  have h₁ : j*(3*h) ≤ n := Nat.div_mul_le_self .. 
  have h₂ : n < (j+1)*(3*h) := by simpa [j,mul_comm] using Nat.lt_mul_div_succ n (show 0<3*h by positivity)
  have hj : 6 ≤ j := (Nat.le_div_iff_mul_le (by positivity : 0<3*h)).mpr (by omega)
  have hjh : 6*h≤j*h := Nat.mul_le_mul_right h hj
  have hbig : R ≤ (200*b^2)*h := by
    have hc := Nat.mul_le_mul_right (100*b^2) (show h+1≤2*h by omega)
    nlinarith only [hhi,hc]
  have hjR : j*h≤R := by nlinarith only [h₁,hn,Nat.zero_le (j*h)]
  refine ⟨j,Finset.mem_Icc.mpr ⟨by omega,Nat.le_of_mul_le_mul_right (hjR.trans hbig) hh⟩,?_,?_,hjR⟩
  · nlinarith only [h₁,Nat.zero_le (j*h)]
  · nlinarith only [h₂,hjh]


namespace ThinWeighted
open Finset Filter MeasureTheory GoldbachSmoothWindow GoldbachPrincipalSeries GoldbachWeightedException
open GoldbachPolynomialMinor205 (series wave scale representations)
open GoldbachMovingWindows (primeLog primeLog_energy)
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped Classical
variable [GoldbachMajorCutoff]

private theorem weight_energy (X : ℕ) :
    (∑ k ∈ Finset.range (4 * X + 1), (primeWeight X k)^2) ≤
      Real.log 4 * ((4 * X : ℕ) : ℝ) * Real.log ((4 * X : ℕ) : ℝ) := by
  refine (Finset.sum_le_sum (g := fun k => (primeLog k)^2) fun k _ => ?_).trans (primeLog_energy (4 * X))
  obtain ⟨hl, hu⟩ := weight_range ((k : ℝ) / (X : ℝ))
  rw [primeWeight, mul_pow]
  have hw : (scaledWeight (X : ℝ) (k : ℝ)) ^ 2 ≤ 1 := by
    simpa only [scaledWeight, one_pow] using pow_le_pow_left₀ hl hu 2
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (sq_nonneg (primeLog k))

open Set in
private theorem smooth_weight_variation : ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℕ, 0 < X →
    totalVariation (fun j => scaledWeight (X : ℝ) (j : ℝ)) (2 * X) ≤ 4 * K := by
  obtain ⟨M, hM, hderiv⟩ := weight_derivative_bound 1
  refine ⟨M, hM, ?_⟩
  intro X hX
  have hXR : 0 < (X : ℝ) := by exact_mod_cast hX
  have hLip (x y : ℝ) : |weight y - weight x| ≤ M * |y - x| := by
    have hb (t : ℝ) : ‖deriv weight t‖ ≤ M := by
      simpa only [iteratedDeriv_one] using hderiv t
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (weight_smooth (n := 1)).differentiable (by norm_num) t)
      (fun t _ => hb t) (mem_univ x) (mem_univ y)
  have h0 : scaledWeight (X : ℝ) ((0 : ℕ) : ℝ) = 0 := by
    apply weight_zero
    left
    norm_num
  have h2 : scaledWeight (X : ℝ) ((2 * X : ℕ) : ℝ) = 0 := by
    apply weight_zero
    right
    push_cast
    exact (le_div_iff₀ hXR).mpr (by linarith)
  have hs (j : ℕ) :
      |scaledWeight (X : ℝ) ((j + 1 : ℕ) : ℝ) - scaledWeight (X : ℝ) (j : ℝ)| ≤ M / (X : ℝ) := by
    unfold scaledWeight
    have he : ((j + 1 : ℕ) : ℝ) / (X : ℝ) - (j : ℝ) / (X : ℝ) = 1 / (X : ℝ) := by
      push_cast
      rw [← sub_div]
      ring
    simpa only [he, abs_of_pos (one_div_pos.mpr hXR), mul_one_div] using
      hLip ((j : ℝ) / (X : ℝ)) (((j + 1 : ℕ) : ℝ) / (X : ℝ))
  unfold totalVariation
  dsimp only
  rw [h0, h2, abs_zero, zero_add, add_zero]
  calc
    _ ≤ ∑ _j ∈ Finset.range (2 * X), M / (X : ℝ) := Finset.sum_le_sum fun j _ => hs j
    _ = 2 * M := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      field_simp
    _ ≤ _ := by linarith

private theorem weight_variation : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 0 < X →
    GoldbachNarrowMajor.abelVariation X (2 * X - 1)
       (fun k => (scaledWeight (X : ℝ) (k : ℝ) : ℂ)) ≤ C := by
  obtain ⟨K, hK, hvar⟩ := smooth_weight_variation
  refine ⟨1 + 4 * K, by positivity, ?_⟩
  intro X hX
  let w (k : ℕ) := scaledWeight (X : ℝ) (k : ℝ)
  have hw (k : ℕ) : 0 ≤ w k ∧ w k ≤ 1 := weight_range ((k : ℝ) / (X : ℝ))
  have hsub : Finset.Ioc X (2 * X - 1 - 1) ⊆ Finset.range (2 * X) := by
    intro k hk
    have hh := (mem_Ioc.mp hk).2
    exact mem_range.mpr (by omega)
  have hterm (k : ℕ) : ‖((w k : ℝ) : ℂ) - ((w (k + 1) : ℝ) : ℂ)‖ = |w (k + 1) - w k| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  change ‖(w (2 * X - 1) : ℂ)‖ + ∑ j ∈ Finset.Ioc X (2 * X - 1 - 1),
    ‖(w j : ℂ) - (w (j + 1) : ℂ)‖ ≤ 1 + 4 * K
  simp_rw [hterm]
  refine add_le_add ?_ ?_
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _).1]
    exact (hw _).2
  · apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans
    have hh := hvar X hX
    change |w 0| + (∑ j ∈ Finset.range (2 * X), |w (j + 1) - w j|) + |w (2 * X)| ≤ 4 * K at hh
    linarith only [hh, abs_nonneg (w 0), abs_nonneg (w (2 * X))]

private theorem arc_measurable (X : ℕ) : MeasurableSet (GoldbachNarrowMajor.arcs (4 * X) (cutoff X)) :=
  GoldbachEstermann.measurable_block_arcs (cutoff X) (4 * X)

omit [GoldbachMajorCutoff] in
private theorem integrand_continuous (X m : ℕ) : Continuous (integrand X m) := by
  unfold integrand primeSeries series wave
  fun_prop

private theorem coefficients_cancel {X m : ℕ} (hm : representations m = 0) :
    majorCoefficient X m + minorCoefficient X m = 0 := by
  have hpairs (i j : ℕ) (he : i + j = m) : primeWeight X i * primeWeight X j = 0 := by
    have hn : ¬ (i.Prime ∧ j.Prime) := by
      intro h
      have hf : i ∈ (Finset.range (m + 1)).filter (fun p => p.Prime ∧ (m - p).Prime) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h.1, ?_⟩
        rw [show m - i = j by omega]
        exact h.2
      exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨i, hf⟩)) hm
    by_cases hi : i.Prime
    · have hj : ¬ j.Prime := fun h => hn ⟨hi, h⟩
      simp [primeWeight, primeLog, hj]
    · simp [primeWeight, primeLog, hi]
  have hz : (∫ t in (0 : ℝ)..1, integrand X m t) = 0 :=
    WindowBessel.ExceptionalCoefficients.zero_from_pairs (primeWeight X) m (4 * X) hpairs
  rw [major_eq_indicator]
  exact (WindowBessel.ExceptionalCoefficients.indicator_integral_split
    (arc_measurable X) ((integrand_continuous X m).intervalIntegrable 0 1)).trans hz


private def domain (X : ℕ) := Set.Ioc (0:ℝ) 1 ∩ (GoldbachNarrowMajor.arcs (4*X) (cutoff X))ᶜ
private lemma minor_re (X m : ℕ) : (minorCoefficient X m).re = arcCoefficient (domain X) (primeSeries X) m := by
  unfold minorCoefficient arcCoefficient domain
  rw [intervalIntegral.integral_of_le zero_le_one,MeasureTheory.setIntegral_indicator (arc_measurable X).compl]
  apply congrArg Complex.re
  apply MeasureTheory.setIntegral_congr_fun ((measurableSet_Ioc).inter (arc_measurable X).compl)
  intro t _
  unfold integrand
  dsimp only
  rw [star_phase]
  congr 1
  unfold wave
  push_cast
  congr 1
  ring

omit [GoldbachMajorCutoff] in
private lemma log_absorb (D e : ℝ) (hD : 0<D) (he : 0<e) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, D*(Real.log ((4*X:ℕ):ℝ))^k ≤ (X:ℝ)^e := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k:ℝ) he).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (by positivity : 0 < 1/(D*2^k))
  filter_upwards [h,eventually_ge_atTop (4:ℕ)] with X hh hX
  have hx : (4:ℝ)≤X := by exact_mod_cast hX
  have hx0 : (0:ℝ)<X := by linarith
  have hL := Real.log_nonneg (by linarith : (1:ℝ)≤X)
  change ‖(Real.log (X:ℝ))^(k:ℝ)‖ ≤ (1/(D*2^k))*‖(X:ℝ)^e‖ at hh
  rw [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hL _),Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at hh
  have hlog : Real.log ((4*X:ℕ):ℝ) ≤ 2*Real.log X := by
    push_cast
    rw [Real.log_mul (by norm_num) hx0.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<4) hx]
  calc _ ≤ D*(2*Real.log X)^k := mul_le_mul_of_nonneg_left
             (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog _) hD.le
       _ = (D*2^k)*(Real.log X)^k := by rw [mul_pow]; ring
       _ ≤ _ := by
         have hd : 0<D*2^k := by positivity
         rw [one_div_mul_eq_div] at hh
         simpa only [mul_comm (D*2^k)] using (le_div_iff₀ hd).mp hh

private lemma block_sup : ∀ᶠ X : ℕ in atTop, ∀ t ∈ domain X,
    ‖primeSeries X t‖ ≤ (X:ℝ)^(1-1/16:ℝ) := by
  obtain ⟨D, hD, hvar⟩ := weight_variation
  obtain ⟨N, hN⟩ := eventually_atTop.1 GoldbachNarrowMajor.weighted_minor_prefix
  filter_upwards [eventually_ge_atTop (max N (2 ^ 200)),log_absorb (D*800000) (1/40) (by positivity) (by norm_num) 4] with X hX hlog
  let n := 4 * X
  let P := cutoff X
  have hX0 : 0 < X := by
    have h := (le_max_right N (2 ^ 200)).trans hX
    exact (by positivity : 0 < (2 ^ 200 : ℕ)).trans_le h
  have hn : 2 ^ 200 ≤ n := ((le_max_right N _).trans hX).trans (by dsimp [n]; omega)
  have hnN : N ≤ n := ((le_max_left N _).trans hX).trans (by dsimp [n]; omega)
  obtain ⟨hP, _, _, hPn, _⟩ := GoldbachWeightedException.chosen_cutoff_bounds (X:=X) hn
  have hPN : P ≤ n := by change 2 * P ≤ n at hPn; omega
  have hP' : 1 ≤ P := hP
  let B := 100000 * Real.log (n : ℝ) ^ 4 * scale n P
  have hB : 0 ≤ B := by unfold B scale; positivity
  have hminor : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ GoldbachNarrowMajor.arcs n P →
      ‖series n (primeWeight X) t‖ ≤ D * B := by
    intro t ht hnot
    change ‖primeSeries X t‖ ≤ D * B
    rw [primeSeries_eq_block hX0]
    have hab : X < 2 * X - 1 := by
      have h : 2 ≤ X := (by norm_num : 2 ≤ 2 ^ (200 : ℕ)).trans ((le_max_right N _).trans hX)
      omega
    have h := hN n hnN P hP' hPN t ht hnot X (2 * X - 1) hab (by dsimp [n]; omega)
      (fun k => (scaledWeight (X : ℝ) (k : ℝ) : ℂ))
    exact h.trans (mul_le_mul_of_nonneg_right (hvar X hX0) hB)
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast hX0
  have hx0 := zero_lt_one.trans_le hx1
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1≤n by dsimp [n]; omega)
  have hn0 := zero_lt_one.trans_le hn1
  have hlarge := (chosen_cutoff_bounds (X:=X) hn).2.1
  have hroot : (n:ℝ)^(1/10:ℝ) ≤ Real.sqrt P := by
    rw [Real.sqrt_eq_rpow]
    have hf := Real.rpow_le_rpow (Real.rpow_nonneg hn0.le _) hlarge (by norm_num : (0:ℝ)≤1/2)
    rw [←Real.rpow_mul hn0.le] at hf
    norm_num at hf
    exact hf
  have hsc : scale n P ≤ 2*(n:ℝ)^(9/10:ℝ) := by
    have hf := div_le_div_of_nonneg_left hn0.le (Real.rpow_pos_of_pos hn0 _) hroot
    have heq : (n:ℝ)/(n:ℝ)^(1/10:ℝ) = (n:ℝ)^(9/10:ℝ) := by
      rw [show (9/10:ℝ)=1-1/10 by norm_num,Real.rpow_sub hn0, Real.rpow_one]
    rw [heq] at hf
    change (n:ℝ)/Real.sqrt P + (n:ℝ)^(4/5:ℝ) ≤ _
    linarith [Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (4/5:ℝ)≤9/10)]
  have hnX : (n:ℝ)^(9/10:ℝ) ≤ 4*(X:ℝ)^(9/10:ℝ) := by
    dsimp only [n]; push_cast; rw [Real.mul_rpow (by norm_num) hx0.le]
    gcongr
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4) (by norm_num : (9/10:ℝ)≤1)).trans_eq (Real.rpow_one _)
  intro t ht
  have ht' := hminor t (Set.Ioc_subset_Icc_self ht.1) ht.2
  apply ht'.trans
  calc D*B ≤ D*(100000*(Real.log n)^4*(2*(4*(X:ℝ)^(9/10:ℝ)))) := by dsimp only [B]; gcongr; linarith only [hsc,hnX]
       _ = ((D*800000)*(Real.log n)^4)*(X:ℝ)^(9/10:ℝ) := by ring
       _ ≤ (X:ℝ)^(1/40:ℝ)*(X:ℝ)^(9/10:ℝ) := mul_le_mul_of_nonneg_right hlog (by positivity)
       _ ≤ _ := by rw [←Real.rpow_add hx0]; apply Real.rpow_le_rpow_of_exponent_le hx1; norm_num

private lemma block_energy {η : ℝ} (hη : 0<η) : ∀ᶠ X : ℕ in atTop,
    (∫ t in (0:ℝ)..1, ‖primeSeries X t‖^2) ≤ (X:ℝ)^(1+η) := by
  filter_upwards [log_absorb (4*Real.log 4) η (by positivity) hη 1,eventually_ge_atTop (1:ℕ)] with X h hx
  have ht := weight_energy X
  have hp := frequency_energy (range (4*X+1)) id (primeWeight X)
  change (∫ t in (0:ℝ)..1, ‖primeSeries X t‖^2) = _ at hp
  rw [hp]
  simp only [id_eq,Finset.sum_ite_eq] 
  calc _ = ∑ i ∈ range (4*X+1), (primeWeight X i)^2 := by apply sum_congr rfl; intro i hi; simp [hi,pow_two]
       _ ≤ _ := ht
       _ = (X:ℝ)*((4*Real.log 4)*(Real.log ((4*X:ℕ):ℝ))^1) := by push_cast; ring
       _ ≤ (X:ℝ)*(X:ℝ)^η := mul_le_mul_of_nonneg_left h (by positivity)
       _ = _ := by rw [Real.rpow_add (by exact_mod_cast hx : 0<(X:ℝ)),Real.rpow_one]

private lemma weighted_minor_count
    (r : ℕ) (hr : 0 < r) (C : ℝ) (hC : 0 < C) :
    let q : ℝ := 2*r
    let δ := (1/4:ℝ) / (16*q)
    ∀ᶠ X : ℕ in Filter.atTop, ∀ A : Finset ℕ,
      (∫ t in (0:ℝ)..1, ‖∑ n ∈ A, phase (n*t)‖^(2*r)) ≤
        C * (A.card : ℝ)^(2*r) * (X:ℝ)^(-1+1/16:ℝ) →
      ((A.filter (fun n => (X:ℝ)^(1-δ) ≤
        |arcCoefficient (domain X) (primeSeries X) n|)).card : ℝ) ≤
        C^(1/q) * A.card * (X:ℝ)^(-δ) := by
  let c : ℝ := 1/4
  have hc : 0<c := by norm_num [c]
  intro q δ
  have hq : 1 < q := by dsimp [q]; exact_mod_cast (show 1 < 2*r by omega)
  have hq0 : 0 < q := by linarith
  have hfrac : 0 ≤ 1-1/q := by rw [le_sub_comm]; simpa using (one_div_le_one_div_of_le zero_lt_one hq.le)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [block_sup,Filter.eventually_ge_atTop (1:ℕ),block_energy hδ] with X hsup' hX hE
  intro A hA
  let x : ℝ := X
  let m := domain X
  let M : ℝ := A.card
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast hX
  have hx : 0 < x := by linarith
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hS : Continuous (primeSeries X) := by unfold primeSeries series wave; fun_prop
  have hsup (t : ℝ) (ht : t ∈ m) : ‖primeSeries X t‖ ≤ x^(1-c/4) := by
    simpa only [c,show (1-(1:ℝ)/4/4)=1-1/16 by norm_num] using hsup' t ht
  have H := minor_first_moment A hS (measurableSet_Ioc.inter (arc_measurable X).compl) (fun _ ht => ht.1)
    (Real.rpow_nonneg hx.le (1-c/4)) hsup r hr
  have hqn : ((2*r : ℕ) : ℝ) = q := by simp [q]
  have hA' : (∫ t in (0:ℝ)..1, ‖∑ n ∈ A, phase (n*t)‖^(2*r)) ≤
      C * M^q * x^(-1+c/4) := by simpa only [c,show (-1+(1:ℝ)/4/4)=-1+1/16 by norm_num,←hqn, Real.rpow_natCast] using hA
  let U := (x^(1-c/4))^(2/q) * (x^(1+δ))^(1-1/q) *
      (C * M^q * x^(-1+c/4))^(1/q)
  have hu : (∑ n ∈ A, |arcCoefficient m (primeSeries X) n|) ≤ U := by
    apply H.trans
    apply mul_le_mul
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _) hE hfrac
    · exact Real.rpow_le_rpow (intervalIntegral.integral_nonneg zero_le_one fun _ _ => pow_nonneg (norm_nonneg _) _) hA' (by positivity)
    · exact Real.rpow_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ => pow_nonneg (norm_nonneg _) _) _
    · positivity
  have htail := minor_tail_card A m (primeSeries X) (Real.rpow_pos_of_pos hx (1-δ)) hu
  apply htail.trans
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hx (1-δ))]
  dsimp only [U]
  rw [Real.mul_rpow (mul_nonneg hC.le (Real.rpow_nonneg hM _)) (Real.rpow_nonneg hx.le _),
    Real.mul_rpow hC.le (Real.rpow_nonneg hM _), ← Real.rpow_mul hM, mul_one_div_cancel hq0.ne',
    Real.rpow_one, ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le]
  let e := (1-c/4)*(2/q) + (1+δ)*(1-1/q) + (-1+c/4)*(1/q)
  have hexp : e ≤ -δ + (1-δ) := by
    dsimp [e,δ,c]
    field_simp
    nlinarith only [hq0]
  calc
    _ = (C^(1/q) * M) * x^e := by dsimp [e]; rw [Real.rpow_add hx, Real.rpow_add hx]; ring
    _ ≤ (C^(1/q) * M) * x^(-δ+(1-δ)) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 hexp) (mul_nonneg (Real.rpow_nonneg hC.le _) hM)
    _ = _ := by rw [Real.rpow_add hx]; ring
end ThinWeighted

namespace ThinWeighted
open Finset Filter MeasureTheory GoldbachSignedPairs GoldbachWeightedException
open GoldbachPolynomialMinor205 (representations)
open scoped Classical
private def badGoldbach (n : ℕ) : Prop := Even n ∧ ¬∃ p < n+1, Nat.Prime p ∧ Nat.Prime (n-p)

private lemma central_count {a L C : ℝ} (ha : 0<a) (hL : 0<L) (hC : 0<C)
    {r : ℕ} (hr : 0<r) :
    ∃ d W : ℝ, 0<d ∧ d<1 ∧ 0<W ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (R : ℕ) (A : Finset ℕ), X≤R → A ⊆ range R →
      (∀ m : ℕ, 1 ≤ m → m≤R → ((A.filter (fun n => m∣n)).card:ℝ) ≤ L*A.card*(m:ℝ)^(-a)) →
      (∫ t in (0:ℝ)..1, ‖∑ n ∈ A, phase (n*t)‖^(2*r)) ≤ C*(A.card:ℝ)^(2*r)*(R:ℝ)^(-1+1/16:ℝ) →
      ((A.filter (fun n => n ∈ GoldbachCenterWindows.centralWindow X ∧ badGoldbach n)).card:ℝ) ≤
        W*A.card*(X:ℝ)^(-d) := by
  obtain ⟨cut,L₁,c,H,N,hc,hH,hfloor⟩ := ThinSigned.spectrum_floor
  let : GoldbachMajorCutoff := cut
  let q : ℝ := 2*r
  let δ : ℝ := (1/4)/(16*q)
  let u : ℝ := (81/400)*a
  let d := min u δ
  let W := (2:ℝ)^N*(L*(H:ℝ)^a)+C^(1/q)
  have hq : 1<q := by dsimp [q]; exact_mod_cast (show 1<2*r by omega)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδ' : δ<1 := by dsimp [δ]; apply (div_lt_iff₀ (by positivity)).mpr; linarith
  have hd : 0<d := lt_min (by dsimp [u]; positivity) hδ
  refine ⟨d,W,hd,(min_le_right ..).trans_lt hδ',by dsimp [W]; positivity,?_⟩
  have hlim := (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hfloor,weighted_minor_count r hr C hC,hlim.eventually_ge_atTop (1/c),
    eventually_ge_atTop (1:ℕ)] with X hfloor hminor hxlim hX
  intro R A hXR hA hdvd hMoment
  have hx1 : 1≤(X:ℝ) := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans_le hx1
  have hhr : (0:ℝ)<H := by exact_mod_cast hH
  let T := (X:ℝ)^(81/400:ℝ)
  let S := @cappedGlobalModes cut X L₁
  let B := A.filter (fun m => 0 < m ∧ T < (classModulus S globalLevel H m:ℝ))
  let M := A.filter (fun n => (X:ℝ)^(1-δ) ≤ |arcCoefficient (domain X) (primeSeries X) n|)
  have hmaj := divisor_family_count S globalLevel H R hH A hA (T:=T) (by dsimp [T]; positivity) ha hL.le hdvd
  change (B.card:ℝ) ≤ _ at hmaj
  have hmono := Real.rpow_le_rpow_of_nonpos hx0 (by exact_mod_cast hXR : (X:ℝ)≤R) (by norm_num : (-1+1/16:ℝ)≤0)
  have hmin := hminor A (hMoment.trans (mul_le_mul_of_nonneg_left hmono (by positivity)))
  change (M.card:ℝ) ≤ C^(1/q)*A.card*(X:ℝ)^(-δ) at hmin
  have hsub : A.filter (fun n => n ∈ GoldbachCenterWindows.centralWindow X ∧ badGoldbach n) ⊆ B ∪ M := by
    intro n hn
    obtain ⟨hnA,hcent,he,hbad⟩ := mem_filter.mp hn
    have hn0 : 0<n := by have h := (GoldbachCenterWindows.mem_centralWindow.mp hcent).1; omega
    by_cases hl : T < (classModulus S globalLevel H n:ℝ)
    · exact mem_union_left _ (mem_filter.mpr ⟨hnA,hn0,hl⟩)
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨hnA,?_⟩
    have hma := hfloor.2 n hcent he (le_of_not_gt hl)
    have hz : representations n = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hpR,hp,hq'⟩ := mem_filter.mp hp
      exact hbad ⟨p,mem_range.mp hpR,hp,hq'⟩
    have heq := congrArg Complex.re (coefficients_cancel (X:=X) hz)
    rw [Complex.add_re,minor_re,Complex.zero_re] at heq
    have hscale : (X:ℝ)^(1-δ) ≤ c*X := by
      rw [Real.rpow_sub hx0,Real.rpow_one]
      have hlow := (div_le_iff₀ hc).mp (show 1/c≤(X:ℝ)^δ from hxlim)
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hx0 _)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hlow hx0.le]
    linarith only [hscale,hma,heq,neg_le_abs (arcCoefficient (domain X) (primeSeries X) n)]
  have hmass : (T/H)^(-a) = (H:ℝ)^a*(X:ℝ)^(-u) := by
    dsimp only [T,u]
    rw [Real.div_rpow (by positivity) hhr.le, ←Real.rpow_mul hx0.le,Real.rpow_neg hhr.le]
    rw [mul_neg,div_inv_eq_mul,mul_comm]
  have hbd : (B.card:ℝ) ≤ (2:ℝ)^N*(L*(H:ℝ)^a)*A.card*(X:ℝ)^(-d) := by
    apply hmaj.trans
    rw [hmass]
    calc _ ≤ (2:ℝ)^N*(L*A.card*((H:ℝ)^a*(X:ℝ)^(-d))) := by
           gcongr
           · norm_num
           · exact hfloor.1
           · exact min_le_left u δ
         _ = _ := by ring
  have hmd : (M.card:ℝ) ≤ C^(1/q)*A.card*(X:ℝ)^(-d) := hmin.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (min_le_right ..))) (by positivity))
  calc _ ≤ (B.card:ℝ)+M.card := by exact_mod_cast (card_le_card hsub).trans (card_union_le ..)
       _ ≤ _ := add_le_add hbd hmd
       _ = _ := by dsimp [W]; ring
end ThinWeighted

theorem Conjectures.Cuts.Taskf581762e6a3c922d1f7edd30 : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * (↑x1 * x2)) * Complex.I); let x2 : ℕ → Prop := fun (x2 : ℕ) => Even x2 ∧ ¬∃ x3 < x2 + (1 : ℕ), Nat.Prime x3 ∧ Nat.Prime (x2 - x3); ∀ (x3 x4 : ℕ), (2 : ℕ) ≤ x3 → (3 : ℕ) ≤ x4 → x4 ≤ x3 → ∀ (x8 : ℕ → Finset ℕ), (∀ (x9 : ℕ), x8 x9 ⊆ Finset.range (x3 ^ (x9 + (1 : ℕ)))) → (∀ (x10 : ℕ), (x8 x10).card = x4 * (x4 - (1 : ℕ)) ^ x10) → (∀ (x11 : ℕ), (0 : ℕ) < x11 → ∀ x13 ∈ x8 x11, x3 ^ (x11 + (1 : ℕ)) ≤ x3 ^ (2 : ℕ) * x13) → (∃ (x12 : ℝ) (x13 : ℝ), (0 : ℝ) < x12 ∧ (0 : ℝ) < x13 ∧ ∀ (x14 x15 : ℕ), (1 : ℕ) ≤ x15 → x15 ≤ x3 ^ (x14 + (1 : ℕ)) → ↑{x18 ∈ x8 x14 | x15 ∣ x18}.card ≤ x13 * ↑(x8 x14).card * ↑x15 ^ (-x12)) → (∀ (x13 : ℝ), (0 : ℝ) < x13 → x13 < (1 : ℝ) → ∃ (x16 : ℕ), (0 : ℕ) < x16 ∧ ∃ (x17 : ℝ), (0 : ℝ) < x17 ∧ ∀ (x18 : ℕ), ∫ (x19 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖∑ x20 ∈ x8 x18, x1 x20 x19‖ ^ ((2 : ℕ) * x16) ≤ x17 * ↑(x8 x18).card ^ ((2 : ℕ) * x16) * ↑(x3 ^ (x18 + (1 : ℕ))) ^ ((-1 : ℝ) + x13)) → ∃ (x14 : ℝ) (x15 : ℝ), (0 : ℝ) < x14 ∧ x14 < (1 : ℝ) ∧ (0 : ℝ) < x15 ∧ ∀ (x16 : ℕ), (∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), (∑ x18 ∈ x8 x16, x1 x18 x17) * (starRingEnd ℂ) (∑ x18 ∈ Finset.range (x3 ^ (x16 + (1 : ℕ))) with x2 x18, x1 x18 x17)).re ≤ x15 * ((1 : ℝ) + ↑(x4 * (x4 - (1 : ℕ)) ^ x16)) ^ ((1 : ℝ) - x14)) := by
  classical
  intro E Bad b D hb hD hDb S hsupport hpop hsize hmult hmom
  suffices hcount : ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k,
      (((S k).filter Bad).card : ℝ) ≤ C * (1 + ((S k).card : ℝ))^(1-δ) by
    obtain ⟨δ,C,hδ,hδ',hC,h⟩ := hcount
    refine ⟨δ,C,hδ,hδ',hC,fun k => ?_⟩
    rw [show (∫ t in (0 : ℝ)..1, (∑ n ∈ S k, E n t) * (starRingEnd ℂ)
        (∑ n ∈ (Finset.range (b^(k+1))).filter Bad, E n t)).re =
        (((S k).filter Bad).card : ℝ) from exception_pairing _ _ (hsupport k) Bad]
    simpa only [hpop] using h k
  let X (k : ℕ) := b^(k+1)
  obtain ⟨r,hr,C,hC,hMoment⟩ := hmom (1/16) (by norm_num) (by norm_num)
  obtain ⟨a,L,ha,hL,hdvd⟩ := hmult
  obtain ⟨d,W,hd,hd1,hW,hcent⟩ := ThinWeighted.central_count ha hL hC hr
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hcent
  let J := Finset.Icc 1 (200*b^2)
  let F : ℝ := (200*b^2 : ℕ)
  let K := (N+2)*(100*b^2)
  let L₀ : ℝ := ∑ k ∈ Finset.range K, ((S k).card:ℝ)
  have hL₀ : 0≤L₀ := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hF : 1 ≤ F := by dsimp [F]; exact_mod_cast (show 0<200*b^2 by positivity)
  let U := 1 + (J.card : ℝ)*W*F + L₀
  have hJU : ((J.card : ℝ)*W*F) ≤ U := by dsimp [U]; linarith
  have hcoef : 0 ≤ (J.card : ℝ)*W*F := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hW.le) (zero_le_one.trans hF)
  have hLU : L₀ ≤ U := by dsimp only [U]; linarith only [hcoef]
  have hU : 0 < U := by dsimp only [U]; linarith only [hcoef,hL₀]
  refine ⟨d,U,hd,hd1,hU,fun k => ?_⟩
  let M : ℝ := (S k).card
  have hM : 0 < M := by
    dsimp [M]; rw [hpop]; exact_mod_cast Nat.mul_pos (by omega : 0 < D) (pow_pos (by omega : 0 < D-1) k)
  have hbase : 1 ≤ 1+M := by linarith
  have hscale := Real.one_le_rpow hbase (sub_nonneg.mpr hd1.le)
  by_cases hk : k < K
  · have hsmall : M ≤ L₀ := Finset.single_le_sum (fun i _ => Nat.cast_nonneg (S i).card)
        (Finset.mem_range.mpr hk)
    have htriv : (((S k).filter Bad).card : ℝ) ≤ M := by
      dsimp only [M]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    exact (htriv.trans (hsmall.trans hLU)).trans (le_mul_of_one_le_right hU.le hscale)
  · have hkb : K ≤ k := by omega
    have hXk : k ≤ X k := by
      have h2 : k+1 < 2^(k+1) := Nat.lt_two_pow_self
      exact (by omega : k ≤ 2^(k+1)).trans (Nat.pow_le_pow_left hb _)

    let R := X k
    let h := R/(100*b^2)
    have hbig : K ≤ R := hkb.trans hXk
    have hb0 : 0 < 100*b^2 := by positivity
    have hlow : N+2 ≤ h := (Nat.le_div_iff_mul_le hb0).mpr hbig
    have hR : 200*b^2 ≤ R := by
      calc 200*b^2 = 2*(100*b^2) := by ring
           _ ≤ K := Nat.mul_le_mul_right _ (by omega : 2 ≤ N+2)
           _ ≤ R := hbig
    have hk0 : 0<k := (Nat.mul_pos (by omega : 0<N+2) hb0).trans_le hkb
    let B (j : ℕ) := (S k).filter (fun n => j*h≤R ∧ n ∈ GoldbachCenterWindows.centralWindow (j*h) ∧ Bad n)
    have hcov : (S k).filter Bad ⊆ J.biUnion B := by
      intro n hn
      obtain ⟨hnA,hnBad⟩ := Finset.mem_filter.mp hn
      obtain ⟨j,hj,hlo,hhi,hjR⟩ := central_grid b R n hR hb (Finset.mem_range.mp (hsupport k hnA)) (hsize k hk0 n hnA)
      change 5*(j*h)≤2*n at hlo
      change 2*n≤7*(j*h) at hhi
      exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨hnA,hjR,(by simp only [GoldbachCenterWindows.centralWindow,Finset.mem_filter,Finset.mem_Icc]; omega),hnBad⟩⟩
    have hbound (j : ℕ) (hj : j∈J) : ((B j).card:ℝ) ≤ W*F*(1+M)^(1-d) := by
      by_cases hjR : j*h≤R
      · have hjh : h≤j*h := by simpa using Nat.mul_le_mul_right h (Finset.mem_Icc.mp hj).1
        have hrow := hN (j*h) (by omega) R (S k) hjR (hsupport k) (hdvd k) (hMoment k)
        have hsub : B j ⊆ (S k).filter (fun n => n ∈ GoldbachCenterWindows.centralWindow (j*h) ∧ ThinWeighted.badGoldbach n) := by
          intro n hn
          obtain ⟨ha,_,hcent,hb'⟩ := Finset.mem_filter.mp hn
          exact Finset.mem_filter.mpr ⟨ha,hcent,hb'⟩
        have hRup : R ≤ (200*b^2)*h := by
          have hhi : R<(h+1)*(100*b^2) := by simpa [h,mul_comm] using Nat.lt_mul_div_succ R hb0
          have hle := Nat.mul_le_mul_right (100*b^2) (show h+1≤2*h by omega)
          nlinarith only [hhi,hle]
        have hMR : (S k).card ≤ R := (Finset.card_le_card (hsupport k)).trans_eq (Finset.card_range _)
        have hMF : M ≤ F*((j*h:ℕ):ℝ) := by
          dsimp only [F,M]
          exact_mod_cast hMR.trans (hRup.trans (Nat.mul_le_mul_left _ hjh))
        have hs := scale_mass_saving hM (by exact_mod_cast (show 0<j*h by omega) : (0:ℝ)<(j*h:ℕ)) hF hMF hd.le hd1.le
        calc _ ≤ _ := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hrow
             _ = W*(M*((j*h:ℕ):ℝ)^(-d)) := by ring
             _ ≤ _ := (mul_le_mul_of_nonneg_left hs hW.le).trans_eq (by ring)
      · have hempty : B j = ∅ := by simp [B,hjR]
        rw [hempty,Finset.card_empty,Nat.cast_zero]
        positivity
    have hsum := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    calc
      _ ≤ ∑ j ∈ J, ((B j).card:ℝ) := by exact_mod_cast hsum
      _ ≤ ∑ _j ∈ J, W*F*(1+M)^(1-d) := Finset.sum_le_sum hbound
      _ = (J.card*W*F)*(1+M)^(1-d) := by simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hJU (by positivity)

