import Mathlib

open Finset MeasureTheory Polynomial
open scoped Interval ComplexConjugate

/-! A finite polynomial form of the short-interval Fourier estimate used in
Gallagher's lemma. The polynomial for a moving sum is the product with a
finite geometric window. -/

namespace GoldbachFiniteGallagher

noncomputable def phase (x : ℝ) : ℂ :=
  Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)

theorem phase_add (x y : ℝ) : phase (x+y) = phase x*phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  unfold phase
  rw [← Complex.exp_conj]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

theorem phase_npow (x : ℝ) (k : ℕ) : (phase x)^k = phase ((k:ℝ)*x) := by
  induction k with
  | zero => simp [phase]
  | succ k h =>
      rw [pow_succ,h,Nat.cast_succ,add_mul,one_mul,phase_add]

theorem phase_int_integral (k : ℤ) :
    (∫ x in (0:ℝ)..1, phase ((k:ℝ)*x)) = if k=0 then 1 else 0 := by
  by_cases h : k=0
  · subst k
    simp [phase]
  · let c : ℂ := (k:ℂ)*(2*Real.pi*Complex.I)
    have hc : c ≠ 0 := by
      unfold c
      apply mul_ne_zero (by exact_mod_cast h)
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have hfun : (fun x : ℝ => phase ((k:ℝ)*x)) = fun x : ℝ => Complex.exp (c*(x:ℂ)) := by
      funext x
      unfold phase c
      congr 1
      push_cast
      ring
    have h₁ : Complex.exp c = 1 := Complex.exp_int_mul_two_pi_mul_I k
    rw [hfun,integral_exp_mul_complex hc]
    simp [h,h₁]

theorem continuous_eval_phase (P : Polynomial ℂ) : Continuous (fun x => P.eval (phase x)) := by
  have h : Continuous phase := by unfold phase; fun_prop
  exact P.continuous.comp h

private lemma evaluation_sum (P : Polynomial ℂ) (x : ℝ) :
    P.eval (phase x) = ∑ k ∈ P.support, P.coeff k*phase ((k:ℝ)*x) := by
  rw [Polynomial.eval_eq_sum]
  simp only [Polynomial.sum,phase_npow]

private lemma pair_expansion (P : Polynomial ℂ) (x : ℝ) :
    P.eval (phase x)*conj (P.eval (phase x)) =
      ∑ i ∈ P.support, ∑ j ∈ P.support,
        (P.coeff i*conj (P.coeff j))*phase (((i:ℤ)-(j:ℤ):ℤ)*x) := by
  simp only [evaluation_sum,map_sum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [map_mul,← phase_neg,show (((i:ℤ)-(j:ℤ):ℤ):ℝ)*x =
    (i:ℝ)*x + -((j:ℝ)*x) by push_cast; ring,phase_add]
  ring

private lemma integrate_pair (P : Polynomial ℂ) (i j : ℕ) :
    (∫ x in (0:ℝ)..1,
        (P.coeff i*conj (P.coeff j))*phase (((i:ℤ)-(j:ℤ):ℤ)*x)) =
      if i=j then (Complex.normSq (P.coeff i):ℂ) else 0 := by
  rw [intervalIntegral.integral_const_mul,phase_int_integral]
  by_cases h : i=j
  · subst j
    simp [Complex.mul_conj]
  · have h' : (i:ℤ)-(j:ℤ) ≠ 0 := by omega
    simp [h,h']

theorem parseval_complex (P : Polynomial ℂ) :
    (∫ x in (0:ℝ)..1, P.eval (phase x)*conj (P.eval (phase x))) =
      ∑ k ∈ P.support, (Complex.normSq (P.coeff k):ℂ) := by
  calc
    _ = ∫ x in (0:ℝ)..1, (∑ i ∈ P.support, ∑ j ∈ P.support,
        (P.coeff i*conj (P.coeff j))*phase (((i:ℤ)-(j:ℤ):ℤ)*x)) :=
      intervalIntegral.integral_congr (fun x _ => pair_expansion P x)
    _ = ∑ i ∈ P.support, ∑ j ∈ P.support,
        (∫ x in (0:ℝ)..1, (P.coeff i*conj (P.coeff j))*phase (((i:ℤ)-(j:ℤ):ℤ)*x)) := by
      have h (i : ℕ) :
          Continuous (fun x => ∑ j ∈ P.support,
            (P.coeff i*conj (P.coeff j))*phase (((i:ℤ)-(j:ℤ):ℤ)*x)) := by
        unfold phase
        fun_prop
      rw [intervalIntegral.integral_finsetSum (fun i _ => (h i).intervalIntegrable _ _)]
      apply sum_congr rfl
      intro i _
      apply intervalIntegral.integral_finsetSum
      intro j _
      have hj : Continuous (fun x =>
          (P.coeff i*conj (P.coeff j))*phase (((i:ℤ)-(j:ℤ):ℤ)*x)) := by
        unfold phase
        fun_prop
      exact hj.intervalIntegrable _ _
    _ = _ := by
      simp_rw [integrate_pair]
      apply sum_congr rfl
      intro i hi
      simp [hi]

theorem parseval (P : Polynomial ℂ) :
    (∫ x in (0:ℝ)..1, ‖P.eval (phase x)‖^2) =
      ∑ k ∈ P.support, ‖P.coeff k‖^2 := by
  let f := fun x => P.eval (phase x)*conj (P.eval (phase x))
  have h := congrArg Complex.re (parseval_complex P)
  have hI : IntervalIntegrable f volume 0 1 := by
    have hc := continuous_eval_phase P
    exact (hc.mul (continuous_star.comp hc)).intervalIntegrable _ _
  change (∫ x in (0:ℝ)..1, f x).re =
    (∑ k ∈ P.support, (Complex.normSq (P.coeff k):ℂ)).re at h
  simp only [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
    Complex.re_sum,Complex.ofReal_re] at h ⊢
  have hEq : (fun x => ‖P.eval (phase x)‖^2) = fun x => (f x).re := by
    funext x
    unfold f
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have hre : (∫ x in Set.Ioc (0:ℝ) 1, (f x).re) =
      (∫ x in Set.Ioc (0:ℝ) 1, f x).re := integral_re hI.1
  rw [hEq,hre]
  simpa only [Complex.normSq_eq_norm_sq] using h


noncomputable def window (h : ℕ) : Polynomial ℂ :=
  ∑ j ∈ range h, X^j


theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _


/-- The coefficients are the input sequence on the interval from one to N. -/
noncomputable def massPolynomial (z : ℕ → ℂ) (N : ℕ) : Polynomial ℂ :=
  ∑ a ∈ Icc 1 N, monomial a (z a)

theorem mass_coeff (z : ℕ → ℂ) (N a : ℕ) :
    (massPolynomial z N).coeff a = if a ∈ Icc 1 N then z a else 0 := by
  classical
  unfold massPolynomial
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial_apply]
  by_cases h : a ∈ Icc 1 N
  · simp [h]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro b hb
    have hne : b ≠ a := fun e => h (e ▸ hb)
    simp [hne]


theorem window_eval_pow (m : ℕ) (t : ℝ) :
    (window m).eval (phase t) = ∑ j ∈ range m, (phase t)^j := by
  simp [window,Polynomial.eval_finsetSum]

theorem window_norm_le_card (m : ℕ) (t : ℝ) :
    ‖(window m).eval (phase t)‖ ≤ (m:ℝ) := by
  rw [window_eval_pow]
  calc
    _ ≤ ∑ j ∈ range m, ‖(phase t)^j‖ := norm_sum_le _ _
    _ = _ := by simp [norm_pow,phase_norm]


noncomputable def windowEnergy (P : Polynomial ℂ) (h : ℕ) : ℝ :=
  ∑ k ∈ (P*window h).support, ‖(P*window h).coeff k‖^2


private theorem two_pow_pos (j : ℕ) : 0 < (2:ℕ)^j := pow_pos (by decide) _
noncomputable def dyadicEnergy (P : Polynomial ℂ) (j : ℕ) : ℝ :=
  windowEnergy P (2^j)/((2^j:ℕ):ℝ)


theorem window_one : window 1 = 1 := by simp [window]

theorem windowEnergy_le_initial (P : Polynomial ℂ) (h : ℕ) :
    windowEnergy P h ≤ (h:ℝ)^2*windowEnergy P 1 := by
  let A := fun x => ‖P.eval (phase x)‖^2
  let B := fun x => ‖(P*window h).eval (phase x)‖^2
  have hA : Continuous A := (continuous_eval_phase P).norm.pow 2
  have hB : Continuous B := (continuous_eval_phase (P*window h)).norm.pow 2
  have hPoint (x : ℝ) (_ : x ∈ Set.Icc (0:ℝ) 1) : B x ≤ (h:ℝ)^2*A x := by
    have hnorm := window_norm_le_card h x
    have hs := mul_self_le_mul_self (norm_nonneg _) hnorm
    dsimp [A,B]
    rw [Polynomial.eval_mul,norm_mul,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa only [pow_two] using hs) (sq_nonneg _)
  have hScaled : Continuous (fun x => (h:ℝ)^2 * A x) := continuous_const.mul hA
  have hi := intervalIntegral.integral_mono_on (show (0:ℝ) ≤ 1 by norm_num)
    (hB.intervalIntegrable (μ := volume) 0 1) (hScaled.intervalIntegrable (μ := volume) 0 1) hPoint
  rw [intervalIntegral.integral_const_mul] at hi
  simpa only [windowEnergy,window_one,mul_one, ← parseval] using hi

theorem dyadicEnergy_le_initial (P : Polynomial ℂ) (j : ℕ) :
    dyadicEnergy P j ≤ ((2^j:ℕ):ℝ)*windowEnergy P 1 := by
  have hp : (0:ℝ) < ((2^j:ℕ):ℝ) := by exact_mod_cast two_pow_pos j
  unfold dyadicEnergy
  apply (div_le_iff₀ hp).2
  have h := windowEnergy_le_initial P (2^j)
  convert h using 1
  ring

private theorem sum_small_pow (L : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (∑ j ∈ (range (L+1)).filter (fun j => ((2^j:ℕ):ℝ)≤t), ((2^j:ℕ):ℝ)) ≤ 2*t := by
  classical
  by_cases he : 1≤t
  · let u := ⌊t⌋₊
    let k := Nat.log 2 u
    have hu : 1≤u := Nat.le_floor (by simpa using he)
    have hsub : (range (L+1)).filter (fun j => ((2^j:ℕ):ℝ)≤t) ⊆ range (k+1) := by
      intro j hj
      have hj' : (2:ℕ)^j≤u := Nat.le_floor (mem_filter.mp hj).2
      exact mem_range.2 (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hj'))
    have hv : (2:ℕ)^k≤u := Nat.pow_log_le_self 2 (by omega)
    have hv' : ((2^k:ℕ):ℝ)≤t :=
      (by exact_mod_cast hv : ((2^k:ℕ):ℝ) ≤ (u:ℝ)).trans (Nat.floor_le ht)
    have hgeo := geom_sum_mul (2:ℝ) (k+1)
    norm_num at hgeo
    simp only [pow_succ] at hgeo
    calc
      _ ≤ ∑ j ∈ range (k+1), ((2^j:ℕ):ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => Nat.cast_nonneg _)
      _ = 2*((2^k:ℕ):ℝ)-1 := by
        push_cast
        linarith
      _ ≤ 2*t := by linarith
  · have he' : (range (L+1)).filter (fun j => ((2^j:ℕ):ℝ)≤t) = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro j hj
      have hj' : (1:ℝ)≤((2^j:ℕ):ℝ) := by exact_mod_cast two_pow_pos j
      exact he (hj'.trans (mem_filter.mp hj).2)
    rw [he',sum_empty]
    positivity

theorem short_dyadicEnergy_bound (P : Polynomial ℂ) (L : ℕ) (t : ℝ) (ht : 0≤t) :
    (∑ j ∈ (range (L+1)).filter (fun j => ((2^j:ℕ):ℝ)≤t), dyadicEnergy P j) ≤
      2*t*windowEnergy P 1 := by
  have hE : 0 ≤ windowEnergy P 1 := sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ ∑ j ∈ (range (L+1)).filter (fun j => ((2^j:ℕ):ℝ)≤t), ((2^j:ℕ):ℝ)*windowEnergy P 1 :=
      sum_le_sum fun j _ => dyadicEnergy_le_initial P j
    _ = (∑ j ∈ (range (L+1)).filter (fun j => ((2^j:ℕ):ℝ)≤t), ((2^j:ℕ):ℝ))*windowEnergy P 1 :=
      by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_small_pow L t ht) hE

noncomputable def centered (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n - 1

noncomputable def centeredPolynomial (N : ℕ) : Polynomial ℂ :=
  massPolynomial (fun a => (centered a:ℂ)) N

private theorem centered_initial_eq (N : ℕ) :
    windowEnergy (centeredPolynomial N) 1 = ∑ a ∈ Icc 1 N, (centered a)^2 := by
  let P := centeredPolynomial N
  have hCoeff (a : ℕ) : P.coeff a = if a ∈ Icc 1 N then (centered a:ℂ) else 0 :=
    mass_coeff _ _ _
  have hsub : P.support ⊆ Icc 1 N := by
    intro a ha
    by_contra h
    exact (Polynomial.mem_support_iff.mp ha) (by simp [hCoeff,h])
  change windowEnergy P 1 = _
  simp only [windowEnergy,window_one,mul_one]
  calc
    _ = ∑ a ∈ Icc 1 N, ‖P.coeff a‖^2 := by
      apply sum_subset hsub
      intro a _ ha
      simp [Polynomial.notMem_support_iff.mp ha]
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      simp [hCoeff,ha,Complex.norm_real,Real.norm_eq_abs,sq_abs]

noncomputable def initialConstant : ℝ := Real.log 4+4+1/Real.log 2

theorem initialConstant_pos : 0 < initialConstant := by
  have h₄ : 0≤Real.log 4 := Real.log_nonneg (by norm_num)
  have h₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  unfold initialConstant
  positivity

theorem centered_initial_energy (N : ℕ) (hN : 2≤N) :
    windowEnergy (centeredPolynomial N) 1 ≤ initialConstant*(N:ℝ)*Real.log (N:ℝ) := by
  have hNr : (2:ℝ)≤N := by exact_mod_cast hN
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNlog : Real.log 2 ≤ Real.log (N:ℝ) := Real.log_le_log (by norm_num) hNr
  let u := Real.log (N:ℝ)
  have hu : 0≤u := hp.le.trans hNlog
  have hRule (a : ℕ) (ha : a∈Icc 1 N) :
      (centered a)^2 ≤ u*ArithmeticFunction.vonMangoldt a+1 := by
    have ha1 : (0:ℝ)<a := by exact_mod_cast (show 0<a from (mem_Icc.mp ha).1)
    have haN : (a:ℝ)≤N := by exact_mod_cast (mem_Icc.mp ha).2
    have hpos : 0≤ArithmeticFunction.vonMangoldt a := ArithmeticFunction.vonMangoldt_nonneg
    have hh := ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log ha1 haN)
    have hm := mul_le_mul_of_nonneg_right hh hpos
    unfold centered
    nlinarith only [hm,hpos]
  have hPsi : Chebyshev.psi (N:ℝ) = ∑ a ∈ Icc 1 N, ArithmeticFunction.vonMangoldt a := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast]
    congr 1
  have hOne : 1 ≤ u/Real.log 2 := (one_le_div hp).2 hNlog
  rw [centered_initial_eq]
  calc
    _ ≤ ∑ a ∈ Icc 1 N, (u*ArithmeticFunction.vonMangoldt a+1) := sum_le_sum hRule
    _ = u*Chebyshev.psi (N:ℝ)+(N:ℝ) := by
      rw [sum_add_distrib,←mul_sum,←hPsi]
      simp [Nat.card_Icc]
    _ ≤ u*((Real.log 4+4)*(N:ℝ))+(N:ℝ)*(u/Real.log 2) := by
      have hψ := mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)) hu
      have h₁ := mul_le_mul_of_nonneg_left hOne (Nat.cast_nonneg N)
      linarith only [hψ,h₁]
    _ = _ := by unfold initialConstant; dsimp [u]; ring

/-- Short dyadic windows need no new prime-pair input. -/
theorem centered_short_windows (N : ℕ) (hN : 2≤N) :
    (∑ j ∈ (range (Nat.log 2 N+1)).filter (fun j => ((2^j:ℕ):ℝ)≤Real.log (N:ℝ)),
        dyadicEnergy (centeredPolynomial N) j) ≤
      (2*initialConstant)*(N:ℝ)*(Real.log (N:ℝ))^2 := by
  have hNr : (2:ℝ)≤N := by exact_mod_cast hN
  have h0 : 0≤Real.log (N:ℝ) := Real.log_nonneg (by linarith)
  calc
    _ ≤ 2*Real.log (N:ℝ)*windowEnergy (centeredPolynomial N) 1 :=
      short_dyadicEnergy_bound _ _ _ h0
    _ ≤ 2*Real.log (N:ℝ)*(initialConstant*(N:ℝ)*Real.log (N:ℝ)) :=
      mul_le_mul_of_nonneg_left (centered_initial_energy N hN) (by positivity)
    _ = _ := by ring


end GoldbachFiniteGallagher

theorem Conjectures.Cuts.Task5100bc7ec1b364950e829142 :
    (have x1 : ℕ → ℕ → ℝ := fun (x1 x2 : ℕ) =>   have x3 : Polynomial ℂ := ∑ x3 ∈ Finset.Icc (1 : ℕ) x1, (Polynomial.monomial x3) ↑(ArithmeticFunction.vonMangoldt x3 - (1 : ℝ));   have x4 : Polynomial ℂ := ∑ x4 ∈ Finset.range ((2 : ℕ) ^ x2), Polynomial.X ^ x4;   have x5 : Polynomial ℂ := x3 * x4;   (∑ x6 ∈ x5.support, ‖x5.coeff x6‖ ^ (2 : ℕ)) / ↑((2 : ℕ) ^ x2); ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∀ (x3 : ℕ), (2 : ℕ) ≤ x3 → ∑ x5 ∈ Finset.range (Nat.log (2 : ℕ) x3 + (1 : ℕ)) with ↑((2 : ℕ) ^ x5) ≤ Real.log ↑x3, x1 x3 x5 ≤ x2 * ↑x3 * Real.log ↑x3 ^ (2 : ℕ)) := by
  exact ⟨2*GoldbachFiniteGallagher.initialConstant,
    mul_pos (by norm_num) GoldbachFiniteGallagher.initialConstant_pos,
    GoldbachFiniteGallagher.centered_short_windows⟩
