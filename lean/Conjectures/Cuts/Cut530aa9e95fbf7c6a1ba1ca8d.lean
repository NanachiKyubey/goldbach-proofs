import Mathlib

open Finset MeasureTheory Polynomial
open scoped Interval ComplexConjugate

-- child 1 en: Unconditional normalized window second-moment bound summed over dyadic window lengths at most log N.
-- child 1 zh: 无条件估计长度至多 log N 的所有二进短窗，其归一化二次矩之和。
-- child 2 en: Under RH, bound the sum of normalized centered second moments at dyadic window lengths above log N.
-- child 2 zh: 由黎曼猜想控制长度大于 log N 的二进窗口的归一化中心二次矩之和。
theorem Conjectures.Cuts.Cut530aa9e95fbf7c6a1ba1ca8d
    (hShort : (let E : ℕ → ℕ → ℝ := fun N j =>
      let P : Polynomial ℂ :=
        ∑ a ∈ Finset.Icc 1 N, Polynomial.monomial a
          (((ArithmeticFunction.vonMangoldt a - (1 : ℝ)) : ℝ) : ℂ)
      let W : Polynomial ℂ := ∑ b ∈ Finset.range ((2 : ℕ)^j), Polynomial.X^b
      let Q := P*W
      (∑ k ∈ Q.support, ‖Q.coeff k‖^2)/(((2 : ℕ)^j : ℕ) : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (∑ j ∈ (Finset.range (Nat.log 2 N+1)).filter
        (fun j => (((2 : ℕ)^j : ℕ) : ℝ) ≤ Real.log (N : ℝ)), E N j) ≤ C*(N : ℝ)*(Real.log (N : ℝ))^2))
    (hLong : (let E : ℕ → ℕ → ℝ := fun N j =>
      let P : Polynomial ℂ :=
        ∑ a ∈ Finset.Icc 1 N, Polynomial.monomial a
          (((ArithmeticFunction.vonMangoldt a - (1 : ℝ)) : ℝ) : ℂ)
      let W : Polynomial ℂ := ∑ b ∈ Finset.range ((2 : ℕ)^j), Polynomial.X^b
      let Q := P*W
      (∑ k ∈ Q.support, ‖Q.coeff k‖^2)/(((2 : ℕ)^j : ℕ) : ℝ)
    RiemannHypothesis →
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (∑ j ∈ (Finset.range (Nat.log 2 N+1)).filter
        (fun j => Real.log (N : ℝ) < (((2 : ℕ)^j : ℕ) : ℝ)), E N j) ≤ C*(N : ℝ)*(Real.log (N : ℝ))^2)) :
    (let z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - (1 : ℝ)
     RiemannHypothesis → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
       |∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a), z a*z b| ≤
         C*(N : ℝ)*(Real.log (N : ℝ))^2) := by
  classical

  let phase (x : ℝ) : ℂ :=
    Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)

  have phase_add (x y : ℝ) : phase (x+y) = phase x*phase y := by
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

  have phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
    unfold phase
    rw [← Complex.exp_conj]
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
    congr 1
    push_cast
    ring

  have phase_npow (x : ℝ) (k : ℕ) : (phase x)^k = phase ((k:ℝ)*x) := by
    induction k with
    | zero => simp [phase]
    | succ k h =>
        rw [pow_succ,h,Nat.cast_succ,add_mul,one_mul,phase_add]

  have phase_int_integral (k : ℤ) :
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

  have continuous_eval_phase (P : Polynomial ℂ) : Continuous (fun x => P.eval (phase x)) := by
    have h : Continuous phase := by unfold phase; fun_prop
    exact P.continuous.comp h

  have evaluation_sum (P : Polynomial ℂ) (x : ℝ) :
      P.eval (phase x) = ∑ k ∈ P.support, P.coeff k*phase ((k:ℝ)*x) := by
    rw [Polynomial.eval_eq_sum]
    simp only [Polynomial.sum,phase_npow]

  have pair_expansion (P : Polynomial ℂ) (x : ℝ) :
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

  have integrate_pair (P : Polynomial ℂ) (i j : ℕ) :
      (∫ x in (0:ℝ)..1,
          (P.coeff i*conj (P.coeff j))*phase (((i:ℤ)-(j:ℤ):ℤ)*x)) =
        if i=j then (Complex.normSq (P.coeff i):ℂ) else 0 := by
    rw [intervalIntegral.integral_const_mul,phase_int_integral]
    by_cases h : i=j
    · subst j
      simp [Complex.mul_conj]
    · have h' : (i:ℤ)-(j:ℤ) ≠ 0 := by omega
      simp [h,h']

  have parseval_complex (P : Polynomial ℂ) :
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

  have parseval (P : Polynomial ℂ) :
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

  let window (h : ℕ) : Polynomial ℂ :=
    ∑ j ∈ range h, X^j

  let radius (h : ℕ) : ℝ :=
    1/(6*(h:ℝ))

  have radius_pos {h : ℕ} (hh : 0<h) : 0<radius h := by
    have : (0:ℝ)<h := by exact_mod_cast hh
    unfold radius
    positivity

  have radius_le_one {h : ℕ} (hh : 0<h) : radius h ≤ 1 := by
    have h₁ : (1:ℝ) ≤ h := by exact_mod_cast hh
    unfold radius
    exact (div_le_one (by positivity)).mpr (by linarith)

  have phase_re (t : ℝ) : (phase t).re = Real.cos (2*Real.pi*t) :=
    Complex.exp_ofReal_mul_I_re _

  have phase_norm (t : ℝ) : ‖phase t‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _

  have window_coeff (P : Polynomial ℂ) (h k : ℕ) :
      (P * window h).coeff k =
        ∑ j ∈ range h, if j ≤ k then P.coeff (k-j) else 0 := by
    simp [window,Finset.mul_sum,Polynomial.coeff_mul_X_pow']

  have window_norm_ge {h : ℕ} (hh : 0<h) {x : ℝ}
      (hx : x ∈ Set.Icc 0 (radius h)) : (h:ℝ)/2 ≤ ‖(window h).eval (phase x)‖ := by
    have hhr : (0:ℝ) < h := by exact_mod_cast hh
    have hxt : (6*(h:ℝ))*x ≤ 1 := by
      have h := (le_div_iff₀ (show 0 < 6*(h:ℝ) by positivity)).mp hx.2
      simpa only [mul_comm] using h
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [window,Polynomial.eval_finsetSum,Polynomial.eval_X_pow,phase_npow,Complex.re_sum]
    have hsum : (∑ j ∈ range h, (1:ℝ)/2) = (h:ℝ)/2 := by simp [div_eq_mul_inv]
    rw [← hsum]
    refine sum_le_sum (fun j hj => ?_)
    have hjr : (j:ℝ) ≤ h := by exact_mod_cast (mem_range.mp hj).le
    have hjx := mul_le_mul_of_nonneg_right hjr hx.1
    have harg : 2*Real.pi*((j:ℝ)*x) ≤ Real.pi/3 := by
      have hb := mul_le_mul_of_nonneg_left hjx Real.pi_pos.le
      have hc := mul_le_mul_of_nonneg_left hxt Real.pi_pos.le
      linarith only [hb,hc]
    have ha0 : 0 ≤ 2*Real.pi*((j:ℝ)*x) :=
      mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
        (mul_nonneg (Nat.cast_nonneg j) hx.1)
    have hpi : Real.pi/3 ≤ Real.pi := by linarith [Real.pi_pos]
    rw [phase_re,← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn ⟨ha0,harg.trans hpi⟩ ⟨div_nonneg Real.pi_pos.le (by norm_num),hpi⟩ harg


  have window_estimate (P : Polynomial ℂ) {h : ℕ} (hh : 0<h) :
      (∫ x in (0:ℝ)..radius h, ‖P.eval (phase x)‖^2) ≤
        (4/(h:ℝ)^2)*(∑ k ∈ (P*window h).support, ‖(P*window h).coeff k‖^2) := by
    let c : ℝ := 4/(h:ℝ)^2
    let A := fun x => ‖P.eval (phase x)‖^2
    let B := fun x => ‖(P*window h).eval (phase x)‖^2
    have hhr : (0:ℝ)<h := by exact_mod_cast hh
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hA : Continuous A := (continuous_eval_phase P).norm.pow 2
    have hB : Continuous B := (continuous_eval_phase (P*window h)).norm.pow 2
    have hPoint (x : ℝ) (hx : x ∈ Set.Icc 0 (radius h)) : A x ≤ c*B x := by
      have hge := window_norm_ge hh hx
      have hs := mul_self_le_mul_self (by positivity : 0 ≤ (h:ℝ)/2) hge
      have hm := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖P.eval (phase x)‖)
      dsimp [A,B,c]
      rw [Polynomial.eval_mul,norm_mul,mul_pow]
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (sq_pos_of_pos hhr)).2
      nlinarith only [hm]
    have hpart : (∫ x in (0:ℝ)..radius h, B x) ≤ ∫ x in (0:ℝ)..1, B x := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hB.intervalIntegrable 0 (radius h)) (hB.intervalIntegrable (radius h) 1)]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall
        (radius_le_one hh) (fun x => sq_nonneg _))
    change (∫ x in (0:ℝ)..radius h, A x) ≤ c*_
    calc
      _ ≤ ∫ x in (0:ℝ)..radius h, c*B x := intervalIntegral.integral_mono_on
        (radius_pos hh).le (hA.intervalIntegrable _ _) ((continuous_const.mul hB).intervalIntegrable _ _) hPoint
      _ = c*(∫ x in (0:ℝ)..radius h, B x) := intervalIntegral.integral_const_mul c B
      _ ≤ c*(∫ x in (0:ℝ)..1, B x) := mul_le_mul_of_nonneg_left hpart hc
      _ = _ := by rw [show (∫ x in (0:ℝ)..1, B x) = _ from parseval (P*window h)]



  have coefficient_integral (P : Polynomial ℂ) (k : ℕ) :
      (∫ x in (0:ℝ)..1, P.eval (phase x)*phase (-((k:ℝ)*x))) = P.coeff k := by
    classical
    have hPoint (x : ℝ) :
        P.eval (phase x)*phase (-((k:ℝ)*x)) =
          ∑ j ∈ P.support, P.coeff j*phase (((j:ℤ)-(k:ℤ):ℤ)*x) := by
      rw [evaluation_sum,Finset.sum_mul]
      apply sum_congr rfl
      intro j _
      rw [mul_assoc,← phase_add]
      congr 2
      push_cast
      ring
    calc
      _ = ∫ x in (0:ℝ)..1, (∑ j ∈ P.support, P.coeff j*phase (((j:ℤ)-(k:ℤ):ℤ)*x)) :=
        intervalIntegral.integral_congr (fun x _ => hPoint x)
      _ = ∑ j ∈ P.support, (∫ x in (0:ℝ)..1, P.coeff j*phase (((j:ℤ)-(k:ℤ):ℤ)*x)) := by
        apply intervalIntegral.integral_finsetSum
        intro j _
        have hc : Continuous (fun x => P.coeff j*phase (((j:ℤ)-(k:ℤ):ℤ)*x)) := by
          unfold phase
          fun_prop
        exact hc.intervalIntegrable _ _
      _ = ∑ j ∈ P.support, if j=k then P.coeff j else 0 := by
        apply sum_congr rfl
        intro j _
        rw [intervalIntegral.integral_const_mul,phase_int_integral]
        by_cases h : j=k
        · subst j
          simp
        · have hne : (j:ℤ)-(k:ℤ) ≠ 0 := by omega
          simp [h,hne]
      _ = _ := by
        by_cases hk : k ∈ P.support
        · simp [hk]
        · have hz := Polynomial.notMem_support_iff.mp hk
          rw [hz]
          apply sum_eq_zero
          intro j hj
          have hne : j ≠ k := fun h => hk (h ▸ hj)
          simp [hne]

  have kernel_expansion (m : ℕ) (t : ℝ) :
      (window m).eval (phase t) = ∑ j ∈ range m, phase ((j:ℝ)*t) := by
    simp [window,Polynomial.eval_finsetSum,phase_npow]

  have partial_sum_integral (P : Polynomial ℂ) (m : ℕ) :
      (∫ x in (0:ℝ)..1, P.eval (phase x)*(window m).eval (phase (-x))) =
        ∑ k ∈ range m, P.coeff k := by
    simp_rw [kernel_expansion,Finset.mul_sum,mul_neg]
    have h (i : ℕ) : Continuous (fun x => P.eval (phase x)*phase (-((i:ℝ)*x))) := by
      apply (continuous_eval_phase P).mul
      unfold phase
      fun_prop
    rw [intervalIntegral.integral_finsetSum (fun j _ => (h j).intervalIntegrable _ _)]
    simp_rw [coefficient_integral]


  let massPolynomial (z : ℕ → ℂ) (N : ℕ) : Polynomial ℂ :=
    ∑ a ∈ Icc 1 N, monomial a (z a)

  have mass_coeff (z : ℕ → ℂ) (N a : ℕ) :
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

  have mass_eval (z : ℕ → ℂ) (N : ℕ) (t : ℝ) :
      (massPolynomial z N).eval (phase t) = ∑ a ∈ Icc 1 N, z a*phase ((a:ℝ)*t) := by
    simp [massPolynomial,Polynomial.eval_finsetSum,Polynomial.eval_monomial,phase_npow,mul_comm]

  have triangle_reindex (z : ℕ → ℂ) (N a : ℕ) :
      (∑ k ∈ range (N+1), if a ≤ k ∧ k-a ∈ Icc 1 N then z a*z (k-a) else 0) =
        ∑ b ∈ Icc 1 (N-a), z a*z b := by
    classical
    rw [← sum_filter]
    apply sum_nbij' (fun k => k-a) (fun b => a+b)
    · intro k hk
      simp only [mem_filter,mem_range,mem_Icc] at hk ⊢
      omega
    · intro b hb
      simp only [mem_filter,mem_range,mem_Icc] at hb ⊢
      omega
    · intro k hk
      simp only [mem_filter,mem_range,mem_Icc] at hk
      omega
    · intro b hb
      omega
    · intro k hk
      rfl

  have triangle_coeff (z : ℕ → ℂ) (N : ℕ) :
      (∑ k ∈ range (N+1), ((massPolynomial z N)^2).coeff k) =
        ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z a*z b := by
    classical
    let P := massPolynomial z N
    have hstep (k : ℕ) :
        (P^2).coeff k =
          ∑ a ∈ Icc 1 N, if a ≤ k ∧ k-a ∈ Icc 1 N then z a*z (k-a) else 0 := by
      simp only [pow_two]
      change ((∑ a ∈ Icc 1 N, monomial a (z a))*P).coeff k = _
      rw [Finset.sum_mul,Polynomial.finsetSum_coeff]
      apply sum_congr rfl
      intro a _
      by_cases hk : a≤k
      · conv_lhs => rw [show k = (k-a)+a by omega,Polynomial.coeff_monomial_mul]
        simp [P,mass_coeff,hk,mul_ite]
      · have hlt : k<a := Nat.lt_of_not_ge hk
        rw [ite_eq_right (fun he => hk he.1),Polynomial.coeff_mul]
        apply sum_eq_zero
        rintro ⟨i,j⟩ hij
        have ha : i+j=k := by simpa using hij
        have hne : a≠i := by omega
        simp [hne]
    change (∑ k ∈ range (N+1), (P^2).coeff k) = _
    simp_rw [hstep]
    rw [Finset.sum_comm]
    exact sum_congr rfl (fun a _ => triangle_reindex z N a)


  have triangle_integral (z : ℕ → ℂ) (N : ℕ) :
      (∫ x in (0:ℝ)..1, ((massPolynomial z N).eval (phase x))^2*
        (window (N+1)).eval (phase (-x))) =
        ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z a*z b := by
    have h := partial_sum_integral ((massPolynomial z N)^2) (N+1)
    simp only [Polynomial.eval_pow] at h
    exact h.trans (triangle_coeff z N)


  have window_eval_pow (m : ℕ) (t : ℝ) :
      (window m).eval (phase t) = ∑ j ∈ range m, (phase t)^j := by
    simp [window,Polynomial.eval_finsetSum]

  have window_norm_le_card (m : ℕ) (t : ℝ) :
      ‖(window m).eval (phase t)‖ ≤ (m:ℝ) := by
    rw [window_eval_pow]
    calc
      _ ≤ ∑ j ∈ range m, ‖(phase t)^j‖ := norm_sum_le _ _
      _ = _ := by simp [norm_pow,phase_norm]

  have window_reflect (m : ℕ) (t : ℝ) :
      (window m).eval (phase (-t)) = conj ((window m).eval (phase t)) := by
    rw [window_eval_pow m (-t),window_eval_pow m t,phase_neg]
    simp only [map_pow,map_sum]

  have phase_one : phase 1 = 1 := by
    simp [phase]

  have phase_one_sub (t : ℝ) : phase (1-t) = conj (phase t) := by
    rw [sub_eq_add_neg,phase_add,phase_one,one_mul,phase_neg]

  have window_one_sub (m : ℕ) (t : ℝ) :
      (window m).eval (phase (1-t)) = conj ((window m).eval (phase t)) := by
    rw [window_eval_pow m (1-t),window_eval_pow m t,phase_one_sub]
    simp only [map_pow,map_sum]

  have phase_chord {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
      4*t ≤ ‖phase t-1‖ := by
    have hb : 2*t ≤ 1 := by linarith
    have ha : 0 ≤ 2*t := by linarith
    have hs := Real.le_sin_mul ha hb
    have hnonneg : 0 ≤ 2*Real.sin (Real.pi/2*(2*t)) := by linarith
    unfold phase
    rw [mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2*Real.pi*t/2 = Real.pi/2*(2*t) by ring,Real.norm_eq_abs,abs_of_nonneg hnonneg]
    linarith

  have window_norm_le_inv (m : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
      ‖(window m).eval (phase t)‖ ≤ 1/(2*t) := by
    have hgeom : (window m).eval (phase t)*(phase t-1) = (phase t)^m-1 := by
      rw [window_eval_pow]
      exact geom_sum_mul (phase t) m
    have hle : ‖(phase t)^m-1‖ ≤ 2 := by
      calc
        _ ≤ ‖(phase t)^m‖+‖(1:ℂ)‖ := norm_sub_le _ _
        _ = 2 := by simp [norm_pow,phase_norm,one_add_one_eq_two]
    have hh := phase_chord ht.le ht'
    rw [← hgeom,norm_mul] at hle
    have h := (mul_le_mul_of_nonneg_left hh (norm_nonneg ((window m).eval (phase t)))).trans hle
    apply (le_div_iff₀ (by positivity : 0<2*t)).2
    linarith

  let windowEnergy (P : Polynomial ℂ) (h : ℕ) : ℝ :=
    ∑ k ∈ (P*window h).support, ‖(P*window h).coeff k‖^2


  have local_mass_of_window_energy (P : Polynomial ℂ) {C : ℝ} {h : ℕ} (hh : 0<h)
      (hbound : windowEnergy P h ≤ C*(h:ℝ)) :
      (∫ x in (0:ℝ)..radius h, ‖P.eval (phase x)‖^2) ≤ 4*C/(h:ℝ) := by
    have hhr : (0:ℝ)<h := by exact_mod_cast hh
    calc
      _ ≤ (4/(h:ℝ)^2)*windowEnergy P h := window_estimate P hh
      _ ≤ (4/(h:ℝ)^2)*(C*(h:ℝ)) := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = _ := by field_simp

  have mass_on_subinterval (P : Polynomial ℂ) {a b c : ℝ}
      (ha : 0 ≤ a) (_hab : a ≤ b) (hbc : b ≤ c) :
      (∫ x in a..b, ‖P.eval (phase x)‖^2) ≤ ∫ x in (0:ℝ)..c, ‖P.eval (phase x)‖^2 := by
    have hC : Continuous (fun x => ‖P.eval (phase x)‖^2) := (continuous_eval_phase P).norm.pow 2
    have h₁ := intervalIntegral.integral_add_adjacent_intervals
      (hC.intervalIntegrable (μ := volume) 0 a) (hC.intervalIntegrable (μ := volume) a b)
    have h₂ := intervalIntegral.integral_add_adjacent_intervals
      (hC.intervalIntegrable (μ := volume) 0 b) (hC.intervalIntegrable (μ := volume) b c)
    have hA : 0 ≤ ∫ x in (0:ℝ)..a, ‖P.eval (phase x)‖^2 :=
      intervalIntegral.integral_nonneg_of_forall ha (fun x => sq_nonneg _)
    have hB : 0 ≤ ∫ x in b..c, ‖P.eval (phase x)‖^2 :=
      intervalIntegral.integral_nonneg_of_forall hbc (fun x => sq_nonneg _)
    linarith

  have radius_antitone {a b : ℕ} (ha : 0<a) (hab : a≤b) : radius b ≤ radius a := by
    have har : (0:ℝ)<a := by exact_mod_cast ha
    have habr : (a:ℝ)≤b := by exact_mod_cast hab
    unfold radius
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

  have two_pow_pos (j : ℕ) : 0 < (2:ℕ)^j := pow_pos (by decide) _

  have radius_dyadic_half (j : ℕ) : radius (2^j) ≤ 1/2 := by
    have h := radius_antitone (by decide : 0<(1:ℕ)) (two_pow_pos j)
    exact h.trans (by norm_num [radius])


  have half_kernel_bound (P : Polynomial ℂ) (m L : ℕ) (C : ℕ → ℝ)
      (hEnergy : ∀ j ≤ L, windowEnergy P (2^j) ≤ C j*((2^j:ℕ):ℝ)) :
      (∫ x in (0:ℝ)..(1/2), ‖P.eval (phase x)‖^2*‖(window m).eval (phase x)‖) ≤
        4*(C L)*(m:ℝ)/((2^L:ℕ):ℝ)+24*(∑ j ∈ range L, C j)+3*(C 0) := by
    let A : ℝ → ℝ := fun x => ‖P.eval (phase x)‖^2
    let K : ℝ → ℝ := fun x => ‖(window m).eval (phase x)‖
    let F : ℝ → ℝ := fun x => A x*K x
    have hA : Continuous A := (continuous_eval_phase P).norm.pow 2
    have hK : Continuous K := (continuous_eval_phase (window m)).norm
    have hF : Continuous F := hA.mul hK
    have hFint (a b : ℝ) : IntervalIntegrable F volume a b := hF.intervalIntegrable a b
    have hCompare {a b d : ℝ} (hab : a≤b) (hPoint : ∀ x ∈ Set.Icc a b, K x ≤ d) :
        (∫ x in a..b, F x) ≤ d*(∫ x in a..b, A x) := by
      have hdA : Continuous (fun x => A x*d) := hA.mul continuous_const
      rw [mul_comm,← intervalIntegral.integral_mul_const d A]
      exact intervalIntegral.integral_mono_on hab (hFint a b) (hdA.intervalIntegrable _ _)
        (fun x hx => mul_le_mul_of_nonneg_left (hPoint x hx) (sq_nonneg _))
    have hLow : (∫ x in (0:ℝ)..radius (2^L), F x) ≤ 4*(C L)*(m:ℝ)/((2^L:ℕ):ℝ) := by
      have hBound := hCompare (radius_pos (two_pow_pos L)).le (d := (m:ℝ))
        (fun x _ => window_norm_le_card m x)
      have hMass := local_mass_of_window_energy P (two_pow_pos L) (hEnergy L le_rfl)
      change _ ≤ (4*(C L)*(m:ℝ))/((2^L:ℕ):ℝ)
      calc
        _ ≤ (m:ℝ)*(∫ x in (0:ℝ)..radius (2^L), A x) := hBound
        _ ≤ (m:ℝ)*(4*(C L)/((2^L:ℕ):ℝ)) := mul_le_mul_of_nonneg_left hMass (Nat.cast_nonneg m)
        _ = _ := by ring
    have hStep (j : ℕ) (hj : j<L) :
        (∫ x in radius (2^(j+1))..radius (2^j), F x) ≤ 24*(C j) := by
      have hposj : (0:ℝ) < ((2^j:ℕ):ℝ) := by exact_mod_cast two_pow_pos j
      have hposj' : (0:ℝ) < ((2^(j+1):ℕ):ℝ) := by exact_mod_cast two_pow_pos (j+1)
      have hrpos := radius_pos (two_pow_pos (j+1))
      have hrle : radius (2^(j+1)) ≤ radius (2^j) :=
        radius_antitone (two_pow_pos j) (by simp [pow_succ])
      have hinv : 1/(2*radius (2^(j+1))) = 6*((2^j:ℕ):ℝ) := by
        simp only [radius,Nat.cast_pow,Nat.cast_ofNat,pow_succ,Nat.cast_mul]
        field_simp
      have hBound := hCompare hrle (d := 6*((2^j:ℕ):ℝ)) (fun x hx => by
        have hxpos := hrpos.trans_le hx.1
        have hu := hx.2.trans (radius_dyadic_half j)
        have hmon : 1/(2*x) ≤ 1/(2*radius (2^(j+1))) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith [hx.1])
        exact (window_norm_le_inv m hxpos hu).trans (hmon.trans_eq hinv))
      have hMass := (mass_on_subinterval P hrpos.le hrle (le_refl (radius (2^j)))).trans
        (local_mass_of_window_energy P (two_pow_pos j) (hEnergy j hj.le))
      calc
        _ ≤ (6*((2^j:ℕ):ℝ))*(∫ x in radius (2^(j+1))..radius (2^j), A x) := hBound
        _ ≤ (6*((2^j:ℕ):ℝ))*(4*(C j)/((2^j:ℕ):ℝ)) := mul_le_mul_of_nonneg_left hMass (by positivity)
        _ = 24*(C j) := by
          field_simp
          ring
    have hShells (j : ℕ) (hj : j≤L) : (∫ x in radius (2^j)..radius 1, F x) ≤ 24*(∑ i ∈ range j, C i) := by
      induction j with
      | zero => simp
      | succ j ih =>
          have hj' : j<L := hj
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hFint (radius (2^(j+1))) (radius (2^j))) (hFint (radius (2^j)) (radius 1))]
          have hsum := add_le_add (hStep j hj') (ih hj'.le)
          rw [Finset.sum_range_succ]
          linarith only [hsum]
    have hRest : (∫ x in radius 1..(1/2), F x) ≤ 3*(C 0) := by
      have hrpos := radius_pos (by decide : 0<(1:ℕ))
      have hrhalf : radius 1 ≤ (1:ℝ)/2 := by norm_num [radius]
      have hBound := hCompare hrhalf (d := 3) (fun x hx => by
        have hxpos := hrpos.trans_le hx.1
        have hmon : 1/(2*x) ≤ 1/(2*radius 1) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith [hx.1])
        exact (window_norm_le_inv m hxpos hx.2).trans (hmon.trans_eq (by norm_num [radius])))
      have hOne : window 1 = 1 := by simp [window]
      have hEnergy0 : windowEnergy P 1 ≤ C 0 := by simpa using hEnergy 0 (Nat.zero_le L)
      have hMass : (∫ x in radius 1..(1/2), A x) ≤ C 0 := by
        calc
          _ ≤ ∫ x in (0:ℝ)..1, A x := mass_on_subinterval P hrpos.le hrhalf (by norm_num)
          _ = windowEnergy P 1 := by simpa [windowEnergy,hOne] using parseval P
          _ ≤ C 0 := hEnergy0
      exact hBound.trans (mul_le_mul_of_nonneg_left hMass (by norm_num))
    change (∫ x in (0:ℝ)..(1/2), F x) ≤ _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hFint 0 (radius 1)) (hFint (radius 1) (1/2))]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hFint 0 (radius (2^L))) (hFint (radius (2^L)) (radius 1))]
    exact add_le_add (add_le_add hLow (hShells L le_rfl)) hRest

  have phase_nat (k : ℕ) : phase (k:ℝ) = 1 := by
    simpa only [phase_one,one_pow,mul_one] using (phase_npow 1 k).symm

  have mass_reflect (z : ℕ → ℝ) (N : ℕ) (x : ℝ) :
      (massPolynomial (fun a => (z a:ℂ)) N).eval (phase (1-x)) =
        conj ((massPolynomial (fun a => (z a:ℂ)) N).eval (phase x)) := by
    rw [mass_eval,mass_eval,map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_mul,Complex.conj_ofReal,mul_sub,mul_one,sub_eq_add_neg,
      phase_add,phase_nat,one_mul,phase_neg]

  have triangle_window_bound (z : ℕ → ℝ) {N : ℕ} (L : ℕ) (C : ℕ → ℝ)
      (hEnergy : ∀ j ≤ L,
        windowEnergy (massPolynomial (fun a => (z a:ℂ)) N) (2^j) ≤ C j*((2^j:ℕ):ℝ)) :
      |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z a*z b| ≤
        2*(4*(C L)*(N+1:ℕ)/((2^L:ℕ):ℝ)+24*(∑ j ∈ range L, C j)+3*(C 0)) := by
    let P := massPolynomial (fun a => (z a:ℂ)) N
    let K := window (N+1)
    let f : ℝ → ℝ := fun x => ‖P.eval (phase x)‖^2*‖K.eval (phase x)‖
    have hI (a b : ℝ) : IntervalIntegrable f volume a b := by
      have h : Continuous f := ((continuous_eval_phase P).norm.pow 2).mul (continuous_eval_phase K).norm
      exact h.intervalIntegrable a b
    have hRef (x : ℝ) : f (1-x) = f x := by
      dsimp [f,P,K]
      rw [mass_reflect,window_one_sub,Complex.norm_conj,Complex.norm_conj]
    have hWhole : (∫ x in (0:ℝ)..1, f x) = 2*(∫ x in (0:ℝ)..(1/2), f x) := by
      have hRight : (∫ x in (1/2:ℝ)..1, f x) = ∫ x in (0:ℝ)..(1/2), f x := by
        have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := (1/2:ℝ)) f 1
        simp only [hRef,sub_zero,show (1:ℝ)-1/2 = 1/2 by norm_num] at h
        exact h.symm
      rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 (1/2)) (hI (1/2) 1),hRight]
      ring
    have hTriangle : (∫ x in (0:ℝ)..1, (P.eval (phase x))^2*K.eval (phase (-x))) =
        ((∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z a*z b : ℝ):ℂ) := by
      push_cast
      exact triangle_integral (fun a => (z a:ℂ)) N
    calc
      _ = ‖∫ x in (0:ℝ)..1, (P.eval (phase x))^2*K.eval (phase (-x))‖ := by
        rw [hTriangle,Complex.norm_real,Real.norm_eq_abs]
      _ ≤ ∫ x in (0:ℝ)..1, ‖(P.eval (phase x))^2*K.eval (phase (-x))‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ = ∫ x in (0:ℝ)..1, f x := by
        apply intervalIntegral.integral_congr
        intro x _
        change ‖(P.eval (phase x))^2*(window (N+1)).eval (phase (-x))‖ =
          ‖P.eval (phase x)‖^2*‖(window (N+1)).eval (phase x)‖
        rw [norm_mul,norm_pow,window_reflect,Complex.norm_conj]
      _ = 2*(∫ x in (0:ℝ)..(1/2), f x) := hWhole
      _ ≤ _ := mul_le_mul_of_nonneg_left (half_kernel_bound P (N+1) L C hEnergy) (by norm_num)


  let dyadicEnergy (P : Polynomial ℂ) (j : ℕ) : ℝ :=
    windowEnergy P (2^j)/((2^j:ℕ):ℝ)

  have dyadicEnergy_nonneg (P : Polynomial ℂ) (j : ℕ) : 0 ≤ dyadicEnergy P j :=
    div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

  have dyadicEnergy_mul (P : Polynomial ℂ) (j : ℕ) :
      dyadicEnergy P j * ((2^j:ℕ):ℝ) = windowEnergy P (2^j) := by
    have h : (0:ℝ) < ((2^j:ℕ):ℝ) := by exact_mod_cast two_pow_pos j
    exact div_mul_cancel₀ _ h.ne'


  have triangle_bound_by_window_sum (z : ℕ → ℝ) (N : ℕ) :
      |∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N-a), z a*z b| ≤
        70*(∑ j ∈ range (Nat.log 2 N+1), dyadicEnergy (massPolynomial (fun a => (z a:ℂ)) N) j) := by
    let L := Nat.log 2 N
    let P := massPolynomial (fun a => (z a:ℂ)) N
    let Q := dyadicEnergy P
    let S := ∑ j ∈ range (L+1), Q j
    have hQ (j : ℕ) : 0≤Q j := dyadicEnergy_nonneg P j
    have hqi (j : ℕ) (hj : j≤L) : Q j ≤ S :=
      single_le_sum (fun j _ => hQ j) (mem_range.2 (Nat.lt_succ_of_le hj))
    have hs : (∑ j ∈ range L, Q j) ≤ S := by
      dsimp [S]
      rw [sum_range_succ]
      exact le_add_of_nonneg_right (hQ L)
    have hbig : N+1 ≤ 2*(2:ℕ)^L := by
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) N
      simpa only [L,pow_succ,mul_comm] using Nat.succ_le_of_lt h
    have hpos : (0:ℝ)<((2^L:ℕ):ℝ) := by exact_mod_cast two_pow_pos L
    have hm : ((N+1:ℕ):ℝ)/((2^L:ℕ):ℝ) ≤ 2 :=
      (div_le_iff₀ hpos).2 (by exact_mod_cast hbig)
    have hMain := triangle_window_bound z (N := N) L Q
      (fun j _ => le_of_eq (dyadicEnergy_mul P j).symm)
    have h₁ := hqi L le_rfl
    have h₂ := hqi 0 (Nat.zero_le _)
    have h₃ := mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (hQ L))
    change _ ≤ 70*S
    calc
      _ ≤ 2*(4*Q L*(N+1:ℕ)/((2^L:ℕ):ℝ)+24*(∑ j ∈ range L, Q j)+3*(Q 0)) := hMain
      _ = 2*(4*Q L*(((N+1:ℕ):ℝ)/((2^L:ℕ):ℝ))+24*(∑ j ∈ range L, Q j)+3*(Q 0)) := by ring
      _ ≤ _ := by linarith only [h₁,h₂,h₃,hs]


  let centered (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n - 1

  let centeredPolynomial (N : ℕ) : Polynomial ℂ :=
    massPolynomial (fun a => (centered a:ℂ)) N

  change (RiemannHypothesis → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
       |∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N-a), centered a*centered b| ≤
         C*(N : ℝ)*(Real.log (N : ℝ))^2)
  intro hRH
  obtain ⟨C₁,hC₁,h₁⟩ := hShort
  obtain ⟨C₂,hC₂,h₂⟩ := hLong hRH
  refine ⟨70*(C₁+C₂),by positivity,?_⟩
  intro N hN
  let P := centeredPolynomial N
  let T := Finset.range (Nat.log 2 N+1)
  let Q := dyadicEnergy P
  let isShort := fun j : ℕ => ((2^j:ℕ):ℝ) ≤ Real.log (N:ℝ)
  let isLong := fun j : ℕ => Real.log (N:ℝ) < ((2^j:ℕ):ℝ)
  have hLeft : (∑ j ∈ T.filter isShort, Q j) ≤ C₁*(N:ℝ)*(Real.log (N:ℝ))^2 := h₁ N hN
  have hRight : (∑ j ∈ T.filter isLong, Q j) ≤ C₂*(N:ℝ)*(Real.log (N:ℝ))^2 := h₂ N hN
  have hPartition : (∑ j ∈ T, Q j) =
      (∑ j ∈ T.filter isShort, Q j)+(∑ j ∈ T.filter isLong, Q j) := by
    have hf : (fun j => ¬ isShort j) = isLong := by
      funext j
      dsimp [isShort,isLong]
      exact propext not_le
    simpa only [hf] using (Finset.sum_filter_add_sum_filter_not T isShort (f := Q)).symm
  calc
    _ ≤ 70*(∑ j ∈ T, Q j) := triangle_bound_by_window_sum centered N
    _ = 70*((∑ j ∈ T.filter isShort, Q j)+(∑ j ∈ T.filter isLong, Q j)) := by rw [hPartition]
    _ ≤ 70*(C₁*(N:ℝ)*(Real.log (N:ℝ))^2+C₂*(N:ℝ)*(Real.log (N:ℝ))^2) :=
      mul_le_mul_of_nonneg_left (add_le_add hLeft hRight) (by norm_num)
    _ = _ := by ring
