import Mathlib

open scoped BigOperators
open MeasureTheory

namespace Task51c90ad3e46ae7517e6a5b74Aux

noncomputable def phase (x : ℝ) : ℂ :=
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
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) (Complex.exp (c * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (t : ℂ)) * c) t := h1.cexp
      simpa [mul_div_cancel_right₀ _ hc] using h2.div_const c
    have hcont : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have hexp1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have hexp0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [hexp1, hexp0, sub_self]

theorem parseval_finset (A : Finset ℕ) (w : ℕ → ℝ) :
    intervalIntegral
      (fun t : ℝ => ‖∑ k ∈ A, (w k : ℂ) * phase ((k : ℝ) * t)‖ ^ 2)
      (0 : ℝ) 1 MeasureTheory.volume = ∑ k ∈ A, (w k) ^ 2 := by
  let S : ℝ → ℂ := fun t => ∑ k ∈ A, (w k : ℂ) * phase ((k : ℝ) * t)
  have hpoint : ∀ t : ℝ,
      ((‖S t‖ ^ 2 : ℝ) : ℂ) =
        ∑ j ∈ A, ∑ k ∈ A, ((w j : ℂ) * (w k : ℂ)) *
          Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)) := by
    intro t
    have hns : ((‖S t‖ ^ 2 : ℝ) : ℂ) = S t * star (S t) := by
      have hmc := Complex.mul_conj (S t)
      rw [Complex.normSq_eq_norm_sq] at hmc
      exact hmc.symm
    rw [hns]
    dsimp only [S]
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    rw [show (w j : ℂ) * phase ((j : ℝ) * t) * ((w k : ℂ) * star (phase ((k : ℝ) * t))) =
      ((w j : ℂ) * (w k : ℂ)) * (phase ((j : ℝ) * t) * star (phase ((k : ℝ) * t))) by ring]
    rw [phase_mul_star j k t]
  have hcomplex :
      ((intervalIntegral (fun t : ℝ => ‖S t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume : ℝ) : ℂ) =
        ∑ k ∈ A, ((w k : ℂ) * (w k : ℂ)) := by
    rw [← intervalIntegral.integral_ofReal]
    calc
      intervalIntegral (fun t : ℝ => ((‖S t‖ ^ 2 : ℝ) : ℂ)) (0 : ℝ) 1 MeasureTheory.volume
        = intervalIntegral
            (fun t : ℝ => ∑ j ∈ A, ∑ k ∈ A, ((w j : ℂ) * (w k : ℂ)) *
              Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)))
            (0 : ℝ) 1 MeasureTheory.volume :=
          intervalIntegral.integral_congr fun t _ => hpoint t
      _ = ∑ j ∈ A,
            intervalIntegral
              (fun t : ℝ => ∑ k ∈ A, ((w j : ℂ) * (w k : ℂ)) *
                Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)))
              (0 : ℝ) 1 MeasureTheory.volume := by
          refine intervalIntegral.integral_finsetSum fun j _ => ?_
          exact Continuous.intervalIntegrable (by fun_prop) 0 1
      _ = ∑ j ∈ A, ∑ k ∈ A,
            intervalIntegral
              (fun t : ℝ => ((w j : ℂ) * (w k : ℂ)) *
                Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)))
              (0 : ℝ) 1 MeasureTheory.volume := by
          refine Finset.sum_congr rfl fun j _ => ?_
          refine intervalIntegral.integral_finsetSum fun k _ => ?_
          exact Continuous.intervalIntegrable (by fun_prop) 0 1
      _ = ∑ j ∈ A, ∑ k ∈ A,
            ((w j : ℂ) * (w k : ℂ)) * (if ((j : ℤ) - (k : ℤ)) = 0 then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [intervalIntegral.integral_const_mul, int_exp_zero_one ((j : ℤ) - (k : ℤ))]
      _ = ∑ j ∈ A, ((w j : ℂ) * (w j : ℂ)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj
            have hne : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
            simp [hne]
          · intro hj'
            exact (hj' hj).elim
  have hre := congrArg Complex.re hcomplex
  rw [Complex.ofReal_re] at hre
  rw [show (fun t : ℝ => ‖∑ k ∈ A, (w k : ℂ) * phase ((k : ℝ) * t)‖ ^ 2) = (fun t : ℝ => ‖S t‖ ^ 2) from rfl]
  rw [hre, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]

theorem log_lt_55 {n : ℕ} (hn1 : 1 ≤ n) (hup : (n : ℝ) < Real.exp (Real.exp (19 / 5 : ℝ))) :
    Real.log (n : ℝ) < 55 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have h1 : Real.log (n : ℝ) < Real.exp (19 / 5 : ℝ) :=
    (Real.log_lt_iff_lt_exp hn0).mpr hup
  have h2 : Real.exp (19 / 5 : ℝ) ≤ Real.exp ((4 : ℕ) : ℝ) :=
    Real.exp_le_exp.mpr (by norm_num)
  have h3 : Real.exp ((4 : ℕ) : ℝ) = (Real.exp 1) ^ 4 := by
    simp
  rw [h3] at h2
  have he1 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have he_lt : Real.exp 1 < (2.72 : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have hp4 : (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ he_lt he1 (by decide)
  have h55 : (2.72 : ℝ) ^ 4 < 55 := by norm_num
  linarith

theorem prime_log_sq_sum_le (n : ℕ) (hn1 : 1 ≤ n) :
    (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (Real.log (p : ℝ)) ^ 2) ≤
      (6 : ℝ) * Real.log (n : ℝ) * (n : ℝ) := by
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hterm : ∀ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      (Real.log (p : ℝ)) ^ 2 ≤ Real.log (n : ℝ) * Real.log (p : ℝ) := by
    intro p hp
    obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
    have hple : p ≤ n := (Finset.mem_Icc.mp hpI).2
    have hlp0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_le)
    have hlple : Real.log (p : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast hpP.pos) (by exact_mod_cast hple)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hlple hlp0
  have hIoc : Finset.Icc 1 n = Finset.Ioc 0 ⌊(n : ℝ)⌋₊ := by
    rw [Nat.floor_natCast]
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have htheta : (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)) =
      Chebyshev.theta (n : ℝ) := by
    rw [hIoc, Chebyshev.theta]
  have hlog4 : Real.log 4 + 4 ≤ (6 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have htheta_le : Chebyshev.theta (n : ℝ) ≤ (6 : ℝ) * (n : ℝ) := by
    calc
      Chebyshev.theta (n : ℝ) ≤ Chebyshev.psi (n : ℝ) := Chebyshev.theta_le_psi (n : ℝ)
      _ ≤ (Real.log 4 + 4) * (n : ℝ) := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
      _ ≤ (6 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg n)
  calc
    (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (Real.log (p : ℝ)) ^ 2)
      ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (n : ℝ) * Real.log (p : ℝ) :=
        Finset.sum_le_sum hterm
    _ = Real.log (n : ℝ) * ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) :=
        (Finset.mul_sum ..).symm
    _ = Real.log (n : ℝ) * Chebyshev.theta (n : ℝ) := by rw [htheta]
    _ ≤ Real.log (n : ℝ) * ((6 : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left htheta_le hlogn
    _ = (6 : ℝ) * Real.log (n : ℝ) * (n : ℝ) := by ring

theorem higher_mangoldt_sq_sum_le (n : ℕ) (hn1 : 1 ≤ n) :
    (∑ m ∈ (Finset.Icc 1 n).filter (fun m => IsPrimePow m ∧ ¬Nat.Prime m),
        (ArithmeticFunction.vonMangoldt m) ^ 2) ≤
      (2 : ℝ) * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  let P := (Finset.Icc 1 n).filter Nat.Prime
  let H := (Finset.Icc 1 n).filter (fun m => IsPrimePow m ∧ ¬Nat.Prime m)
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hterm : ∀ m ∈ H,
      (ArithmeticFunction.vonMangoldt m) ^ 2 ≤
        Real.log (n : ℝ) * ArithmeticFunction.vonMangoldt m := by
    intro m hm
    obtain ⟨hmI, _⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hmI
    have h0 : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
    have hle : ArithmeticFunction.vonMangoldt m ≤ Real.log (n : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmn))
    rw [sq]
    exact mul_le_mul_of_nonneg_right hle h0
  have hdisj : Disjoint P H := by
    rw [Finset.disjoint_left]
    intro m hmP hmH
    exact (Finset.mem_filter.mp hmH).2.2 (Finset.mem_filter.mp hmP).2
  have hsub : P ∪ H ⊆ Finset.Icc 1 n :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hIoc : Finset.Icc 1 n = Finset.Ioc 0 ⌊(n : ℝ)⌋₊ := by
    rw [Nat.floor_natCast]
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hP_sum : (∑ p ∈ P, ArithmeticFunction.vonMangoldt p) = Chebyshev.theta (n : ℝ) := by
    calc
      (∑ p ∈ P, ArithmeticFunction.vonMangoldt p)
        = ∑ p ∈ P, Real.log (p : ℝ) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            exact ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
      _ = Chebyshev.theta (n : ℝ) := by
            dsimp only [P]
            rw [hIoc, Chebyshev.theta]
  have hpsi_sum : (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k) =
      Chebyshev.psi (n : ℝ) := by
    rw [hIoc, Chebyshev.psi]
  have hH_le_diff : (∑ m ∈ H, ArithmeticFunction.vonMangoldt m) ≤
      Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) := by
    have hunion : (∑ p ∈ P, ArithmeticFunction.vonMangoldt p) +
        (∑ m ∈ H, ArithmeticFunction.vonMangoldt m) ≤
        ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k := by
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        ArithmeticFunction.vonMangoldt_nonneg
    rw [hP_sum, hpsi_sum] at hunion
    linarith
  have hdiff : Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) ≤
      (2 : ℝ) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) :=
    Chebyshev.psi_sub_theta_le (by exact_mod_cast hn1)
  calc
    (∑ m ∈ H, (ArithmeticFunction.vonMangoldt m) ^ 2)
      ≤ ∑ m ∈ H, Real.log (n : ℝ) * ArithmeticFunction.vonMangoldt m :=
        Finset.sum_le_sum hterm
    _ = Real.log (n : ℝ) * ∑ m ∈ H, ArithmeticFunction.vonMangoldt m :=
        (Finset.mul_sum ..).symm
    _ ≤ Real.log (n : ℝ) * ((2 : ℝ) * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (hH_le_diff.trans hdiff) hlogn
    _ = (2 : ℝ) * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring

end Task51c90ad3e46ae7517e6a5b74Aux

theorem Conjectures.Cuts.Task51c90ad3e46ae7517e6a5b74 :
    have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I)
    have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) x2 with Nat.Prime x4, ↑(Real.log ↑x4) * x1 (↑x4 * x3)
    have x3 : ℕ → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℝ) => ∑ x5 ∈ Finset.Icc (1 : ℕ) x3 with IsPrimePow x5 ∧ ¬Nat.Prime x5, ↑(ArithmeticFunction.vonMangoldt x5) * x1 (↑x5 * x4)
    have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ) (x8 : ℤ), (1 : ℕ) ≤ x6 ∧ x6 ≤ (105 : ℕ) ∧ x7 < x6 ∧ x7.Coprime x6 ∧ |x5 - (↑x7 / ↑x6 + ↑x8)| ≤ (105 : ℝ) / (↑x6 * ↑x4)}
    have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => Set.Icc (0 : ℝ) (1 : ℝ) \ x4 x5
    ∀ (x6 : ℕ), (4000000000000000000 : ℕ) < x6 → (30 : ℕ) ∣ x6 → ↑x6 < Real.exp (Real.exp (19 / 5 : ℝ)) → ‖∫ (x10 : ℝ) in x5 x6, ((2 : ℂ) * x2 x6 x10 * x3 x6 x10 + x3 x6 x10 ^ (2 : ℕ)) * x1 (-↑x6 * x10)‖ ≤ ↑x6 / (5 : ℝ) := by
  dsimp only
  intro n hn_big _hn_div hn_up
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let P : Finset ℕ := (Finset.Icc 1 n).filter Nat.Prime
  let H : Finset ℕ := (Finset.Icc 1 n).filter (fun m => IsPrimePow m ∧ ¬Nat.Prime m)
  let Sp : ℝ → ℂ := fun t => ∑ p ∈ P, (Real.log (p : ℝ) : ℂ) * Task51c90ad3e46ae7517e6a5b74Aux.phase ((p : ℝ) * t)
  let Sh : ℝ → ℂ := fun t => ∑ m ∈ H, (ArithmeticFunction.vonMangoldt m : ℂ) * Task51c90ad3e46ae7517e6a5b74Aux.phase ((m : ℝ) * t)
  let G : ℝ → ℂ := fun t => ((2 : ℂ) * Sp t * Sh t + Sh t ^ 2) * Task51c90ad3e46ae7517e6a5b74Aux.phase (-(n : ℝ) * t)
  let B : ℝ → ℝ := fun t => (1 / 3000 : ℝ) * ‖Sp t‖ ^ 2 + (3001 : ℝ) * ‖Sh t‖ ^ 2
  let minor : Set ℝ := Set.Icc (0 : ℝ) 1 \
    {t : ℝ | ∃ (q a : ℕ) (k : ℤ), 1 ≤ q ∧ q ≤ 105 ∧ a < q ∧ a.Coprime q ∧
      |t - ((a : ℝ) / (q : ℝ) + (k : ℝ))| ≤ (105 : ℝ) / ((q : ℝ) * (n : ℝ))}
  change ‖∫ t in minor, G t‖ ≤ (n : ℝ) / 5
  have hSp_cont : Continuous Sp := by
    dsimp only [Sp, Task51c90ad3e46ae7517e6a5b74Aux.phase]
    fun_prop
  have hSh_cont : Continuous Sh := by
    dsimp only [Sh, Task51c90ad3e46ae7517e6a5b74Aux.phase]
    fun_prop
  have hG_cont : Continuous G := by
    dsimp only [G, Task51c90ad3e46ae7517e6a5b74Aux.phase]
    exact ((continuous_const.mul hSp_cont |>.mul hSh_cont).add (hSh_cont.pow 2)).mul (by fun_prop)
  have hB_cont : Continuous B := by
    dsimp only [B]
    exact (continuous_const.mul (hSp_cont.norm.pow 2)).add (continuous_const.mul (hSh_cont.norm.pow 2))
  have hpoint : ∀ t : ℝ, ‖G t‖ ≤ B t := by
    intro t
    have hnorm_phase : ‖Task51c90ad3e46ae7517e6a5b74Aux.phase (-(n : ℝ) * t)‖ = 1 := by
      dsimp only [Task51c90ad3e46ae7517e6a5b74Aux.phase]
      exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (-(n : ℝ) * t))
    have h1 : ‖G t‖ ≤ 2 * ‖Sp t‖ * ‖Sh t‖ + ‖Sh t‖ ^ 2 := by
      dsimp only [G]
      rw [norm_mul, hnorm_phase, mul_one]
      calc
        ‖(2 : ℂ) * Sp t * Sh t + Sh t ^ 2‖
          ≤ ‖(2 : ℂ) * Sp t * Sh t‖ + ‖Sh t ^ 2‖ := norm_add_le _ _
        _ = 2 * ‖Sp t‖ * ‖Sh t‖ + ‖Sh t‖ ^ 2 := by
            rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
    have h2 : 2 * ‖Sp t‖ * ‖Sh t‖ + ‖Sh t‖ ^ 2 ≤ B t := by
      dsimp only [B]
      nlinarith [sq_nonneg (‖Sp t‖ - 3000 * ‖Sh t‖)]
    exact h1.trans h2
  have hIntG : IntegrableOn (fun t => ‖G t‖) (Set.Icc (0 : ℝ) 1) :=
    hG_cont.norm.integrableOn_Icc
  have hIntB : IntegrableOn B (Set.Icc (0 : ℝ) 1) :=
    hB_cont.integrableOn_Icc
  have hstep1 : ‖∫ t in minor, G t‖ ≤ ∫ t in Set.Icc (0 : ℝ) 1, B t := by
    calc
      ‖∫ t in minor, G t‖ ≤ ∫ t in minor, ‖G t‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Icc (0 : ℝ) 1, ‖G t‖ :=
        MeasureTheory.setIntegral_mono_set hIntG
          (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (Filter.Eventually.of_forall fun _ hx => Set.sdiff_subset hx)
      _ ≤ ∫ t in Set.Icc (0 : ℝ) 1, B t :=
        MeasureTheory.integral_mono_ae hIntG hIntB
          (Filter.Eventually.of_forall hpoint)
  have hstep2 : (∫ t in Set.Icc (0 : ℝ) 1, B t) =
      (1 / 3000 : ℝ) * (∑ p ∈ P, (Real.log (p : ℝ)) ^ 2) +
        (3001 : ℝ) * (∑ m ∈ H, (ArithmeticFunction.vonMangoldt m) ^ 2) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [B]
    have hi1 : IntervalIntegrable (fun t => (1 / 3000 : ℝ) * ‖Sp t‖ ^ 2) volume 0 1 :=
      (continuous_const.mul (hSp_cont.norm.pow 2)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t => (3001 : ℝ) * ‖Sh t‖ ^ 2) volume 0 1 :=
      (continuous_const.mul (hSh_cont.norm.pow 2)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [Task51c90ad3e46ae7517e6a5b74Aux.parseval_finset P (fun p => Real.log (p : ℝ)),
      Task51c90ad3e46ae7517e6a5b74Aux.parseval_finset H (fun m => ArithmeticFunction.vonMangoldt m)]
  have hlog55 : Real.log (n : ℝ) < 55 :=
    Task51c90ad3e46ae7517e6a5b74Aux.log_lt_55 hn1 hn_up
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hP_bd : (∑ p ∈ P, (Real.log (p : ℝ)) ^ 2) ≤ 330 * (n : ℝ) := by
    calc
      (∑ p ∈ P, (Real.log (p : ℝ)) ^ 2)
        ≤ (6 : ℝ) * Real.log (n : ℝ) * (n : ℝ) :=
          Task51c90ad3e46ae7517e6a5b74Aux.prime_log_sq_sum_le n hn1
      _ ≤ (6 : ℝ) * 55 * (n : ℝ) := by
          nlinarith [hn_pos, hlog55]
      _ = 330 * (n : ℝ) := by ring
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / (2000000000 : ℝ) := by
    have hbigR : ((2000000000 : ℝ) ^ 2) ≤ (n : ℝ) := by
      have hnat : 4000000000000000000 ≤ n := hn_big.le
      have hcast : (4000000000000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
      linarith [show ((2000000000 : ℝ) ^ 2) = 4000000000000000000 by norm_num]
    have hs : (2000000000 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have h := Real.sqrt_le_sqrt hbigR
      rwa [Real.sqrt_sq (by norm_num)] at h
    rw [le_div_iff₀ (by norm_num)]
    calc
      Real.sqrt (n : ℝ) * (2000000000 : ℝ)
        ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
      _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hH_bd : (∑ m ∈ H, (ArithmeticFunction.vonMangoldt m) ^ 2) ≤
      6050 * ((n : ℝ) / (2000000000 : ℝ)) := by
    have hlog_sq : (Real.log (n : ℝ)) ^ 2 ≤ 3025 := by
      nlinarith [hlog0, hlog55]
    calc
      (∑ m ∈ H, (ArithmeticFunction.vonMangoldt m) ^ 2)
        ≤ (2 : ℝ) * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 :=
          Task51c90ad3e46ae7517e6a5b74Aux.higher_mangoldt_sq_sum_le n hn1
      _ ≤ (2 : ℝ) * Real.sqrt (n : ℝ) * 3025 :=
          mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      _ = 6050 * Real.sqrt (n : ℝ) := by ring
      _ ≤ 6050 * ((n : ℝ) / (2000000000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
  calc
    ‖∫ t in minor, G t‖ ≤ ∫ t in Set.Icc (0 : ℝ) 1, B t := hstep1
    _ = (1 / 3000 : ℝ) * (∑ p ∈ P, (Real.log (p : ℝ)) ^ 2) +
          (3001 : ℝ) * (∑ m ∈ H, (ArithmeticFunction.vonMangoldt m) ^ 2) := hstep2
    _ ≤ (1 / 3000 : ℝ) * (330 * (n : ℝ)) +
          (3001 : ℝ) * (6050 * ((n : ℝ) / (2000000000 : ℝ))) := by
        linarith [hP_bd, hH_bd]
    _ ≤ (n : ℝ) / 5 := by linarith [hn_pos]
