import Mathlib

/- B13 Fourier identities and divisor estimate are adapted from
goldbach-proofs, Conjectures/Goldbach/B13BilateralVaughanReduction.lean,
which attributes the divisor estimate to goldbach-proofs PR #2468,
revision 3d9be84b446f4e30f46b52e1c83dc7e49e4535d9 (Apache-2.0). -/

open Finset Filter MeasureTheory Topology
open scoped Classical ComplexConjugate

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5500000 in
theorem Conjectures.Cuts.Cut86f49f6d2523405f309224f2 :
  (let P := fun (t : ℝ) => Complex.exp ((↑(2 * Real.pi * t) : ℂ) * Complex.I)
    let F := fun (n : ℕ) (x : ℝ) => ⌊(n : ℝ)^x⌋₊
    let D := fun n => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ F n (1/3) ∧ a ≤ q ∧ a.Coprime q ∧
      |t-(a:ℝ)/q| ≤ (↑(256*F n (1/3)*(Nat.log 2 (n+2))^2 : ℕ):ℝ)/((q:ℝ)*n)}
    let WL := fun (n m : ℕ) => ∑ a ∈ m.divisors with F n (1/16) < a ∧ a ≤ F n (1/4) ∧
      max (F n (1/16)) 0 < m / a ∧ m / a ≤ n, (∑ d ∈ a.divisors with F n (1/16) < d,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ)) * ArithmeticFunction.vonMangoldt (m / a)
    let WR := fun (n m : ℕ) => ∑ a ∈ m.divisors with F n (1/3) < a ∧ a ≤ F n (2/3) ∧
      F n (1/16) < m / a ∧ m / a ≤ F n (33/64) ∧ (m / a).Prime ∧ ¬(m / a ∣ n) ∧ (F n (111/256) < m / a ∧ m / a ≤ F n (1/2)),
      (-(∑ d ∈ a.divisors with d ≤ F n (1/16) ∧ d*(m/a) ≤ F n (1/16)*F n (111/256), ((ArithmeticFunction.moebius d : ℤ) : ℝ))) *
        ArithmeticFunction.vonMangoldt (m / a)
    let S := fun (n : ℕ) (a : ℕ → ℝ) (t : ℝ) => ∑ m ∈ Finset.Ioo (F n (63/64)) (n-F n (63/64)),
      (a m : ℂ)*P ((m:ℝ)*t)
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n : ℕ, N≤n → Even n →
      |(∫ t in (0:ℝ)..1, (D n)ᶜ.indicator (fun x =>
        S n (WL n) x * S n (WR n) x * P (-(n:ℝ)*x)) t).re| ≤ ε*n) →
  (let P := fun (t : ℝ) => Complex.exp ((↑(2 * Real.pi * t) : ℂ) * Complex.I)
    let F := fun (n : ℕ) (x : ℝ) => ⌊(n : ℝ)^x⌋₊
    let D := fun n => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ F n (1/3) ∧ a ≤ q ∧ a.Coprime q ∧
      |t-(a:ℝ)/q| ≤ (↑(256*F n (1/3)*(Nat.log 2 (n+2))^2 : ℕ):ℝ)/((q:ℝ)*n)}
    let WL := fun (n m : ℕ) => ∑ a ∈ m.divisors with F n (1/16) < a ∧ a ≤ F n (1/4) ∧
      max (F n (1/16)) 0 < m / a ∧ m / a ≤ n, (∑ d ∈ a.divisors with F n (1/16) < d,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ)) * ArithmeticFunction.vonMangoldt (m / a)
    let WR := fun (n m : ℕ) => ∑ a ∈ m.divisors with F n (1/3) < a ∧ a ≤ F n (2/3) ∧
      F n (1/16) < m / a ∧ m / a ≤ F n (33/64) ∧ (m / a).Prime ∧ ¬(m / a ∣ n) ∧ (F n (111/256) < m / a ∧ m / a ≤ F n (1/2)),
      (-(∑ d ∈ a.divisors with d ≤ F n (1/16) ∧ ¬(d*(m/a) ≤ F n (1/16)*F n (111/256)), ((ArithmeticFunction.moebius d : ℤ) : ℝ))) *
        ArithmeticFunction.vonMangoldt (m / a)
    let S := fun (n : ℕ) (a : ℕ → ℝ) (t : ℝ) => ∑ m ∈ Finset.Ioo (F n (63/64)) (n-F n (63/64)),
      (a m : ℂ)*P ((m:ℝ)*t)
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n : ℕ, N≤n → Even n →
      |(∫ t in (0:ℝ)..1, (D n)ᶜ.indicator (fun x =>
        S n (WL n) x * S n (WR n) x * P (-(n:ℝ)*x)) t).re| ≤ ε*n) →
  (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℝ → ℕ := fun (x2 : ℕ) (x3 : ℝ) => ⌊(↑x2 : ℝ) ^ x3⌋₊; have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 (1 / 3 : ℝ) ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 : ℝ) / (↑x5 : ℝ)| ≤ (↑((256 : ℕ) * x2 x3 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x5 : ℝ) * (↑x3 : ℝ))}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => ∑ x6 ∈ x5.divisors with x2 x4 (1 / 16 : ℝ) < x6 ∧ x6 ≤ x2 x4 (1 / 4 : ℝ) ∧ Max.max (x2 x4 (1 / 16 : ℝ)) (0 : ℕ) < x5 / x6 ∧ x5 / x6 ≤ x4, (∑ x7 ∈ x6.divisors with x2 x4 (1 / 16 : ℝ) < x7, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x7) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x5 / x6); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => ∑ x7 ∈ x6.divisors with x2 x5 (1 / 3 : ℝ) < x7 ∧ x7 ≤ x2 x5 (2 / 3 : ℝ) ∧ x2 x5 (1 / 16 : ℝ) < x6 / x7 ∧ x6 / x7 ≤ x2 x5 (33 / 64 : ℝ) ∧ Nat.Prime (x6 / x7) ∧ ¬x6 / x7 ∣ x5 ∧ x2 x5 (111 / 256 : ℝ) < x6 / x7 ∧ x6 / x7 ≤ x2 x5 (1 / 2 : ℝ), (∑ x8 ∈ x7.divisors with x2 x5 (1 / 16 : ℝ) < x8, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x8) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x6 / x7); have x6 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℕ → ℝ) (x8 : ℝ) => ∑ x9 ∈ Finset.Ioo (x2 x6 (63 / 64 : ℝ)) (x6 - x2 x6 (63 / 64 : ℝ)), (↑(x7 x9) : ℂ) * x1 ((↑x9 : ℝ) * x8); ∀ (x7 : ℝ), (0 : ℝ) < x7 → ∃ (x9 : ℕ), ∀ (x10 : ℕ), x9 ≤ x10 → Even x10 → |(∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (x3 x10)ᶜ.indicator (fun (x14 : ℝ) => x6 x10 (x4 x10) x14 * x6 x10 (x5 x10) x14 * x1 (-(↑x10 : ℝ) * x14)) x13).re| ≤ x7 * (↑x10 : ℝ)) := by
  let frequency (k : ℤ) : ℂ := (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)

  let mode (k : ℤ) (t : ℝ) : ℂ := Complex.exp (frequency k * (t : ℂ))

  have continuous_mode (k : ℤ) : Continuous (mode k) := by
    unfold mode
    fun_prop

  have mode_integral (k : ℤ) :
      (∫ t in (0 : ℝ)..1, mode k t) = if k = 0 then 1 else 0 := by
    by_cases zero : k = 0
    · simp [zero, mode, frequency]
    · have kNonzero : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr zero
      have piNonzero : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have frequencyNonzero : frequency k ≠ 0 := by
        exact mul_ne_zero kNonzero (mul_ne_zero (mul_ne_zero (by norm_num) piNonzero) Complex.I_ne_zero)
      change (∫ t in (0 : ℝ)..1, Complex.exp (frequency k * (t : ℂ))) = _
      rw [ite_eq_right zero, integral_exp_mul_complex frequencyNonzero]
      simp [frequency, Complex.exp_int_mul_two_pi_mul_I]

  have mode_mul_conj (j k : ℤ) (t : ℝ) :
      mode j t * star (mode k t) = mode (j - k) t := by
    change Complex.exp (frequency j * (t : ℂ)) *
      conj (Complex.exp (frequency k * (t : ℂ))) = _
    rw [← Complex.exp_conj, ← Complex.exp_add]
    unfold mode frequency
    congr 1
    have conjTwo : (starRingEnd ℂ) 2 = 2 := by
      simpa only [Nat.cast_ofNat] using (map_natCast (starRingEnd ℂ) 2)
    simp [map_mul, Complex.conj_I, Int.cast_sub, conjTwo]
    ring

  have parseval_finite_modes (limit : ℕ) (coefficient : ℕ → ℂ) :
      (∫ t in (0 : ℝ)..1,
        ((‖∑ j ∈ range limit, coefficient j * mode (j : ℤ) t‖ ^ 2 : ℝ) : ℂ)) =
        ∑ j ∈ range limit, ((‖coefficient j‖ ^ 2 : ℝ) : ℂ) := by
    let entry (j k : ℕ) (t : ℝ) : ℂ :=
      coefficient j * star (coefficient k) * mode ((j : ℤ) - (k : ℤ)) t
    have entryContinuous (j k : ℕ) : Continuous (entry j k) :=
      continuous_const.mul (continuous_mode ((j : ℤ) - (k : ℤ)))
    calc
      _ = ∫ t in (0 : ℝ)..1, ∑ j ∈ range limit, ∑ k ∈ range limit, entry j k t := by
        apply intervalIntegral.integral_congr
        intro t _
        change ((‖∑ j ∈ range limit, coefficient j * mode (j : ℤ) t‖ ^ 2 : ℝ) : ℂ) = _
        rw [Complex.ofReal_pow, ← Complex.mul_conj']
        change (∑ j ∈ range limit, coefficient j * mode (j : ℤ) t) *
            star (∑ j ∈ range limit, coefficient j * mode (j : ℤ) t) = _
        rw [star_sum, sum_mul_sum]
        refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
        rw [star_mul]
        calc
          _ = coefficient j * star (coefficient k) *
              (mode (j : ℤ) t * star (mode (k : ℤ) t)) := by ac_rfl
          _ = _ := by rw [mode_mul_conj]
      _ = ∑ j ∈ range limit, ∑ k ∈ range limit, ∫ t in (0 : ℝ)..1, entry j k t := by
        rw [intervalIntegral.integral_finsetSum]
        · refine sum_congr rfl fun j _ => ?_
          rw [intervalIntegral.integral_finsetSum]
          exact fun k _ => (entryContinuous j k).intervalIntegrable _ _
        · intro j _
          exact (continuous_finsetSum _ fun k _ => entryContinuous j k).intervalIntegrable _ _
      _ = _ := by
        refine sum_congr rfl fun j jMember => ?_
        rw [sum_eq_single_of_mem j jMember]
        · simp [entry, intervalIntegral.integral_const_mul, mode_integral, Complex.mul_conj']
        · intro k _ different
          have frequencyNonzero : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
          simp [entry, intervalIntegral.integral_const_mul, mode_integral, frequencyNonzero]

  have parseval_real (limit : ℕ) (coefficient : ℕ → ℂ) :
      (∫ t in (0 : ℝ)..1, ‖∑ j ∈ range limit, coefficient j * mode (j : ℤ) t‖ ^ 2) =
        ∑ j ∈ range limit, ‖coefficient j‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, ← intervalIntegral.integral_ofReal]
    exact parseval_finite_modes limit coefficient

  have divisorPower (K : ℕ) (hK : 0<K) :
      ∃ C : ℝ,1≤C ∧ ∀ n : ℕ, 0<n → (n.divisors.card:ℝ)^K ≤ C*n := by
    have hl := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) K (by norm_num : (1:ℝ)<2)).bound (by norm_num : (0:ℝ)<1)
    obtain ⟨E,hE⟩ := eventually_atTop.mp hl
    let c : ℝ := (2:ℝ)^K*((E:ℝ)+1)^K
    have hc : 1≤c := by
      dsimp [c]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E]))
    have small (e : ℕ) : ((e:ℝ)+1)^K ≤ c*(2:ℝ)^e := by
      by_cases he : e<E
      · have hle : ((e:ℝ)+1)^K ≤ ((E:ℝ)+1)^K := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show e+1≤E+1 by omega)) _
        have h2 : (1:ℝ)≤2^K := one_le_pow₀ (by norm_num)
        have h3 : (1:ℝ)≤2^e := one_le_pow₀ (by norm_num)
        exact hle.trans ((le_mul_of_one_le_left (by positivity) h2).trans (le_mul_of_one_le_right (by positivity) h3))
      · have hs := hE (e+1) (by omega)
        simp only [Function.comp_apply,Real.norm_eq_abs,Nat.cast_add,Nat.cast_one,abs_of_nonneg (pow_nonneg (by positivity : 0≤(e:ℝ)+1) K),abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) (e+1)),one_mul,pow_succ] at hs
        rw [abs_of_nonneg (by positivity)] at hs
        have hK1 : (2:ℝ)≤2^K := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hK)
        have hE1 : (1:ℝ)≤((E:ℝ)+1)^K := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E])
        have hc2 : (2:ℝ)≤c := hK1.trans (le_mul_of_one_le_right (by positivity) hE1)
        exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_right hc2 (by positivity : 0≤(2:ℝ)^e)])
    let P : ℕ := 2^K
    refine ⟨c^P,one_le_pow₀ hc,?_⟩
    intro n hn
    have hprod : (∏ p ∈ n.primeFactors,(p:ℝ)^(n.factorization p))=n := by
      exact_mod_cast (by simpa [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne' :
        (∏ p ∈ n.primeFactors,p^(n.factorization p))=n)
    have hlocal (p : ℕ) (hp : p∈n.primeFactors) :
        ((n.factorization p:ℝ)+1)^K ≤ (if p<P then c else 1)*(p:ℝ)^(n.factorization p) := by
      have h2 : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      split_ifs with h
      · exact (small _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h2 _) (by linarith))
      · rw [one_mul]
        have he : ∀ e : ℕ,(e:ℝ)+1 ≤ (2:ℝ)^e := by
          intro e; induction e with
          | zero => norm_num
          | succ e ih => push_cast; rw [pow_succ]; linarith [show (0:ℝ)≤e by positivity]
        calc
          _ ≤ ((2:ℝ)^n.factorization p)^K := pow_le_pow_left₀ (by positivity) (he _) _
          _ = ((2:ℝ)^K)^n.factorization p := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 2^K≤p by omega)) _
    have hcount : ((n.primeFactors.filter (·<P)).card)≤P := by
      have : n.primeFactors.filter (·<P)⊆range P := fun _ h => mem_range.mpr (mem_filter.mp h).2
      simpa using card_le_card this
    have hfactor : (∏ p ∈ n.primeFactors, if p<P then c else 1)≤c^P := by
      rw [←prod_filter,prod_const]; exact pow_le_pow_right₀ hc hcount
    rw [Nat.card_divisors hn.ne',Nat.cast_prod,←prod_pow]
    simp only [Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ ∏ p ∈ n.primeFactors, (if p<P then c else 1)*(p:ℝ)^(n.factorization p) :=
        prod_le_prod₀ (fun _ _ => by positivity) hlocal
      _ ≤ _ := by rw [prod_mul_distrib,hprod]; exact mul_le_mul_of_nonneg_right hfactor (by positivity)


  have divisor_envelope_at (k : ℕ) (hk : 0 < k) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n m : ℕ, m ≤ n →
      (m.divisors.card : ℝ) ≤ C * (n : ℝ) ^ (1 / (k : ℝ) : ℝ) := by
    obtain ⟨C, CLower, estimate⟩ := divisorPower k hk
    let p : ℝ := 1 / (k : ℝ)
    have CNonnegative : 0 ≤ C := zero_le_one.trans CLower
    refine ⟨C ^ p, Real.one_le_rpow CLower (by unfold p; positivity), fun n m upper => ?_⟩
    by_cases mPositive : 0 < m
    · have mReal : (m : ℝ) ≤ n := by exact_mod_cast upper
      have standard := (estimate m mPositive).trans (mul_le_mul_of_nonneg_left mReal CNonnegative)
      have powered := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m.divisors.card) k) standard
        (show 0 ≤ p by dsimp [p]; positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m.divisors.card),
        Real.mul_rpow CNonnegative (Nat.cast_nonneg n)] at powered
      have kReal : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      have kp : (k : ℝ) * p = 1 := by unfold p; field_simp
      rw [kp, Real.rpow_one] at powered
      exact powered
    · have mZero : m = 0 := by omega
      subst m
      simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero]
      positivity


  let F (n : ℕ) (x : ℝ) : ℕ := ⌊(n : ℝ)^x⌋₊

  let phase (t : ℝ) : ℂ := Complex.exp ((↑(2 * Real.pi * t) : ℂ) * Complex.I)

  let wide (n : ℕ) : Set ℝ := {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ F n (1/3) ∧ a ≤ q ∧
    a.Coprime q ∧ |t-(a:ℝ)/q| ≤ (↑(256*F n (1/3)*(Nat.log 2 (n+2))^2 : ℕ):ℝ)/((q:ℝ)*n)}

  let weight (n l r p q m : ℕ) : ℝ := ∑ a ∈ m.divisors with l<a ∧ a≤r ∧
    max (F n (1/16)) p < m/a ∧ m/a≤q, (∑ d ∈ a.divisors with F n (1/16)<d,
    ((ArithmeticFunction.moebius d : ℤ) : ℝ)) * ArithmeticFunction.vonMangoldt (m/a)

  let poly (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ m ∈ range (n+1), (u m : ℂ)*phase ((m:ℝ)*t)

  let J (n : ℕ) (D : Set ℝ) (u v : ℕ → ℝ) : ℂ :=
    ∫ t in (0 : ℝ)..1, D.indicator (fun x => poly n u x * poly n v x * phase (-(n:ℝ)*x)) t

  let trim (n : ℕ) (u : ℕ → ℝ) (m : ℕ) : ℝ :=
    if m ∈ Ioo (F n (63/64)) (n-F n (63/64)) then u m else 0

  let edge (n : ℕ) (u : ℕ → ℝ) (m : ℕ) : ℝ :=
    if m ∈ Ioo (F n (63/64)) (n-F n (63/64)) then 0 else u m

  have wide_measurable (n : ℕ) : MeasurableSet (wide n) := by
    let A (q a : ℕ) : Set ℝ := {t | 1 ≤ q ∧ q ≤ F n (1/3) ∧ a ≤ q ∧ a.Coprime q ∧
      |t-(a:ℝ)/q| ≤ (↑(256*F n (1/3)*(Nat.log 2 (n+2))^2 : ℕ):ℝ)/((q:ℝ)*n)}
    have ha : wide n = ⋃ q : ℕ, ⋃ a : ℕ, A q a := by ext t; simp [wide, A]
    rw [ha]
    apply MeasurableSet.iUnion
    intro q
    apply MeasurableSet.iUnion
    intro a
    by_cases h : 1 ≤ q ∧ q ≤ F n (1/3) ∧ a ≤ q ∧ a.Coprime q
    · have hA : A q a = {t : ℝ | |t-(a:ℝ)/q| ≤
          (↑(256*F n (1/3)*(Nat.log 2 (n+2))^2 : ℕ):ℝ)/((q:ℝ)*n)} := by
        ext t
        obtain ⟨h1, h2, h3, h4⟩ := h
        simp only [A, Set.mem_ofPred_eq, h1, h2, h3, true_and]
        exact and_iff_right h4
      rw [hA]
      exact (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const).measurableSet
    · have hA : A q a = ∅ := by
        ext t
        simp only [A, Set.mem_ofPred_eq, Set.mem_empty_iff_false]
        tauto
      rw [hA]
      exact MeasurableSet.empty

  have weight_bound (n l r p q m : ℕ) (hm : m ≤ n) (hn : 0 < n) :
      |weight n l r p q m| ≤ (m.divisors.card : ℝ)^2 * Real.log n := by
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    unfold weight
    rw [← Real.norm_eq_abs]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _a ∈ m.divisors.filter (fun a => l < a ∧ a ≤ r ∧
            max (F n (1/16)) p < m/a ∧ m/a≤q), (m.divisors.card : ℝ)*Real.log n := by
        apply sum_le_sum
        intro a ha
        have ha' := (mem_filter.mp ha).1
        have hm0 : 0 < m := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors ha')
        have haq : 0 < m/a := Nat.div_pos (Nat.le_of_dvd hm0 (Nat.dvd_of_mem_divisors ha'))
          (Nat.pos_of_mem_divisors ha')
        have hMangoldt : ArithmeticFunction.vonMangoldt (m/a) ≤ Real.log n :=
          ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast haq)
            (by exact_mod_cast (Nat.div_le_self m a).trans hm))
        have hμ : ‖∑ d ∈ a.divisors with F n (1/16) < d,
            ((ArithmeticFunction.moebius d : ℤ) : ℝ)‖ ≤ (m.divisors.card : ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          calc
            _ ≤ ∑ _d ∈ a.divisors with F n (1/16)<_d, (1:ℝ) := by
              apply sum_le_sum
              intro d _
              rw [Real.norm_eq_abs]
              exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
            _ ≤ ∑ _d ∈ m.divisors, (1:ℝ) := by
              apply sum_le_sum_of_subset_of_nonneg
              · intro d hd
                have hd' := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
                exact Nat.mem_divisors.mpr ⟨hd'.trans (Nat.dvd_of_mem_divisors ha'), hm0.ne'⟩
              · intros; norm_num
            _ = _ := by simp
        rw [norm_mul, Real.norm_eq_abs (ArithmeticFunction.vonMangoldt _),
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_mul hμ hMangoldt ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
      _ ≤ ∑ _a ∈ m.divisors, (m.divisors.card : ℝ)*Real.log n :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => mul_nonneg (by positivity) hlog)
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

  have eventually_weight_bound : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ l r p q m : ℕ, m ≤ n → |weight n l r p q m| ≤ C*(n:ℝ)^(1/1024:ℝ) := by
    obtain ⟨C, hc, hC⟩ := divisor_envelope_at 4096 (by decide)
    refine ⟨C^(2:ℕ), by positivity, ?_⟩
    have hlog : ∀ᶠ n : ℕ in atTop, ‖Real.log (n : ℝ) ^ (1 : ℝ)‖ ≤ 1 * ‖(n : ℝ) ^ (1/2048:ℝ)‖ :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        ((isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ) < 1/2048)).bound
          (by norm_num : (0:ℝ)<1))
    filter_upwards [eventually_ge_atTop 1, hlog] with n hn hlog
    intro l r p q m hm
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    simp only [Real.rpow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg hlog0,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hlog
    refine (weight_bound n l r p q m hm (by omega)).trans ?_
    calc
      _ ≤ (C*(n:ℝ)^(1/4096:ℝ))^(2:ℕ) * (n:ℝ)^(1/2048:ℝ) :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (hC n m hm) 2) hlog hlog0 (by positivity)
      _ = _ := by
        rw [mul_pow, pow_two ((n:ℝ)^(1/4096:ℝ)), ← Real.rpow_add (show 0 < (n:ℝ) by positivity), mul_assoc,
          ← Real.rpow_add (show 0 < (n:ℝ) by positivity)]
        norm_num

  have poly_continuous (n : ℕ) (u : ℕ → ℝ) : Continuous (poly n u) := by
    unfold poly phase
    fun_prop

  have phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
    simp [phase, Complex.norm_exp, Complex.mul_re]

  have J_integrable (n : ℕ) (D : Set ℝ) (hD : MeasurableSet D) (u v : ℕ → ℝ) :
      IntervalIntegrable (D.indicator (fun x => poly n u x * poly n v x * phase (-(n:ℝ)*x))) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hc : Continuous (fun x => poly n u x * poly n v x * phase (-(n:ℝ)*x)) := by
      apply ((poly_continuous n u).mul (poly_continuous n v)).mul
      unfold phase
      fun_prop
    exact (hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hD

  have J_add_right (n : ℕ) (D : Set ℝ) (hD : MeasurableSet D) (u v w : ℕ → ℝ) :
      J n D u (v+w) = J n D u v + J n D u w := by
    unfold J
    rw [← intervalIntegral.integral_add (J_integrable n D hD u v) (J_integrable n D hD u w)]
    apply intervalIntegral.integral_congr
    intro t _
    have hs : poly n (v+w) t = poly n v t + poly n w t := by
      simp [poly, Pi.add_apply, add_mul, sum_add_distrib]
    by_cases ht : t ∈ D <;> simp [ht, hs, mul_add, add_mul]

  have J_comm (n : ℕ) (D : Set ℝ) (u v : ℕ → ℝ) : J n D u v = J n D v u := by
    simp only [J, mul_comm (poly n u _) (poly n v _)]

  have J_add_left (n : ℕ) (D : Set ℝ) (hD : MeasurableSet D) (u v w : ℕ → ℝ) :
      J n D (u+v) w = J n D u w + J n D v w := by
    rw [J_comm n D (u+v), J_add_right n D hD, J_comm n D w u, J_comm n D w v]

  have square_integral (n : ℕ) (u : ℕ → ℝ) :
      (∫ t in (0:ℝ)..1, ‖poly n u t‖^2) = ∑ m ∈ range (n+1), |u m|^2 := by
    have eq (m : ℕ) (t : ℝ) : phase ((m:ℝ)*t) = mode (m:ℤ) t := by
      unfold phase mode frequency
      congr 1
      push_cast
      ring
    simpa only [poly, eq, Complex.norm_real, Real.norm_eq_abs] using
      (parseval_real (n+1) (fun m => (u m : ℂ)))

  have J_norm_le (n : ℕ) (D : Set ℝ) (hD : MeasurableSet D) (u v : ℕ → ℝ)
      (a : ℝ) (ha : 0 < a) :
      ‖J n D u v‖ ≤ (a*(∑ m ∈ range (n+1), |u m|^2)+a⁻¹*(∑ m ∈ range (n+1), |v m|^2))/2 := by
    let major (t : ℝ) := (a*‖poly n u t‖^2+a⁻¹*‖poly n v t‖^2)/2
    have hmajor : Continuous major := by
      unfold major
      exact ((continuous_const.mul ((poly_continuous n u).norm.pow 2)).add
        (continuous_const.mul ((poly_continuous n v).norm.pow 2))).div_const _
    have hpoint (t : ℝ) : ‖D.indicator (fun x => poly n u x * poly n v x * phase (-(n:ℝ)*x)) t‖ ≤ major t := by
      by_cases ht : t∈D
      · rw [Set.indicator_of_mem ht, norm_mul, norm_mul, phase_norm, mul_one]
        unfold major
        have hs := sq_nonneg (a*‖poly n u t‖-‖poly n v t‖)
        have hh : 2*(‖poly n u t‖*‖poly n v t‖)*a ≤
            (a*‖poly n u t‖^2+a⁻¹*‖poly n v t‖^2)*a := by
          have hcancel : a⁻¹*‖poly n v t‖^2*a = ‖poly n v t‖^2 := by
            calc
              _ = (a⁻¹*a)*‖poly n v t‖^2 := by ring
              _ = _ := by rw [inv_mul_cancel₀ ha.ne', one_mul]
          rw [add_mul, hcancel]
          nlinarith only [hs]
        have hc := le_of_mul_le_mul_right hh ha
        linarith only [hc]
      · rw [Set.indicator_of_notMem ht, norm_zero]
        dsimp [major]
        positivity
    calc
      _ ≤ ∫ t in (0 : ℝ)..1,
          ‖D.indicator (fun x => poly n u x * poly n v x * phase (-(n:ℝ)*x)) t‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, major t :=
        intervalIntegral.integral_mono_on zero_le_one (J_integrable n D hD u v).norm
          (hmajor.intervalIntegrable _ _) (fun t _ => hpoint t)
      _ = _ := by
        unfold major
        have c1 : Continuous (fun t => a*‖poly n u t‖^2) :=
          continuous_const.mul ((poly_continuous n u).norm.pow 2)
        have c2 : Continuous (fun t => a⁻¹*‖poly n v t‖^2) :=
          continuous_const.mul ((poly_continuous n v).norm.pow 2)
        have h1 := c1.intervalIntegrable (μ := volume) (0:ℝ) 1
        have h2 := c2.intervalIntegrable (μ := volume) (0:ℝ) 1
        rw [intervalIntegral.integral_div, intervalIntegral.integral_add h1 h2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, square_integral, square_integral]

  have sum_sq_full {n : ℕ} {C : ℝ} (v : ℕ → ℝ) (hv : ∀ m ≤ n, |v m| ≤ C) :
      (∑ m ∈ range (n+1), |v m|^2) ≤ ((n:ℝ)+1)*C^2 := by
    calc
      _ ≤ ∑ _m ∈ range (n+1), C^2 := sum_le_sum fun m hm =>
        pow_le_pow_left₀ (abs_nonneg _) (hv m (Nat.lt_succ_iff.mp (mem_range.mp hm))) 2
      _ = _ := by simp

  have sum_sq_trim {n : ℕ} {C : ℝ} (u : ℕ → ℝ) (hu : ∀ m ≤ n, |u m| ≤ C) :
      (∑ m ∈ range (n+1), |trim n u m|^2) ≤ ((n:ℝ)+1)*C^2 := by
    refine sum_sq_full _ fun m hm => ?_
    have hc := (abs_nonneg _).trans (hu m hm)
    unfold trim
    split <;> simp [hu m hm, hc]

  have sum_sq_edge {n : ℕ} {C : ℝ} (u : ℕ → ℝ) (hu : ∀ m ≤ n, |u m| ≤ C) :
      (∑ m ∈ range (n+1), |edge n u m|^2) ≤ 2*((F n (63/64):ℝ)+1)*C^2 := by
    let E := F n (63/64)
    let boundary := Icc 0 E ∪ Icc (n-E) n
    have hc : 0 ≤ C := (abs_nonneg _).trans (hu 0 (Nat.zero_le n))
    have hsub : ((range (n+1)).filter (fun m => m ∉ Ioo E (n-E))) ⊆ boundary := by
      intro m hm
      obtain ⟨hb, hs⟩ := mem_filter.mp hm
      simp only [mem_range, mem_Ioo, not_and_or, not_lt] at hb hs
      rcases hs with hs | hs
      · exact mem_union_left _ (mem_Icc.mpr ⟨Nat.zero_le _, hs⟩)
      · exact mem_union_right _ (mem_Icc.mpr ⟨hs, by omega⟩)
    have hcard : boundary.card ≤ 2*(E+1) := by
      refine (card_union_le _ _).trans ?_
      rw [Nat.card_Icc, Nat.card_Icc]
      omega
    calc
      _ = ∑ m ∈ (range (n+1)).filter (fun m => m ∉ Ioo E (n-E)), |u m|^2 := by
        rw [sum_filter]
        refine sum_congr rfl fun m _ => ?_
        change |(if m∈Ioo E (n-E) then 0 else u m)|^2 = _
        by_cases hm : m∈Ioo E (n-E) <;> simp [hm]
      _ ≤ ∑ _m ∈ (range (n+1)).filter (fun m => m ∉ Ioo E (n-E)), C^2 := by
        exact sum_le_sum fun m hm => pow_le_pow_left₀ (abs_nonneg _) (hu m (by have := mem_range.mp (mem_filter.mp hm).1; omega)) 2
      _ ≤ ∑ _m ∈ boundary, C^2 := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

  have trim_add_edge (n : ℕ) (u : ℕ → ℝ) : trim n u + edge n u = u := by
    ext m
    simp only [Pi.add_apply, trim, edge]
    by_cases hm : m ∈ Ioo (F n (63/64)) (n-F n (63/64)) <;> simp [hm]

  have trim_poly (n : ℕ) (u : ℕ → ℝ) (t : ℝ) :
      poly n (trim n u) t = ∑ m ∈ Ioo (F n (63/64)) (n-F n (63/64)), (u m:ℂ)*phase ((m:ℝ)*t) := by
    have hset : (range (n+1)).filter (fun m => m∈Ioo (F n (63/64)) (n-F n (63/64))) =
        Ioo (F n (63/64)) (n-F n (63/64)) := by
      ext m
      simp only [mem_filter, mem_range, mem_Ioo]
      omega
    unfold poly
    rw [← hset, sum_filter]
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : m∈Ioo (F n (63/64)) (n-F n (63/64))
    · simp only [trim, ite_eq_left hm]
    · simp only [trim, ite_eq_right hm, Complex.ofReal_zero, zero_mul]

  have weight_low_high (n l r k m : ℕ) (hkn : k ≤ n) :
      weight n l r 0 n m = weight n l r 0 k m + weight n l r k n m := by
    unfold weight
    simp only [sum_filter, ← sum_add_distrib, max_eq_left (Nat.zero_le (F n (1/16))), max_lt_iff]
    apply sum_congr rfl
    intro a ha
    by_cases h : l < a ∧ a ≤ r ∧ F n (1/16) < m/a ∧ m/a ≤ n
    · by_cases hk : m/a ≤ k
      · have hlow : l < a ∧ a ≤ r ∧ F n (1/16) < m/a ∧ m/a ≤ k := by omega
        have hhi : ¬(l < a ∧ a ≤ r ∧ (F n (1/16) < m/a ∧ k < m/a) ∧ m/a ≤ n) := by omega
        simp only [if_pos h, if_pos hlow, if_neg hhi, add_zero]
      · have hlow : ¬(l < a ∧ a ≤ r ∧ F n (1/16) < m/a ∧ m/a ≤ k) := by omega
        have hhi : l < a ∧ a ≤ r ∧ (F n (1/16) < m/a ∧ k < m/a) ∧ m/a ≤ n := by omega
        simp only [if_pos h, if_neg hlow, if_pos hhi, zero_add]
    · have hlow : ¬(l < a ∧ a ≤ r ∧ F n (1/16) < m/a ∧ m/a ≤ k) := by omega
      have hhi : ¬(l < a ∧ a ≤ r ∧ (F n (1/16) < m/a ∧ k < m/a) ∧ m/a ≤ n) := by omega
      simp only [if_neg h, if_neg hlow, if_neg hhi, add_zero]

  have trim_add (n : ℕ) (u v : ℕ → ℝ) : trim n (u+v) = trim n u + trim n v := by
    ext m
    by_cases hm : m ∈ Ioo (F n (63/64)) (n-F n (63/64))
    · simp only [trim, Pi.add_apply, ite_eq_left hm]
    · simp only [trim, Pi.add_apply, ite_eq_right hm, zero_add]

  have F_le (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : x ≤ 1) : F n x ≤ n := by
    have hnr : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hb : (n:ℝ)^x ≤ (n:ℝ) := (Real.rpow_le_rpow_of_exponent_le hnr hx).trans_eq (Real.rpow_one _)
    exact Nat.floor_le_of_le hb

  have pair_edge_bound (n : ℕ) (hn : 1 ≤ n) (D : Set ℝ) (hD : MeasurableSet D)
      (u v : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
      (hu : ∀ m ≤ n, |u m| ≤ C*(n:ℝ)^(1/1024:ℝ))
      (hv : ∀ m ≤ n, |v m| ≤ C*(n:ℝ)^(1/1024:ℝ)) :
      ‖J n D (edge n u) v‖ ≤ 3*C^2*(n:ℝ)^(1-3/512:ℝ) := by
    have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : 0 < (n:ℝ) := by linarith
    let A : ℝ := (n:ℝ)^(1/128:ℝ)
    let B : ℝ := C*(n:ℝ)^(1/1024:ℝ)
    let E := F n (63/64)
    have ha : 0 < A := Real.rpow_pos_of_pos hn0 _
    have hb : 0 ≤ B := by dsimp [B]; positivity
    have hE : (E:ℝ)+1 ≤ 2*(n:ℝ)^(63/64:ℝ) := by
      have hf : (E:ℝ) ≤ (n:ℝ)^(63/64:ℝ) := Nat.floor_le (by positivity)
      have hg : (1:ℝ) ≤ (n:ℝ)^(63/64:ℝ) := Real.one_le_rpow hnr (by norm_num)
      linarith
    have hN : (n:ℝ)+1 ≤ 2*(n:ℝ) := by linarith
    have hpow : (n:ℝ)^(127/128:ℝ)*((n:ℝ)^(1/1024:ℝ))^(2:ℕ) = (n:ℝ)^(1-3/512:ℝ) := by
      rw [pow_two, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
      norm_num
    have hAE : A*(n:ℝ)^(63/64:ℝ) = (n:ℝ)^(127/128:ℝ) := by
      dsimp [A]
      rw [← Real.rpow_add hn0]
      norm_num
    have hAN : A⁻¹*(n:ℝ) = (n:ℝ)^(127/128:ℝ) := by
      dsimp [A]
      calc
        _ = (n:ℝ)^(-(1/128):ℝ)*(n:ℝ)^(1:ℝ) := by rw [Real.rpow_neg hn0.le, Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hn0]; norm_num
    refine (J_norm_le n D hD (edge n u) v A ha).trans ?_
    calc
      _ ≤ (A*(2*((E:ℝ)+1)*B^2)+A⁻¹*(((n:ℝ)+1)*B^2))/2 := by
        gcongr
        · exact sum_sq_edge u hu
        · exact sum_sq_full v hv
      _ ≤ (A*(2*(2*(n:ℝ)^(63/64:ℝ))*B^2)+A⁻¹*((2*(n:ℝ))*B^2))/2 := by gcongr
      _ = 3*C^2*(n:ℝ)^(1-3/512:ℝ) := by
        calc
          _ = (2*(A*(n:ℝ)^(63/64:ℝ))+A⁻¹*(n:ℝ))*B^2 := by ring
          _ = _ := by
            rw [hAE, hAN]
            dsimp [B]
            linear_combination 3*C^(2:ℕ)*hpow

  have trim_error (l₁ r₁ l₃ r₃ : ℕ → ℕ) (D : ℕ → Set ℝ)
      (hD : ∀ n, MeasurableSet (D n)) (e : ℝ) (he : 0 < e) :
      ∀ᶠ n : ℕ in atTop,
      ‖J n (D n) (weight n (l₁ n) (r₁ n) 0 n) (weight n (l₃ n) (r₃ n) 0 n) -
        J n (D n) (trim n (weight n (l₁ n) (r₁ n) 0 n))
          (trim n (weight n (l₃ n) (r₃ n) 0 n))‖ ≤ e*(n:ℝ) := by
    obtain ⟨C, hC, hW⟩ := eventually_weight_bound
    have hs : Tendsto (fun n : ℕ => 6*C^2*(n:ℝ)^(-(3/512):ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/512)).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (6*C^2)
    filter_upwards [eventually_ge_atTop 1, hW, hs.eventually_le_const he] with n hn hW hs
    let u := weight n (l₁ n) (r₁ n) 0 n
    let v := weight n (l₃ n) (r₃ n) 0 n
    let d := D n
    have hu : ∀ m ≤ n, |u m| ≤ C*(n:ℝ)^(1/1024:ℝ) := fun m hm => hW _ _ _ _ m hm
    have hv : ∀ m ≤ n, |v m| ≤ C*(n:ℝ)^(1/1024:ℝ) := fun m hm => hW _ _ _ _ m hm
    have hu' : ∀ m ≤ n, |trim n u m| ≤ C*(n:ℝ)^(1/1024:ℝ) := by
      intro m hm
      by_cases hc : m∈Ioo (F n (63/64)) (n-F n (63/64))
      · simpa only [trim, ite_eq_left hc] using hu m hm
      · simp only [trim, ite_eq_right hc, abs_zero]
        positivity
    have hdecomp : J n d u v - J n d (trim n u) (trim n v) =
        J n d (edge n u) v + J n d (trim n u) (edge n v) := by
      calc
        J n d u v - J n d (trim n u) (trim n v) =
            (J n d (trim n u) v + J n d (edge n u) v) - J n d (trim n u) (trim n v) := by
          rw [← J_add_left n d (hD n), trim_add_edge]
        _ = _ := by
          have heq : J n d (trim n u) v =
              J n d (trim n u) (trim n v) + J n d (trim n u) (edge n v) := by
            rw [← J_add_right n d (hD n), trim_add_edge]
          rw [heq]
          ring
    have hr : (0:ℝ)<n := by exact_mod_cast (show 0 < n by omega)
    change ‖J n d u v - J n d (trim n u) (trim n v)‖ ≤ _
    rw [hdecomp]
    calc
      _ ≤ ‖J n d (edge n u) v‖ + ‖J n d (trim n u) (edge n v)‖ := norm_add_le _ _
      _ ≤ (3*C^2*(n:ℝ)^(1-3/512:ℝ))+(3*C^2*(n:ℝ)^(1-3/512:ℝ)) := by
        rw [J_comm n d (trim n u)]
        exact add_le_add (pair_edge_bound n hn d (hD n) u v C hC.le hu hv)
          (pair_edge_bound n hn d (hD n) v (trim n u) C hC.le hv hu')
      _ = (6*C^2*(n:ℝ)^(-(3/512):ℝ))*(n:ℝ) := by
        rw [show (1-3/512:ℝ) = -(3/512)+1 by norm_num, Real.rpow_add hr, Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs hr.le

  let rawWeight (n l r m : ℕ) : ℝ := ∑ a ∈ m.divisors with l < a ∧ a ≤ r ∧ F n (1/16) < m / a,
    (∑ d ∈ a.divisors with F n (1/16) < d, ((ArithmeticFunction.moebius d : ℤ):ℝ)) *
      ArithmeticFunction.vonMangoldt (m/a)

  have rawWeight_eq (n l r m : ℕ) (hm : m ≤ n) : rawWeight n l r m = weight n l r 0 n m := by
    have hq (a : ℕ) : m/a ≤ n := (Nat.div_le_self m a).trans hm
    simp only [rawWeight, weight, max_eq_left (Nat.zero_le (F n (1/16))), hq, and_true]

  have rawJ_eq (n l r L R : ℕ) (D : Set ℝ) :
      J n D (rawWeight n l r) (rawWeight n L R) = J n D (weight n l r 0 n) (weight n L R 0 n) := by
    have hpoly (l r : ℕ) (t : ℝ) : poly n (rawWeight n l r) t = poly n (weight n l r 0 n) t := by
      unfold poly
      apply sum_congr rfl
      intro m hm
      rw [rawWeight_eq n l r m (Nat.lt_succ_iff.mp (mem_range.mp hm))]
    simp only [J, hpoly]

  have J_trim_split (n l r L R k : ℕ) (hk : k ≤ n) (D : Set ℝ) (hD : MeasurableSet D) :
      J n D (trim n (weight n l r 0 n)) (trim n (weight n L R 0 n)) =
        J n D (trim n (weight n l r 0 n)) (trim n (weight n L R 0 k)) +
          J n D (trim n (weight n l r 0 n)) (trim n (weight n L R k n)) := by
    rw [← J_add_right n D hD, ← trim_add]
    congr 2
    ext m
    exact weight_low_high n L R k m hk
  let baseGate (n m a : ℕ) := F n (1/3) < a ∧ a ≤ F n (2/3) ∧
    F n (1/16) < m / a ∧ m / a ≤ F n (33/64) ∧ (m / a).Prime ∧ ¬(m / a ∣ n) ∧
    (F n (111/256) < m / a ∧ m / a ≤ F n (1/2))
  let original (n m : ℕ) := ∑ a ∈ m.divisors.filter (baseGate n m),
    (∑ d ∈ a.divisors with F n (1/16) < d, (ArithmeticFunction.moebius d : ℝ)) *
      ArithmeticFunction.vonMangoldt (m/a)
  let restricted (gate : ℕ → ℕ → Prop) (n m : ℕ) := ∑ a ∈ m.divisors.filter (baseGate n m),
    (-(∑ d ∈ a.divisors with d ≤ F n (1/16) ∧ gate n (d*(m/a)),
      (ArithmeticFunction.moebius d : ℝ))) * ArithmeticFunction.vonMangoldt (m/a)
  let small (n v : ℕ) := v ≤ F n (1/16)*F n (111/256)
  let large (n v : ℕ) := ¬ small n v
  let leftCentral (n : ℕ) := trim n (weight n (F n (1/16)) (F n (1/4)) 0 n)
  let pair (f : ℕ → ℕ → ℝ) (n : ℕ) := J n (wide n)ᶜ (leftCentral n) (trim n (f n))
  let saving (f : ℕ → ℂ) : Prop :=
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → |(f n).re| ≤ ε*(n : ℝ)
  have coefficient_partition (n : ℕ) (hn : 1 ≤ n) :
      original n = restricted small n + restricted large n := by
    funext m
    simp only [original, restricted, Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun a ha => ?_
    have haB := (mem_filter.mp ha).2.1
    have hB : 1 ≤ F n (1/3) := by
      exact Nat.le_floor (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
    have hunit : a ≠ 1 := by omega
    have hz : (∑ d ∈ a.divisors, (ArithmeticFunction.moebius d : ℝ)) = 0 := by
      have hi : (∑ d ∈ a.divisors, ArithmeticFunction.moebius d) = 0 := by
        rw [← ArithmeticFunction.coe_mul_zeta_apply (f := ArithmeticFunction.moebius),
          ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply_ne hunit]
      exact_mod_cast hi
    have h₁ := sum_filter_add_sum_filter_not a.divisors (fun d => d ≤ F n (1/16))
      (fun d => (ArithmeticFunction.moebius d : ℝ))
    simp only [not_le, hz] at h₁
    have h₂ := sum_filter_add_sum_filter_not (a.divisors.filter (fun d => d ≤ F n (1/16)))
      (fun d => small n (d*(m/a))) (fun d => (ArithmeticFunction.moebius d : ℝ))
    simp only [filter_filter] at h₂
    have h₃ : (∑ d ∈ a.divisors with F n (1/16) < d, (ArithmeticFunction.moebius d : ℝ)) =
      -(∑ d ∈ a.divisors with d ≤ F n (1/16) ∧ small n (d*(m/a)),
        (ArithmeticFunction.moebius d : ℝ)) -
      (∑ d ∈ a.divisors with d ≤ F n (1/16) ∧ large n (d*(m/a)), (ArithmeticFunction.moebius d : ℝ)) := by
      simp only [large]
      linarith only [h₁,h₂]
    rw [h₃]
    simp only [sub_eq_add_neg, add_mul, neg_mul]
    congr!
  have pair_partition (n : ℕ) (hn : 1 ≤ n) :
      pair original n = pair (restricted small) n + pair (restricted large) n := by
    unfold pair
    rw [coefficient_partition n hn, trim_add, J_add_right n _ (wide_measurable n).compl]
  intro short long
  have hs : saving (pair (restricted small)) := by
    simpa only [saving,pair,leftCentral,trim_poly,J,wide,weight,restricted,baseGate,small,F,phase] using short
  have hl : saving (pair (restricted large)) := by
    simpa only [saving,pair,leftCentral,trim_poly,J,wide,weight,restricted,baseGate,large,small,F,phase] using long
  have h : saving (pair original) := by
    intro ε hε
    obtain ⟨N,hN⟩ := hs (ε/2) (by positivity)
    obtain ⟨M,hM⟩ := hl (ε/2) (by positivity)
    refine ⟨max 1 (max N M), fun n hn he => ?_⟩
    rw [pair_partition n (by omega), Complex.add_re]
    exact (abs_add_le ..).trans (by linarith only [hN n (by omega) he,hM n (by omega) he])
  simpa only [saving,pair,leftCentral,trim_poly,J,wide,weight,original,baseGate,F,phase] using h
