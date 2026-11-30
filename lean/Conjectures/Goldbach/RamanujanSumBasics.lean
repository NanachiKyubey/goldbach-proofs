import Mathlib

/-!
# Ramanujan-type exponential sums over reduced residue classes

This module defines the additive character `E x = exp (2 π i x)` and the Ramanujan-type sum
`cR q k`, that is the exponential sum of `a ↦ E (a k / q)` over the reduced residue classes `a`
modulo `q`. Such sums are the arithmetic factor of every major-arc model of the circle method.

Reusable definitions and lemmas live in the namespace
`Conjectures.Goldbach.RamanujanSumBasics_aux`; the bundled statement is
`Conjectures.Goldbach.RamanujanSumBasics`.

Main facts:

* `cR_periodic`: `cR q k = cR q (Nat.mod k q)` for `1 ≤ q`;
* `cR_eq_of_coprime`: `cR q k = cR q 1` whenever `k` is coprime to `q` (change of variables
  `a ↦ a k` on the units);
* `cR_one_eq`: `cR q 1 = μ q` for `2 ≤ q`, the classical identity of Ramanujan;
* `cR_eq_zero_of_not_squarefree`: `cR q 1 = 0` when `q` is not squarefree;
* `norm_cR_le` and `cR_zero_eq`: `‖cR q k‖ ≤ φ q` and `cR q 0 = φ q` for `q ≠ 1`;
* `cR_eq_sum_divisors`: the divisor expansion from which all of the above are derived.

Caveat on the modulus `q = 1`. With the definition used here, both `0` and `1` are coprime to `1`,
so the sum has two terms and `cR 1 k = 2` for every `k` (lemma `cR_one_eq_two`). Hence the
statements that compare `cR` with `Nat.totient` or with the Moebius function carry the hypothesis
`q ≠ 1` or `2 ≤ q`.
-/

namespace Conjectures.Goldbach.RamanujanSumBasics_aux

/-- The additive character `x ↦ exp (2 π i x)` on the reals. -/
noncomputable def E (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- The Ramanujan-type sum of `a ↦ E (a k / q)` over the reduced residue classes modulo `q`. -/
noncomputable def cR (q k : ℕ) : ℂ :=
  Finset.sum ((Finset.Icc 0 q).filter (fun a => Nat.Coprime a q))
    (fun a => E ((a : ℝ) * (k : ℝ) / (q : ℝ)))

lemma E_eq (x : ℝ) : E x = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) := by
  unfold E
  congr 1
  push_cast
  ring

lemma E_add (x y : ℝ) : E (x + y) = E x * E y := by
  have h : ((2 * Real.pi * (x + y) : ℝ) : ℂ) * Complex.I
      = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold E
  rw [h, Complex.exp_add]

lemma E_zero : E 0 = 1 := by
  simp [E]

lemma E_nat (m : ℕ) : E (m : ℝ) = 1 := by
  have h : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I
      = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  unfold E
  rw [h, Complex.exp_nat_mul_two_pi_mul_I]

lemma E_add_nat (x : ℝ) (m : ℕ) : E (x + (m : ℝ)) = E x := by
  rw [E_add, E_nat, mul_one]

lemma norm_E (x : ℝ) : ‖E x‖ = 1 := by
  unfold E
  rw [Complex.norm_exp]
  have h : (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I).re = 0 := by
    simp [Complex.mul_re]
  rw [h, Real.exp_zero]

/-- The character `E (k / n)` is `1` exactly when `n` divides `k`. -/
lemma E_div_eq_one_iff (k n : ℕ) (hn : n ≠ 0) :
    E ((k : ℝ) / (n : ℝ)) = 1 ↔ n ∣ k := by
  have hcast : (((k : ℝ) / (n : ℝ) : ℝ) : ℂ) = (k : ℂ) / (n : ℂ) := by
    push_cast
    ring
  rw [E_eq, hcast, ← mul_div_assoc]
  exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hn

/-- The sum only depends on `k` modulo `q`. -/
lemma cR_periodic {q k : ℕ} (hq : 1 ≤ q) : cR q k = cR q (Nat.mod k q) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  unfold cR
  refine Finset.sum_congr rfl ?_
  intro a _
  have hk : (k : ℝ) = ((Nat.mod k q : ℕ) : ℝ) + (q : ℝ) * ((Nat.div k q : ℕ) : ℝ) := by
    have h := Nat.div_add_mod k q
    have h' : (q : ℝ) * ((Nat.div k q : ℕ) : ℝ) + ((Nat.mod k q : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast h
    linarith
  have harg : (a : ℝ) * (k : ℝ) / (q : ℝ)
      = (a : ℝ) * ((Nat.mod k q : ℕ) : ℝ) / (q : ℝ) + ((a * Nat.div k q : ℕ) : ℝ) := by
    rw [hk]
    push_cast
    field_simp
  rw [harg, E_add_nat]

lemma filter_coprime_Icc_eq_range (q : ℕ) (hq : 2 ≤ q) :
    (Finset.Icc 0 q).filter (fun a => Nat.Coprime a q) =
      (Finset.range q).filter (fun a => Nat.Coprime a q) := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, ha⟩, hcop⟩
    have ha0 : a ≠ 0 := by
      intro h0
      subst h0
      rw [Nat.coprime_zero_left] at hcop
      omega
    have haq : a ≠ q := by
      intro h1
      rw [h1] at hcop
      have h3 : Nat.gcd q q = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
      rw [Nat.gcd_self] at h3
      omega
    omega
  · rintro ⟨ha, hcop⟩
    exact ⟨⟨Nat.zero_le a, by omega⟩, hcop⟩

lemma filter_coprime_Icc_zero :
    (Finset.Icc 0 0).filter (fun a => Nat.Coprime a 0) = ∅ := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
  rintro ⟨⟨_, ha⟩, hcop⟩
  have ha0 : a = 0 := by omega
  subst ha0
  exact Nat.not_coprime_zero_zero hcop

/-- The number of reduced residue classes in `Finset.Icc 0 q` is `φ q`, except at `q = 1`. -/
lemma card_filter_coprime (q : ℕ) (hq : q ≠ 1) :
    ((Finset.Icc 0 q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · rw [filter_coprime_Icc_zero, Finset.card_empty, Nat.totient_zero]
  · have hq2 : 2 ≤ q := by omega
    rw [filter_coprime_Icc_eq_range q hq2]
    have hset : (Finset.range q).filter (fun a => Nat.Coprime a q) =
        (Finset.range q).filter (fun a => Nat.Coprime q a) :=
      Finset.filter_congr (fun a _ => Nat.coprime_comm)
    rw [hset, Nat.totient_eq_card_coprime]

/-- The trivial bound for the Ramanujan-type sum. -/
lemma norm_cR_le {q k : ℕ} (hq : q ≠ 1) : ‖cR q k‖ ≤ (Nat.totient q : ℝ) := by
  unfold cR
  calc ‖∑ a ∈ (Finset.Icc 0 q).filter (fun a => Nat.Coprime a q),
          E ((a : ℝ) * (k : ℝ) / (q : ℝ))‖
      ≤ ∑ a ∈ (Finset.Icc 0 q).filter (fun a => Nat.Coprime a q),
          ‖E ((a : ℝ) * (k : ℝ) / (q : ℝ))‖ := norm_sum_le _ _
    _ = ((Finset.Icc 0 q).filter (fun a => Nat.Coprime a q)).card := by
        simp [norm_E]
    _ = (Nat.totient q : ℝ) := by
        rw [card_filter_coprime q hq]

/-- The value of the sum at `k = 0`. -/
lemma cR_zero_eq {q : ℕ} (hq : q ≠ 1) : cR q 0 = (Nat.totient q : ℂ) := by
  unfold cR
  have h : ∀ a : ℕ, E ((a : ℝ) * ((0 : ℕ) : ℝ) / (q : ℝ)) = 1 := by
    intro a
    have hz : (a : ℝ) * ((0 : ℕ) : ℝ) / (q : ℝ) = 0 := by simp
    rw [hz, E_zero]
  simp_rw [h]
  rw [Finset.sum_const, card_filter_coprime q hq]
  simp

lemma cR_zero_modulus (k : ℕ) : cR 0 k = 0 := by
  unfold cR
  rw [filter_coprime_Icc_zero, Finset.sum_empty]

/-- The degenerate value at the modulus `q = 1`. -/
lemma cR_one_eq_two (k : ℕ) : cR 1 k = 2 := by
  unfold cR
  have hS : (Finset.Icc 0 1).filter (fun a => Nat.Coprime a 1) = Finset.Icc 0 1 := by
    ext a
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, Nat.coprime_one_right a⟩⟩
  rw [hS]
  have h : ∀ a ∈ Finset.Icc (0 : ℕ) 1, E ((a : ℝ) * (k : ℝ) / ((1 : ℕ) : ℝ)) = 1 := by
    intro a _
    have h1 : (a : ℝ) * (k : ℝ) / ((1 : ℕ) : ℝ) = ((a * k : ℕ) : ℝ) := by
      push_cast
      ring
    rw [h1, E_nat]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Nat.card_Icc]
  simp [nsmul_eq_mul]

/-- The geometric sum of the character over a full residue system. -/
lemma sum_E_range_mul (n k : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range n, E ((j : ℝ) * (k : ℝ) / (n : ℝ)) =
      if n ∣ k then (n : ℂ) else 0 := by
  have hn0 : n ≠ 0 := by omega
  have hr : ∀ j : ℕ, E ((j : ℝ) * (k : ℝ) / (n : ℝ)) = (E ((k : ℝ) / (n : ℝ))) ^ j := by
    intro j
    induction j with
    | zero => simp [E_zero]
    | succ j ih =>
      have h1 : ((j + 1 : ℕ) : ℝ) * (k : ℝ) / (n : ℝ)
          = ((j : ℝ) * (k : ℝ) / (n : ℝ)) + ((k : ℝ) / (n : ℝ)) := by
        push_cast
        ring
      rw [h1, E_add, ih, pow_succ]
  simp_rw [hr]
  by_cases hdiv : n ∣ k
  · rw [if_pos hdiv]
    have h1 : E ((k : ℝ) / (n : ℝ)) = 1 := (E_div_eq_one_iff k n hn0).mpr hdiv
    simp_rw [h1, one_pow]
    simp
  · rw [if_neg hdiv]
    have hne : E ((k : ℝ) / (n : ℝ)) ≠ 1 := fun h => hdiv ((E_div_eq_one_iff k n hn0).mp h)
    have hpow : (E ((k : ℝ) / (n : ℝ))) ^ n = 1 := by
      have h2 : E ((k : ℝ) / (n : ℝ))
          = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (n : ℂ))) := by
        rw [E_eq]
        push_cast
        ring
      rw [h2, ← Complex.exp_nat_mul]
      have h3 : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (n : ℂ)))
          = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
        calc (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (n : ℂ)))
            = (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * ((k : ℂ) / (n : ℂ))) := by ring
          _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by rw [mul_div_cancel₀ _ hnC]
          _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
      rw [h3, Complex.exp_nat_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul_neg (E ((k : ℝ) / (n : ℝ))) n
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (Ne.symm hne))

/-- The Moebius function sums to `1` over the divisors of `1` and to `0` otherwise. -/
lemma sum_moebius_divisors (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) = if m = 1 then 1 else 0 := by
  have hm0 : m ≠ 0 := by omega
  have hconv : ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ)
      = ∑ x ∈ m.divisorsAntidiagonal,
          ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) x.fst) *
            ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.snd) := by
    refine Finset.sum_nbij (fun d => (d, Nat.div m d)) ?_ ?_ ?_ ?_
    · intro d hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨Nat.mul_div_cancel' hdvd, hm0⟩
    · intro d1 _ d2 _ h
      exact congrArg Prod.fst h
    · intro x hx
      rcases x with ⟨a, b⟩
      have hx' : (a, b) ∈ m.divisorsAntidiagonal := Finset.mem_coe.mp hx
      rw [Nat.mem_divisorsAntidiagonal] at hx'
      have ha : 0 < a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        subst ha0
        rw [zero_mul] at hx'
        omega
      refine ⟨a, Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨⟨b, hx'.1.symm⟩, hm0⟩), ?_⟩
      have hx'' : a * b = m := by simpa using hx'.1
      have hb' : Nat.div (a * b) a = b := Nat.mul_div_cancel_left b ha
      simp only [Prod.fst, Prod.snd]
      rw [← hx'', hb']
    · intro d hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have h1 : 0 < Nat.div m d := Nat.div_pos (Nat.le_of_dvd hm hdvd) hdpos
      dsimp only [Prod.fst, Prod.snd]
      have hz : ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) (Nat.div m d)) = 1 := by
        rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne (by omega)]
        simp
      rw [hz, mul_one, ArithmeticFunction.intCoe_apply]
  rw [hconv, ← ArithmeticFunction.mul_apply, ArithmeticFunction.coe_moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

/-- Inclusion-exclusion step: the Moebius sum over the divisors of `q` that divide `a`. -/
lemma sum_moebius_indicator (a q : ℕ) (hq : 1 ≤ q) :
    ∑ d ∈ (q.divisors).filter (fun d => d ∣ a), ((ArithmeticFunction.moebius d : ℤ) : ℂ)
      = if Nat.Coprime a q then 1 else 0 := by
  have hq0 : q ≠ 0 := by omega
  have hqpos : 0 < q := by omega
  have hpos : 0 < Nat.gcd a q := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right a q) hqpos
  have hdiv : (Nat.gcd a q).divisors = (q.divisors).filter (fun d => d ∣ a) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨hd, -⟩
      have hd' := Nat.dvd_gcd_iff.mp hd
      exact ⟨⟨hd'.2, hq0⟩, hd'.1⟩
    · rintro ⟨⟨hdq, -⟩, hda⟩
      exact ⟨Nat.dvd_gcd_iff.mpr ⟨hda, hdq⟩, hpos.ne'⟩
  rw [← hdiv, sum_moebius_divisors (Nat.gcd a q) (by omega)]

lemma sum_indicator_mul (q k : ℕ) (hq : 1 ≤ q) (a : ℕ) :
    (if Nat.Coprime a q then E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0)
      = ∑ d ∈ q.divisors, if d ∣ a then
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0 := by
  by_cases hcop : Nat.Coprime a q
  · rw [if_pos hcop]
    have h2 : ∑ d ∈ (q.divisors).filter (fun d => d ∣ a),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) = 1 := by
      have h3 := sum_moebius_indicator a q hq
      rwa [if_pos hcop] at h3
    have h4 : ∑ d ∈ q.divisors,
        (if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) = 1 := by
      rw [← Finset.sum_filter]
      exact h2
    calc E ((a : ℝ) * (k : ℝ) / (q : ℝ))
        = (∑ d ∈ q.divisors,
            if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
            E ((a : ℝ) * (k : ℝ) / (q : ℝ)) := by rw [h4, one_mul]
      _ = ∑ d ∈ q.divisors, if d ∣ a then
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) * E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro d _
          split_ifs <;> ring
  · rw [if_neg hcop]
    have h2 : ∑ d ∈ (q.divisors).filter (fun d => d ∣ a),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) = 0 := by
      have h3 := sum_moebius_indicator a q hq
      rwa [if_neg hcop] at h3
    have h4 : ∑ d ∈ q.divisors,
        (if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) = 0 := by
      rw [← Finset.sum_filter]
      exact h2
    calc (0 : ℂ)
        = (∑ d ∈ q.divisors,
            if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
            E ((a : ℝ) * (k : ℝ) / (q : ℝ)) := by rw [h4, zero_mul]
      _ = ∑ d ∈ q.divisors, if d ∣ a then
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) * E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro d _
          split_ifs <;> ring

/-- Divisor expansion of the Ramanujan-type sum. -/
lemma cR_eq_sum_divisors (q k : ℕ) (hq : 2 ≤ q) :
    cR q k = ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      (if Nat.div q d ∣ k then ((Nat.div q d : ℕ) : ℂ) else 0) := by
  have hq1 : 1 ≤ q := by omega
  have hS : (Finset.Icc 0 q).filter (fun a => Nat.Coprime a q) =
      (Finset.range q).filter (fun a => Nat.Coprime a q) := filter_coprime_Icc_eq_range q hq
  unfold cR
  rw [hS, Finset.sum_filter]
  have h1 : ∀ a ∈ Finset.range q,
      (if Nat.Coprime a q then E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0)
        = ∑ d ∈ q.divisors, if d ∣ a then
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) * E ((a : ℝ) * (k : ℝ) / (q : ℝ)) else 0 := by
    intro a _
    exact sum_indicator_mul q k hq1 a
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro d hd
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hmul : q = d * Nat.div q d := (Nat.mul_div_cancel' hdq).symm
  have hn : 1 ≤ Nat.div q d := Nat.div_pos (Nat.le_of_dvd hq1 hdq) hdpos
  have hinner : ∑ a ∈ (Finset.range q).filter (fun a => d ∣ a),
      E ((a : ℝ) * (k : ℝ) / (q : ℝ)) =
      ∑ j ∈ Finset.range (Nat.div q d),
        E ((j : ℝ) * (k : ℝ) / ((Nat.div q d : ℕ) : ℝ)) := by
    refine Finset.sum_nbij (fun a => Nat.div a d) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      rw [Finset.mem_range]
      have e1 : d * Nat.div a d = a := Nat.mul_div_cancel' ha.2
      have e2 : d * Nat.div q d = q := Nat.mul_div_cancel' hdq
      have hlt : d * Nat.div a d < d * Nat.div q d := by
        rw [e1, e2]
        exact ha.1
      exact (Nat.mul_lt_mul_left hdpos).mp hlt
    · intro a1 ha1 a2 ha2 h
      have h1 : d ∣ a1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha1)).2
      have h2 : d ∣ a2 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha2)).2
      have e1 : d * Nat.div a1 d = a1 := Nat.mul_div_cancel' h1
      have e2 : d * Nat.div a2 d = a2 := Nat.mul_div_cancel' h2
      have h' : Nat.div a1 d = Nat.div a2 d := h
      rw [← e1, ← e2, h']
    · intro b hb
      have hb' : b ∈ Finset.range (Nat.div q d) := Finset.mem_coe.mp hb
      rw [Finset.mem_range] at hb'
      refine ⟨d * b, Finset.mem_coe.mpr ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, dvd_mul_right d b⟩
        rw [hmul]
        exact (Nat.mul_lt_mul_left hdpos).mpr hb'
      · exact Nat.mul_div_cancel_left b hdpos
    · intro a ha
      have hda : d ∣ a := (Finset.mem_filter.mp ha).2
      have h1 : d * Nat.div a d = a := Nat.mul_div_cancel' hda
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
      have hnR : ((Nat.div q d : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : Nat.div q d ≠ 0)
      have hmulR : (q : ℝ) = (d : ℝ) * ((Nat.div q d : ℕ) : ℝ) := by exact_mod_cast hmul
      have h1R : (a : ℝ) = (d : ℝ) * ((Nat.div a d : ℕ) : ℝ) := by exact_mod_cast h1.symm
      congr 1
      rw [hmulR, h1R]
      field_simp
  rw [hinner, sum_E_range_mul (Nat.div q d) k hn]

/-- Ramanujan's identity for the coprime case. -/
lemma cR_one_eq {q : ℕ} (hq : 2 ≤ q) : cR q 1 = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  have hq0 : q ≠ 0 := by omega
  rw [cR_eq_sum_divisors q 1 hq]
  have hterm : ∀ d ∈ q.divisors,
      (if Nat.div q d ∣ 1 then ((Nat.div q d : ℕ) : ℂ) else 0) = if d = q then 1 else 0 := by
    intro d hd
    have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hmul : q = d * Nat.div q d := (Nat.mul_div_cancel' hdq).symm
    have hself : Nat.div q q = 1 := Nat.div_self (by omega)
    have hne : Nat.div q d = 1 ↔ d = q := by
      constructor
      · intro h1
        rw [h1, mul_one] at hmul
        exact hmul.symm
      · intro h1
        rw [h1, hself]
    by_cases h : d = q
    · have hdk : Nat.div q d ∣ 1 := by simp [h, hself]
      have hv : ((Nat.div q d : ℕ) : ℂ) = 1 := by simp [h, hself]
      rw [if_pos h, if_pos hdk, hv]
    · have hdk : ¬ (Nat.div q d ∣ 1) := by
        rw [Nat.dvd_one]
        exact fun h1 => h (hne.mp h1)
      rw [if_neg h, if_neg hdk]
  have h6 : ∀ d ∈ q.divisors,
      ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        (if Nat.div q d ∣ 1 then ((Nat.div q d : ℕ) : ℂ) else 0) =
      if d = q then ((ArithmeticFunction.moebius q : ℤ) : ℂ) else 0 := by
    intro d hd
    rw [hterm d hd]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl h6, Finset.sum_ite_eq', if_pos (Nat.mem_divisors_self q hq0)]

/-- Multiplication by a unit permutes the reduced residue classes. -/
lemma cR_eq_of_coprime {q k : ℕ} (hq : 1 ≤ q) (hk : Nat.Coprime k q) :
    cR q k = cR q 1 := by
  by_cases hq1 : q = 1
  · subst hq1
    rw [cR_one_eq_two k, cR_one_eq_two 1]
  · have hq2 : 2 ≤ q := by omega
    rw [cR_eq_sum_divisors q k hq2, cR_one_eq hq2]
    have h6 : ∀ d ∈ q.divisors,
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          (if Nat.div q d ∣ k then ((Nat.div q d : ℕ) : ℂ) else 0) =
        if d = q then ((ArithmeticFunction.moebius q : ℤ) : ℂ) else 0 := by
      intro d hd
      have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1
      have hmul : q = d * Nat.div q d := (Nat.mul_div_cancel' hdq).symm
      have hdivq : Nat.div q d ∣ q := Nat.div_dvd_of_dvd hdq
      have hself : Nat.div q q = 1 := Nat.div_self (by omega)
      have hne : Nat.div q d = 1 ↔ d = q := by
        constructor
        · intro h1
          rw [h1, mul_one] at hmul
          exact hmul.symm
        · intro h1
          rw [h1, hself]
      by_cases h : d = q
      · have hdk : Nat.div q d ∣ k := by simp [h, hself]
        have hv : ((Nat.div q d : ℕ) : ℂ) = 1 := by simp [h, hself]
        rw [if_pos h, if_pos hdk, hv, h, mul_one]
      · have hnd : ¬ (Nat.div q d ∣ k) := by
          intro hdk
          have h1 : Nat.div q d ∣ Nat.gcd k q := Nat.dvd_gcd hdk hdivq
          rw [hk.gcd_eq_one, Nat.dvd_one] at h1
          exact h (hne.mp h1)
        rw [if_neg h, if_neg hnd, mul_zero]
    rw [Finset.sum_congr rfl h6, Finset.sum_ite_eq',
      if_pos (Nat.mem_divisors_self q (by omega))]

/-- The sum vanishes on moduli that are not squarefree. -/
lemma cR_eq_zero_of_not_squarefree {q : ℕ} (h : ¬ Squarefree q) : cR q 1 = 0 := by
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · rw [cR_zero_modulus 1]
  · have hq2 : 2 ≤ q := by
      have hne : q ≠ 1 := by
        intro h1
        subst h1
        exact h squarefree_one
      omega
    rw [cR_one_eq hq2, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

end Conjectures.Goldbach.RamanujanSumBasics_aux

namespace Conjectures.Goldbach

/-- Bundle of the basic properties of the Ramanujan-type sums over reduced residue classes. -/
theorem RamanujanSumBasics (q k : ℕ) (hq : 2 ≤ q) :
    RamanujanSumBasics_aux.cR q k = RamanujanSumBasics_aux.cR q (Nat.mod k q) ∧
      (Nat.Coprime k q → RamanujanSumBasics_aux.cR q k = RamanujanSumBasics_aux.cR q 1) ∧
      RamanujanSumBasics_aux.cR q 1 = ((ArithmeticFunction.moebius q : ℤ) : ℂ) ∧
      (¬ Squarefree q → RamanujanSumBasics_aux.cR q 1 = 0) ∧
      ‖RamanujanSumBasics_aux.cR q k‖ ≤ (Nat.totient q : ℝ) ∧
      RamanujanSumBasics_aux.cR q 0 = (Nat.totient q : ℂ) := by
  refine ⟨RamanujanSumBasics_aux.cR_periodic (by omega),
    fun hk => RamanujanSumBasics_aux.cR_eq_of_coprime (by omega) hk,
    RamanujanSumBasics_aux.cR_one_eq hq,
    fun h => RamanujanSumBasics_aux.cR_eq_zero_of_not_squarefree h,
    RamanujanSumBasics_aux.norm_cR_le (by omega),
    RamanujanSumBasics_aux.cR_zero_eq (by omega)⟩

end Conjectures.Goldbach
