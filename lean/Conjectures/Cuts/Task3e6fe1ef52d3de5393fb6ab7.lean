import Mathlib
import Conjectures.TwinPrimes.UnconditionalShort

namespace Conjectures.Cuts.Task3e6fe1ef_aux

open Finset Filter MeasureTheory
open scoped BigOperators ComplexConjugate Topology

noncomputable section

/-! ### Section 1: Additive character and elementary bounds -/

private def E (x : ℝ) : ℂ :=
  Complex.exp (((2 : ℝ) * Real.pi * x : ℝ) * Complex.I)

private lemma E_zero : E 0 = 1 := by
  simp [E]

private lemma E_add (x y : ℝ) : E (x + y) = E x * E y := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma E_neg (x : ℝ) : E (-x) = conj (E x) := by
  unfold E
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private lemma E_int (k : ℤ) : E (k : ℝ) = 1 := by
  unfold E
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast
  ring

private lemma E_nat (k : ℕ) : E (k : ℝ) = 1 := by
  simpa using E_int (k : ℤ)

private lemma norm_E (x : ℝ) : ‖E x‖ = 1 := by
  unfold E
  exact Complex.norm_exp_ofReal_mul_I _

private lemma continuous_E : Continuous E := by
  unfold E
  fun_prop

private lemma norm_E_sub_one_le (x : ℝ) : ‖E x - 1‖ ≤ 2 * Real.pi * |x| := by
  have h1 : E x - 1 = Complex.exp (↑(2 * Real.pi * x) * Complex.I) - Complex.exp 0 := by
    simp [E]
  rw [h1]
  have hbound : ‖Complex.exp (↑(2 * Real.pi * x) * Complex.I) - Complex.exp 0‖ ≤
      ‖(↑(2 * Real.pi * x) * Complex.I : ℂ)‖ := by
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Complex.exp ((↑(s * (2 * Real.pi * x)) : ℂ) * Complex.I))
          ((↑(2 * Real.pi * x) * Complex.I : ℂ) *
            Complex.exp ((↑(t * (2 * Real.pi * x)) : ℂ) * Complex.I)) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ => (↑(s * (2 * Real.pi * x)) : ℂ) * Complex.I)
          (↑(2 * Real.pi * x) * Complex.I) t := by
        have hmul : HasDerivAt (fun s : ℝ => s * (2 * Real.pi * x)) (2 * Real.pi * x) t := by
          simpa using (hasDerivAt_id t).mul_const (2 * Real.pi * x)
        simpa using (hmul.ofReal_comp).mul_const Complex.I
      simpa [mul_comm] using hlin.cexp
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s : ℝ => Complex.exp ((↑(s * (2 * Real.pi * x)) : ℂ) * Complex.I))
      (f' := fun t : ℝ => (↑(2 * Real.pi * x) * Complex.I : ℂ) *
        Complex.exp ((↑(t * (2 * Real.pi * x)) : ℂ) * Complex.I))
      (s := Set.Icc (0 : ℝ) 1)
      (C := ‖(↑(2 * Real.pi * x) * Complex.I : ℂ)‖)
      (fun t ht => (hderiv t ht).hasDerivWithinAt)
      (fun t _ => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])
      (convex_Icc 0 1)
      (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one)
    simpa [one_mul, zero_mul] using hmvt
  refine hbound.trans_eq ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

private lemma norm_E_sub_E_le (x y : ℝ) : ‖E x - E y‖ ≤ 2 * Real.pi * |x - y| := by
  have h : E x - E y = E y * (E (x - y) - 1) := by
    rw [mul_sub, mul_one, ← E_add, add_sub_cancel]
  rw [h, norm_mul, norm_E, one_mul]
  exact norm_E_sub_one_le (x - y)

private lemma E_eq_one_iff (x : ℝ) : E x = 1 ↔ ∃ k : ℤ, x = k := by
  unfold E
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h' : (↑(2 * Real.pi * x) : ℂ) * Complex.I = ((k : ℂ) * (2 * Real.pi : ℂ)) * Complex.I := by
      simpa [mul_assoc] using hk
    have hI : (↑(2 * Real.pi * x) : ℂ) = (k : ℂ) * (2 * Real.pi : ℂ) :=
      mul_right_cancel₀ Complex.I_ne_zero h'
    have hR : 2 * Real.pi * x = (k : ℝ) * (2 * Real.pi) := by
      have hI' : (↑(2 * Real.pi * x) : ℂ) = ↑((k : ℝ) * (2 * Real.pi)) := by
        simpa using hI
      exact Complex.ofReal_injective hI'
    have h2pi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
    exact mul_left_cancel₀ h2pi (by linarith)
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

private lemma E_rat_eq_of_modEq {r a b : ℕ} (hr : 0 < r) (h : a ≡ b [MOD r]) :
    E ((a : ℝ) / (r : ℝ)) = E ((b : ℝ) / (r : ℝ)) := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rcases le_total a b with hab | hba
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hab).mp h
    have hsub : (b : ℝ) / (r : ℝ) = (a : ℝ) / (r : ℝ) + (k : ℝ) := by
      have hba' : (b : ℝ) - (a : ℝ) = (r : ℝ) * (k : ℝ) := by
        have h2 : (b : ℝ) - (a : ℝ) = ((b - a : ℕ) : ℝ) := (Nat.cast_sub hab).symm
        rw [h2, hk]
        push_cast
        rfl
      field_simp [hr0]
      linarith
    rw [hsub, E_add, E_nat, mul_one]
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hba).mp h.symm
    have hsub : (a : ℝ) / (r : ℝ) = (b : ℝ) / (r : ℝ) + (k : ℝ) := by
      have hab' : (a : ℝ) - (b : ℝ) = (r : ℝ) * (k : ℝ) := by
        have h2 : (a : ℝ) - (b : ℝ) = ((a - b : ℕ) : ℝ) := (Nat.cast_sub hba).symm
        rw [h2, hk]
        push_cast
        rfl
      field_simp [hr0]
      linarith
    rw [hsub, E_add, E_nat, mul_one]

private lemma totient_ratio_prod_bound :
    ∀ (s : Finset ℕ), (∀ p ∈ s, 2 ≤ p) →
      (∏ p ∈ s, ((p : ℝ) / ((p : ℝ) - 1))) ≤ (s.card : ℝ) + 1 := by
  intro s hs
  induction hk : s.card generalizing s with
  | zero =>
    have hs0 : s = ∅ := Finset.card_eq_zero.mp hk
    subst hs0
    simp
  | succ k ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.max' hne
    have hm_mem : m ∈ s := Finset.max'_mem s hne
    let s' := s.erase m
    have hs'_card : s'.card = k := by
      rw [Finset.card_erase_of_mem hm_mem, hk]
      omega
    have hs'_ge2 : ∀ p ∈ s', 2 ≤ p := fun p hp => hs p (Finset.mem_of_mem_erase hp)
    have hih := ih s' hs'_ge2 hs'_card
    have hm_ge : k + 2 ≤ m := by
      have hsub : s ⊆ Finset.Icc 2 m := by
        intro p hp
        exact Finset.mem_Icc.mpr ⟨hs p hp, Finset.le_max' s p hp⟩
      have hcard := Finset.card_le_card hsub
      rw [hk, Nat.card_Icc] at hcard
      omega
    have hm_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hs m hm_mem
      linarith
    have hfrac : (m : ℝ) / ((m : ℝ) - 1) ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
      rw [div_le_div_iff₀ hm_pos (by positivity)]
      have hmR : (k : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hm_ge
      nlinarith
    have hprod_nonneg : 0 ≤ ∏ p ∈ s', ((p : ℝ) / ((p : ℝ) - 1)) := by
      refine Finset.prod_nonneg fun p hp => div_nonneg (Nat.cast_nonneg _) ?_
      have : (2 : ℝ) ≤ p := by exact_mod_cast hs'_ge2 p hp
      linarith
    rw [← Finset.mul_prod_erase s _ hm_mem]
    calc
      ((m : ℝ) / ((m : ℝ) - 1)) * ∏ p ∈ s', ((p : ℝ) / ((p : ℝ) - 1))
          ≤ (((k : ℝ) + 2) / ((k : ℝ) + 1)) * ((k : ℝ) + 1) :=
            mul_le_mul hfrac hih hprod_nonneg (by positivity)
      _ = (k : ℝ) + 2 := by
            field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
      _ = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring

private lemma totient_ratio_le (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) / (q.totient : ℝ) ≤ (Nat.log 2 q : ℝ) + 1 := by
  have htot : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - ((p : ℝ))⁻¹) := by
    have h := congrArg (Rat.cast (K := ℝ)) (Nat.totient_eq_mul_prod_factors q)
    simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv] using h
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hratio : (q : ℝ) / (q.totient : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [htot, div_mul_eq_div_div, div_self hqpos.ne', one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  rw [hratio]
  have hge2 : ∀ p ∈ q.primeFactors, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h1 := totient_ratio_prod_bound q.primeFactors hge2
  have hpow : 2 ^ q.primeFactors.card ≤ q := by
    calc
      2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, (2 : ℕ) := by simp
      _ ≤ ∏ p ∈ q.primeFactors, p := Finset.prod_le_prod (fun p hp => hge2 p hp)
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hcard : q.primeFactors.card ≤ Nat.log 2 q :=
    Nat.le_log_of_pow_le (by decide) hpow
  have hcardR : (q.primeFactors.card : ℝ) ≤ (Nat.log 2 q : ℝ) := by exact_mod_cast hcard
  linarith

private lemma nat_log2_le_four_log (n : ℕ) (hn : 4 ≤ n) :
    (Nat.log 2 (n + 2) : ℝ) ≤ 4 * Real.log (n : ℝ) := by
  have h2pow : (2 : ℝ) ^ (Nat.log 2 (n + 2)) ≤ (n + 2 : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)
  have hlog_pow : ((Nat.log 2 (n + 2) : ℝ)) * Real.log 2 ≤ Real.log (n + 2 : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h2pow
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hle_sq : (n + 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hlog_n2 : Real.log (n + 2 : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    calc
      Real.log (n + 2 : ℝ) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) hle_sq
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
  have hnn : (0 : ℝ) ≤ Nat.log 2 (n + 2) := Nat.cast_nonneg _
  nlinarith

private lemma half_log_le_nat_log2 (n : ℕ) (hn : 16 ≤ n) :
    Real.log (n : ℝ) / 2 ≤ (Nat.log 2 (n + 2) : ℝ) := by
  have hlt : (n + 2 : ℝ) < (2 : ℝ) ^ (Nat.log 2 (n + 2) + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
  have hlog_lt : Real.log (n : ℝ) ≤ ((Nat.log 2 (n + 2) : ℝ) + 1) * Real.log 2 := by
    have h1 : Real.log (n : ℝ) ≤ Real.log (n + 2 : ℝ) :=
      Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log (n + 2 : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 (n + 2) + 1)) :=
      Real.log_le_log (by positivity) hlt.le
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hlog_ge : 4 ≤ Nat.log 2 (n + 2) :=
    Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 4 ≤ n + 2)
  have hlog_geR : (4 : ℝ) ≤ Nat.log 2 (n + 2) := by exact_mod_cast hlog_ge
  nlinarith

/-! ### Section 2: Ramanujan sums, local AP sums, and singular series floor -/

private def ram (r h : ℕ) : ℂ :=
  ∑ a ∈ (Finset.range r).filter (fun a => a.Coprime r), E ((h : ℝ) * (a : ℝ) / (r : ℝ))

private lemma ram_one (h : ℕ) : ram 1 h = 1 := by
  simp [ram, E]

private lemma ram_mul {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hcop : q.Coprime r) (h : ℕ) :
    ram (q * r) h = ram q h * ram r h := by
  let U := fun m : ℕ => (Finset.range m).filter (fun a => a.Coprime m)
  let combine : ℕ × ℕ → ℕ := fun p => HMod.hMod (p.1 * r + p.2 * q) (q * r)
  have hqr : 0 < q * r := Nat.mul_pos hq hr
  have hmem : ∀ p ∈ U q ×ˢ U r, combine p ∈ U (q * r) := by
    intro p hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    have hac : p.1.Coprime q := (Finset.mem_filter.mp ha).2
    have hbc : p.2.Coprime r := (Finset.mem_filter.mp hb).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hqr), ?_⟩
    rw [Nat.coprime_mul_iff_right]
    constructor
    · have hmod : combine p ≡ p.1 * r [MOD q] := by
        have h1 : combine p ≡ p.1 * r + p.2 * q [MOD q * r] := Nat.mod_modEq _ _
        have h2 := h1.of_dvd (dvd_mul_right q r)
        simpa [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left] using h2
      rw [Nat.coprime_iff_gcd_eq_one, hmod.gcd_eq]
      exact (hac.mul_left hcop.symm).gcd_eq_one
    · have hmod : combine p ≡ p.2 * q [MOD r] := by
        have h1 : combine p ≡ p.1 * r + p.2 * q [MOD q * r] := Nat.mod_modEq _ _
        have h2 := h1.of_dvd (dvd_mul_left r q)
        simpa [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right] using h2
      rw [Nat.coprime_iff_gcd_eq_one, hmod.gcd_eq]
      exact (hbc.mul_left hcop).gcd_eq_one
  have hinj : Set.InjOn combine ↑(U q ×ˢ U r) := by
    intro p1 hp1 p2 hp2 heq
    obtain ⟨ha1, hb1⟩ := Finset.mem_product.mp hp1
    obtain ⟨ha2, hb2⟩ := Finset.mem_product.mp hp2
    have hmod : p1.1 * r + p1.2 * q ≡ p2.1 * r + p2.2 * q [MOD q * r] := by
      rw [Nat.ModEq]
      exact heq
    have h1 : p1.1 = p2.1 := by
      have hm := hmod.of_dvd (dvd_mul_right q r)
      have hm' : p1.1 * r ≡ p2.1 * r [MOD q] := by
        simpa [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left] using hm
      exact (Nat.ModEq.cancel_right_of_coprime hcop hm').eq_of_lt_of_lt
        (Finset.mem_range.mp (Finset.mem_filter.mp ha1).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp ha2).1)
    have h2 : p1.2 = p2.2 := by
      have hm := hmod.of_dvd (dvd_mul_left r q)
      have hm' : p1.2 * q ≡ p2.2 * q [MOD r] := by
        simpa [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right] using hm
      exact (Nat.ModEq.cancel_right_of_coprime hcop.symm hm').eq_of_lt_of_lt
        (Finset.mem_range.mp (Finset.mem_filter.mp hb1).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hb2).1)
    exact Prod.ext h1 h2
  have hcard_U : ∀ m : ℕ, (U m).card = m.totient := fun m => by
    simp [U, Nat.totient_eq_card_coprime, Nat.coprime_comm]
  have hcov : (U q ×ˢ U r).image combine = U (q * r) := by
    apply Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmem)
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, hcard_U, hcard_U, hcard_U,
      Nat.totient_mul hcop]
  have hphase : ∀ p : ℕ × ℕ,
      E ((h : ℝ) * (combine p : ℝ) / ((q * r : ℕ) : ℝ)) =
        E ((h : ℝ) * (p.1 : ℝ) / (q : ℝ)) * E ((h : ℝ) * (p.2 : ℝ) / (r : ℝ)) := by
    intro p
    rw [← E_add]
    have hmod : h * combine p ≡ h * (p.1 * r + p.2 * q) [MOD q * r] :=
      Nat.ModEq.mul_left h (Nat.mod_modEq _ _)
    have he := E_rat_eq_of_modEq hqr hmod
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have hl : (h : ℝ) * (combine p : ℝ) / ((q * r : ℕ) : ℝ) =
        ((h * combine p : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) := by push_cast; ring
    have hr' : (h : ℝ) * (p.1 : ℝ) / (q : ℝ) + (h : ℝ) * (p.2 : ℝ) / (r : ℝ) =
        ((h * (p.1 * r + p.2 * q) : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) := by
      push_cast; field_simp [hq0, hr0]
    rw [hl, hr']
    exact he
  change ∑ z ∈ U (q * r), E ((h : ℝ) * (z : ℝ) / ((q * r : ℕ) : ℝ)) =
    (∑ a ∈ U q, E ((h : ℝ) * (a : ℝ) / (q : ℝ))) * ∑ b ∈ U r, E ((h : ℝ) * (b : ℝ) / (r : ℝ))
  rw [← hcov, Finset.sum_image hinj, Finset.sum_mul_sum, ← Finset.sum_product']
  exact Finset.sum_congr rfl fun p _ => hphase p

private lemma full_char_sum {q : ℕ} (hq : 0 < q) (h : ℕ) :
    ∑ a ∈ Finset.range q, E ((h : ℝ) * (a : ℝ) / (q : ℝ)) = if q ∣ h then (q : ℂ) else 0 := by
  by_cases hd : q ∣ h
  · rw [ite_eq_left hd]
    obtain ⟨k, rfl⟩ := hd
    have hterm : ∀ a ∈ Finset.range q, E (((q * k : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)) = 1 := by
      intro a _
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have heq : ((q * k : ℕ) : ℝ) * (a : ℝ) / (q : ℝ) = ((k * a : ℕ) : ℝ) := by
        push_cast
        field_simp [hq0]
      rw [heq, E_nat]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hd]
    let z : ℂ := E ((h : ℝ) / (q : ℝ))
    have hz_ne : z ≠ 1 := by
      intro hz1
      obtain ⟨k, hk⟩ := (E_eq_one_iff _).mp hz1
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hhq : (h : ℝ) = (k : ℝ) * (q : ℝ) := by
        have := congrArg (· * (q : ℝ)) hk
        simpa [div_mul_cancel₀ _ hq0] using this
      have hk0 : 0 ≤ k := by
        have h1 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg _
        have h2 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
        exact_mod_cast (show (0 : ℝ) ≤ (k : ℝ) by nlinarith)
      lift k to ℕ using hk0
      push_cast at hhq
      have hnat : h = q * k := by
        have : (h : ℝ) = ((q * k : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      exact hd ⟨k, hnat⟩
    have hpow : ∀ n : ℕ, E ((h : ℝ) * (n : ℝ) / (q : ℝ)) = z ^ n := by
      intro n
      induction n with
      | zero => simp [E_zero]
      | succ n ih =>
        rw [pow_succ, ← ih]
        dsimp only [z]
        rw [← E_add]
        congr 1
        push_cast
        ring
    have hgeom : ∑ a ∈ Finset.range q, E ((h : ℝ) * (a : ℝ) / (q : ℝ)) =
        ∑ a ∈ Finset.range q, z ^ a :=
      Finset.sum_congr rfl fun a _ => hpow a
    rw [hgeom, geom_sum_eq hz_ne]
    have hzq : z ^ q = 1 := by
      rw [← hpow q]
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have heq : (h : ℝ) * (q : ℝ) / (q : ℝ) = (h : ℝ) := mul_div_cancel_right₀ _ hq0
      rw [heq, E_nat]
    rw [hzq, sub_self, zero_div]

private lemma ram_primePower {p : ℕ} (hp : p.Prime) (j h : ℕ) :
    ram (p ^ (j + 1)) h =
      (if p ^ (j + 1) ∣ h then ((p ^ (j + 1) : ℕ) : ℂ) else 0) -
        (if p ^ j ∣ h then ((p ^ j : ℕ) : ℂ) else 0) := by
  let m := p ^ j
  have hm : 0 < m := pow_pos hp.pos j
  let mult := (Finset.range m).image (fun b => p * b)
  have hsub : mult ⊆ Finset.range (p ^ (j + 1)) := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_range, pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hb) hp.pos
  have hfilter : (Finset.range (p ^ (j + 1))).filter (fun a => a.Coprime (p ^ (j + 1))) =
      Finset.range (p ^ (j + 1)) \ mult := by
    rw [Finset.sdiff_eq_filter]
    refine Finset.filter_congr fun a ha => ?_
    rw [Nat.coprime_pow_right_iff (Nat.succ_pos j), Nat.coprime_comm, hp.coprime_iff_not_dvd]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨b, rfl⟩
      refine Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr ?_, rfl⟩
      rw [Finset.mem_range, pow_succ'] at ha
      exact (Nat.mul_lt_mul_left hp.pos).mp ha
    · intro ha'
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha'
      exact dvd_mul_right p b
  have hremoved : ∑ a ∈ mult, E ((h : ℝ) * (a : ℝ) / ((p ^ (j + 1) : ℕ) : ℝ)) =
      ∑ b ∈ Finset.range m, E ((h : ℝ) * (b : ℝ) / (m : ℝ)) := by
    rw [show mult = (Finset.range m).image (fun b => p * b) from rfl,
      Finset.sum_image (mul_right_injective₀ hp.ne_zero).injOn]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [pow_succ']
    dsimp only [m]
    push_cast
    field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast hp.ne_zero]
  unfold ram
  rw [hfilter, ← full_char_sum (pow_pos hp.pos (j + 1)) h, ← full_char_sum hm h, ← hremoved]
  exact eq_sub_of_add_eq (Finset.sum_sdiff hsub)

private lemma ram_prime {p : ℕ} (hp : p.Prime) (h : ℕ) :
    ram p h = (if p ∣ h then (p : ℂ) else 0) - 1 := by
  simpa using ram_primePower hp 0 h

private lemma ram_unit_power {p : ℕ} (hp : p.Prime) (j h : ℕ) (hc : h.Coprime p) :
    ram (p ^ (j + 1)) h = if j = 0 then -1 else 0 := by
  have hd : ¬ p ∣ h := hp.coprime_iff_not_dvd.mp hc.symm
  have hpow : ∀ k : ℕ, ¬ p ^ (k + 1) ∣ h :=
    fun k hh => hd ((dvd_pow_self p (Nat.succ_ne_zero k)).trans hh)
  rw [ram_primePower hp j h, ite_eq_right (hpow j)]
  cases j with
  | zero => simp
  | succ k => simp [hpow k]

private lemma ram_unit (r h : ℕ) (hc : h.Coprime r) : ram r h = ram r 1 := by
  induction r using Nat.recOnPrimeCoprime with
  | zero => simp [ram]
  | prime_pow p j hp =>
    cases j with
    | zero => simp [ram_one]
    | succ k =>
      have hc' := (Nat.coprime_pow_right_iff (Nat.succ_pos k) h p).mp hc
      rw [ram_unit_power hp k h hc', ram_unit_power hp k 1 (by simp)]
  | coprime a b ha hb hab ia ib =>
    obtain ⟨h1, h2⟩ := Nat.coprime_mul_iff_right.mp hc
    rw [ram_mul (by omega) (by omega) hab, ram_mul (by omega) (by omega) hab, ia h1, ib h2]

private lemma norm_ram_one_le (r : ℕ) : ‖ram r 1‖ ≤ 1 := by
  induction r using Nat.recOnPrimeCoprime with
  | zero => simp [ram]
  | prime_pow p j hp =>
    cases j with
    | zero => simp [ram_one]
    | succ k =>
      rw [ram_unit_power hp k 1 (by simp)]
      split_ifs <;> simp
  | coprime a b ha hb hab ia ib =>
    rw [ram_mul (by omega) (by omega) hab, norm_mul]
    calc
      ‖ram a 1‖ * ‖ram b 1‖ ≤ 1 * 1 := mul_le_mul ia ib (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private def localCoeff (p n : ℕ) : ℝ :=
  if p ∣ n then 1 / ((p : ℝ) - 1) else -(1 / ((p : ℝ) - 1) ^ 2)

private def coeff (r n : ℕ) : ℂ :=
  (ram r 1 / (r.totient : ℂ)) ^ 2 * conj (ram r n)

private lemma coeff_one (n : ℕ) : coeff 1 n = 1 := by
  simp [coeff, ram_one]

private lemma coeff_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (n : ℕ) :
    coeff (a * b) n = coeff a n * coeff b n := by
  unfold coeff
  rw [ram_mul ha hb hc, ram_mul ha hb hc, Nat.totient_mul hc, Nat.cast_mul, map_mul]
  ring

private lemma coeff_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    coeff p n = (localCoeff p n : ℂ) := by
  have hone : ¬ p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp h)
  have hne : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  rw [coeff, ram_prime hp, ram_prime hp, ite_eq_right hone, Nat.totient_prime hp,
    Nat.cast_sub hp.one_le, Nat.cast_one]
  by_cases hd : p ∣ n <;> simp [localCoeff, hd] <;> field_simp

private lemma coeff_higher_power {p : ℕ} (hp : p.Prime) (k n : ℕ) :
    coeff (p ^ (k + 2)) n = 0 := by
  have h := ram_unit_power hp (k + 1) 1 (by simp)
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false] at h
  simp [coeff, h]

private lemma coeff_not_squarefree {r : ℕ} (n : ℕ) (hr : 0 < r) (hs : ¬ Squarefree r) :
    coeff r n = 0 := by
  induction r using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (hs squarefree_one).elim
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => exact (hs (by simpa using hp.squarefree)).elim
      | succ j => exact coeff_higher_power hp j n
  | coprime a b ha hb hab ia ib =>
    rw [coeff_mul (by omega) (by omega) hab]
    by_cases h : Squarefree a
    · rw [ib (by omega) (fun h' => hs ((Nat.squarefree_mul hab).mpr ⟨h, h'⟩)), mul_zero]
    · rw [ia (by omega) h, zero_mul]

private lemma coeff_prime_prod (n : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    coeff (∏ p ∈ s, p) n = ((∏ p ∈ s, localCoeff p n : ℝ) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | @insert p s hp ih =>
    have hprime := hs p (Finset.mem_insert_self _ _)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hprime (hs' r hr)).mpr fun he => hp (he ▸ hr)
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      coeff_mul hprime.pos (Finset.prod_pos fun r hr => (hs' r hr).pos) hcop,
      coeff_prime hprime, ih hs', Complex.ofReal_mul]

private lemma coeff_im_zero {r : ℕ} (hr : 0 < r) (n : ℕ) : (coeff r n).im = 0 := by
  by_cases hs : Squarefree r
  · have hprod := Nat.prod_primeFactors_of_squarefree hs
    have h := coeff_prime_prod n r.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    rw [hprod] at h
    rw [h, Complex.ofReal_im]
  · rw [coeff_not_squarefree n hr hs, Complex.zero_im]

private def badFactor (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1) ^ 2

private lemma badFactor_nonneg (p : ℕ) : 0 ≤ badFactor p := by
  unfold badFactor; positivity

private lemma tail_telescope (m : ℕ) :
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
    rw [show (m : ℝ) + 5 - 1 = m + 4 by ring]
    field_simp [show (m : ℝ) + 4 ≠ 0 by linarith, show (m : ℝ) + 1 + 4 ≠ 0 by linarith]
    nlinarith only [hm]

private lemma product_bad_factors {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) :
    ∏ p ∈ s, (1 + badFactor p) ≤ 5 / 3 := by
  have hrest : ∀ p ∈ s.erase 3, 5 ≤ p := by
    intro p hp
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    obtain ⟨hprime, hpos⟩ := hs p hmem
    have hfour : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hprime
    omega
  have htail : ∏ p ∈ s.erase 3, (1 + badFactor p) ≤ 4 / 3 := by
    let m := (s.erase 3).sup id
    have hsub : s.erase 3 ⊆ Finset.range (m + 5) := by
      intro p hp
      have h : p ≤ m := Finset.le_sup (f := id) hp
      exact Finset.mem_range.mpr (by omega)
    calc
      ∏ p ∈ s.erase 3, (1 + badFactor p)
          = ∏ p ∈ s.erase 3, (if 5 ≤ p then 1 + badFactor p else 1) :=
            Finset.prod_congr rfl fun p hp => (ite_eq_left (hrest p hp)).symm
      _ ≤ ∏ p ∈ Finset.range (m + 5), (if 5 ≤ p then 1 + badFactor p else 1) := by
            refine Finset.prod_le_prod_of_subset_of_one_le₀ hsub ?_ ?_
            · intro i _; split_ifs <;> linarith [badFactor_nonneg i]
            · intro i _ _; split_ifs <;> linarith [badFactor_nonneg i]
      _ ≤ 4 * ((m : ℝ) + 3) / (3 * ((m : ℝ) + 4)) := tail_telescope m
      _ ≤ 4 / 3 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
  have hsub : s ⊆ insert 3 (s.erase 3) := by intro p hp; by_cases p = 3 <;> simp_all
  calc
    ∏ p ∈ s, (1 + badFactor p)
        ≤ ∏ p ∈ insert 3 (s.erase 3), (1 + badFactor p) :=
          Finset.prod_le_prod_of_subset_of_one_le₀ hsub
            (fun p _ => by linarith [badFactor_nonneg p])
            (fun p _ _ => by linarith [badFactor_nonneg p])
    _ = (5 / 4) * ∏ p ∈ s.erase 3, (1 + badFactor p) := by
          rw [Finset.prod_insert (Finset.notMem_erase _ _)]
          congr 1
          norm_num [badFactor]
    _ ≤ (5 / 4) * (4 / 3) := mul_le_mul_of_nonneg_left htail (by norm_num)
    _ = 5 / 3 := by norm_num

private lemma negative_factors_lower {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 2 < p)
    (W : ℕ → ℝ) (hnonneg : ∀ k, 0 ≤ W k) (hmono : ∀ i j, 0 < i → i ≤ j → W j ≤ W i)
    {d : ℕ} (hd : 0 < d) :
    W d / 3 ≤ ∑ t ∈ s.powerset, (∏ p ∈ t, -badFactor p) * W (d * ∏ p ∈ t, p) := by
  let P := s.powerset.erase ∅
  have hempty : ∅ ∈ s.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have hrest : (∑ t ∈ P, ∏ p ∈ t, badFactor p) + 1 ≤ 5 / 3 := by
    have h := Finset.prod_one_add (f := badFactor) s
    rw [← Finset.sum_erase_add _ _ hempty] at h
    simp only [Finset.prod_empty] at h
    rw [← h]
    exact product_bad_factors hs
  have hterm : ∀ t ∈ P,
      -(W d * ∏ p ∈ t, badFactor p) ≤ (∏ p ∈ t, -badFactor p) * W (d * ∏ p ∈ t, p) := by
    intro t ht
    have ht' : t ⊆ s := Finset.mem_powerset.mp (Finset.mem_erase.mp ht).2
    have hprod : 0 < ∏ p ∈ t, p := Finset.prod_pos fun p hp => (hs p (ht' hp)).1.pos
    have hle := hmono d (d * ∏ p ∈ t, p) hd (Nat.le_mul_of_pos_right d hprod)
    apply (abs_le.mp ?_).1
    rw [abs_mul, abs_of_nonneg (hnonneg _), Finset.abs_prod]
    simp_rw [abs_neg, abs_of_nonneg (badFactor_nonneg _)]
    rw [mul_comm (W d)]
    exact mul_le_mul_of_nonneg_left hle (Finset.prod_nonneg fun _ _ => badFactor_nonneg _)
  have low := Finset.sum_le_sum hterm
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum] at low
  have cap := mul_le_mul_of_nonneg_left (show (∑ t ∈ P, ∏ p ∈ t, badFactor p) ≤ 2 / 3 by linarith)
    (hnonneg d)
  rw [← Finset.sum_erase_add _ _ hempty]
  simp only [Finset.prod_empty, mul_one, one_mul]
  dsimp only [P] at low cap
  linarith

private lemma signed_powerset_floor (n : ℕ) (W : ℕ → ℝ) (hnonneg : ∀ k, 0 ≤ W k)
    (hmono : ∀ i j, 0 < i → i ≤ j → W j ≤ W i)
    (B G : Finset ℕ) (hB : ∀ p ∈ B, (p.Prime ∧ 2 < p) ∧ ¬ p ∣ n)
    (hG : ∀ p ∈ G, p.Prime ∧ p ∣ n) (d : ℕ) (hd : 0 < d) :
    W d / 3 ≤ ∑ t ∈ (G ∪ B).powerset,
      (∏ p ∈ t, localCoeff p n) * W (d * ∏ p ∈ t, p) := by
  classical
  induction G using Finset.induction_on generalizing d with
  | empty =>
    rw [Finset.empty_union]
    apply (negative_factors_lower (fun p hp => (hB p hp).1) W hnonneg hmono hd).trans
    apply le_of_eq
    refine Finset.sum_congr rfl fun t ht => ?_
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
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
        W (d * ∏ r ∈ insert p t, r) := by
      calc
        0 ≤ localCoeff p n * (∑ t ∈ (G ∪ B).powerset, (∏ r ∈ t, localCoeff r n) *
            W (d * p * ∏ r ∈ t, r)) :=
          mul_nonneg hsign
            ((div_nonneg (hnonneg _) (by norm_num)).trans (ih hG' _ (Nat.mul_pos hd hp'.1.pos)))
        _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht => ?_
          have hpt : p ∉ t := fun h => hpGB (Finset.mem_powerset.mp ht h)
          rw [Finset.prod_insert hpt, Finset.prod_insert hpt, ← mul_assoc d,
            mul_assoc (localCoeff p n)]
    linarith [ih hG' d hd]

private lemma arith_floor_coprime {Q q L : ℕ} (hQ : 1 ≤ Q) (hL : Even L) :
    (1 / 3 : ℝ) ≤ ∑ r ∈ Finset.Icc 1 Q, if r.Coprime q then (coeff r L).re else 0 := by
  classical
  let Pq := ((Finset.range (Q + 1)).filter Nat.Prime).filter (fun p => ¬ p ∣ q)
  let W : ℕ → ℝ := fun r => if r ≤ Q then 1 else 0
  have hW_nonneg : ∀ k, 0 ≤ W k := fun k => by dsimp [W]; split_ifs <;> norm_num
  have hW_mono : ∀ i j, 0 < i → i ≤ j → W j ≤ W i := fun i j _ hij => by
    dsimp [W]
    by_cases hj : j ≤ Q
    · rw [ite_eq_left hj, ite_eq_left (hij.trans hj)]
    · rw [ite_eq_right hj]; split_ifs <;> norm_num
  have hprime : ∀ t ∈ Pq.powerset, ∀ p ∈ t, p.Prime := fun t ht p hp =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp ht hp)).1).2
  have hnotdvd : ∀ t ∈ Pq.powerset, ∀ p ∈ t, ¬ p ∣ q := fun t ht p hp =>
    (Finset.mem_filter.mp (Finset.mem_powerset.mp ht hp)).2
  have hreindex : (∑ r ∈ Finset.Icc 1 Q, if r.Coprime q then (coeff r L).re else 0) =
      ∑ t ∈ Pq.powerset, (∏ p ∈ t, localCoeff p L) * W (∏ p ∈ t, p) := by
    symm
    refine Finset.sum_bij_ne_zero (fun t _ _ => ∏ p ∈ t, p) ?_ ?_ ?_ ?_
    · intro t ht hnz
      have hpos : 1 ≤ ∏ p ∈ t, p := Finset.prod_pos fun p hp => (hprime t ht p hp).pos
      have hle : ∏ p ∈ t, p ≤ Q := by
        by_contra hgt
        apply hnz
        simp [W, not_le.mp hgt]
      exact Finset.mem_Icc.mpr ⟨hpos, hle⟩
    · intro s hs _ t ht _ he
      exact (Nat.primeFactors_prod (hprime s hs)).symm.trans
        ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (hprime t ht)))
    · intro r hr hnz
      have hr' := Finset.mem_Icc.mp hr
      have hrcop : r.Coprime q := by
        by_contra hc
        exact hnz (ite_eq_right hc)
      have hsq : Squarefree r := by
        by_contra hns
        exact hnz (by rw [ite_eq_left hrcop, coeff_not_squarefree L hr'.1 hns, Complex.zero_re])
      have hprod := Nat.prod_primeFactors_of_squarefree hsq
      have hsub : r.primeFactors ∈ Pq.powerset := by
        refine Finset.mem_powerset.mpr fun p hp => ?_
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpdvd : p ∣ r := Nat.dvd_of_mem_primeFactors hp
        have hpndvd : ¬ p ∣ q := fun hq' => hpr.not_dvd_one (hrcop ▸ Nat.dvd_gcd hpdvd hq')
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hr'.2)),
            hpr⟩, hpndvd⟩
      have hc := coeff_prime_prod L r.primeFactors (hprime _ hsub)
      rw [hprod] at hc
      refine ⟨r.primeFactors, hsub, ?_, hprod⟩
      intro hh
      apply hnz
      rw [ite_eq_left hrcop, hc, Complex.ofReal_re]
      rw [hprod] at hh
      have hWr : W r = 1 := ite_eq_left hr'.2
      rw [hWr, mul_one] at hh
      exact hh
    · intro t ht hnz
      have hle : ∏ p ∈ t, p ≤ Q := by
        by_contra hgt
        apply hnz
        simp [W, not_le.mp hgt]
      have hcop : (∏ p ∈ t, p).Coprime q :=
        Nat.coprime_prod_left_iff.mpr fun p hp =>
          (hprime t ht p hp).coprime_iff_not_dvd.mpr (hnotdvd t ht p hp)
      dsimp only [W]
      rw [ite_eq_left hcop, coeff_prime_prod L t (hprime t ht), Complex.ofReal_re,
        ite_eq_left hle, mul_one]
  let G := Pq.filter (fun p => p ∣ L)
  let B := Pq.filter (fun p => ¬ p ∣ L)
  have hGB : G ∪ B = Pq := by ext p; simp [G, B]; tauto
  have hB : ∀ p ∈ B, (p.Prime ∧ 2 < p) ∧ ¬ p ∣ L := by
    intro p hp
    have hp1 := Finset.mem_filter.mp hp
    have hpr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1.1).1).2
    have hne : p ≠ 2 := fun e => hp1.2 (e ▸ even_iff_two_dvd.mp hL)
    exact ⟨⟨hpr, lt_of_le_of_ne hpr.two_le (Ne.symm hne)⟩, hp1.2⟩
  have hG : ∀ p ∈ G, p.Prime ∧ p ∣ L := fun p hp =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2,
      (Finset.mem_filter.mp hp).2⟩
  have h := signed_powerset_floor L W hW_nonneg hW_mono B G hB hG 1 zero_lt_one
  rw [hGB] at h
  rw [hreindex]
  have hW1 : W 1 = 1 := ite_eq_left hQ
  simpa only [one_mul, hW1] using h

private def localSum (q a r t : ℕ) : ℂ :=
  ∑ s ∈ (Finset.range r).filter (fun s => Nat.Coprime (q * s + a) (q * r)),
    E ((s : ℝ) * (t : ℝ) / (r : ℝ))

private def uFactor (q a r t : ℕ) : ℂ :=
  ((q : ℂ) / ((q * r).totient : ℂ)) * localSum q a r t

private lemma coprime_mul_add_iff {q a r s : ℕ} (ha : a.Coprime q) :
    Nat.Coprime (q * s + a) (q * r) ↔ Nat.Coprime (q * s + a) r := by
  rw [Nat.coprime_mul_iff_right]
  have hq : Nat.Coprime (q * s + a) q := by
    rw [Nat.coprime_iff_gcd_eq_one, add_comm, mul_comm q s, Nat.gcd_add_mul_right_left]
    exact ha.gcd_eq_one
  exact ⟨fun h => h.2, fun h => ⟨hq, h⟩⟩

private lemma localSum_eq_zero_of_not_coprime {q a r t : ℕ}
    (hr : 1 ≤ r) (ha : a.Coprime q) (ht : t.Coprime r) (hnc : ¬ r.Coprime q) :
    localSum q a r t = 0 := by
  let g := Nat.gcd r q
  have hg_dvd_r : g ∣ r := Nat.gcd_dvd_left r q
  have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right r q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q hr
  have hg_ge2 : 2 ≤ g := by
    have : g ≠ 1 := hnc
    omega
  let r' := r / g
  let q' := q / g
  have hr_eq : g * r' = r := Nat.mul_div_cancel' hg_dvd_r
  have hq_eq : g * q' = q := Nat.mul_div_cancel' hg_dvd_q
  have hr'_pos : 0 < r' := Nat.pos_of_mul_pos_left (hr_eq.symm ▸ hr : 0 < g * r')
  let S := (Finset.range r).filter (fun s => Nat.Coprime (q * s + a) (q * r))
  let shift : ℕ → ℕ := fun s => HMod.hMod (s + r') r
  have hshift_mod : ∀ s : ℕ, q * shift s + a ≡ q * s + a [MOD r] := by
    intro s
    have h1 : shift s ≡ s + r' [MOD r] := Nat.mod_modEq _ _
    have h2 : q * shift s + a ≡ q * (s + r') + a [MOD r] :=
      (Nat.ModEq.mul_left q h1).add_right a
    have h3 : q * (s + r') + a = (q * s + a) + r * q' := by
      calc
        q * (s + r') + a = q * s + a + q * r' := by ring
        _ = q * s + a + (g * q') * r' := by rw [hq_eq]
        _ = q * s + a + (g * r') * q' := by ring
        _ = (q * s + a) + r * q' := by rw [hr_eq]
    rw [h3] at h2
    exact h2.trans (by simp [Nat.ModEq, Nat.add_mod])
  have hshift_mem : ∀ s ∈ S, shift s ∈ S := by
    intro s hs
    have hcop := (Finset.mem_filter.mp hs).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hr), ?_⟩
    rw [coprime_mul_add_iff ha] at hcop ⊢
    rw [Nat.coprime_iff_gcd_eq_one, (hshift_mod s).gcd_eq]
    exact hcop.gcd_eq_one
  have hshift_inj : Set.InjOn shift ↑S := by
    intro s1 hs1 s2 hs2 heq
    have h1 : s1 < r := Finset.mem_range.mp (Finset.mem_filter.mp hs1).1
    have h2 : s2 < r := Finset.mem_range.mp (Finset.mem_filter.mp hs2).1
    have hmod : s1 + r' ≡ s2 + r' [MOD r] := by
      rw [Nat.ModEq]
      exact heq
    have hmod' : s1 ≡ s2 [MOD r] := Nat.ModEq.add_right_cancel' r' hmod
    exact hmod'.eq_of_lt_of_lt h1 h2
  have hshift_bij : S.image shift = S := by
    apply Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hshift_mem)
    rw [Finset.card_image_of_injOn hshift_inj]
  have hrot : localSum q a r t = E ((t : ℝ) / (g : ℝ)) * localSum q a r t := by
    change ∑ s ∈ S, E ((s : ℝ) * (t : ℝ) / (r : ℝ)) =
      E ((t : ℝ) / (g : ℝ)) * ∑ s ∈ S, E ((s : ℝ) * (t : ℝ) / (r : ℝ))
    conv_lhs => rw [← hshift_bij]
    rw [Finset.sum_image hshift_inj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hmod : shift s * t ≡ (s + r') * t [MOD r] :=
      Nat.ModEq.mul_right t (Nat.mod_modEq _ _)
    have he := E_rat_eq_of_modEq hr hmod
    rw [← E_add]
    have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hr'0 : (r' : ℝ) ≠ 0 := by exact_mod_cast hr'_pos.ne'
    have hrR : (r : ℝ) = (g : ℝ) * (r' : ℝ) := by exact_mod_cast hr_eq.symm
    have hl : (shift s : ℝ) * (t : ℝ) / (r : ℝ) = ((shift s * t : ℕ) : ℝ) / (r : ℝ) := by
      push_cast; ring
    have hr'' : (t : ℝ) / (g : ℝ) + (s : ℝ) * (t : ℝ) / (r : ℝ) =
        (((s + r') * t : ℕ) : ℝ) / (r : ℝ) := by
      rw [hrR]; push_cast; field_simp [hg0, hr'0]; ring
    rw [hl, hr'']
    exact he
  have hphase_ne : E ((t : ℝ) / (g : ℝ)) ≠ 1 := by
    intro h1
    obtain ⟨k, hk⟩ := (E_eq_one_iff _).mp h1
    have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have htg : (t : ℝ) = (k : ℝ) * (g : ℝ) := by
      have := congrArg (· * (g : ℝ)) hk
      simpa [div_mul_cancel₀ _ hg0] using this
    have hk0 : 0 ≤ k := by
      have h1 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
      have h2 : (0 : ℝ) < g := by exact_mod_cast hg_pos
      exact_mod_cast (show (0 : ℝ) ≤ k by nlinarith)
    lift k to ℕ using hk0
    push_cast at htg
    have hdvd_t : g ∣ t := ⟨k, by
      have : (t : ℝ) = ((g * k : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this⟩
    have h1' : g ∣ 1 := ht ▸ Nat.dvd_gcd hdvd_t hg_dvd_r
    have := Nat.le_of_dvd zero_lt_one h1'
    omega
  have hzero : (1 - E ((t : ℝ) / (g : ℝ))) * localSum q a r t = 0 := by
    rw [sub_mul, one_mul, ← hrot, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hphase_ne.symm)

private lemma exists_mod_inv {q r : ℕ} (hr : 1 ≤ r) (hcop : r.Coprime q) :
    ∃ u : ℕ, u.Coprime r ∧ q * u ≡ 1 [MOD r] := by
  let _ : NeZero r := ⟨by omega⟩
  have hunit : IsUnit (q : ZMod r) := (ZMod.isUnit_iff_coprime q r).mpr hcop.symm
  obtain ⟨v, hv⟩ := hunit
  let u : ℕ := ((v⁻¹ : (ZMod r)ˣ) : ZMod r).val
  have hqmul : (q : ZMod r) * (u : ZMod r) = 1 := by
    rw [ZMod.natCast_zmod_val, ← hv]
    exact Units.mul_inv v
  have hmod : q * u ≡ 1 [MOD r] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact hqmul
  have hucop : u.Coprime r := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact v⁻¹.isUnit
  exact ⟨u, hucop, hmod⟩

private lemma localSum_eq_of_coprime {q a r t u : ℕ}
    (hr : 1 ≤ r) (ha : a.Coprime q) (ht : t.Coprime r)
    (hu_cop : u.Coprime r) (hu_inv : q * u ≡ 1 [MOD r]) :
    localSum q a r t = E (-((u : ℝ) * (a : ℝ) * (t : ℝ) / (r : ℝ))) * ram r 1 := by
  let S := (Finset.range r).filter (fun s => Nat.Coprime (q * s + a) (q * r))
  let U := (Finset.range r).filter (fun v => v.Coprime r)
  let phi : ℕ → ℕ := fun s => HMod.hMod (q * s + a) r
  have hmem : ∀ s ∈ S, phi s ∈ U := by
    intro s hs
    have hcop := (coprime_mul_add_iff ha).mp (Finset.mem_filter.mp hs).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hr), ?_⟩
    dsimp only [phi]
    rw [Nat.coprime_iff_gcd_eq_one, (Nat.mod_modEq (q * s + a) r).gcd_eq]
    exact hcop.gcd_eq_one
  have hqcop : q.Coprime r := by
    have h1 : Nat.gcd q r ∣ q * u := dvd_mul_of_dvd_left (Nat.gcd_dvd_left q r) u
    have h2 : Nat.gcd q r ∣ r := Nat.gcd_dvd_right q r
    have h3 := hu_inv.of_dvd h2
    have h4 : Nat.gcd q r ∣ 1 := by
      have : 0 ≡ 1 [MOD Nat.gcd q r] := by
        calc
          0 ≡ q * u [MOD Nat.gcd q r] := (Nat.modEq_zero_iff_dvd.mpr h1).symm
          _ ≡ 1 [MOD Nat.gcd q r] := h3
      exact Nat.modEq_zero_iff_dvd.mp this.symm
    exact Nat.dvd_one.mp h4
  have hinj : Set.InjOn phi ↑S := by
    intro s1 hs1 s2 hs2 heq
    have h1 : s1 < r := Finset.mem_range.mp (Finset.mem_filter.mp hs1).1
    have h2 : s2 < r := Finset.mem_range.mp (Finset.mem_filter.mp hs2).1
    have hmod : q * s1 + a ≡ q * s2 + a [MOD r] := by
      rw [Nat.ModEq]
      exact heq
    have hmod' : q * s1 ≡ q * s2 [MOD r] := Nat.ModEq.add_right_cancel' a hmod
    exact (Nat.ModEq.cancel_left_of_coprime hqcop.symm hmod').eq_of_lt_of_lt h1 h2
  have hsurj : ∀ v ∈ U, ∃ s ∈ S, phi s = v := by
    intro v hv
    have hvlt : v < r := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
    have hvcop : v.Coprime r := (Finset.mem_filter.mp hv).2
    let _ : NeZero r := ⟨by omega⟩
    let s : ℕ := ((u : ZMod r) * ((v : ZMod r) - (a : ZMod r))).val
    have hslt : s < r := ZMod.val_lt _
    have hqs : ((q * s + a : ℕ) : ZMod r) = (v : ZMod r) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      have hqu : (q : ZMod r) * (u : ZMod r) = 1 := by
        have := (ZMod.natCast_eq_natCast_iff (q * u) 1 r).mpr hu_inv
        simpa using this
      calc
        (q : ZMod r) * ((u : ZMod r) * ((v : ZMod r) - (a : ZMod r))) + (a : ZMod r)
            = ((q : ZMod r) * (u : ZMod r)) * ((v : ZMod r) - (a : ZMod r)) + (a : ZMod r) := by ring
        _ = (v : ZMod r) := by rw [hqu]; ring
    have hmod : q * s + a ≡ v [MOD r] := (ZMod.natCast_eq_natCast_iff _ _ r).mp hqs
    have hphi : phi s = v := by
      change HMod.hMod (q * s + a) r = v
      have := hmod
      rw [Nat.ModEq, Nat.mod_eq_of_lt hvlt] at this
      exact this
    have hsS : s ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hslt, ?_⟩
      rw [coprime_mul_add_iff ha, Nat.coprime_iff_gcd_eq_one, hmod.gcd_eq]
      exact hvcop.gcd_eq_one
    exact ⟨s, hsS, hphi⟩
  have himg : S.image phi = U := by
    ext v
    constructor
    · intro hv
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
      exact hmem s hs
    · intro hv
      obtain ⟨s, hs, rfl⟩ := hsurj v hv
      exact Finset.mem_image_of_mem phi hs
  rw [← ram_unit r (u * t) (hu_cop.mul_left ht)]
  unfold localSum ram
  change ∑ s ∈ S, E ((s : ℝ) * (t : ℝ) / (r : ℝ)) =
    E (-((u : ℝ) * (a : ℝ) * (t : ℝ) / (r : ℝ))) *
      ∑ v ∈ U, E (((u * t : ℕ) : ℝ) * (v : ℝ) / (r : ℝ))
  rw [← himg, Finset.sum_image hinj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hmod1 : s * t + u * a * t ≡ u * t * phi s [MOD r] := by
    have h1 : q * u * s ≡ 1 * s [MOD r] := Nat.ModEq.mul_right s hu_inv
    have h2 : u * phi s ≡ u * (q * s + a) [MOD r] := Nat.ModEq.mul_left u (Nat.mod_modEq _ _)
    have h3 : u * (q * s + a) = q * u * s + u * a := by ring
    have h4 : u * phi s ≡ s + u * a [MOD r] := by
      rw [h3] at h2
      simpa using h2.trans (h1.add_right (u * a))
    have h5 := Nat.ModEq.mul_right t h4
    have h6 : u * phi s * t = u * t * phi s := by ring
    have h7 : (s + u * a) * t = s * t + u * a * t := by ring
    rw [h6, h7] at h5
    exact h5.symm
  have he := E_rat_eq_of_modEq hr hmod1
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hstep : E ((s : ℝ) * (t : ℝ) / (r : ℝ)) * E ((u : ℝ) * (a : ℝ) * (t : ℝ) / (r : ℝ)) =
      E (((u * t : ℕ) : ℝ) * (phi s : ℝ) / (r : ℝ)) := by
    rw [← E_add]
    have hl : (s : ℝ) * (t : ℝ) / (r : ℝ) + (u : ℝ) * (a : ℝ) * (t : ℝ) / (r : ℝ) =
        ((s * t + u * a * t : ℕ) : ℝ) / (r : ℝ) := by push_cast; field_simp [hr0]
    have hr' : ((u * t : ℕ) : ℝ) * (phi s : ℝ) / (r : ℝ) =
        ((u * t * phi s : ℕ) : ℝ) / (r : ℝ) := by push_cast; ring
    rw [hl, hr']
    exact he
  calc
    E ((s : ℝ) * (t : ℝ) / (r : ℝ))
        = E (-((u : ℝ) * (a : ℝ) * (t : ℝ) / (r : ℝ))) *
            (E ((s : ℝ) * (t : ℝ) / (r : ℝ)) * E ((u : ℝ) * (a : ℝ) * (t : ℝ) / (r : ℝ))) := by
          rw [← mul_assoc, mul_comm (E (- _)), mul_assoc, ← E_add, neg_add_cancel, E_zero, mul_one]
    _ = E (-((u : ℝ) * (a : ℝ) * (t : ℝ) / (r : ℝ))) *
          E (((u * t : ℕ) : ℝ) * (phi s : ℝ) / (r : ℝ)) := by rw [hstep]

private lemma norm_localSum_le_one {q a r t : ℕ}
    (hr : 1 ≤ r) (ha : a.Coprime q) (ht : t.Coprime r) :
    ‖localSum q a r t‖ ≤ 1 := by
  by_cases hcop : r.Coprime q
  · obtain ⟨u, hucop, huinv⟩ := exists_mod_inv hr hcop
    rw [localSum_eq_of_coprime hr ha ht hucop huinv, norm_mul, norm_E, one_mul]
    exact norm_ram_one_le r
  · rw [localSum_eq_zero_of_not_coprime hr ha ht hcop, norm_zero]
    exact zero_le_one

private lemma norm_uFactor_le {q a r t : ℕ}
    (hq : 1 ≤ q) (hr : 1 ≤ r) (ha : a.Coprime q) (ht : t.Coprime r) :
    ‖uFactor q a r t‖ ≤ (q : ℝ) / (q.totient : ℝ) := by
  by_cases hcop : r.Coprime q
  · unfold uFactor
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast,
      Nat.totient_mul hcop.symm, Nat.cast_mul]
    have hrtot : (1 : ℝ) ≤ (r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr
    have hqtot : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
    have hloc := norm_localSum_le_one hr ha ht
    calc
      (q : ℝ) / ((q.totient : ℝ) * (r.totient : ℝ)) * ‖localSum q a r t‖
          ≤ (q : ℝ) / ((q.totient : ℝ) * (r.totient : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hloc (by positivity)
      _ ≤ (q : ℝ) / ((q.totient : ℝ) * 1) := by
            rw [mul_one]
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
              (mul_le_mul_of_nonneg_left hrtot hqtot.le)
      _ = (q : ℝ) / (q.totient : ℝ) := by rw [mul_one]
  · unfold uFactor
    rw [localSum_eq_zero_of_not_coprime hr ha ht hcop, mul_zero, norm_zero]
    positivity

private lemma sum_uFactor_eq {q a b r m : ℕ}
    (hr : 1 ≤ r) (ha : a.Coprime q) (hb : b.Coprime q) :
    (∑ t ∈ (Finset.range r).filter (fun t => t.Coprime r),
        uFactor q a r t * uFactor q b r t * E (-(m : ℝ) * (t : ℝ) / (r : ℝ))) =
      if r.Coprime q then ((q : ℂ) / (q.totient : ℂ)) ^ 2 * coeff r (q * m + a + b) else 0 := by
  by_cases hcop : r.Coprime q
  · rw [ite_eq_left hcop]
    obtain ⟨u, hucop, huinv⟩ := exists_mod_inv hr hcop
    let U := (Finset.range r).filter (fun t => t.Coprime r)
    have hterm : ∀ t ∈ U,
        uFactor q a r t * uFactor q b r t * E (-(m : ℝ) * (t : ℝ) / (r : ℝ)) =
          ((q : ℂ) / (q.totient : ℂ)) ^ 2 * (ram r 1 / (r.totient : ℂ)) ^ 2 *
            E (-(((q * m + a + b : ℕ) : ℝ) * ((HMod.hMod (u * t) r : ℕ) : ℝ) / (r : ℝ))) := by
      intro t ht
      have htcop : t.Coprime r := (Finset.mem_filter.mp ht).2
      unfold uFactor
      rw [localSum_eq_of_coprime hr ha htcop hucop huinv,
        localSum_eq_of_coprime hr hb htcop hucop huinv,
        Nat.totient_mul hcop.symm, Nat.cast_mul]
      have hphase :
          E (-((u : ℝ) * (a : ℝ) * (t : ℝ) / (r : ℝ))) *
              E (-((u : ℝ) * (b : ℝ) * (t : ℝ) / (r : ℝ))) *
              E (-(m : ℝ) * (t : ℝ) / (r : ℝ)) =
            E (-(((q * m + a + b : ℕ) : ℝ) * ((HMod.hMod (u * t) r : ℕ) : ℝ) / (r : ℝ))) := by
        rw [← E_add, ← E_add]
        have hneg_l :
            -((u : ℝ) * (a : ℝ) * (t : ℝ) / (r : ℝ)) +
              -((u : ℝ) * (b : ℝ) * (t : ℝ) / (r : ℝ)) + -(m : ℝ) * (t : ℝ) / (r : ℝ) =
            -(((u * a * t + u * b * t + m * t : ℕ) : ℝ) / (r : ℝ)) := by
          have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
          push_cast; field_simp [hr0]; ring
        rw [hneg_l, E_neg, E_neg]
        congr 1
        have hmod : u * a * t + u * b * t + m * t ≡ (q * m + a + b) * HMod.hMod (u * t) r [MOD r] := by
          have h1 : m * t ≡ q * u * m * t [MOD r] := by
            have := Nat.ModEq.mul_right (m * t) huinv.symm
            simpa [mul_assoc] using this
          have h2 : u * a * t + u * b * t + m * t ≡ (q * m + a + b) * (u * t) [MOD r] := by
            have h3 := (Nat.ModEq.refl (u * a * t + u * b * t)).add h1
            have h4 : u * a * t + u * b * t + q * u * m * t = (q * m + a + b) * (u * t) := by ring
            rwa [h4] at h3
          exact h2.trans (Nat.ModEq.mul_left _ (Nat.mod_modEq (u * t) r).symm)
        have he := E_rat_eq_of_modEq hr hmod
        have hr' : ((q * m + a + b : ℕ) : ℝ) * ((HMod.hMod (u * t) r : ℕ) : ℝ) / (r : ℝ) =
            (((q * m + a + b) * HMod.hMod (u * t) r : ℕ) : ℝ) / (r : ℝ) := by
          push_cast; ring
        rw [hr']
        exact he
      calc
        ((q : ℂ) / ((q.totient : ℂ) * (r.totient : ℂ)) *
            (E (-((u : ℝ) * (a : ℝ) * (t : ℝ) / (r : ℝ))) * ram r 1)) *
          ((q : ℂ) / ((q.totient : ℂ) * (r.totient : ℂ)) *
            (E (-((u : ℝ) * (b : ℝ) * (t : ℝ) / (r : ℝ))) * ram r 1)) *
          E (-(m : ℝ) * (t : ℝ) / (r : ℝ))
            = ((q : ℂ) / (q.totient : ℂ)) ^ 2 * (ram r 1 / (r.totient : ℂ)) ^ 2 *
                (E (-((u : ℝ) * (a : ℝ) * (t : ℝ) / (r : ℝ))) *
                  E (-((u : ℝ) * (b : ℝ) * (t : ℝ) / (r : ℝ))) *
                  E (-(m : ℝ) * (t : ℝ) / (r : ℝ))) := by ring
        _ = _ := by rw [hphase]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    let psi : ℕ → ℕ := fun t => HMod.hMod (u * t) r
    have hpsi_mem : ∀ t ∈ U, psi t ∈ U := by
      intro t ht
      have htcop := (Finset.mem_filter.mp ht).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hr), ?_⟩
      dsimp only [psi]
      rw [Nat.coprime_iff_gcd_eq_one, (Nat.mod_modEq (u * t) r).gcd_eq]
      exact (hucop.mul_left htcop).gcd_eq_one
    have hpsi_inj : Set.InjOn psi ↑U := by
      intro t1 ht1 t2 ht2 heq
      have h1 : t1 < r := Finset.mem_range.mp (Finset.mem_filter.mp ht1).1
      have h2 : t2 < r := Finset.mem_range.mp (Finset.mem_filter.mp ht2).1
      have hmod : u * t1 ≡ u * t2 [MOD r] := by
        rw [Nat.ModEq]
        exact heq
      exact (Nat.ModEq.cancel_left_of_coprime hucop.symm hmod).eq_of_lt_of_lt h1 h2
    have hpsi_bij : U.image psi = U := by
      apply Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hpsi_mem)
      rw [Finset.card_image_of_injOn hpsi_inj]
    have hsum_eq :
        (∑ t ∈ U, E (-(((q * m + a + b : ℕ) : ℝ) * ((psi t : ℕ) : ℝ) / (r : ℝ)))) =
          conj (ram r (q * m + a + b)) := by
      have h1 : (∑ t ∈ U, E (-(((q * m + a + b : ℕ) : ℝ) * ((psi t : ℕ) : ℝ) / (r : ℝ)))) =
          ∑ t' ∈ U.image psi, E (-(((q * m + a + b : ℕ) : ℝ) * ((t' : ℕ) : ℝ) / (r : ℝ))) :=
        (Finset.sum_image (f := fun t' : ℕ =>
          E (-(((q * m + a + b : ℕ) : ℝ) * ((t' : ℕ) : ℝ) / (r : ℝ)))) hpsi_inj).symm
      rw [h1, hpsi_bij]
      unfold ram
      rw [map_sum]
      exact Finset.sum_congr rfl fun t' _ => E_neg _
    rw [hsum_eq, coeff]
    ring
  · rw [ite_eq_right hcop]
    refine Finset.sum_eq_zero fun t ht => ?_
    have htcop := (Finset.mem_filter.mp ht).2
    unfold uFactor
    rw [localSum_eq_zero_of_not_coprime hr ha htcop hcop]
    simp

/-! ### Section 3: Kernel K(M, beta) and its integral floor -/

private def kerSum (M : ℕ) (β : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (M + 1), E ((k : ℝ) * β)

private lemma continuous_kerSum (M : ℕ) : Continuous (kerSum M) := by
  unfold kerSum E
  fun_prop

private lemma norm_kerSum_le (M : ℕ) (β : ℝ) : ‖kerSum M β‖ ≤ (M : ℝ) + 1 := by
  unfold kerSum
  calc
    ‖∑ k ∈ Finset.range (M + 1), E ((k : ℝ) * β)‖
        ≤ ∑ k ∈ Finset.range (M + 1), ‖E ((k : ℝ) * β)‖ := norm_sum_le _ _
    _ = ∑ _k ∈ Finset.range (M + 1), (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_E _
    _ = (M : ℝ) + 1 := by simp

private lemma norm_kerSum_neg (M : ℕ) (β : ℝ) : ‖kerSum M (-β)‖ = ‖kerSum M β‖ := by
  have h : kerSum M (-β) = conj (kerSum M β) := by
    unfold kerSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← E_neg]
    congr 1
    ring
  rw [h, Complex.norm_conj]

private lemma norm_kerSum_tail_le (M : ℕ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) :
    ‖kerSum M β‖ ≤ 1 / (2 * β) := by
  have hgeom : (1 - E β) * kerSum M β = 1 - E (((M + 1 : ℕ) : ℝ) * β) := by
    unfold kerSum
    have hpow : ∀ k : ℕ, E ((k : ℝ) * β) = (E β) ^ k := by
      intro k
      induction k with
      | zero => simp [E_zero]
      | succ k ih =>
        rw [pow_succ, ← ih, ← E_add]
        congr 1
        push_cast
        ring
    simp_rw [hpow]
    have h1 := mul_geom_sum (E β) (M + 1)
    have h2 : (1 - E β) * ∑ i ∈ Finset.range (M + 1), (E β) ^ i = 1 - (E β) ^ (M + 1) := by
      calc
        (1 - E β) * ∑ i ∈ Finset.range (M + 1), (E β) ^ i
            = -((E β - 1) * ∑ i ∈ Finset.range (M + 1), (E β) ^ i) := by ring
        _ = -((E β) ^ (M + 1) - 1) := by rw [h1]
        _ = 1 - (E β) ^ (M + 1) := by ring
    rw [h2, ← hpow (M + 1)]
  have hnum : ‖1 - E (((M + 1 : ℕ) : ℝ) * β)‖ ≤ 2 := by
    calc
      ‖1 - E (((M + 1 : ℕ) : ℝ) * β)‖ ≤ ‖(1 : ℂ)‖ + ‖E (((M + 1 : ℕ) : ℝ) * β)‖ :=
        norm_sub_le _ _
      _ = 2 := by rw [norm_one, norm_E]; norm_num
  have hsin : 2 * β ≤ Real.sin (Real.pi * β) := by
    have h := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * β)
      (by nlinarith [Real.pi_pos] : Real.pi * β ≤ Real.pi / 2)
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have heq : 2 / Real.pi * (Real.pi * β) = 2 * β := by field_simp [hpi.ne']
    linarith
  have hden_sq : (4 * β) ^ 2 ≤ ‖1 - E β‖ ^ 2 := by
    have hE : E β = (Real.cos (2 * Real.pi * β) : ℂ) + (Real.sin (2 * Real.pi * β) : ℂ) * Complex.I := by
      unfold E
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hnormSq : ‖1 - E β‖ ^ 2 =
        (1 - Real.cos (2 * Real.pi * β)) ^ 2 + (-Real.sin (2 * Real.pi * β)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hE]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hcos2 : Real.cos (2 * Real.pi * β) = 1 - 2 * (Real.sin (Real.pi * β)) ^ 2 := by
      have h := Real.cos_two_mul (Real.pi * β)
      rw [show 2 * (Real.pi * β) = 2 * Real.pi * β by ring] at h
      have hcs := Real.cos_sq_add_sin_sq (Real.pi * β)
      linarith
    have hcs2 := Real.cos_sq_add_sin_sq (2 * Real.pi * β)
    have htrig : (1 - Real.cos (2 * Real.pi * β)) ^ 2 + (-Real.sin (2 * Real.pi * β)) ^ 2 =
        4 * (Real.sin (Real.pi * β)) ^ 2 := by
      nlinarith
    rw [hnormSq, htrig]
    nlinarith
  have hden : 4 * β ≤ ‖1 - E β‖ := by nlinarith [norm_nonneg (1 - E β)]
  have hmul : 4 * β * ‖kerSum M β‖ ≤ 2 := by
    calc
      4 * β * ‖kerSum M β‖ ≤ ‖1 - E β‖ * ‖kerSum M β‖ := mul_le_mul_of_nonneg_right hden (norm_nonneg _)
      _ = ‖(1 - E β) * kerSum M β‖ := (norm_mul _ _).symm
      _ = ‖1 - E (((M + 1 : ℕ) : ℝ) * β)‖ := by rw [hgeom]
      _ ≤ 2 := hnum
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma integral_E_int (z : ℤ) :
    (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), E ((z : ℝ) * β)) = if z = 0 then 1 else 0 := by
  by_cases hz : z = 0
  · subst hz
    simp [E_zero]
    norm_num
  · rw [ite_eq_right hz]
    let c : ℂ := ((2 * Real.pi * (z : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      refine mul_ne_zero ?_ Complex.I_ne_zero
      have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
      have hzR : (z : ℝ) ≠ 0 := by exact_mod_cast hz
      exact_mod_cast mul_ne_zero hpi hzR
    have hderiv : ∀ β ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) (E ((z : ℝ) * β)) β := by
      intro β _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c β := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := β)).const_mul c
      have h2 := (h1.cexp).div_const c
      rw [mul_div_cancel_right₀ _ hc] at h2
      convert h2 using 1
      unfold E
      congr 1
      dsimp only [c]
      push_cast
      ring
    have hint : IntervalIntegrable (fun β : ℝ => E ((z : ℝ) * β)) volume (-1 / 2) (1 / 2) :=
      (continuous_E.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hdiff : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) = Complex.exp (c * ((-1 / 2 : ℝ) : ℂ)) := by
      have hsub : c * ((1 / 2 : ℝ) : ℂ) =
          c * ((-1 / 2 : ℝ) : ℂ) + (z : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [c]
        push_cast
        ring
      rw [hsub, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hdiff, sub_self]

private lemma full_kerInt_eq (M m : ℕ) (hm : m ≤ M) :
    (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), kerSum M β ^ 2 * E (-(m : ℝ) * β)) = ((m + 1 : ℕ) : ℂ) := by
  have hexp : ∀ β : ℝ, kerSum M β ^ 2 * E (-(m : ℝ) * β) =
      ∑ k1 ∈ Finset.range (M + 1), ∑ k2 ∈ Finset.range (M + 1),
        E ((((k1 : ℤ) + (k2 : ℤ) - (m : ℤ) : ℤ) : ℝ) * β) := by
    intro β
    unfold kerSum
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k2 _ => ?_
    rw [← E_add, ← E_add]
    congr 1
    push_cast
    ring
  simp_rw [hexp]
  have hint : ∀ k1 k2 : ℕ,
      IntervalIntegrable (fun β : ℝ => E ((((k1 : ℤ) + (k2 : ℤ) - (m : ℤ) : ℤ) : ℝ) * β))
        volume (-1 / 2) (1 / 2) := fun k1 k2 =>
    (continuous_E.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_finsetSum (fun k2 _ => hint _ k2), integral_E_int]
    have hinner : ∀ k1 ∈ Finset.range (M + 1),
        (∑ k2 ∈ Finset.range (M + 1),
          (if (k1 : ℤ) + (k2 : ℤ) - (m : ℤ) = 0 then (1 : ℂ) else 0)) =
        if k1 ≤ m then (1 : ℂ) else 0 := by
      intro k1 _
      by_cases hk : k1 ≤ m
      · rw [ite_eq_left hk]
        rw [Finset.sum_eq_single (m - k1)]
        · have : (k1 : ℤ) + ((m - k1 : ℕ) : ℤ) - (m : ℤ) = 0 := by omega
          simp [this]
        · intro k2 _ hne
          have : (k1 : ℤ) + (k2 : ℤ) - (m : ℤ) ≠ 0 := by omega
          simp [this]
        · intro hnot
          exfalso
          exact hnot (Finset.mem_range.mpr (by omega))
      · rw [ite_eq_right hk]
        refine Finset.sum_eq_zero fun k2 _ => ?_
        have : (k1 : ℤ) + (k2 : ℤ) - (m : ℤ) ≠ 0 := by omega
        simp [this]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hfilt : (Finset.range (M + 1)).filter (fun k1 => k1 ≤ m) = Finset.range (m + 1) := by
      ext k1
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · intro k1 _
    exact ⟨integrable_finsetSum _ (fun k2 _ => (hint k1 k2).1),
      integrable_finsetSum _ (fun k2 _ => (hint k1 k2).2)⟩

private lemma kerInt_re_lower (M m : ℕ) (hm : m ≤ M) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (m : ℝ) - 1 / (2 * δ) ≤ (∫ β in (-δ)..δ, kerSum M β ^ 2 * E (-(m : ℝ) * β)).re := by
  let g : ℝ → ℂ := fun β => kerSum M β ^ 2 * E (-(m : ℝ) * β)
  have hg_cont : Continuous g :=
    ((continuous_kerSum M).pow 2).mul (continuous_E.comp (continuous_const.mul continuous_id))
  have hnorm_g : ∀ β : ℝ, ‖g β‖ = ‖kerSum M β‖ ^ 2 := fun β => by
    dsimp only [g]
    rw [norm_mul, norm_pow, norm_E, mul_one]
  have hright_K : (∫ β in δ..(1 / 2 : ℝ), ‖kerSum M β‖ ^ 2) ≤ 1 / (4 * δ) := by
    have hpw : ∀ β ∈ Set.Icc δ (1 / 2 : ℝ), ‖kerSum M β‖ ^ 2 ≤ 1 / (4 * β ^ 2) := by
      intro β hβ
      have hK := norm_kerSum_tail_le M (lt_of_lt_of_le hδ0 hβ.1) hβ.2
      calc
        ‖kerSum M β‖ ^ 2 ≤ (1 / (2 * β)) ^ 2 := by nlinarith [norm_nonneg (kerSum M β)]
        _ = 1 / (4 * β ^ 2) := by ring
    have hinv_int : IntervalIntegrable (fun β : ℝ => 1 / (4 * β ^ 2)) volume δ (1 / 2) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hδ1]
      refine continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2)) ?_
      intro β hβ
      exact mul_ne_zero four_ne_zero (pow_ne_zero 2 (lt_of_lt_of_le hδ0 hβ.1).ne')
    have hmono := intervalIntegral.integral_mono_on hδ1
      (show IntervalIntegrable (fun β : ℝ => ‖kerSum M β‖ ^ 2) volume δ (1 / 2) from
        ((continuous_kerSum M).norm.pow 2).intervalIntegrable _ _)
      hinv_int hpw
    have hcalc : (∫ β in δ..(1 / 2 : ℝ), 1 / (4 * β ^ 2)) = 1 / (4 * δ) - 1 / 2 := by
      have hderiv : ∀ β ∈ Set.uIcc δ (1 / 2 : ℝ),
          HasDerivAt (fun x : ℝ => -(4 * x)⁻¹) (1 / (4 * β ^ 2)) β := by
        intro β hβ
        rw [Set.uIcc_of_le hδ1] at hβ
        have hβ0 : β ≠ 0 := (lt_of_lt_of_le hδ0 hβ.1).ne'
        have hm' : HasDerivAt (fun x : ℝ => 4 * x) 4 β := by
          simpa using (hasDerivAt_id β).const_mul (4 : ℝ)
        have h := (hm'.inv (mul_ne_zero four_ne_zero hβ0)).neg
        convert h using 1
        field_simp [hβ0]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hinv_int]
      field_simp [hδ0.ne']
      ring
    linarith
  have htail_right : ‖∫ β in δ..(1 / 2 : ℝ), g β‖ ≤ 1 / (4 * δ) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm hδ1 (f := g) (μ := volume)
    simp_rw [hnorm_g] at h1
    linarith
  have htail_left : ‖∫ β in (-1 / 2 : ℝ)..(-δ), g β‖ ≤ 1 / (4 * δ) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (by linarith : (-1 / 2 : ℝ) ≤ -δ)
      (f := g) (μ := volume)
    simp_rw [hnorm_g] at h1
    have hsymm : (∫ β in (-1 / 2 : ℝ)..(-δ), ‖kerSum M β‖ ^ 2) = ∫ β in δ..(1 / 2 : ℝ), ‖kerSum M β‖ ^ 2 := by
      calc
        (∫ β in (-1 / 2 : ℝ)..(-δ), ‖kerSum M β‖ ^ 2)
            = ∫ β in (-1 / 2 : ℝ)..(-δ), ‖kerSum M (-β)‖ ^ 2 := by simp_rw [norm_kerSum_neg]
        _ = ∫ β in (-(-δ))..(-(-1 / 2 : ℝ)), ‖kerSum M β‖ ^ 2 :=
              intervalIntegral.integral_comp_neg (fun β => ‖kerSum M β‖ ^ 2)
        _ = ∫ β in δ..(1 / 2 : ℝ), ‖kerSum M β‖ ^ 2 := by norm_num
    rw [hsymm] at h1
    linarith
  have hsplit1 : (∫ β in (-1 / 2 : ℝ)..(-δ), g β) + (∫ β in (-δ)..(1 / 2 : ℝ), g β) =
      ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g β :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
  have hsplit2 : (∫ β in (-δ)..δ, g β) + (∫ β in δ..(1 / 2 : ℝ), g β) =
      ∫ β in (-δ)..(1 / 2 : ℝ), g β :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
  have hfull : (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g β) = ((m + 1 : ℕ) : ℂ) :=
    full_kerInt_eq M m hm
  have hdiff : ((m + 1 : ℕ) : ℂ) - (∫ β in (-δ)..δ, g β) =
      (∫ β in (-1 / 2 : ℝ)..(-δ), g β) + (∫ β in δ..(1 / 2 : ℝ), g β) := by
    linear_combination -hfull - hsplit1 - hsplit2
  have hnorm_diff : ‖((m + 1 : ℕ) : ℂ) - (∫ β in (-δ)..δ, g β)‖ ≤ 1 / (2 * δ) := by
    rw [hdiff]
    calc
      ‖(∫ β in (-1 / 2 : ℝ)..(-δ), g β) + (∫ β in δ..(1 / 2 : ℝ), g β)‖
          ≤ ‖∫ β in (-1 / 2 : ℝ)..(-δ), g β‖ + ‖∫ β in δ..(1 / 2 : ℝ), g β‖ :=
            norm_add_le _ _
      _ ≤ 1 / (4 * δ) + 1 / (4 * δ) := add_le_add htail_left htail_right
      _ = 1 / (2 * δ) := by ring
  have hre := Complex.re_le_norm (((m + 1 : ℕ) : ℂ) - (∫ β in (-δ)..δ, g β))
  rw [Complex.sub_re, Complex.natCast_re] at hre
  have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  linarith

/-! ### Section 4: Major-arc splitting and model comparison -/

private def primeW (n : ℕ) : ℝ :=
  if Nat.Prime n then Real.log (n : ℝ) else 0

private def apSum (q a M : ℕ) (α : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (M + 1), (primeW (q * k + a) : ℂ) * E ((k : ℝ) * α)

private def apIntegrand (q a b M m : ℕ) (α : ℝ) : ℂ :=
  apSum q a M α * apSum q b M α * E (-(m : ℝ) * α)

private def arcs (Q M : ℕ) : Set ℝ :=
  {α : ℝ | ∃ r t : ℕ, 1 ≤ r ∧ r ≤ Q ∧ t ≤ r ∧ t.Coprime r ∧
    |α - (t : ℝ) / (r : ℝ)| ≤ (Q : ℝ) / (M : ℝ)}

private def numerators (r : ℕ) : Finset ℕ :=
  (Finset.range (r + 1)).filter (fun t => t.Coprime r)

private def center (r t : ℕ) : ℝ := (t : ℝ) / (r : ℝ)
private def delta (Q M : ℕ) : ℝ := (Q : ℝ) / (M : ℝ)
private def window (Q M r t : ℕ) : Set ℝ := Set.Icc (center r t - delta Q M) (center r t + delta Q M)
private def leftEnd (Q M r t : ℕ) : ℝ := max (center r t - delta Q M) 0 - center r t
private def rightEnd (Q M r t : ℕ) : ℝ := min (center r t + delta Q M) 1 - center r t

private lemma continuous_apSum (q a M : ℕ) : Continuous (apSum q a M) := by
  unfold apSum E
  fun_prop

private lemma continuous_apIntegrand (q a b M m : ℕ) : Continuous (apIntegrand q a b M m) := by
  unfold apIntegrand
  exact ((continuous_apSum q a M).mul (continuous_apSum q b M)).mul
    (continuous_E.comp (continuous_const.mul continuous_id))

private lemma delta_nonneg (Q M : ℕ) : 0 ≤ delta Q M := by
  unfold delta; positivity

private lemma mem_window_iff (Q M r t : ℕ) (α : ℝ) :
    α ∈ window Q M r t ↔ |α - center r t| ≤ delta Q M := by
  change _ ∧ _ ↔ _
  rw [abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma cross_eq_of_overlap {Q M r1 r2 t1 t2 : ℕ} {α : ℝ}
    (hsep : 2 * Q ^ 3 < M)
    (hr1 : r1 ∈ Finset.Icc 1 Q) (hr2 : r2 ∈ Finset.Icc 1 Q)
    (h1 : α ∈ window Q M r1 t1) (h2 : α ∈ window Q M r2 t2) :
    t1 * r2 = t2 * r1 := by
  obtain ⟨hr1_1, hr1_Q⟩ := Finset.mem_Icc.mp hr1
  obtain ⟨hr2_1, hr2_Q⟩ := Finset.mem_Icc.mp hr2
  have hr1R : (0 : ℝ) < r1 := by exact_mod_cast hr1_1
  have hr2R : (0 : ℝ) < r2 := by exact_mod_cast hr2_1
  have hMR : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hsmall : 2 * Q * r1 * r2 < M := by
    have hmul : r1 * r2 ≤ Q * Q := Nat.mul_le_mul hr1_Q hr2_Q
    have hmul2 : 2 * Q * (r1 * r2) ≤ 2 * Q * (Q * Q) := Nat.mul_le_mul_left (2 * Q) hmul
    have hpow : 2 * Q * (Q * Q) = 2 * Q ^ 3 := by ring
    have hassoc : 2 * Q * r1 * r2 = 2 * Q * (r1 * r2) := by ring
    omega
  have hradii : delta Q M + delta Q M < 1 / ((r1 : ℝ) * (r2 : ℝ)) := by
    unfold delta
    rw [show (Q : ℝ) / (M : ℝ) + (Q : ℝ) / (M : ℝ) = (2 * (Q : ℝ)) / (M : ℝ) by ring]
    rw [div_lt_div_iff₀ hMR (mul_pos hr1R hr2R)]
    have hsmallR : 2 * (Q : ℝ) * (r1 : ℝ) * (r2 : ℝ) < (M : ℝ) := by exact_mod_cast hsmall
    linarith
  by_contra hne
  have hsep_gap : 1 / ((r1 : ℝ) * (r2 : ℝ)) ≤ |(t1 : ℝ) / r1 - (t2 : ℝ) / r2| := by
    rw [show (t1 : ℝ) / r1 - (t2 : ℝ) / r2 = ((t1 : ℝ) * r2 - (t2 : ℝ) * r1) / ((r1 : ℝ) * r2) by
      field_simp [hr1R.ne', hr2R.ne']]
    rw [abs_div, abs_of_pos (mul_pos hr1R hr2R)]
    rw [div_le_div_iff_of_pos_right (mul_pos hr1R hr2R)]
    rcases lt_or_gt_of_ne hne with hab | hba
    · have hgap : (t1 : ℝ) * r2 + 1 ≤ (t2 : ℝ) * r1 := by exact_mod_cast Nat.succ_le_of_lt hab
      linarith [neg_le_abs ((t1 : ℝ) * r2 - (t2 : ℝ) * r1)]
    · have hgap : (t2 : ℝ) * r1 + 1 ≤ (t1 : ℝ) * r2 := by exact_mod_cast Nat.succ_le_of_lt hba
      linarith [le_abs_self ((t1 : ℝ) * r2 - (t2 : ℝ) * r1)]
  have htri := abs_sub_le ((t1 : ℝ) / r1) α ((t2 : ℝ) / r2)
  rw [abs_sub_comm ((t1 : ℝ) / r1) α] at htri
  have hw1 := (mem_window_iff Q M r1 t1 α).mp h1
  have hw2 := (mem_window_iff Q M r2 t2 α).mp h2
  unfold center at hw1 hw2
  linarith

private lemma center_unique {Q M r1 r2 t1 t2 : ℕ} {α : ℝ}
    (hsep : 2 * Q ^ 3 < M)
    (hr1 : r1 ∈ Finset.Icc 1 Q) (hr2 : r2 ∈ Finset.Icc 1 Q)
    (ht1 : t1 ∈ numerators r1) (ht2 : t2 ∈ numerators r2)
    (h1 : α ∈ window Q M r1 t1) (h2 : α ∈ window Q M r2 t2) :
    r1 = r2 ∧ t1 = t2 := by
  have he := cross_eq_of_overlap hsep hr1 hr2 h1 h2
  have hc1 := (Finset.mem_filter.mp ht1).2
  have hc2 := (Finset.mem_filter.mp ht2).2
  have h12 : r1 ∣ r2 := hc1.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left r1 t2)
  have h21 : r2 ∣ r1 := hc2.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left r2 t1)
  obtain rfl := Nat.dvd_antisymm h12 h21
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (Finset.mem_Icc.mp hr1).1 he⟩

private lemma arc_indicator_sum {Q M : ℕ} (hsep : 2 * Q ^ 3 < M) (F : ℝ → ℂ) (α : ℝ) :
    (arcs Q M).indicator F α =
      ∑ r ∈ Finset.Icc 1 Q, ∑ t ∈ numerators r, (window Q M r t).indicator F α := by
  classical
  by_cases hα : α ∈ arcs Q M
  · rw [Set.indicator_of_mem hα]
    obtain ⟨r, t, hr1, hrQ, ht_le, ht_cop, habs⟩ := hα
    have hr := Finset.mem_Icc.mpr ⟨hr1, hrQ⟩
    have ht : t ∈ numerators r :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht_cop⟩
    have hw := (mem_window_iff Q M r t α).mpr habs
    symm
    calc
      ∑ r' ∈ Finset.Icc 1 Q, ∑ t' ∈ numerators r', (window Q M r' t').indicator F α
          = ∑ t' ∈ numerators r, (window Q M r t').indicator F α := by
            refine Finset.sum_eq_single_of_mem r hr fun r' hr' hne => ?_
            exact Finset.sum_eq_zero fun t' ht' =>
              Set.indicator_of_notMem (fun hw' => hne (center_unique hsep hr' hr ht' ht hw' hw).1) _
      _ = (window Q M r t).indicator F α := by
            refine Finset.sum_eq_single_of_mem t ht fun t' ht' hne => ?_
            exact Set.indicator_of_notMem
              (fun hw' => hne (center_unique hsep hr hr ht' ht hw' hw).2) _
      _ = F α := Set.indicator_of_mem hw _
  · rw [Set.indicator_of_notMem hα]
    symm
    refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun t ht => ?_
    exact Set.indicator_of_notMem (fun hw => hα ⟨r, t, (Finset.mem_Icc.mp hr).1,
      (Finset.mem_Icc.mp hr).2, Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ht).1),
      (Finset.mem_filter.mp ht).2, (mem_window_iff Q M r t α).mp hw⟩) _

private lemma clipped_order {Q M r t : ℕ} (hr : 0 < r) (ht : t ≤ r) :
    -delta Q M ≤ leftEnd Q M r t ∧ leftEnd Q M r t ≤ rightEnd Q M r t ∧ rightEnd Q M r t ≤ delta Q M := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hc0 : 0 ≤ center r t := by unfold center; positivity
  have hc1 : center r t ≤ 1 := (div_le_one hrR).mpr (by exact_mod_cast ht)
  have hd := delta_nonneg Q M
  unfold leftEnd rightEnd
  refine ⟨by linarith [le_max_left (center r t - delta Q M) 0], ?_,
    by linarith [min_le_left (center r t + delta Q M) 1]⟩
  apply sub_le_sub_right
  exact max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) zero_le_one)

private lemma indicator_clipped {Q M r t : ℕ} (hr : 0 < r) (ht : t ≤ r) (F : ℝ → ℂ) :
    (∫ α in (0 : ℝ)..1, (window Q M r t).indicator F α) =
      ∫ β in leftEnd Q M r t..rightEnd Q M r t, F (center r t + β) := by
  rw [intervalIntegral.integral_comp_add_left]
  have h := (clipped_order (Q := Q) (M := M) hr ht).2.1
  unfold leftEnd rightEnd at h ⊢
  simp only [add_sub_cancel]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    window, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    Set.Icc_inter_Icc,
    intervalIntegral.integral_of_le
      (by linarith : max (center r t - delta Q M) 0 ≤ min (center r t + delta Q M) 1),
    ← integral_Icc_eq_integral_Ioc]

private def actualPiece (q a b M m Q r t : ℕ) : ℂ :=
  ∫ β in leftEnd Q M r t..rightEnd Q M r t, apIntegrand q a b M m (center r t + β)

private lemma major_split {q a b M m Q : ℕ} (hsep : 2 * Q ^ 3 < M) :
    (∫ α in (0 : ℝ)..1, (arcs Q M).indicator (apIntegrand q a b M m) α) =
      ∑ r ∈ Finset.Icc 1 Q, ∑ t ∈ numerators r, actualPiece q a b M m Q r t := by
  have hcont := continuous_apIntegrand q a b M m
  have hInt : ∀ r t : ℕ,
      IntervalIntegrable ((window Q M r t).indicator (apIntegrand q a b M m)) volume 0 1 :=
    fun r t => ⟨(hcont.intervalIntegrable 0 1).1.indicator measurableSet_Icc,
      (hcont.intervalIntegrable 0 1).2.indicator measurableSet_Icc⟩
  simp_rw [arc_indicator_sum hsep]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [intervalIntegral.integral_finsetSum (fun t _ => hInt r t)]
    exact Finset.sum_congr rfl fun t ht => indicator_clipped (Finset.mem_Icc.mp hr).1
      (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)) _
  · intro r _
    exact ⟨integrable_finsetSum _ (fun t _ => (hInt r t).1),
      integrable_finsetSum _ (fun t _ => (hInt r t).2)⟩

private def modelPoint (q a b M m r t : ℕ) (β : ℝ) : ℂ :=
  (uFactor q a r t * kerSum M β) * (uFactor q b r t * kerSum M β) * E (-(m : ℝ) * (center r t + β))

private def modelPiece (q a b M m Q r t : ℕ) : ℂ :=
  (uFactor q a r t * uFactor q b r t * E (-(m : ℝ) * center r t)) *
    ∫ β in leftEnd Q M r t..rightEnd Q M r t, kerSum M β ^ 2 * E (-(m : ℝ) * β)

private lemma modelPiece_eq (q a b M m Q r t : ℕ) :
    (∫ β in leftEnd Q M r t..rightEnd Q M r t, modelPoint q a b M m r t β) =
      modelPiece q a b M m Q r t := by
  have h : ∀ β : ℝ, modelPoint q a b M m r t β =
      (uFactor q a r t * uFactor q b r t * E (-(m : ℝ) * center r t)) *
        (kerSum M β ^ 2 * E (-(m : ℝ) * β)) := by
    intro β
    unfold modelPoint
    rw [mul_add, E_add]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul]
  rfl

private lemma delta_le_inv {Q M r : ℕ} (hsep : 2 * Q ^ 3 < M) (hr1 : 1 ≤ r) (hrQ : r ≤ Q) :
    delta Q M ≤ 1 / (r : ℝ) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr1
  have hMR : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  unfold delta
  rw [div_le_div_iff₀ hMR hrR, one_mul]
  have hQr : Q * r ≤ M := by
    have h1 : Q * r ≤ Q * Q := Nat.mul_le_mul_left Q hrQ
    have h2 : Q * Q ≤ 2 * Q ^ 3 := by
      have : 1 ≤ Q := le_trans hr1 hrQ
      nlinarith
    omega
  exact_mod_cast hQr

private lemma interior_order {r t : ℕ} (hr : 1 < r) (ht : t ∈ numerators r) : 0 < t ∧ t < r := by
  obtain ⟨hmem, hcop⟩ := Finset.mem_filter.mp ht
  have hle : t ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hmem)
  have ht0 : t ≠ 0 := by rintro rfl; simp [Nat.Coprime] at hcop; omega
  have htr : t ≠ r := by rintro rfl; simp [Nat.Coprime] at hcop; omega
  omega

private lemma uncut {Q M r t : ℕ} (hsep : 2 * Q ^ 3 < M) (hr1 : 1 < r) (hrQ : r ≤ Q)
    (ht : t ∈ numerators r) :
    leftEnd Q M r t = -delta Q M ∧ rightEnd Q M r t = delta Q M := by
  obtain ⟨ht0, htr⟩ := interior_order hr1 ht
  have hrR : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hd := delta_le_inv hsep (by omega : 1 ≤ r) hrQ
  have hc1 : 1 / (r : ℝ) ≤ center r t :=
    div_le_div_of_nonneg_right (by exact_mod_cast ht0) hrR.le
  have hc2 : center r t + 1 / (r : ℝ) ≤ 1 := by
    rw [center, ← add_div, div_le_one hrR]
    exact_mod_cast (Nat.succ_le_of_lt htr)
  unfold leftEnd rightEnd
  rw [max_eq_left (by linarith), min_eq_left (by linarith)]
  constructor <;> ring

private lemma uFactor_one {q a t : ℕ} (ha : a.Coprime q) :
    uFactor q a 1 t = (q : ℂ) / (q.totient : ℂ) := by
  unfold uFactor localSum
  have hfilt : (Finset.range 1).filter (fun s => Nat.Coprime (q * s + a) (q * 1)) = {0} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · intro h; omega
    · rintro rfl; simpa using ha
  rw [hfilt, Finset.sum_singleton]
  simp [E_zero]

private lemma model_by_denom {q a b M m Q r : ℕ}
    (hsep : 2 * Q ^ 3 < M) (hr1 : 1 ≤ r) (hrQ : r ≤ Q)
    (ha : a.Coprime q) (hb : b.Coprime q) :
    (∑ t ∈ numerators r, modelPiece q a b M m Q r t) =
      (if r.Coprime q then ((q : ℂ) / (q.totient : ℂ)) ^ 2 * coeff r (q * m + a + b) else 0) *
        ∫ β in (-delta Q M)..(delta Q M), kerSum M β ^ 2 * E (-(m : ℝ) * β) := by
  rcases eq_or_lt_of_le hr1 with rfl | hgt
  · have hQ1 : 1 ≤ Q := hrQ
    have hd0 : 0 ≤ delta Q M := delta_nonneg Q M
    have hd1 : delta Q M ≤ 1 := by simpa using delta_le_inv hsep le_rfl hQ1
    have h0 : leftEnd Q M 1 0 = 0 ∧ rightEnd Q M 1 0 = delta Q M := by
      change max (0 / (1 : ℝ) - delta Q M) 0 - 0 / 1 = 0 ∧
        min (0 / 1 + delta Q M) 1 - 0 / 1 = delta Q M
      simp [hd0, hd1]
    have h1 : leftEnd Q M 1 1 = -delta Q M ∧ rightEnd Q M 1 1 = 0 := by
      change max (1 / (1 : ℝ) - delta Q M) 0 - 1 / 1 = -delta Q M ∧
        min (1 / 1 + delta Q M) 1 - 1 / 1 = 0
      rw [one_div_one, max_eq_left (by linarith), min_eq_right (by linarith)]
      constructor <;> ring
    have hnum : numerators 1 = {0, 1} := by decide
    have hg_cont : Continuous (fun β : ℝ => kerSum M β ^ 2 * E (-(m : ℝ) * β)) :=
      ((continuous_kerSum M).pow 2).mul (continuous_E.comp (continuous_const.mul continuous_id))
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-delta Q M) 0)
      (hg_cont.intervalIntegrable 0 (delta Q M))
    have hEm : E (-(m : ℝ)) = 1 := by
      simpa using E_int (-(m : ℤ))
    rw [hnum, Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton,
      ite_eq_left (Nat.coprime_one_left q)]
    simp only [modelPiece, h0.1, h0.2, h1.1, h1.2, uFactor_one ha, uFactor_one hb,
      center, Nat.cast_zero, Nat.cast_one, div_one, mul_zero, mul_one, E_zero, hEm, coeff_one]
    rw [← mul_add, add_comm (∫ β in (0 : ℝ)..(delta Q M), _), hadd]
    ring
  · have hs : numerators r = (Finset.range r).filter (fun t => t.Coprime r) := by
      ext t
      constructor
      · intro ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (interior_order hgt ht).2,
          (Finset.mem_filter.mp ht).2⟩
      · intro ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (by have := Finset.mem_range.mp (Finset.mem_filter.mp ht).1; omega),
          (Finset.mem_filter.mp ht).2⟩
    have hterm : ∀ t ∈ numerators r,
        modelPiece q a b M m Q r t =
          (uFactor q a r t * uFactor q b r t * E (-(m : ℝ) * (t : ℝ) / (r : ℝ))) *
            ∫ β in (-delta Q M)..(delta Q M), kerSum M β ^ 2 * E (-(m : ℝ) * β) := by
      intro t ht
      obtain ⟨hl, hr'⟩ := uncut hsep hgt hrQ ht
      simp only [modelPiece, hl, hr', center]
      congr 2
      congr 1
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hs, sum_uFactor_eq hr1 ha hb]

private lemma major_error_of_pointwise {q a b M m Q : ℕ} {Bsup Eunif : ℝ}
    (hsep : 2 * Q ^ 3 < M) (hBsup : 0 ≤ Bsup) (hEunif : 0 ≤ Eunif)
    (ha : a.Coprime q) (hb : b.Coprime q)
    (hbound : ∀ r ∈ Finset.Icc 1 Q, ∀ t ∈ numerators r, ∀ β : ℝ, |β| ≤ delta Q M →
      ‖apSum q a M (center r t + β)‖ ≤ Bsup ∧
      ‖uFactor q b r t * kerSum M β‖ ≤ Bsup ∧
      ‖apSum q a M (center r t + β) - uFactor q a r t * kerSum M β‖ ≤ Eunif ∧
      ‖apSum q b M (center r t + β) - uFactor q b r t * kerSum M β‖ ≤ Eunif) :
    ‖(∫ α in (0 : ℝ)..1, (arcs Q M).indicator (apIntegrand q a b M m) α) -
        (∑ r ∈ Finset.Icc 1 Q,
          if r.Coprime q then ((q : ℂ) / (q.totient : ℂ)) ^ 2 * coeff r (q * m + a + b) else 0) *
          (∫ β in (-delta Q M)..(delta Q M), kerSum M β ^ 2 * E (-(m : ℝ) * β))‖ ≤
      8 * (Q : ℝ) ^ 3 / (M : ℝ) * Bsup * Eunif := by
  have hmod :
      (∑ r ∈ Finset.Icc 1 Q,
        if r.Coprime q then ((q : ℂ) / (q.totient : ℂ)) ^ 2 * coeff r (q * m + a + b) else 0) *
        (∫ β in (-delta Q M)..(delta Q M), kerSum M β ^ 2 * E (-(m : ℝ) * β)) =
      ∑ r ∈ Finset.Icc 1 Q, ∑ t ∈ numerators r, modelPiece q a b M m Q r t := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    exact (model_by_denom hsep (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2 ha hb).symm
  rw [major_split hsep, hmod, ← Finset.sum_sub_distrib]
  have hpiece : ∀ r ∈ Finset.Icc 1 Q, ∀ t ∈ numerators r,
      ‖actualPiece q a b M m Q r t - modelPiece q a b M m Q r t‖ ≤
        (2 * delta Q M) * (2 * Bsup * Eunif) := by
    intro r hr t ht
    have hr1 := (Finset.mem_Icc.mp hr).1
    have htle : t ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)
    obtain ⟨hl, hord, hri⟩ := clipped_order (Q := Q) (M := M) hr1 htle
    have hi_cont : Continuous (fun β => apIntegrand q a b M m (center r t + β)) :=
      (continuous_apIntegrand q a b M m).comp (continuous_const.add continuous_id)
    have hm_cont : Continuous (modelPoint q a b M m r t) := by
      unfold modelPoint
      exact ((continuous_const.mul (continuous_kerSum M)).mul (continuous_const.mul (continuous_kerSum M))).mul
        (continuous_E.comp (continuous_const.mul (continuous_const.add continuous_id)))
    rw [actualPiece, ← modelPiece_eq,
      ← intervalIntegral.integral_sub (hi_cont.intervalIntegrable _ _) (hm_cont.intervalIntegrable _ _)]
    have hpw : ∀ β ∈ Set.Icc (leftEnd Q M r t) (rightEnd Q M r t),
        ‖apIntegrand q a b M m (center r t + β) - modelPoint q a b M m r t β‖ ≤
          2 * Bsup * Eunif := by
      intro β hβ
      have habs : |β| ≤ delta Q M := abs_le.mpr ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
      obtain ⟨hSa, hMb, hEa, hEb⟩ := hbound r hr t ht β habs
      unfold apIntegrand modelPoint
      have hfac :
          apSum q a M (center r t + β) * apSum q b M (center r t + β) * E (-(m : ℝ) * (center r t + β)) -
            uFactor q a r t * kerSum M β * (uFactor q b r t * kerSum M β) * E (-(m : ℝ) * (center r t + β)) =
          (apSum q a M (center r t + β) * (apSum q b M (center r t + β) - uFactor q b r t * kerSum M β) +
            (apSum q a M (center r t + β) - uFactor q a r t * kerSum M β) * (uFactor q b r t * kerSum M β)) *
            E (-(m : ℝ) * (center r t + β)) := by ring
      rw [hfac, norm_mul, norm_E, mul_one]
      have htri :
          ‖apSum q a M (center r t + β) * (apSum q b M (center r t + β) - uFactor q b r t * kerSum M β) +
            (apSum q a M (center r t + β) - uFactor q a r t * kerSum M β) * (uFactor q b r t * kerSum M β)‖ ≤
          ‖apSum q a M (center r t + β)‖ * ‖apSum q b M (center r t + β) - uFactor q b r t * kerSum M β‖ +
            ‖apSum q a M (center r t + β) - uFactor q a r t * kerSum M β‖ * ‖uFactor q b r t * kerSum M β‖ := by
        calc
          _ ≤ ‖apSum q a M (center r t + β) * (apSum q b M (center r t + β) - uFactor q b r t * kerSum M β)‖ +
              ‖(apSum q a M (center r t + β) - uFactor q a r t * kerSum M β) * (uFactor q b r t * kerSum M β)‖ :=
            norm_add_le _ _
          _ = _ := by rw [norm_mul, norm_mul]
      calc
        _ ≤ ‖apSum q a M (center r t + β)‖ * ‖apSum q b M (center r t + β) - uFactor q b r t * kerSum M β‖ +
            ‖apSum q a M (center r t + β) - uFactor q a r t * kerSum M β‖ * ‖uFactor q b r t * kerSum M β‖ := htri
        _ ≤ Bsup * Eunif + Eunif * Bsup := add_le_add
              (mul_le_mul hSa hEb (norm_nonneg _) hBsup)
              (mul_le_mul hEa hMb (norm_nonneg _) hEunif)
        _ = 2 * Bsup * Eunif := by ring
    have hnorm := intervalIntegral.norm_integral_le_integral_norm hord
      (f := fun β => apIntegrand q a b M m (center r t + β) - modelPoint q a b M m r t β)
      (μ := volume)
    have hmono := intervalIntegral.integral_mono_on hord
      ((hi_cont.sub hm_cont).norm.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume)) hpw
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hlen : rightEnd Q M r t - leftEnd Q M r t ≤ 2 * delta Q M := by linarith
    calc
      ‖∫ β in leftEnd Q M r t..rightEnd Q M r t,
          apIntegrand q a b M m (center r t + β) - modelPoint q a b M m r t β‖
          ≤ (rightEnd Q M r t - leftEnd Q M r t) * (2 * Bsup * Eunif) := hnorm.trans hmono
      _ ≤ (2 * delta Q M) * (2 * Bsup * Eunif) :=
            mul_le_mul_of_nonneg_right hlen (by positivity)
  have hsum_bound :
      ‖∑ r ∈ Finset.Icc 1 Q,
          ((∑ t ∈ numerators r, actualPiece q a b M m Q r t) -
            ∑ t ∈ numerators r, modelPiece q a b M m Q r t)‖ ≤
        ∑ r ∈ Finset.Icc 1 Q, (numerators r).card * ((2 * delta Q M) * (2 * Bsup * Eunif)) := by
    calc
      _ ≤ ∑ r ∈ Finset.Icc 1 Q,
            ‖(∑ t ∈ numerators r, actualPiece q a b M m Q r t) -
              ∑ t ∈ numerators r, modelPiece q a b M m Q r t‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.Icc 1 Q,
            ∑ t ∈ numerators r, ‖actualPiece q a b M m Q r t - modelPiece q a b M m Q r t‖ := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [← Finset.sum_sub_distrib]
            exact norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.Icc 1 Q,
            ∑ _t ∈ numerators r, ((2 * delta Q M) * (2 * Bsup * Eunif)) := by
            refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun t ht => hpiece r hr t ht
      _ = _ := by
            refine Finset.sum_congr rfl fun r _ => ?_
            simp [Finset.sum_const, nsmul_eq_mul]
  have hcards : (∑ r ∈ Finset.Icc 1 Q, ((numerators r).card : ℝ)) ≤ 2 * (Q : ℝ) ^ 2 := by
    have h1 : ∀ r ∈ Finset.Icc 1 Q, ((numerators r).card : ℝ) ≤ 2 * (Q : ℝ) := by
      intro r hr
      have hrQ : r ≤ Q := (Finset.mem_Icc.mp hr).2
      have hQ1 : 1 ≤ Q := le_trans (Finset.mem_Icc.mp hr).1 hrQ
      have hc : (numerators r).card ≤ r + 1 := by
        dsimp only [numerators]
        exact (Finset.card_filter_le _ _).trans (by simp)
      have h2Q : r + 1 ≤ 2 * Q := by omega
      exact_mod_cast le_trans hc h2Q
    calc
      (∑ r ∈ Finset.Icc 1 Q, ((numerators r).card : ℝ))
          ≤ ∑ _r ∈ Finset.Icc 1 Q, (2 * (Q : ℝ)) := Finset.sum_le_sum h1
      _ = ((Finset.Icc 1 Q).card : ℝ) * (2 * (Q : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Q : ℝ) * (2 * (Q : ℝ)) := by simp [Nat.card_Icc]
      _ = 2 * (Q : ℝ) ^ 2 := by ring
  calc
    _ ≤ (∑ r ∈ Finset.Icc 1 Q, ((numerators r).card : ℝ)) * ((2 * delta Q M) * (2 * Bsup * Eunif)) := by
          simpa [Finset.sum_mul] using hsum_bound
    _ ≤ (2 * (Q : ℝ) ^ 2) * ((2 * delta Q M) * (2 * Bsup * Eunif)) :=
          mul_le_mul_of_nonneg_right hcards (by have := delta_nonneg Q M; positivity)
    _ = 8 * (Q : ℝ) ^ 3 / (M : ℝ) * Bsup * Eunif := by unfold delta; ring

/-! ### Section 5: Fixed-grid Bombieri-Vinogradov approximation of apSum -/

private lemma psi_sub_theta_le (n : ℕ) (hn : 4 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt k - primeW k)) ≤
      4 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
  have hx : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hx0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hIcc : Finset.Icc 1 n = Finset.Ioc 0 n := by
    simpa using Finset.Icc_succ_left_eq_Ioc (0 : ℕ) n
  have hpsi : (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k) = Chebyshev.psi (n : ℝ) := by
    rw [Chebyshev.psi, Nat.floor_natCast, hIcc]
  have htheta : (∑ k ∈ Finset.Icc 1 n, primeW k) = Chebyshev.theta (n : ℝ) := by
    rw [Chebyshev.theta, Nat.floor_natCast, Finset.sum_filter, hIcc]
    rfl
  rw [Finset.sum_sub_distrib, hpsi, htheta, Chebyshev.psi_eq_theta_add_sum_theta hx]
  have hsub : Chebyshev.theta (n : ℝ) +
      (∑ k ∈ Finset.Icc 2 ⌊Real.log (n : ℝ) / Real.log 2⌋₊,
        Chebyshev.theta ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ)))) - Chebyshev.theta (n : ℝ) =
      ∑ k ∈ Finset.Icc 2 ⌊Real.log (n : ℝ) / Real.log 2⌋₊,
        Chebyshev.theta ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) := by ring
  rw [hsub]
  set Kmax : ℕ := ⌊Real.log (n : ℝ) / Real.log 2⌋₊
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKle : (Kmax : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
    Nat.floor_le (div_nonneg hlog_nn hlog2_pos.le)
  have hterm : ∀ k ∈ Finset.Icc 2 Kmax,
      Chebyshev.theta ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ≤ Real.log 4 * Real.sqrt (n : ℝ) := by
    intro k hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hexp : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    calc
      Chebyshev.theta ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
          ≤ Real.log 4 * (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
            Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le _)
      _ ≤ Real.log 4 * (n : ℝ) ^ (1 / 2 : ℝ) := by
            have h1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
            gcongr
      _ = Real.log 4 * Real.sqrt (n : ℝ) := by rw [Real.sqrt_eq_rpow]
  have hcard : ((Finset.Icc 2 Kmax).card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
    rw [Nat.card_Icc]
    have hc : ((Kmax + 1 - 2 : ℕ) : ℝ) ≤ (Kmax : ℝ) := by exact_mod_cast (by omega : Kmax + 1 - 2 ≤ Kmax)
    linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  calc
    (∑ k ∈ Finset.Icc 2 Kmax, Chebyshev.theta ((n : ℝ) ^ ((1 : ℝ) / (k : ℝ))))
        ≤ ∑ _k ∈ Finset.Icc 2 Kmax, (Real.log 4 * Real.sqrt (n : ℝ)) := Finset.sum_le_sum hterm
    _ = ((Finset.Icc 2 Kmax).card : ℝ) * (Real.log 4 * Real.sqrt (n : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.log (n : ℝ) / Real.log 2) * (Real.log 4 * Real.sqrt (n : ℝ)) := by
          gcongr
    _ = 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
          rw [hlog4]
          field_simp [hlog2_pos.ne']
    _ ≤ 4 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
          nlinarith [Real.sqrt_nonneg (n : ℝ)]

private def gridPt (N P j : ℕ) : ℕ := (j * N) / P

private lemma gridPt_zero (N P : ℕ) : gridPt N P 0 = 0 := by
  simp [gridPt]

private lemma gridPt_end (N : ℕ) {P : ℕ} (hP : 0 < P) : gridPt N P P = N := by
  unfold gridPt
  exact Nat.mul_div_cancel_left N hP

private lemma gridPt_mono (N P : ℕ) {i j : ℕ} (hij : i ≤ j) : gridPt N P i ≤ gridPt N P j :=
  Nat.div_le_div_right (Nat.mul_le_mul_right N hij)

private lemma gridPt_step_le (N : ℕ) {P j : ℕ} (hP : 0 < P) (hj : 1 ≤ j) :
    (gridPt N P j : ℝ) - (gridPt N P (j - 1) : ℝ) ≤ (N : ℝ) / (P : ℝ) + 1 := by
  have hle : gridPt N P j ≤ gridPt N P (j - 1) + N / P + 1 := by
    unfold gridPt
    have hsplit : j * N = (j - 1) * N + N := by
      cases j with
      | zero => omega
      | succ k => simp [Nat.succ_mul]
    rw [hsplit]
    have h1 : (j - 1) * N < ((j - 1) * N / P + 1) * P := by
      have := Nat.div_add_mod ((j - 1) * N) P
      have := Nat.mod_lt ((j - 1) * N) hP
      nlinarith
    have h2 : N < (N / P + 1) * P := by
      have := Nat.div_add_mod N P
      have := Nat.mod_lt N hP
      nlinarith
    have h3 : (j - 1) * N + N < (((j - 1) * N / P + N / P + 1) + 1) * P := by linarith
    have h4 : ((j - 1) * N + N) / P < ((j - 1) * N / P + N / P + 1) + 1 :=
      (Nat.div_lt_iff_lt_mul hP).mpr h3
    omega
  have hleR : (gridPt N P j : ℝ) ≤ (gridPt N P (j - 1) : ℝ) + ((N / P : ℕ) : ℝ) + 1 := by
    exact_mod_cast hle
  have hdiv : ((N / P : ℕ) : ℝ) ≤ (N : ℝ) / (P : ℝ) := Nat.cast_div_le
  linarith

private lemma sum_Ioc_partition (g : ℕ → ℕ) (hg0 : g 0 = 0)
    (hgmono : ∀ i j, i ≤ j → g i ≤ g j) (P : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ Finset.Icc 1 P, ∑ n ∈ Finset.Ioc (g (j - 1)) (g j), f n) =
      ∑ n ∈ Finset.Ioc 0 (g P), f n := by
  induction P with
  | zero => simp [hg0]
  | succ P ih =>
    have hIcc : Finset.Icc 1 (P + 1) = insert (P + 1) (Finset.Icc 1 P) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : P + 1 ∉ Finset.Icc 1 P := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem, Nat.add_sub_cancel, ih]
    have hle1 : 0 ≤ g P := Nat.zero_le _
    have hle2 : g P ≤ g (P + 1) := hgmono P (P + 1) (Nat.le_succ P)
    have hunion : Finset.Ioc 0 (g P) ∪ Finset.Ioc (g P) (g (P + 1)) = Finset.Ioc 0 (g (P + 1)) :=
      Finset.Ioc_union_Ioc_eq_Ioc hle1 hle2
    have hdisj : Disjoint (Finset.Ioc 0 (g P)) (Finset.Ioc (g P) (g (P + 1))) :=
      Finset.Ioc_disjoint_Ioc_of_le le_rfl
    rw [add_comm, ← Finset.sum_union hdisj, hunion]

private lemma sum_Ioc_partition_real (g : ℕ → ℕ) (hg0 : g 0 = 0)
    (hgmono : ∀ i j, i ≤ j → g i ≤ g j) (P : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 1 P, ∑ n ∈ Finset.Ioc (g (j - 1)) (g j), f n) =
      ∑ n ∈ Finset.Ioc 0 (g P), f n := by
  induction P with
  | zero => simp [hg0]
  | succ P ih =>
    have hIcc : Finset.Icc 1 (P + 1) = insert (P + 1) (Finset.Icc 1 P) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : P + 1 ∉ Finset.Icc 1 P := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem, Nat.add_sub_cancel, ih]
    have hunion := Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le (g P)) (hgmono P (P + 1) (Nat.le_succ P))
    have hdisj := Finset.Ioc_disjoint_Ioc_of_le (a := 0) (b := g P) (c := g P) (d := g (P + 1)) le_rfl
    rw [add_comm, ← Finset.sum_union hdisj, hunion]

private lemma residue_slice_eq_sub (L U D c : ℕ) (hLU : L ≤ U) :
    (∑ n ∈ (Finset.Ioc L U).filter (fun n => HMod.hMod n D = c),
        ArithmeticFunction.vonMangoldt n) =
      OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt U D c -
        OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt L D c := by
  unfold OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.residueSlice
  have hunion : Finset.Ioc 0 L ∪ Finset.Ioc L U = Finset.Ioc 0 U :=
    Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le L) hLU
  have hdisj : Disjoint (Finset.Ioc 0 L) (Finset.Ioc L U) :=
    Finset.Ioc_disjoint_Ioc_of_le le_rfl
  have hfilt_union :
      (Finset.Ioc 0 U).filter (fun n => HMod.hMod n D = c) =
        (Finset.Ioc 0 L).filter (fun n => HMod.hMod n D = c) ∪
          (Finset.Ioc L U).filter (fun n => HMod.hMod n D = c) := by
    rw [← hunion, Finset.filter_union]
  have hfilt_disj :
      Disjoint ((Finset.Ioc 0 L).filter (fun n => HMod.hMod n D = c))
        ((Finset.Ioc L U).filter (fun n => HMod.hMod n D = c)) :=
    hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum :
      (∑ n ∈ (Finset.Ioc 0 U).filter (fun n => HMod.hMod n D = c),
          ArithmeticFunction.vonMangoldt n) =
        (∑ n ∈ (Finset.Ioc 0 L).filter (fun n => HMod.hMod n D = c),
          ArithmeticFunction.vonMangoldt n) +
        (∑ n ∈ (Finset.Ioc L U).filter (fun n => HMod.hMod n D = c),
          ArithmeticFunction.vonMangoldt n) := by
    rw [hfilt_union, Finset.sum_union hfilt_disj]
  linarith

private lemma inner_block_split {L U q a r t : ℕ}
    (hq : 1 ≤ q) (ha_lt : a < q) (hr : 1 ≤ r) :
    (∑ n ∈ (Finset.Ioc L U).filter (fun n => HMod.hMod n q = a ∧ Nat.Coprime n (q * r)),
        (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * (t : ℝ) / (r : ℝ))) =
      ∑ s ∈ (Finset.range r).filter (fun s => Nat.Coprime (q * s + a) (q * r)),
        E ((s : ℝ) * (t : ℝ) / (r : ℝ)) *
          ((∑ n ∈ (Finset.Ioc L U).filter (fun n => HMod.hMod n (q * r) = q * s + a),
              ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
  let S := (Finset.range r).filter (fun s => Nat.Coprime (q * s + a) (q * r))
  let A := (Finset.Ioc L U).filter (fun n => HMod.hMod n q = a ∧ Nat.Coprime n (q * r))
  let fiber : ℕ → Finset ℕ := fun s =>
    (Finset.Ioc L U).filter (fun n => HMod.hMod n (q * r) = q * s + a)
  have hfiber_disj : (S : Set ℕ).PairwiseDisjoint fiber := by
    intro s1 _ s2 _ hne
    change Disjoint (fiber s1) (fiber s2)
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    have h1 := (Finset.mem_filter.mp hn1).2
    have h2 := (Finset.mem_filter.mp hn2).2
    have heq : q * s1 + a = q * s2 + a := h1.symm.trans h2
    exact hne (Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel heq))
  have hbiUnion : S.biUnion fiber = A := by
    ext n
    simp only [Finset.mem_biUnion, S, A, fiber, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨s, ⟨hsr, hscop⟩, ⟨hnI, hnmod⟩⟩
      have hdiv_eq : n = (q * r) * (n / (q * r)) + (q * s + a) := by
        have := (Nat.div_add_mod n (q * r)).symm
        rwa [hnmod] at this
      have hnmod_q : HMod.hMod n q = a := by
        have h1 : n = q * (r * (n / (q * r)) + s) + a := by linarith
        conv_lhs => rw [h1]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha_lt]
      have hncop : Nat.Coprime n (q * r) := by
        rw [Nat.coprime_iff_gcd_eq_one, ← (Nat.mod_modEq n (q * r)).gcd_eq, hnmod]
        exact hscop.gcd_eq_one
      exact ⟨hnI, hnmod_q, hncop⟩
    · rintro ⟨hnI, hnmod_q, hncop⟩
      let s := HMod.hMod (n / q) r
      have hslt : s < r := Nat.mod_lt _ hr
      have hn_eq : n = (q * r) * ((n / q) / r) + (q * s + a) := by
        have h1 : n = q * (n / q) + a := by
          have := (Nat.div_add_mod n q).symm
          rwa [hnmod_q] at this
        have h2 : n / q = r * ((n / q) / r) + s := (Nat.div_add_mod (n / q) r).symm
        calc
          n = q * (n / q) + a := h1
          _ = q * (r * ((n / q) / r) + s) + a := by conv_lhs => rw [h2]
          _ = (q * r) * ((n / q) / r) + (q * s + a) := by ring
      have hqsa_lt : q * s + a < q * r := by
        have h1 : q * s + q ≤ q * r := by
          have : s + 1 ≤ r := hslt
          calc q * s + q = q * (s + 1) := by ring
            _ ≤ q * r := Nat.mul_le_mul_left q this
        omega
      have hnmod_qr : HMod.hMod n (q * r) = q * s + a := by
        conv_lhs => rw [hn_eq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hqsa_lt]
      have hscop : Nat.Coprime (q * s + a) (q * r) := by
        rw [← hnmod_qr, Nat.coprime_iff_gcd_eq_one, (Nat.mod_modEq n (q * r)).gcd_eq]
        exact hncop.gcd_eq_one
      exact ⟨s, ⟨hslt, hscop⟩, ⟨hnI, hnmod_qr⟩⟩
  change ∑ n ∈ A, _ = ∑ s ∈ S, _
  rw [← hbiUnion, Finset.sum_biUnion hfiber_disj]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hslt : s < r := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnmod := (Finset.mem_filter.mp hn).2
  have hnq : HMod.hMod (n / q) r = s := by
    have h1 : n = (q * r) * (n / (q * r)) + (q * s + a) := by
      have := (Nat.div_add_mod n (q * r)).symm
      rwa [hnmod] at this
    have h2 : n = q * (r * (n / (q * r)) + s) + a := by linarith
    have h3 : n / q = r * (n / (q * r)) + s := by
      conv_lhs => rw [h2]
      rw [Nat.mul_add_div hq, Nat.div_eq_of_lt ha_lt, add_zero]
    conv_lhs => rw [h3]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hslt]
  have hmod_t : (n / q) * t ≡ s * t [MOD r] := by
    have : n / q ≡ s [MOD r] := by rw [Nat.ModEq, hnq, Nat.mod_eq_of_lt hslt]
    exact Nat.ModEq.mul_right t this
  have hE : E (((n / q : ℕ) : ℝ) * (t : ℝ) / (r : ℝ)) = E ((s : ℝ) * (t : ℝ) / (r : ℝ)) := by
    have he := E_rat_eq_of_modEq hr hmod_t
    have hl : ((n / q : ℕ) : ℝ) * (t : ℝ) / (r : ℝ) = (((n / q) * t : ℕ) : ℝ) / (r : ℝ) := by
      push_cast; ring
    have hr' : (s : ℝ) * (t : ℝ) / (r : ℝ) = ((s * t : ℕ) : ℝ) / (r : ℝ) := by push_cast; ring
    rw [hl, hr']
    exact he
  rw [hE, mul_comm]

private lemma approx_step0 {N q a : ℕ} {α : ℝ}
    (hN : 16 ≤ N) (hq3 : 3 ≤ q) (hqN : q ≤ N) (ha_lt : a < q) (ha_cop : a.Coprime q) :
    let M := N / q
    ‖apSum q a M α -
        ∑ k ∈ Finset.range (M + 1),
          (ArithmeticFunction.vonMangoldt (q * k + a) : ℂ) * E ((k : ℝ) * α)‖ ≤
      4 * Real.sqrt ((2 * N : ℕ) : ℝ) * Real.log ((2 * N : ℕ) : ℝ) := by
  intro M
  have hq1 : 1 ≤ q := by omega
  have ha1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    subst ha0
    simp [Nat.Coprime] at ha_cop
    omega
  have hqMa_le : q * M + a ≤ 2 * N := by
    have h1 : q * M ≤ N := Nat.mul_div_le N q
    omega
  have hdiff : apSum q a M α -
      ∑ k ∈ Finset.range (M + 1),
        (ArithmeticFunction.vonMangoldt (q * k + a) : ℂ) * E ((k : ℝ) * α) =
      ∑ k ∈ Finset.range (M + 1),
        ((primeW (q * k + a) - ArithmeticFunction.vonMangoldt (q * k + a) : ℝ) : ℂ) *
          E ((k : ℝ) * α) := by
    unfold apSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_sub, sub_mul]
  rw [hdiff]
  have hle_nonneg : ∀ n : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt n - primeW n := by
    intro n
    unfold primeW
    by_cases hp : Nat.Prime n
    · rw [ite_eq_left hp, ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self]
    · rw [ite_eq_right hp, sub_zero]
      exact ArithmeticFunction.vonMangoldt_nonneg
  have hnorm1 : ‖∑ k ∈ Finset.range (M + 1),
      ((primeW (q * k + a) - ArithmeticFunction.vonMangoldt (q * k + a) : ℝ) : ℂ) *
        E ((k : ℝ) * α)‖ ≤
      ∑ k ∈ Finset.range (M + 1),
        (ArithmeticFunction.vonMangoldt (q * k + a) - primeW (q * k + a)) := by
    calc
      _ ≤ ∑ k ∈ Finset.range (M + 1),
            ‖((primeW (q * k + a) - ArithmeticFunction.vonMangoldt (q * k + a) : ℝ) : ℂ) *
              E ((k : ℝ) * α)‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range (M + 1),
            (ArithmeticFunction.vonMangoldt (q * k + a) - primeW (q * k + a)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
            abs_of_nonneg (hle_nonneg _)]
  have hinj : Set.InjOn (fun k => q * k + a) ↑(Finset.range (M + 1)) := fun k1 _ k2 _ heq =>
    Nat.eq_of_mul_eq_mul_left hq1 (Nat.add_right_cancel heq)
  have hsub : (Finset.range (M + 1)).image (fun k => q * k + a) ⊆ Finset.Icc 1 (2 * N) := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    have hkM : k ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
    have : q * k + a ≤ q * M + a := by nlinarith
    omega
  calc
    _ ≤ ∑ k ∈ Finset.range (M + 1),
          (ArithmeticFunction.vonMangoldt (q * k + a) - primeW (q * k + a)) := hnorm1
    _ = ∑ n ∈ (Finset.range (M + 1)).image (fun k => q * k + a),
          (ArithmeticFunction.vonMangoldt n - primeW n) :=
          (Finset.sum_image (f := fun n => ArithmeticFunction.vonMangoldt n - primeW n) hinj).symm
    _ ≤ ∑ n ∈ Finset.Icc 1 (2 * N), (ArithmeticFunction.vonMangoldt n - primeW n) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hle_nonneg n
    _ ≤ 4 * Real.sqrt ((2 * N : ℕ) : ℝ) * Real.log ((2 * N : ℕ) : ℝ) :=
          psi_sub_theta_le (2 * N) (by omega)

private lemma approx_step1 {N q a : ℕ} {α : ℝ}
    (hN : 16 ≤ N) (hq3 : 3 ≤ q) (hqN : q ≤ N) (ha_lt : a < q) (ha_cop : a.Coprime q) :
    let M := N / q
    ‖(∑ k ∈ Finset.range (M + 1),
          (ArithmeticFunction.vonMangoldt (q * k + a) : ℂ) * E ((k : ℝ) * α)) -
        (∑ n ∈ (Finset.Ioc 0 N).filter (fun n => HMod.hMod n q = a),
          (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * α))‖ ≤
      2 * Real.log ((2 * N : ℕ) : ℝ) := by
  intro M
  have hq1 : 1 ≤ q := by omega
  have ha1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    subst ha0
    simp [Nat.Coprime] at ha_cop
    omega
  have hqMa_le : q * M + a ≤ 2 * N := by
    have h1 : q * M ≤ N := Nat.mul_div_le N q
    omega
  let S1 : ℂ := ∑ k ∈ Finset.range (M + 1),
    (ArithmeticFunction.vonMangoldt (q * k + a) : ℂ) * E ((k : ℝ) * α)
  let S2 : ℂ := ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => HMod.hMod n q = a),
    (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * α)
  let Sm : ℂ := ∑ k ∈ Finset.range M,
    (ArithmeticFunction.vonMangoldt (q * k + a) : ℂ) * E ((k : ℝ) * α)
  have hvm_le : ∀ n : ℕ, n ≤ 2 * N → ArithmeticFunction.vonMangoldt n ≤ Real.log ((2 * N : ℕ) : ℝ) := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [ArithmeticFunction.map_zero]
      exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N))
    · exact (ArithmeticFunction.vonMangoldt_le_log).trans
        (Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hn))
  have h1m : ‖S1 - Sm‖ ≤ Real.log ((2 * N : ℕ) : ℝ) := by
    dsimp only [S1, Sm]
    rw [Finset.sum_range_succ, add_sub_cancel_left, norm_mul, norm_E, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact hvm_le (q * M + a) hqMa_le
  have h2m : ‖S2 - Sm‖ ≤ Real.log ((2 * N : ℕ) : ℝ) := by
    let img := (Finset.range M).image (fun k => q * k + a)
    have hinj : Set.InjOn (fun k => q * k + a) ↑(Finset.range M) := fun k1 _ k2 _ heq =>
      Nat.eq_of_mul_eq_mul_left hq1 (Nat.add_right_cancel heq)
    have hSm_eq : Sm = ∑ n ∈ img,
        (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * α) := by
      dsimp only [Sm, img]
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hdiv : (q * k + a) / q = k := by
        rw [Nat.mul_add_div hq1, Nat.div_eq_of_lt ha_lt, add_zero]
      rw [hdiv]
    let B := (Finset.Ioc 0 N).filter (fun n => HMod.hMod n q = a)
    have himg_sub : img ⊆ B := by
      intro n hn
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
      have hklt : k < M := Finset.mem_range.mp hk
      have hleN : q * k + a ≤ N := by
        have h1 : q * (k + 1) ≤ q * M := Nat.mul_le_mul_left q hklt
        have h2 : q * M ≤ N := Nat.mul_div_le N q
        have h3 : q * k + a < q * (k + 1) := by nlinarith
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hleN⟩, ?_⟩
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha_lt]
    have hsdiff : B \ img ⊆ {q * M + a} := by
      intro n hn
      obtain ⟨hnB, hnimg⟩ := Finset.mem_sdiff.mp hn
      obtain ⟨hnI, hnmod⟩ := Finset.mem_filter.mp hnB
      have hnN : n ≤ N := (Finset.mem_Ioc.mp hnI).2
      have hnq_le : n / q ≤ M := Nat.div_le_div_right hnN
      have hn_eq : n = q * (n / q) + a := by
        have := (Nat.div_add_mod n q).symm
        rwa [hnmod] at this
      have hnq_eq : n / q = M := by
        by_contra hne
        have hlt : n / q < M := by omega
        apply hnimg
        exact Finset.mem_image.mpr ⟨n / q, Finset.mem_range.mpr hlt, hn_eq.symm⟩
      rw [Finset.mem_singleton, hn_eq, hnq_eq]
    have hS2_sub : S2 - Sm = ∑ n ∈ B \ img,
        (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * α) := by
      dsimp only [S2]
      rw [hSm_eq]
      exact (eq_sub_of_add_eq (Finset.sum_sdiff (f := fun n =>
        (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * α)) himg_sub)).symm
    rw [hS2_sub]
    calc
      ‖∑ n ∈ B \ img, (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * α)‖
          ≤ ∑ n ∈ B \ img, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * α)‖ :=
            norm_sum_le _ _
      _ = ∑ n ∈ B \ img, ArithmeticFunction.vonMangoldt n := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ ≤ ∑ n ∈ ({q * M + a} : Finset ℕ), ArithmeticFunction.vonMangoldt n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsdiff fun _ _ _ =>
              ArithmeticFunction.vonMangoldt_nonneg
      _ = ArithmeticFunction.vonMangoldt (q * M + a) := Finset.sum_singleton _ _
      _ ≤ Real.log ((2 * N : ℕ) : ℝ) := hvm_le (q * M + a) hqMa_le
  change ‖S1 - S2‖ ≤ _
  calc
    ‖S1 - S2‖ = ‖(S1 - Sm) - (S2 - Sm)‖ := by ring_nf
    _ ≤ ‖S1 - Sm‖ + ‖S2 - Sm‖ := norm_sub_le _ _
    _ ≤ Real.log ((2 * N : ℕ) : ℝ) + Real.log ((2 * N : ℕ) : ℝ) := add_le_add h1m h2m
    _ = 2 * Real.log ((2 * N : ℕ) : ℝ) := by ring

private lemma approx_step2 {N q a r : ℕ} {α : ℝ}
    (hq1 : 1 ≤ q) (hr1 : 1 ≤ r) (hqrN : q * r ≤ N) :
    ‖(∑ n ∈ (Finset.Ioc 0 N).filter (fun n => HMod.hMod n q = a),
          (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * α)) -
        (∑ n ∈ (Finset.Ioc 0 N).filter (fun n => HMod.hMod n q = a ∧ Nat.Coprime n (q * r)),
          (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * α))‖ ≤
      (Nat.log 2 N : ℝ) * Real.log (N : ℝ) := by
  let B := (Finset.Ioc 0 N).filter (fun n => HMod.hMod n q = a)
  let C := (Finset.Ioc 0 N).filter (fun n => HMod.hMod n q = a ∧ Nat.Coprime n (q * r))
  have hCB : C ⊆ B := fun n hn => by
    have h := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩
  have hdiff : (∑ n ∈ B, (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * α)) -
      (∑ n ∈ C, (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * α)) =
      ∑ n ∈ B \ C, (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * α) :=
    (eq_sub_of_add_eq (Finset.sum_sdiff (f := fun n =>
      (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * α)) hCB)).symm
  have hsub : B \ C ⊆ (Finset.Ioc 0 N).filter (fun n => ¬ Nat.Coprime n (q * r)) := by
    intro n hn
    obtain ⟨hnB, hnC⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hnI, hnq⟩ := Finset.mem_filter.mp hnB
    exact Finset.mem_filter.mpr ⟨hnI, fun hcop => hnC (Finset.mem_filter.mpr ⟨hnI, hnq, hcop⟩)⟩
  change ‖(∑ n ∈ B, _) - (∑ n ∈ C, _)‖ ≤ _
  rw [hdiff]
  calc
    ‖∑ n ∈ B \ C, (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * α)‖
        ≤ ∑ n ∈ B \ C, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * α)‖ :=
          norm_sum_le _ _
    _ = ∑ n ∈ B \ C, ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    _ ≤ ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => ¬ Nat.Coprime n (q * r)),
          ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ (Nat.log 2 N : ℝ) * Real.log ((q * r : ℕ) : ℝ) :=
          OAI.LargePrimeGaps.vonMangoldt_noncoprime_sum_le N (Nat.mul_pos hq1 hr1)
    _ ≤ (Nat.log 2 N : ℝ) * Real.log (N : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact Real.log_le_log (by exact_mod_cast Nat.mul_pos hq1 hr1) (by exact_mod_cast hqrN)

private lemma approx_phase_var {N q Q P j n : ℕ} {β : ℝ}
    (hq1 : 1 ≤ q) (hP1 : 1 ≤ P) (hM1 : 1 ≤ N / q)
    (hj : j ∈ Finset.Icc 1 P) (hn : n ∈ Finset.Ioc (gridPt N P (j - 1)) (gridPt N P j))
    (hβ : |β| ≤ (Q : ℝ) / ((N / q : ℕ) : ℝ)) :
    let M := N / q
    ‖E (((n / q : ℕ) : ℝ) * β) - E (((gridPt N P j : ℝ) / (q : ℝ)) * β)‖ ≤
      4 * Real.pi * ((Q : ℝ) / (P : ℝ) + (Q : ℝ) / (M : ℝ)) := by
  intro M
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM1
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP1
  have hN_le_2qM : (N : ℝ) ≤ 2 * (q : ℝ) * (M : ℝ) := by
    have h1 : N < q * (M + 1) := by
      have := Nat.div_add_mod N q
      have := Nat.mod_lt N hq1
      dsimp only [M]
      nlinarith
    have h2 : M + 1 ≤ 2 * M := by omega
    exact_mod_cast (show N ≤ 2 * q * M by nlinarith)
  have hj1 := (Finset.mem_Icc.mp hj).1
  obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ioc.mp hn
  have hstep_j := gridPt_step_le N hP1 hj1
  have hdiv_lo : (n : ℝ) - (q : ℝ) ≤ (q : ℝ) * ((n / q : ℕ) : ℝ) := by
    have h1 : n < q * (n / q + 1) := by
      have := Nat.div_add_mod n q
      have := Nat.mod_lt n hq1
      nlinarith
    have h2 : (n : ℝ) ≤ (q : ℝ) * (((n / q : ℕ) : ℝ) + 1) := by exact_mod_cast h1.le
    linarith
  have hdiv_hi : (q : ℝ) * ((n / q : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.mul_div_le n q
  have hxj_ge : (n : ℝ) ≤ (gridPt N P j : ℝ) := by exact_mod_cast hn_hi
  have hxj_sub : (gridPt N P j : ℝ) - (n : ℝ) ≤ (N : ℝ) / (P : ℝ) + 1 := by
    have : (gridPt N P (j - 1) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lo.le
    linarith
  have habs_pos : 0 ≤ (gridPt N P j : ℝ) / (q : ℝ) - ((n / q : ℕ) : ℝ) := by
    rw [sub_nonneg, le_div_iff₀ hqR]
    linarith
  have habs_ub : (gridPt N P j : ℝ) / (q : ℝ) - ((n / q : ℕ) : ℝ) ≤
      2 * (M : ℝ) / (P : ℝ) + 2 := by
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have h1 : (gridPt N P j : ℝ) - (q : ℝ) * ((n / q : ℕ) : ℝ) ≤
        (N : ℝ) / (P : ℝ) + 1 + (q : ℝ) := by linarith
    have h2 : (N : ℝ) / (P : ℝ) + 1 + (q : ℝ) ≤ (q : ℝ) * (2 * (M : ℝ) / (P : ℝ) + 2) := by
      have hNP : (N : ℝ) / (P : ℝ) ≤ 2 * (q : ℝ) * (M : ℝ) / (P : ℝ) :=
        div_le_div_of_nonneg_right hN_le_2qM hPR.le
      have : (q : ℝ) * (2 * (M : ℝ) / (P : ℝ) + 2) =
          2 * (q : ℝ) * (M : ℝ) / (P : ℝ) + 2 * (q : ℝ) := by ring
      linarith
    have h3 : (gridPt N P j : ℝ) - (q : ℝ) * ((n / q : ℕ) : ℝ) ≤
        (q : ℝ) * (2 * (M : ℝ) / (P : ℝ) + 2) := h1.trans h2
    rw [sub_le_iff_le_add, div_le_iff₀ hqR]
    linarith
  have hdiff_abs : |((n / q : ℕ) : ℝ) - (gridPt N P j : ℝ) / (q : ℝ)| ≤
      2 * (M : ℝ) / (P : ℝ) + 2 := by
    rw [abs_sub_comm, abs_of_nonneg habs_pos]
    exact habs_ub
  calc
    ‖E (((n / q : ℕ) : ℝ) * β) - E (((gridPt N P j : ℝ) / (q : ℝ)) * β)‖
        ≤ 2 * Real.pi * |((n / q : ℕ) : ℝ) * β - ((gridPt N P j : ℝ) / (q : ℝ)) * β| :=
          norm_E_sub_E_le _ _
    _ = 2 * Real.pi * (|((n / q : ℕ) : ℝ) - (gridPt N P j : ℝ) / (q : ℝ)| * |β|) := by
          rw [← sub_mul, abs_mul]
    _ ≤ 2 * Real.pi * ((2 * (M : ℝ) / (P : ℝ) + 2) * ((Q : ℝ) / (M : ℝ))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul hdiff_abs hβ (abs_nonneg _) (by positivity)) (by positivity)
    _ = 4 * Real.pi * ((Q : ℝ) / (P : ℝ) + (Q : ℝ) / (M : ℝ)) := by
          field_simp [hMR.ne', hPR.ne']
          ring

private lemma approx_step3 {N q a Q P r t : ℕ} {β : ℝ}
    (hN : 1 ≤ N) (hq1 : 1 ≤ q) (hP1 : 1 ≤ P) (hM1 : 1 ≤ N / q)
    (hβ : |β| ≤ (Q : ℝ) / ((N / q : ℕ) : ℝ)) :
    let M := N / q
    let α := (t : ℝ) / (r : ℝ) + β
    ‖(∑ n ∈ (Finset.Ioc 0 N).filter (fun n => HMod.hMod n q = a ∧ Nat.Coprime n (q * r)),
          (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * α)) -
        (∑ j ∈ Finset.Icc 1 P,
          E (((gridPt N P j : ℝ) / (q : ℝ)) * β) *
            ∑ n ∈ (Finset.Ioc (gridPt N P (j - 1)) (gridPt N P j)).filter
              (fun n => HMod.hMod n q = a ∧ Nat.Coprime n (q * r)),
              (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * (t : ℝ) / (r : ℝ)))‖ ≤
      8 * Real.pi * ((Q : ℝ) / (P : ℝ) + (Q : ℝ) / (M : ℝ)) * ((M : ℝ) + 1) * Real.log (N : ℝ) := by
  intro M α
  have hS3_part :
      (∑ n ∈ (Finset.Ioc 0 N).filter (fun n => HMod.hMod n q = a ∧ Nat.Coprime n (q * r)),
          (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * α)) =
      ∑ j ∈ Finset.Icc 1 P,
        ∑ n ∈ (Finset.Ioc (gridPt N P (j - 1)) (gridPt N P j)).filter
          (fun n => HMod.hMod n q = a ∧ Nat.Coprime n (q * r)),
          (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * α) := by
    have h := sum_Ioc_partition (gridPt N P) (gridPt_zero N P) (fun i j hij => gridPt_mono N P hij) P
      (fun n => if HMod.hMod n q = a ∧ Nat.Coprime n (q * r) then
        (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * α) else 0)
    rw [gridPt_end N hP1] at h
    simp_rw [Finset.sum_filter]
    exact h.symm
  have hS4_pull :
      (∑ j ∈ Finset.Icc 1 P,
        E (((gridPt N P j : ℝ) / (q : ℝ)) * β) *
          ∑ n ∈ (Finset.Ioc (gridPt N P (j - 1)) (gridPt N P j)).filter
            (fun n => HMod.hMod n q = a ∧ Nat.Coprime n (q * r)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * (t : ℝ) / (r : ℝ))) =
      ∑ j ∈ Finset.Icc 1 P,
        ∑ n ∈ (Finset.Ioc (gridPt N P (j - 1)) (gridPt N P j)).filter
          (fun n => HMod.hMod n q = a ∧ Nat.Coprime n (q * r)),
          (ArithmeticFunction.vonMangoldt n : ℂ) *
            E (((n / q : ℕ) : ℝ) * (t : ℝ) / (r : ℝ)) * E (((gridPt N P j : ℝ) / (q : ℝ)) * β) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hS3_part, hS4_pull, ← Finset.sum_sub_distrib]
  have hpart_real :
      (∑ j ∈ Finset.Icc 1 P,
          ∑ n ∈ (Finset.Ioc (gridPt N P (j - 1)) (gridPt N P j)).filter
            (fun n => HMod.hMod n q = a),
            ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => HMod.hMod n q = a),
          ArithmeticFunction.vonMangoldt n := by
    have h := sum_Ioc_partition_real (gridPt N P) (gridPt_zero N P)
      (fun i j hij => gridPt_mono N P hij) P
      (fun n => if HMod.hMod n q = a then ArithmeticFunction.vonMangoldt n else 0)
    rw [gridPt_end N hP1] at h
    simp_rw [Finset.sum_filter]
    exact h
  have hsum_err :
      ‖∑ j ∈ Finset.Icc 1 P,
          ((∑ n ∈ (Finset.Ioc (gridPt N P (j - 1)) (gridPt N P j)).filter
              (fun n => HMod.hMod n q = a ∧ Nat.Coprime n (q * r)),
              (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * α)) -
            ∑ n ∈ (Finset.Ioc (gridPt N P (j - 1)) (gridPt N P j)).filter
              (fun n => HMod.hMod n q = a ∧ Nat.Coprime n (q * r)),
              (ArithmeticFunction.vonMangoldt n : ℂ) *
                E (((n / q : ℕ) : ℝ) * (t : ℝ) / (r : ℝ)) *
                E (((gridPt N P j : ℝ) / (q : ℝ)) * β))‖ ≤
        (4 * Real.pi * ((Q : ℝ) / (P : ℝ) + (Q : ℝ) / (M : ℝ))) *
          ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => HMod.hMod n q = a),
            ArithmeticFunction.vonMangoldt n := by
    rw [← hpart_real, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    calc
      _ ≤ ∑ n ∈ (Finset.Ioc (gridPt N P (j - 1)) (gridPt N P j)).filter
            (fun n => HMod.hMod n q = a ∧ Nat.Coprime n (q * r)),
            ‖(ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * α) -
              (ArithmeticFunction.vonMangoldt n : ℂ) *
                E (((n / q : ℕ) : ℝ) * (t : ℝ) / (r : ℝ)) *
                E (((gridPt N P j : ℝ) / (q : ℝ)) * β)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ (Finset.Ioc (gridPt N P (j - 1)) (gridPt N P j)).filter
            (fun n => HMod.hMod n q = a ∧ Nat.Coprime n (q * r)),
            (4 * Real.pi * ((Q : ℝ) / (P : ℝ) + (Q : ℝ) / (M : ℝ))) *
              ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnI := (Finset.mem_filter.mp hn).1
          have hsplit : E (((n / q : ℕ) : ℝ) * α) =
              E (((n / q : ℕ) : ℝ) * (t : ℝ) / (r : ℝ)) * E (((n / q : ℕ) : ℝ) * β) := by
            dsimp only [α]
            rw [← E_add]
            congr 1
            ring
          have hfac :
              (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * α) -
                (ArithmeticFunction.vonMangoldt n : ℂ) *
                  E (((n / q : ℕ) : ℝ) * (t : ℝ) / (r : ℝ)) *
                  E (((gridPt N P j : ℝ) / (q : ℝ)) * β) =
              (ArithmeticFunction.vonMangoldt n : ℂ) *
                E (((n / q : ℕ) : ℝ) * (t : ℝ) / (r : ℝ)) *
                (E (((n / q : ℕ) : ℝ) * β) - E (((gridPt N P j : ℝ) / (q : ℝ)) * β)) := by
            rw [hsplit]; ring
          rw [hfac, norm_mul, norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_comm]
          exact mul_le_mul_of_nonneg_right (approx_phase_var hq1 hP1 hM1 hj hnI hβ)
            ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ ∑ n ∈ (Finset.Ioc (gridPt N P (j - 1)) (gridPt N P j)).filter
            (fun n => HMod.hMod n q = a),
            (4 * Real.pi * ((Q : ℝ) / (P : ℝ) + (Q : ℝ) / (M : ℝ))) *
              ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
            mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg)
          intro n hn
          have h := Finset.mem_filter.mp hn
          exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩
  have hvm_ap_sum :
      (∑ n ∈ (Finset.Ioc 0 N).filter (fun n => HMod.hMod n q = a),
          ArithmeticFunction.vonMangoldt n) ≤ ((M : ℝ) + 1) * Real.log (N : ℝ) := by
    have hcard_le : ((Finset.Ioc 0 N).filter (fun n => HMod.hMod n q = a)).card ≤ M + 1 := by
      have hsub : (Finset.Ioc 0 N).filter (fun n => HMod.hMod n q = a) ⊆
          (Finset.range (M + 1)).image (fun k => q * k + a) := by
        intro n hn
        obtain ⟨hnI, hnmod⟩ := Finset.mem_filter.mp hn
        have hnN : n ≤ N := (Finset.mem_Ioc.mp hnI).2
        have hdiv_le : n / q ≤ M := Nat.div_le_div_right hnN
        refine Finset.mem_image.mpr ⟨n / q, Finset.mem_range.mpr (by omega), ?_⟩
        have := Nat.div_add_mod n q
        rw [hnmod] at this
        exact this
      exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
    calc
      (∑ n ∈ (Finset.Ioc 0 N).filter (fun n => HMod.hMod n q = a),
          ArithmeticFunction.vonMangoldt n)
          ≤ ∑ _n ∈ (Finset.Ioc 0 N).filter (fun n => HMod.hMod n q = a), Real.log (N : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            obtain ⟨hn0, hnN⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
            exact (ArithmeticFunction.vonMangoldt_le_log).trans
              (Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hnN))
      _ = (((Finset.Ioc 0 N).filter (fun n => HMod.hMod n q = a)).card : ℝ) * Real.log (N : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((M : ℝ) + 1) * Real.log (N : ℝ) := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le)
              (Real.log_nonneg (by exact_mod_cast hN))
  have hcoeff_nn : 0 ≤ 4 * Real.pi * ((Q : ℝ) / (P : ℝ) + (Q : ℝ) / (M : ℝ)) := by positivity
  calc
    _ ≤ (4 * Real.pi * ((Q : ℝ) / (P : ℝ) + (Q : ℝ) / (M : ℝ))) * (((M : ℝ) + 1) * Real.log (N : ℝ)) :=
          hsum_err.trans (mul_le_mul_of_nonneg_left hvm_ap_sum hcoeff_nn)
    _ ≤ 8 * Real.pi * ((Q : ℝ) / (P : ℝ) + (Q : ℝ) / (M : ℝ)) * ((M : ℝ) + 1) * Real.log (N : ℝ) := by
          have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
          have hnn : 0 ≤ Real.pi * ((Q : ℝ) / (P : ℝ) + (Q : ℝ) / (M : ℝ)) * ((M : ℝ) + 1) * Real.log (N : ℝ) := by
            positivity
          linarith

private lemma approx_step4 {N q a Q P r t : ℕ} {β : ℝ}
    (hq1 : 1 ≤ q) (ha_lt : a < q) (hr1 : 1 ≤ r) (hrQ : r ≤ Q) :
    ‖(∑ j ∈ Finset.Icc 1 P,
          E (((gridPt N P j : ℝ) / (q : ℝ)) * β) *
            ∑ n ∈ (Finset.Ioc (gridPt N P (j - 1)) (gridPt N P j)).filter
              (fun n => HMod.hMod n q = a ∧ Nat.Coprime n (q * r)),
              (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * (t : ℝ) / (r : ℝ))) -
        ((localSum q a r t / ((q * r).totient : ℂ)) *
          ∑ j ∈ Finset.Icc 1 P,
            (((gridPt N P j : ℝ) - (gridPt N P (j - 1) : ℝ) : ℝ) : ℂ) *
              E (((gridPt N P j : ℝ) / (q : ℝ)) * β))‖ ≤
      2 * (Q : ℝ) *
        ∑ j ∈ Finset.Icc 1 P,
          (OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) (q * r) : ℝ) := by
  let Sset := (Finset.range r).filter (fun s => Nat.Coprime (q * s + a) (q * r))
  have hS4_rw :
      (∑ j ∈ Finset.Icc 1 P,
        E (((gridPt N P j : ℝ) / (q : ℝ)) * β) *
          ∑ n ∈ (Finset.Ioc (gridPt N P (j - 1)) (gridPt N P j)).filter
            (fun n => HMod.hMod n q = a ∧ Nat.Coprime n (q * r)),
            (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * (t : ℝ) / (r : ℝ))) =
      ∑ j ∈ Finset.Icc 1 P,
        E (((gridPt N P j : ℝ) / (q : ℝ)) * β) *
          ∑ s ∈ Sset, E ((s : ℝ) * (t : ℝ) / (r : ℝ)) *
            ((OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt (gridPt N P j) (q * r) (q * s + a) -
              OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt (gridPt N P (j - 1)) (q * r) (q * s + a) : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [inner_block_split hq1 ha_lt hr1]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    exact congrArg Complex.ofReal
      (residue_slice_eq_sub _ _ _ _ (gridPt_mono N P (Nat.sub_le j 1)))
  have hS5_rw :
      ((localSum q a r t / ((q * r).totient : ℂ)) *
        ∑ j ∈ Finset.Icc 1 P,
          (((gridPt N P j : ℝ) - (gridPt N P (j - 1) : ℝ) : ℝ) : ℂ) *
            E (((gridPt N P j : ℝ) / (q : ℝ)) * β)) =
      ∑ j ∈ Finset.Icc 1 P,
        E (((gridPt N P j : ℝ) / (q : ℝ)) * β) *
          ∑ s ∈ Sset, E ((s : ℝ) * (t : ℝ) / (r : ℝ)) *
            ((((gridPt N P j : ℝ) - (gridPt N P (j - 1) : ℝ)) / ((q * r).totient : ℝ) : ℝ) : ℂ) := by
    unfold localSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast]
    ring
  rw [hS4_rw, hS5_rw, ← Finset.sum_sub_distrib]
  have hblock_err : ∀ j ∈ Finset.Icc 1 P,
      ‖E (((gridPt N P j : ℝ) / (q : ℝ)) * β) *
          (∑ s ∈ Sset, E ((s : ℝ) * (t : ℝ) / (r : ℝ)) *
            ((OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt (gridPt N P j) (q * r) (q * s + a) -
              OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt (gridPt N P (j - 1)) (q * r) (q * s + a) : ℝ) : ℂ)) -
        E (((gridPt N P j : ℝ) / (q : ℝ)) * β) *
          (∑ s ∈ Sset, E ((s : ℝ) * (t : ℝ) / (r : ℝ)) *
            ((((gridPt N P j : ℝ) - (gridPt N P (j - 1) : ℝ)) / ((q * r).totient : ℝ) : ℝ) : ℂ))‖ ≤
        (r : ℝ) *
          ((OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) (q * r) : ℝ) +
            (if j = 1 then (0 : ℝ) else
              (OAI.LargePrimeGaps.endpointError (gridPt N P (j - 1) : ℝ) (q * r) : ℝ))) := by
    intro j _
    rw [← mul_sub, norm_mul, norm_E, one_mul, ← Finset.sum_sub_distrib]
    have hterm : ∀ s ∈ Sset,
        ‖E ((s : ℝ) * (t : ℝ) / (r : ℝ)) *
            ((OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt (gridPt N P j) (q * r) (q * s + a) -
              OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt (gridPt N P (j - 1)) (q * r) (q * s + a) : ℝ) : ℂ) -
          E ((s : ℝ) * (t : ℝ) / (r : ℝ)) *
            ((((gridPt N P j : ℝ) - (gridPt N P (j - 1) : ℝ)) / ((q * r).totient : ℝ) : ℝ) : ℂ)‖ ≤
          (OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) (q * r) : ℝ) +
            (if j = 1 then (0 : ℝ) else
              (OAI.LargePrimeGaps.endpointError (gridPt N P (j - 1) : ℝ) (q * r) : ℝ)) := by
      intro s hs
      have hslt : s < r := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
      have hscop : Nat.Coprime (q * s + a) (q * r) := (Finset.mem_filter.mp hs).2
      have hqsa_lt : q * s + a < q * r := by
        have h1 : q * (s + 1) ≤ q * r := Nat.mul_le_mul_left q hslt
        have h2 : q * s + a < q * (s + 1) := by nlinarith
        omega
      rw [← mul_sub, norm_mul, norm_E, one_mul, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      have hsplit :
          (OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt (gridPt N P j) (q * r) (q * s + a) -
            OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt (gridPt N P (j - 1)) (q * r) (q * s + a)) -
            ((gridPt N P j : ℝ) - (gridPt N P (j - 1) : ℝ)) / ((q * r).totient : ℝ) =
          (OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt (gridPt N P j) (q * r) (q * s + a) -
            (gridPt N P j : ℝ) / ((q * r).totient : ℝ)) -
          (OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt (gridPt N P (j - 1)) (q * r) (q * s + a) -
            (gridPt N P (j - 1) : ℝ) / ((q * r).totient : ℝ)) := by ring
      rw [hsplit]
      have hhi := OAI.LargePrimeGaps.endpointClassError_le (gridPt N P j) hqsa_lt hscop
      have hlo : |OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt
          (gridPt N P (j - 1)) (q * r) (q * s + a) -
            (gridPt N P (j - 1) : ℝ) / ((q * r).totient : ℝ)| ≤
          if j = 1 then (0 : ℝ) else
            (OAI.LargePrimeGaps.endpointError (gridPt N P (j - 1) : ℝ) (q * r) : ℝ) := by
        by_cases hj1 : j = 1
        · subst hj1
          rw [ite_eq_left rfl]
          simp [gridPt_zero, OAI.LargePrimeGaps.residuePrefix, OAI.LargePrimeGaps.residueSlice]
        · rw [ite_eq_right hj1]
          exact OAI.LargePrimeGaps.endpointClassError_le (gridPt N P (j - 1)) hqsa_lt hscop
      exact (abs_sub _ _).trans (add_le_add hhi hlo)
    have hcard_S : (Sset.card : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    calc
      _ ≤ ∑ s ∈ Sset,
            ((OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) (q * r) : ℝ) +
              (if j = 1 then (0 : ℝ) else
                (OAI.LargePrimeGaps.endpointError (gridPt N P (j - 1) : ℝ) (q * r) : ℝ))) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = (Sset.card : ℝ) *
            ((OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) (q * r) : ℝ) +
              (if j = 1 then (0 : ℝ) else
                (OAI.LargePrimeGaps.endpointError (gridPt N P (j - 1) : ℝ) (q * r) : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard_S
          (add_nonneg (NNReal.coe_nonneg _) (by split_ifs <;> positivity))
  have hshift_sum :
      (∑ j ∈ Finset.Icc 1 P,
          if j = 1 then (0 : ℝ) else
            (OAI.LargePrimeGaps.endpointError (gridPt N P (j - 1) : ℝ) (q * r) : ℝ)) ≤
        ∑ j ∈ Finset.Icc 1 P,
          (OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) (q * r) : ℝ) := by
    have h1 : (∑ j ∈ Finset.Icc 1 P,
          if j = 1 then (0 : ℝ) else
            (OAI.LargePrimeGaps.endpointError (gridPt N P (j - 1) : ℝ) (q * r) : ℝ)) =
        ∑ j ∈ (Finset.Icc 1 P).filter (fun j => j ≠ 1),
          (OAI.LargePrimeGaps.endpointError (gridPt N P (j - 1) : ℝ) (q * r) : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => by by_cases h : j = 1 <;> simp [h]
    rw [h1]
    have hinj : Set.InjOn (fun j : ℕ => j - 1) ↑((Finset.Icc 1 P).filter (fun j => j ≠ 1)) := by
      intro j1 hj1 j2 hj2 heq
      dsimp only at heq
      have h1' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj1).1).1
      have h2' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj2).1).1
      omega
    have hsub : ((Finset.Icc 1 P).filter (fun j => j ≠ 1)).image (fun j => j - 1) ⊆
        Finset.Icc 1 P := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      have hjI := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
      have hjne := (Finset.mem_filter.mp hj).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_image (f := fun k => (OAI.LargePrimeGaps.endpointError (gridPt N P k : ℝ) (q * r) : ℝ)) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => NNReal.coe_nonneg _
  have hrQ_R : (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hrQ
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 P,
          (r : ℝ) *
            ((OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) (q * r) : ℝ) +
              (if j = 1 then (0 : ℝ) else
                (OAI.LargePrimeGaps.endpointError (gridPt N P (j - 1) : ℝ) (q * r) : ℝ))) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hblock_err)
    _ = (r : ℝ) *
          ((∑ j ∈ Finset.Icc 1 P,
              (OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) (q * r) : ℝ)) +
            (∑ j ∈ Finset.Icc 1 P,
              if j = 1 then (0 : ℝ) else
                (OAI.LargePrimeGaps.endpointError (gridPt N P (j - 1) : ℝ) (q * r) : ℝ))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (Q : ℝ) *
          (2 * ∑ j ∈ Finset.Icc 1 P,
            (OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) (q * r) : ℝ)) := by
        have hnn : 0 ≤ ∑ j ∈ Finset.Icc 1 P,
            (OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) (q * r) : ℝ) :=
          Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
        have hsum2 : (∑ j ∈ Finset.Icc 1 P,
              (OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) (q * r) : ℝ)) +
            (∑ j ∈ Finset.Icc 1 P,
              if j = 1 then (0 : ℝ) else
                (OAI.LargePrimeGaps.endpointError (gridPt N P (j - 1) : ℝ) (q * r) : ℝ)) ≤
            2 * ∑ j ∈ Finset.Icc 1 P,
              (OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) (q * r) : ℝ) := by linarith
        exact mul_le_mul hrQ_R hsum2
          (add_nonneg hnn (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity))
          (Nat.cast_nonneg _)
    _ = _ := by ring

private lemma approx_step5 {N q a Q P r t : ℕ} {β : ℝ}
    (hq1 : 1 ≤ q) (ha_cop : a.Coprime q) (hP1 : 1 ≤ P) (hr1 : 1 ≤ r) (ht_cop : t.Coprime r)
    (hM1 : 1 ≤ N / q) (hβ : |β| ≤ (Q : ℝ) / ((N / q : ℕ) : ℝ)) :
    let M := N / q
    ‖((localSum q a r t / ((q * r).totient : ℂ)) *
          ∑ j ∈ Finset.Icc 1 P,
            (((gridPt N P j : ℝ) - (gridPt N P (j - 1) : ℝ) : ℝ) : ℂ) *
              E (((gridPt N P j : ℝ) / (q : ℝ)) * β)) -
        uFactor q a r t * kerSum M β‖ ≤
      ((q : ℝ) / (q.totient : ℝ)) *
        (8 * Real.pi * ((M : ℝ) * (Q : ℝ) / (P : ℝ) + (Q : ℝ)) + 3) := by
  intro M
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM1
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP1
  have hN_le_2qM : (N : ℝ) ≤ 2 * (q : ℝ) * (M : ℝ) := by
    have h1 : N < q * (M + 1) := by
      have := Nat.div_add_mod N q
      have := Nat.mod_lt N hq1
      dsimp only [M]
      nlinarith
    have h2 : M + 1 ≤ 2 * M := by omega
    exact_mod_cast (show N ≤ 2 * q * M by nlinarith)
  let Gsum : ℂ := ∑ j ∈ Finset.Icc 1 P,
    (((gridPt N P j : ℝ) - (gridPt N P (j - 1) : ℝ) : ℝ) : ℂ) *
      E (((gridPt N P j : ℝ) / (q : ℝ)) * β)
  let Nsum : ℂ := ∑ n ∈ Finset.Ioc 0 N, E (((n / q : ℕ) : ℝ) * β)
  have hfac : ((localSum q a r t / ((q * r).totient : ℂ)) * Gsum) - uFactor q a r t * kerSum M β =
      (uFactor q a r t / (q : ℂ)) * (Gsum - (q : ℂ) * kerSum M β) := by
    unfold uFactor
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    field_simp [hqC]
  change ‖(localSum q a r t / ((q * r).totient : ℂ)) * Gsum - uFactor q a r t * kerSum M β‖ ≤ _
  rw [hfac, norm_mul, norm_div, Complex.norm_natCast]
  have hGN : ‖Gsum - Nsum‖ ≤ 8 * Real.pi * (q : ℝ) * ((M : ℝ) * (Q : ℝ) / (P : ℝ) + (Q : ℝ)) := by
    have hG_part : Gsum = ∑ j ∈ Finset.Icc 1 P,
        ∑ _n ∈ Finset.Ioc (gridPt N P (j - 1)) (gridPt N P j),
          E (((gridPt N P j : ℝ) / (q : ℝ)) * β) := by
      dsimp only [Gsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
      congr 1
      have hle := gridPt_mono N P (Nat.sub_le j 1)
      rw [← Nat.cast_sub hle, Complex.ofReal_natCast]
    have hN_part : Nsum = ∑ j ∈ Finset.Icc 1 P,
        ∑ n ∈ Finset.Ioc (gridPt N P (j - 1)) (gridPt N P j),
          E (((n / q : ℕ) : ℝ) * β) := by
      dsimp only [Nsum]
      have h := sum_Ioc_partition (gridPt N P) (gridPt_zero N P)
        (fun i j hij => gridPt_mono N P hij) P (fun n => E (((n / q : ℕ) : ℝ) * β))
      rw [gridPt_end N hP1] at h
      exact h.symm
    rw [hG_part, hN_part, ← Finset.sum_sub_distrib]
    have hcard_part : (∑ j ∈ Finset.Icc 1 P,
        ((Finset.Ioc (gridPt N P (j - 1)) (gridPt N P j)).card : ℝ)) = (N : ℝ) := by
      have h := sum_Ioc_partition_real (gridPt N P) (gridPt_zero N P)
        (fun i j hij => gridPt_mono N P hij) P (fun _ => (1 : ℝ))
      rw [gridPt_end N hP1] at h
      simpa [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc] using h
    calc
      ‖∑ j ∈ Finset.Icc 1 P,
          ((∑ _n ∈ Finset.Ioc (gridPt N P (j - 1)) (gridPt N P j),
              E (((gridPt N P j : ℝ) / (q : ℝ)) * β)) -
            ∑ n ∈ Finset.Ioc (gridPt N P (j - 1)) (gridPt N P j),
              E (((n / q : ℕ) : ℝ) * β))‖
          ≤ ∑ j ∈ Finset.Icc 1 P,
              ∑ n ∈ Finset.Ioc (gridPt N P (j - 1)) (gridPt N P j),
                ‖E (((gridPt N P j : ℝ) / (q : ℝ)) * β) - E (((n / q : ℕ) : ℝ) * β)‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [← Finset.sum_sub_distrib]
            exact norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 P,
            ∑ _n ∈ Finset.Ioc (gridPt N P (j - 1)) (gridPt N P j),
              (4 * Real.pi * ((Q : ℝ) / (P : ℝ) + (Q : ℝ) / (M : ℝ))) := by
            refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun n hn => ?_
            rw [norm_sub_rev]
            exact approx_phase_var hq1 hP1 hM1 hj hn hβ
      _ = (N : ℝ) * (4 * Real.pi * ((Q : ℝ) / (P : ℝ) + (Q : ℝ) / (M : ℝ))) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            rw [← Finset.sum_mul, hcard_part]
      _ ≤ (2 * (q : ℝ) * (M : ℝ)) * (4 * Real.pi * ((Q : ℝ) / (P : ℝ) + (Q : ℝ) / (M : ℝ))) :=
            mul_le_mul_of_nonneg_right hN_le_2qM (by positivity)
      _ = 8 * Real.pi * (q : ℝ) * ((M : ℝ) * (Q : ℝ) / (P : ℝ) + (Q : ℝ)) := by
            field_simp [hMR.ne', hPR.ne']
            ring
  have hNK : ‖Nsum - (q : ℂ) * kerSum M β‖ ≤ 3 * (q : ℝ) := by
    let Rsum : ℂ := ∑ n ∈ Finset.range (q * M), E (((n / q : ℕ) : ℝ) * β)
    have hR_eq : Rsum = (q : ℂ) * ∑ k ∈ Finset.range M, E ((k : ℝ) * β) := by
      dsimp only [Rsum]
      have hbij : (Finset.range M ×ˢ Finset.range q).image (fun p => q * p.1 + p.2) =
          Finset.range (q * M) := by
        ext n
        simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
        constructor
        · rintro ⟨⟨k, rem⟩, ⟨hk, hrem⟩, rfl⟩
          dsimp only
          have h1 : q * (k + 1) ≤ q * M := Nat.mul_le_mul_left q hk
          have h2 : q * k + rem < q * (k + 1) := by nlinarith
          omega
        · intro hn
          refine ⟨(n / q, HMod.hMod n q), ⟨(Nat.div_lt_iff_lt_mul hq1).mpr (by linarith),
            Nat.mod_lt n hq1⟩, ?_⟩
          exact Nat.div_add_mod n q
      have hinj : Set.InjOn (fun p : ℕ × ℕ => q * p.1 + p.2) ↑(Finset.range M ×ˢ Finset.range q) := by
        intro p1 hp1 p2 hp2 heq
        dsimp only at heq
        have h1 : p1.2 < q := Finset.mem_range.mp (Finset.mem_product.mp hp1).2
        have h2 : p2.2 < q := Finset.mem_range.mp (Finset.mem_product.mp hp2).2
        have hfst : p1.1 = p2.1 := by
          have hd1 : (q * p1.1 + p1.2) / q = p1.1 := by
            rw [Nat.mul_add_div hq1, Nat.div_eq_of_lt h1, add_zero]
          have hd2 : (q * p2.1 + p2.2) / q = p2.1 := by
            rw [Nat.mul_add_div hq1, Nat.div_eq_of_lt h2, add_zero]
          rw [← hd1, ← hd2, heq]
        exact Prod.ext hfst (Nat.add_left_cancel (by rwa [hfst] at heq))
      rw [← hbij, Finset.sum_image hinj, Finset.sum_product]
      have hinner : ∀ k ∈ Finset.range M,
          (∑ rem ∈ Finset.range q, E ((((q * k + rem) / q : ℕ) : ℝ) * β)) =
            (q : ℂ) * E ((k : ℝ) * β) := by
        intro k _
        have ht : ∀ rem ∈ Finset.range q,
            E ((((q * k + rem) / q : ℕ) : ℝ) * β) = E ((k : ℝ) * β) := by
          intro rem hrem
          rw [Nat.mul_add_div hq1, Nat.div_eq_of_lt (Finset.mem_range.mp hrem), add_zero]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    have hRK : ‖Rsum - (q : ℂ) * kerSum M β‖ ≤ (q : ℝ) := by
      rw [hR_eq, kerSum, Finset.sum_range_succ, mul_add]
      have hsub : (q : ℂ) * (∑ x ∈ Finset.range M, E ((x : ℝ) * β)) -
          ((q : ℂ) * (∑ x ∈ Finset.range M, E ((x : ℝ) * β)) + (q : ℂ) * E ((M : ℝ) * β)) =
          -((q : ℂ) * E ((M : ℝ) * β)) := by ring
      rw [hsub, norm_neg, norm_mul, norm_E, mul_one, Complex.norm_natCast]
    have hNR_diff : ‖Nsum - Rsum‖ ≤ 2 * (q : ℝ) := by
      have hqM_le : q * M ≤ N := Nat.mul_div_le N q
      have hqM_pos : 0 < q * M := Nat.mul_pos hq1 hM1
      have hIoc_split : Finset.Ioc 0 N = Finset.Ico 1 (q * M) ∪ Finset.Icc (q * M) N := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]; omega
      have hIoc_disj : Disjoint (Finset.Ico 1 (q * M)) (Finset.Icc (q * M) N) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
      have hR_split : Finset.range (q * M) = insert 0 (Finset.Ico 1 (q * M)) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have h0not : 0 ∉ Finset.Ico 1 (q * M) := by simp
      dsimp only [Nsum, Rsum]
      rw [hIoc_split, Finset.sum_union hIoc_disj, hR_split, Finset.sum_insert h0not]
      have hsub :
          ((∑ x ∈ Finset.Ico 1 (q * M), E (((x / q : ℕ) : ℝ) * β)) +
            ∑ x ∈ Finset.Icc (q * M) N, E (((x / q : ℕ) : ℝ) * β)) -
          (E (((0 / q : ℕ) : ℝ) * β) + ∑ x ∈ Finset.Ico 1 (q * M), E (((x / q : ℕ) : ℝ) * β)) =
          (∑ x ∈ Finset.Icc (q * M) N, E (((x / q : ℕ) : ℝ) * β)) - 1 := by
        simp only [Nat.zero_div, Nat.cast_zero, zero_mul, E_zero]
        ring
      rw [hsub]
      have htail_le : ‖∑ x ∈ Finset.Icc (q * M) N, E (((x / q : ℕ) : ℝ) * β)‖ ≤ (q : ℝ) := by
        calc
          _ ≤ ∑ x ∈ Finset.Icc (q * M) N, ‖E (((x / q : ℕ) : ℝ) * β)‖ := norm_sum_le _ _
          _ = ((Finset.Icc (q * M) N).card : ℝ) := by
                simp [norm_E, Finset.sum_const, nsmul_eq_mul]
          _ ≤ (q : ℝ) := by
                rw [Nat.card_Icc]
                have hlt : N < q * M + q := by
                  have := Nat.div_add_mod N q
                  have := Nat.mod_lt N hq1
                  dsimp only [M]
                  omega
                exact_mod_cast (by omega : N + 1 - q * M ≤ q)
      have h1_le_q : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      calc
        ‖(∑ x ∈ Finset.Icc (q * M) N, E (((x / q : ℕ) : ℝ) * β)) - 1‖
            ≤ ‖∑ x ∈ Finset.Icc (q * M) N, E (((x / q : ℕ) : ℝ) * β)‖ + ‖(1 : ℂ)‖ :=
              norm_sub_le _ _
        _ ≤ (q : ℝ) + 1 := by rw [norm_one]; linarith
        _ ≤ 2 * (q : ℝ) := by linarith
    calc
      ‖Nsum - (q : ℂ) * kerSum M β‖ = ‖(Nsum - Rsum) + (Rsum - (q : ℂ) * kerSum M β)‖ := by ring_nf
      _ ≤ ‖Nsum - Rsum‖ + ‖Rsum - (q : ℂ) * kerSum M β‖ := norm_add_le _ _
      _ ≤ 2 * (q : ℝ) + (q : ℝ) := add_le_add hNR_diff hRK
      _ = 3 * (q : ℝ) := by ring
  have hGK : ‖Gsum - (q : ℂ) * kerSum M β‖ ≤
      (q : ℝ) * (8 * Real.pi * ((M : ℝ) * (Q : ℝ) / (P : ℝ) + (Q : ℝ)) + 3) := by
    calc
      ‖Gsum - (q : ℂ) * kerSum M β‖ = ‖(Gsum - Nsum) + (Nsum - (q : ℂ) * kerSum M β)‖ := by ring_nf
      _ ≤ ‖Gsum - Nsum‖ + ‖Nsum - (q : ℂ) * kerSum M β‖ := norm_add_le _ _
      _ ≤ 8 * Real.pi * (q : ℝ) * ((M : ℝ) * (Q : ℝ) / (P : ℝ) + (Q : ℝ)) + 3 * (q : ℝ) := by
            exact add_le_add hGN hNK
      _ = (q : ℝ) * (8 * Real.pi * ((M : ℝ) * (Q : ℝ) / (P : ℝ) + (Q : ℝ)) + 3) := by ring
  have hu_le : ‖uFactor q a r t‖ / (q : ℝ) ≤ ((q : ℝ) / (q.totient : ℝ)) / (q : ℝ) :=
    div_le_div_of_nonneg_right (norm_uFactor_le hq1 hr1 ha_cop ht_cop) hqR.le
  calc
    ‖uFactor q a r t‖ / (q : ℝ) * ‖Gsum - (q : ℂ) * kerSum M β‖
        ≤ (((q : ℝ) / (q.totient : ℝ)) / (q : ℝ)) *
            ((q : ℝ) * (8 * Real.pi * ((M : ℝ) * (Q : ℝ) / (P : ℝ) + (Q : ℝ)) + 3)) :=
          mul_le_mul hu_le hGK (norm_nonneg _) (by positivity)
    _ = ((q : ℝ) / (q.totient : ℝ)) *
          (8 * Real.pi * ((M : ℝ) * (Q : ℝ) / (P : ℝ) + (Q : ℝ)) + 3) := by
          field_simp [hqR.ne']

private lemma pointwise_major_approx
    {N q a Q P r t : ℕ} {β : ℝ}
    (hN : 16 ≤ N) (hq3 : 3 ≤ q) (hqN : q ≤ N) (ha_lt : a < q) (ha_cop : a.Coprime q)
    (hP1 : 1 ≤ P) (hr1 : 1 ≤ r) (hrQ : r ≤ Q) (ht_cop : t.Coprime r)
    (hqrN : q * r ≤ N) (hM1 : 1 ≤ N / q)
    (hβ : |β| ≤ (Q : ℝ) / ((N / q : ℕ) : ℝ)) :
    let M := N / q
    ‖apSum q a M ((t : ℝ) / (r : ℝ) + β) - uFactor q a r t * kerSum M β‖ ≤
      4 * Real.sqrt ((2 * N : ℕ) : ℝ) * Real.log ((2 * N : ℕ) : ℝ) +
      2 * Real.log ((2 * N : ℕ) : ℝ) +
      (Nat.log 2 N : ℝ) * Real.log (N : ℝ) +
      8 * Real.pi * ((Q : ℝ) / (P : ℝ) + (Q : ℝ) / (M : ℝ)) * ((M : ℝ) + 1) * Real.log (N : ℝ) +
      2 * (Q : ℝ) * (∑ j ∈ Finset.Icc 1 P, (OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) (q * r) : ℝ)) +
      ((q : ℝ) / (q.totient : ℝ)) *
        (8 * Real.pi * ((M : ℝ) * (Q : ℝ) / (P : ℝ) + (Q : ℝ)) + 3) := by
  intro M
  have hq1 : 1 ≤ q := by omega
  let α : ℝ := (t : ℝ) / (r : ℝ) + β
  let S0 : ℂ := apSum q a M α
  let S1 : ℂ := ∑ k ∈ Finset.range (M + 1),
    (ArithmeticFunction.vonMangoldt (q * k + a) : ℂ) * E ((k : ℝ) * α)
  let S2 : ℂ := ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => HMod.hMod n q = a),
    (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * α)
  let S3 : ℂ := ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => HMod.hMod n q = a ∧ Nat.Coprime n (q * r)),
    (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * α)
  let S4 : ℂ := ∑ j ∈ Finset.Icc 1 P,
    E (((gridPt N P j : ℝ) / (q : ℝ)) * β) *
      ∑ n ∈ (Finset.Ioc (gridPt N P (j - 1)) (gridPt N P j)).filter
        (fun n => HMod.hMod n q = a ∧ Nat.Coprime n (q * r)),
        (ArithmeticFunction.vonMangoldt n : ℂ) * E (((n / q : ℕ) : ℝ) * (t : ℝ) / (r : ℝ))
  let S5 : ℂ := (localSum q a r t / ((q * r).totient : ℂ)) *
    ∑ j ∈ Finset.Icc 1 P,
      (((gridPt N P j : ℝ) - (gridPt N P (j - 1) : ℝ) : ℝ) : ℂ) *
        E (((gridPt N P j : ℝ) / (q : ℝ)) * β)
  have h0 : ‖S0 - S1‖ ≤ 4 * Real.sqrt ((2 * N : ℕ) : ℝ) * Real.log ((2 * N : ℕ) : ℝ) :=
    approx_step0 hN hq3 hqN ha_lt ha_cop
  have h1 : ‖S1 - S2‖ ≤ 2 * Real.log ((2 * N : ℕ) : ℝ) :=
    approx_step1 hN hq3 hqN ha_lt ha_cop
  have h2 : ‖S2 - S3‖ ≤ (Nat.log 2 N : ℝ) * Real.log (N : ℝ) :=
    approx_step2 hq1 hr1 hqrN
  have h3 : ‖S3 - S4‖ ≤
      8 * Real.pi * ((Q : ℝ) / (P : ℝ) + (Q : ℝ) / (M : ℝ)) * ((M : ℝ) + 1) * Real.log (N : ℝ) :=
    approx_step3 (by omega) hq1 hP1 hM1 hβ
  have h4 : ‖S4 - S5‖ ≤
      2 * (Q : ℝ) *
        ∑ j ∈ Finset.Icc 1 P, (OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) (q * r) : ℝ) :=
    approx_step4 hq1 ha_lt hr1 hrQ
  have h5 : ‖S5 - uFactor q a r t * kerSum M β‖ ≤
      ((q : ℝ) / (q.totient : ℝ)) *
        (8 * Real.pi * ((M : ℝ) * (Q : ℝ) / (P : ℝ) + (Q : ℝ)) + 3) :=
    approx_step5 hq1 ha_cop hP1 hr1 ht_cop hM1 hβ
  have htri : ‖S0 - uFactor q a r t * kerSum M β‖ ≤
      ‖S0 - S1‖ + ‖S1 - S2‖ + ‖S2 - S3‖ + ‖S3 - S4‖ + ‖S4 - S5‖ +
        ‖S5 - uFactor q a r t * kerSum M β‖ := by
    have h02 : ‖S0 - S2‖ ≤ ‖S0 - S1‖ + ‖S1 - S2‖ := by
      simpa using norm_add_le (S0 - S1) (S1 - S2)
    have h03 : ‖S0 - S3‖ ≤ ‖S0 - S2‖ + ‖S2 - S3‖ := by
      simpa using norm_add_le (S0 - S2) (S2 - S3)
    have h04 : ‖S0 - S4‖ ≤ ‖S0 - S3‖ + ‖S3 - S4‖ := by
      simpa using norm_add_le (S0 - S3) (S3 - S4)
    have h05 : ‖S0 - S5‖ ≤ ‖S0 - S4‖ + ‖S4 - S5‖ := by
      simpa using norm_add_le (S0 - S4) (S4 - S5)
    have h06 : ‖S0 - uFactor q a r t * kerSum M β‖ ≤ ‖S0 - S5‖ + ‖S5 - uFactor q a r t * kerSum M β‖ := by
      simpa using norm_add_le (S0 - S5) (S5 - uFactor q a r t * kerSum M β)
    linarith
  linarith

/-! ### Section 6: BV Markov bound and main theorem assembly -/

private lemma eventually_const_mul_log_pow_le_sqrt (C : ℝ) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, C * (Real.log (N : ℝ)) ^ d ≤ Real.sqrt (N : ℝ) := by
  have h0 : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ d / (N : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      ((isLittleO_log_rpow_rpow_atTop (d : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h1 : Tendsto (fun N : ℕ => (max C 1) * ((Real.log (N : ℝ)) ^ d / (N : ℝ) ^ (1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    simpa using h0.const_mul (max C 1)
  filter_upwards [eventually_ge_atTop (4 : ℕ), h1.eventually_lt_const zero_lt_one] with N hN hlt
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  rw [← Real.sqrt_eq_rpow] at hlt
  have h2 : (max C 1) * (Real.log (N : ℝ)) ^ d < Real.sqrt (N : ℝ) := by
    have := (div_lt_iff₀ hsqrt_pos).mp (by rwa [← mul_div_assoc] at hlt)
    linarith
  have hlog_nn : 0 ≤ (Real.log (N : ℝ)) ^ d :=
    pow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) d
  have hC : C * (Real.log (N : ℝ)) ^ d ≤ (max C 1) * (Real.log (N : ℝ)) ^ d :=
    mul_le_mul_of_nonneg_right (le_max_left C 1) hlog_nn
  linarith

private lemma eventually_const_le_log_pow (C : ℝ) (d : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ N : ℕ in atTop, C ≤ (Real.log (N : ℝ)) ^ d := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ d) atTop atTop :=
    (tendsto_pow_atTop (by omega : d ≠ 0)).comp hlog
  exact hpow.eventually_ge_atTop C

private lemma bv_grid_bound
    {K G ABV bNat B N Q0 Q P j : ℕ} {bBV MBV x0BV : ℝ}
    (hbBV_pos : 0 < bBV) (hMBV_pos : 0 < MBV) (hx0BV : 1 < x0BV)
    (hb_le : bBV ≤ (bNat : ℝ)) (hB_eq : B = K + G + bNat + 5)
    (hBV : ∀ x : ℝ, x0BV ≤ x →
      (∑ D ∈ Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ) * (Real.log x) ^ (-bBV)⌋₊,
        (OAI.LargePrimeGaps.endpointError x D : ℝ)) ≤ MBV * x * (Real.log x) ^ (-(ABV : ℝ)))
    (hN100 : 100 ≤ N) (hL : 2 ≤ Real.log (N : ℝ))
    (hC_bv : 4 * (4 : ℝ) ^ (K + G) ≤ (Real.log (N : ℝ)) ^ 5)
    (hP_sqrt : 2 * (4 : ℝ) ^ G * (Real.log (N : ℝ)) ^ G ≤ Real.sqrt (N : ℝ))
    (hx0_sqrt : 2 * x0BV * (4 : ℝ) ^ G * (Real.log (N : ℝ)) ^ G ≤ Real.sqrt (N : ℝ))
    (hQ0_bound : (Q0 : ℝ) * (Real.log (N : ℝ)) ^ B ≤ Real.sqrt (N : ℝ))
    (hP1 : 1 ≤ P)
    (hQ_ub : (Q : ℝ) ≤ (4 : ℝ) ^ K * (Real.log (N : ℝ)) ^ K)
    (hP_ub : (P : ℝ) ≤ (4 : ℝ) ^ G * (Real.log (N : ℝ)) ^ G)
    (hj : j ∈ Finset.Icc 1 P) :
    (∑ D ∈ Finset.Icc 1 (Q0 * Q),
        (OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) D : ℝ)) ≤
      MBV * (2 : ℝ) ^ ABV * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(ABV : ℝ)) := by
  have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith only [hL]
  have hLpos : (0 : ℝ) < Real.log (N : ℝ) := by linarith only [hL]
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith only [hN1R]
  have hsqrtN_pos : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hsqrtN_le_N : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    rw [Real.sqrt_le_left hNpos.le]; nlinarith only [hN1R]
  have hQP_le_sqrt : 2 * (P : ℝ) ≤ Real.sqrt (N : ℝ) := by linarith only [hP_ub, hP_sqrt]
  have h2P_le_N : 2 * P ≤ N := by
    have : 2 * (P : ℝ) ≤ (N : ℝ) := hQP_le_sqrt.trans hsqrtN_le_N
    exact_mod_cast this
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjP : j ≤ P := (Finset.mem_Icc.mp hj).2
  let xj : ℕ := gridPt N P j
  have hxj_le_N : xj ≤ N := (gridPt_mono N P hjP).trans_eq (gridPt_end N hP1)
  have hxj_ge_div : N / P ≤ xj := Nat.div_le_div_right (Nat.le_mul_of_pos_left N hj1)
  have hxj_ge_half : (N : ℝ) / (2 * (P : ℝ)) ≤ (xj : ℝ) := by
    have h1 : (N : ℝ) / (P : ℝ) - 1 ≤ ((N / P : ℕ) : ℝ) := by
      have hlt : N < (N / P + 1) * P := by
        have hdm := Nat.div_add_mod N P
        have hml := Nat.mod_lt N hP1
        nlinarith only [hdm, hml]
      have hltR : (N : ℝ) ≤ (((N / P : ℕ) : ℝ) + 1) * (P : ℝ) := by exact_mod_cast hlt.le
      have hPR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
      rw [sub_le_iff_le_add, div_le_iff₀ hPR]
      exact hltR
    have h2 : (1 : ℝ) ≤ (N : ℝ) / (2 * (P : ℝ)) := by
      rw [one_le_div (by positivity : (0 : ℝ) < 2 * (P : ℝ))]
      exact_mod_cast h2P_le_N
    have h3 : (N : ℝ) / (2 * (P : ℝ)) = (N : ℝ) / (P : ℝ) - (N : ℝ) / (2 * (P : ℝ)) := by ring
    have h4 : ((N / P : ℕ) : ℝ) ≤ (xj : ℝ) := by exact_mod_cast hxj_ge_div
    linarith only [h1, h2, h3, h4]
  have hxj_ge_sqrt : Real.sqrt (N : ℝ) ≤ (xj : ℝ) := by
    have h1 : (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := (Real.mul_self_sqrt hNpos.le).symm
    have h2 : Real.sqrt (N : ℝ) ≤ (N : ℝ) / (2 * (P : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (P : ℝ))]
      calc
        Real.sqrt (N : ℝ) * (2 * (P : ℝ)) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
          mul_le_mul_of_nonneg_left hQP_le_sqrt hsqrtN_pos.le
        _ = (N : ℝ) := h1.symm
    linarith only [h2, hxj_ge_half]
  have hxj_ge_x0 : x0BV ≤ (xj : ℝ) := by
    have h1 : x0BV ≤ (N : ℝ) / (2 * (P : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (P : ℝ))]
      have hx0_pos : 0 < x0BV := by linarith only [hx0BV]
      have h2 : x0BV * (2 * (P : ℝ)) ≤ Real.sqrt (N : ℝ) := by
        calc
          x0BV * (2 * (P : ℝ)) ≤ x0BV * (2 * ((4 : ℝ) ^ G * (Real.log (N : ℝ)) ^ G)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hP_ub]) hx0_pos.le
          _ = 2 * x0BV * (4 : ℝ) ^ G * (Real.log (N : ℝ)) ^ G := by ring
          _ ≤ Real.sqrt (N : ℝ) := hx0_sqrt
      exact h2.trans hsqrtN_le_N
    linarith only [h1, hxj_ge_half]
  have hxj_pos : (0 : ℝ) < (xj : ℝ) := lt_of_lt_of_le hsqrtN_pos hxj_ge_sqrt
  have hlog_xj_ge : Real.log (N : ℝ) / 2 ≤ Real.log (xj : ℝ) := by
    rw [← Real.log_sqrt hNpos.le]
    exact Real.log_le_log hsqrtN_pos hxj_ge_sqrt
  have hlog_xj_le : Real.log (xj : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hxj_pos (by exact_mod_cast hxj_le_N)
  have hlog_xj_pos : 0 < Real.log (xj : ℝ) := by linarith only [hL, hlog_xj_ge]
  have hQ0Q_le_bv : Q0 * Q ≤ ⌊(xj : ℝ) ^ (1 / 2 : ℝ) * (Real.log (xj : ℝ)) ^ (-bBV)⌋₊ := by
    refine Nat.le_floor ?_
    rw [← Real.sqrt_eq_rpow]
    have hsqrt_xj : Real.sqrt (N : ℝ) / Real.sqrt (2 * (P : ℝ)) ≤ Real.sqrt (xj : ℝ) := by
      rw [← Real.sqrt_div hNpos.le]
      exact Real.sqrt_le_sqrt hxj_ge_half
    have hsqrt2P : Real.sqrt (2 * (P : ℝ)) ≤ 2 * (4 : ℝ) ^ G * (Real.log (N : ℝ)) ^ G := by
      have h4G : (1 : ℝ) ≤ (4 : ℝ) ^ G := one_le_pow₀ (by norm_num)
      have hLG : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ G := one_le_pow₀ hL1
      have hge1 : (1 : ℝ) ≤ 2 * (4 : ℝ) ^ G * (Real.log (N : ℝ)) ^ G := by
        nlinarith only [h4G, hLG]
      have hle : 2 * (P : ℝ) ≤ 2 * (4 : ℝ) ^ G * (Real.log (N : ℝ)) ^ G := by linarith only [hP_ub]
      rw [Real.sqrt_le_left (by linarith only [hge1])]
      nlinarith only [hge1, hle]
    have hlog_inv : ((Real.log (N : ℝ)) ^ bNat)⁻¹ ≤ (Real.log (xj : ℝ)) ^ (-bBV) := by
      rw [Real.rpow_neg hlog_xj_pos.le,
        inv_le_inv₀ (pow_pos hLpos bNat) (Real.rpow_pos_of_pos hlog_xj_pos bBV)]
      calc
        (Real.log (xj : ℝ)) ^ bBV ≤ (Real.log (N : ℝ)) ^ bBV :=
          Real.rpow_le_rpow hlog_xj_pos.le hlog_xj_le hbBV_pos.le
        _ ≤ (Real.log (N : ℝ)) ^ (bNat : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hb_le
        _ = (Real.log (N : ℝ)) ^ bNat := Real.rpow_natCast _ _
    have hQ0_le : (Q0 : ℝ) ≤ Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ B :=
      (le_div_iff₀ (pow_pos hLpos B)).mpr hQ0_bound
    push_cast
    have hprod_le : (Q0 : ℝ) * (Q : ℝ) ≤
        (Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ B) * ((4 : ℝ) ^ K * (Real.log (N : ℝ)) ^ K) :=
      mul_le_mul hQ0_le hQ_ub (Nat.cast_nonneg _) (by positivity)
    have hBsplit : (Real.log (N : ℝ)) ^ B =
        (Real.log (N : ℝ)) ^ K * (Real.log (N : ℝ)) ^ G * (Real.log (N : ℝ)) ^ bNat *
          (Real.log (N : ℝ)) ^ 5 := by
      rw [hB_eq, ← pow_add, ← pow_add, ← pow_add]
    have hdenom_cmp :
        (Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ B) * ((4 : ℝ) ^ K * (Real.log (N : ℝ)) ^ K) ≤
          (Real.sqrt (N : ℝ) / (2 * (4 : ℝ) ^ G * (Real.log (N : ℝ)) ^ G)) *
            ((Real.log (N : ℝ)) ^ bNat)⁻¹ := by
      rw [hBsplit]
      have hLK : (Real.log (N : ℝ)) ^ K ≠ 0 := (pow_pos hLpos K).ne'
      have hLG : (Real.log (N : ℝ)) ^ G ≠ 0 := (pow_pos hLpos G).ne'
      have hLb : (Real.log (N : ℝ)) ^ bNat ≠ 0 := (pow_pos hLpos bNat).ne'
      have hL5 : (Real.log (N : ℝ)) ^ 5 ≠ 0 := (pow_pos hLpos 5).ne'
      have h4G : (4 : ℝ) ^ G ≠ 0 := by positivity
      have hlhs :
          (Real.sqrt (N : ℝ) / ((Real.log (N : ℝ)) ^ K * (Real.log (N : ℝ)) ^ G *
              (Real.log (N : ℝ)) ^ bNat * (Real.log (N : ℝ)) ^ 5)) *
            ((4 : ℝ) ^ K * (Real.log (N : ℝ)) ^ K) =
          Real.sqrt (N : ℝ) * (4 : ℝ) ^ K /
            ((Real.log (N : ℝ)) ^ G * (Real.log (N : ℝ)) ^ bNat * (Real.log (N : ℝ)) ^ 5) := by
        field_simp [hLK, hLG, hLb, hL5]
      have hrhs :
          (Real.sqrt (N : ℝ) / (2 * (4 : ℝ) ^ G * (Real.log (N : ℝ)) ^ G)) *
            ((Real.log (N : ℝ)) ^ bNat)⁻¹ =
          Real.sqrt (N : ℝ) /
            (2 * (4 : ℝ) ^ G * (Real.log (N : ℝ)) ^ G * (Real.log (N : ℝ)) ^ bNat) := by
        field_simp [hLG, hLb, h4G]
      rw [hlhs, hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow4 : (4 : ℝ) ^ K * (2 * (4 : ℝ) ^ G) ≤ (Real.log (N : ℝ)) ^ 5 := by
        have h4Knn : (0 : ℝ) ≤ (4 : ℝ) ^ K := by positivity
        have h4Gnn : (0 : ℝ) ≤ (4 : ℝ) ^ G := by positivity
        have h1 : (4 : ℝ) ^ K * (2 * (4 : ℝ) ^ G) = 2 * (4 : ℝ) ^ (K + G) := by
          rw [pow_add]; ring
        have h4KGnn : (0 : ℝ) ≤ (4 : ℝ) ^ (K + G) := by positivity
        linarith only [h1, hC_bv, h4KGnn]
      have hnn : 0 ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ G * (Real.log (N : ℝ)) ^ bNat := by
        positivity
      calc
        Real.sqrt (N : ℝ) * (4 : ℝ) ^ K *
            (2 * (4 : ℝ) ^ G * (Real.log (N : ℝ)) ^ G * (Real.log (N : ℝ)) ^ bNat)
            = (Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ G * (Real.log (N : ℝ)) ^ bNat) *
                ((4 : ℝ) ^ K * (2 * (4 : ℝ) ^ G)) := by ring
        _ ≤ (Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ G * (Real.log (N : ℝ)) ^ bNat) *
              (Real.log (N : ℝ)) ^ 5 := mul_le_mul_of_nonneg_left hpow4 hnn
        _ = Real.sqrt (N : ℝ) *
              ((Real.log (N : ℝ)) ^ G * (Real.log (N : ℝ)) ^ bNat * (Real.log (N : ℝ)) ^ 5) := by ring
    have hsqrt_le : Real.sqrt (N : ℝ) / (2 * (4 : ℝ) ^ G * (Real.log (N : ℝ)) ^ G) ≤
        Real.sqrt (xj : ℝ) :=
      le_trans (div_le_div_of_nonneg_left hsqrtN_pos.le (Real.sqrt_pos.mpr (by positivity)) hsqrt2P)
        hsqrt_xj
    exact (hprod_le.trans hdenom_cmp).trans
      (mul_le_mul hsqrt_le hlog_inv (by positivity) (Real.sqrt_nonneg _))
  have hsub : Finset.Icc 1 (Q0 * Q) ⊆
      Finset.Icc 1 ⌊(xj : ℝ) ^ (1 / 2 : ℝ) * (Real.log (xj : ℝ)) ^ (-bBV)⌋₊ :=
    Finset.Icc_subset_Icc_right hQ0Q_le_bv
  have hbv_xj := hBV (xj : ℝ) hxj_ge_x0
  have hlog_pow : (Real.log (xj : ℝ)) ^ (-(ABV : ℝ)) ≤
      (2 : ℝ) ^ ABV * (Real.log (N : ℝ)) ^ (-(ABV : ℝ)) := by
    calc
      (Real.log (xj : ℝ)) ^ (-(ABV : ℝ))
          ≤ (Real.log (N : ℝ) / 2) ^ (-(ABV : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hlog_xj_ge (by linarith)
      _ = (2 : ℝ) ^ (ABV : ℝ) * (Real.log (N : ℝ)) ^ (-(ABV : ℝ)) := by
            rw [Real.div_rpow hLpos.le (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
      _ = (2 : ℝ) ^ ABV * (Real.log (N : ℝ)) ^ (-(ABV : ℝ)) := by rw [Real.rpow_natCast]
  calc
    (∑ D ∈ Finset.Icc 1 (Q0 * Q),
        (OAI.LargePrimeGaps.endpointError (xj : ℝ) D : ℝ))
        ≤ ∑ D ∈ Finset.Icc 1 ⌊(xj : ℝ) ^ (1 / 2 : ℝ) * (Real.log (xj : ℝ)) ^ (-bBV)⌋₊,
            (OAI.LargePrimeGaps.endpointError (xj : ℝ) D : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => NNReal.coe_nonneg _
    _ ≤ MBV * (xj : ℝ) * (Real.log (xj : ℝ)) ^ (-(ABV : ℝ)) := hbv_xj
    _ ≤ MBV * (N : ℝ) * ((2 : ℝ) ^ ABV * (Real.log (N : ℝ)) ^ (-(ABV : ℝ))) := by
          have hxjR : (xj : ℝ) ≤ (N : ℝ) := by exact_mod_cast hxj_le_N
          exact mul_le_mul (mul_le_mul_of_nonneg_left hxjR hMBV_pos.le) hlog_pow
            (by positivity) (by positivity)
    _ = MBV * (2 : ℝ) ^ ABV * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(ABV : ℝ)) := by ring

private lemma badQ_markov_bound
    {A K G Eneed ABV N Q0 Q P : ℕ} {MBV : ℝ}
    (hABV_eq : ABV = A + Eneed + K + G + 2)
    (hMBV_pos : 0 < MBV) (hN100 : 100 ≤ N) (hL : 2 ≤ Real.log (N : ℝ))
    (hC_markov : (4 : ℝ) ^ (K + G) * MBV * (2 : ℝ) ^ ABV ≤ (Real.log (N : ℝ)) ^ 2)
    (hQ_ub : (Q : ℝ) ≤ (4 : ℝ) ^ K * (Real.log (N : ℝ)) ^ K)
    (hP_ub : (P : ℝ) ≤ (4 : ℝ) ^ G * (Real.log (N : ℝ)) ^ G)
    (hBV_grid : ∀ j ∈ Finset.Icc 1 P,
      (∑ D ∈ Finset.Icc 1 (Q0 * Q),
          (OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) D : ℝ)) ≤
        MBV * (2 : ℝ) ^ ABV * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(ABV : ℝ))) :
    let badVal : ℕ → ℝ := fun q =>
      ∑ r ∈ Finset.Icc 1 Q, ∑ j ∈ Finset.Icc 1 P,
        (OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) (q * r) : ℝ)
    let badQ : Finset ℕ := (Finset.Icc 3 Q0).filter
      (fun q => (N : ℝ) / (Real.log (N : ℝ)) ^ Eneed < (q : ℝ) * badVal q)
    (badQ.card : ℝ) * (Real.log (N : ℝ)) ^ A ≤ (Q0 : ℝ) := by
  intro badVal badQ
  have hLpos : (0 : ℝ) < Real.log (N : ℝ) := by linarith only [hL]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hbadVal_nn : ∀ q : ℕ, 0 ≤ badVal q := fun q =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  have hsum_bad : (∑ q ∈ Finset.Icc 3 Q0, badVal q) ≤
      (Q : ℝ) * (P : ℝ) * (MBV * (2 : ℝ) ^ ABV * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(ABV : ℝ))) := by
    dsimp only [badVal]
    rw [Finset.sum_comm]
    have hinner : ∀ r ∈ Finset.Icc 1 Q,
        (∑ q ∈ Finset.Icc 3 Q0, ∑ j ∈ Finset.Icc 1 P,
            (OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) (q * r) : ℝ)) ≤
          (P : ℝ) * (MBV * (2 : ℝ) ^ ABV * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(ABV : ℝ))) := by
      intro r hr
      have hr1 := (Finset.mem_Icc.mp hr).1
      have hrQ := (Finset.mem_Icc.mp hr).2
      rw [Finset.sum_comm]
      have hj_bound : ∀ j ∈ Finset.Icc 1 P,
          (∑ q ∈ Finset.Icc 3 Q0,
              (OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) (q * r) : ℝ)) ≤
            MBV * (2 : ℝ) ^ ABV * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(ABV : ℝ)) := by
        intro j hj
        have hinj : Set.InjOn (fun q => q * r) ↑(Finset.Icc 3 Q0) := fun q1 _ q2 _ heq =>
          Nat.eq_of_mul_eq_mul_right hr1 heq
        have hsub : (Finset.Icc 3 Q0).image (fun q => q * r) ⊆ Finset.Icc 1 (Q0 * Q) := by
          intro D hD
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hD
          have hq' := Finset.mem_Icc.mp hq
          exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) hr1, Nat.mul_le_mul hq'.2 hrQ⟩
        rw [← Finset.sum_image (f := fun D =>
          (OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) D : ℝ)) hinj]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => NNReal.coe_nonneg _).trans
          (hBV_grid j hj)
      calc
        _ ≤ ∑ _j ∈ Finset.Icc 1 P,
              (MBV * (2 : ℝ) ^ ABV * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(ABV : ℝ))) :=
          Finset.sum_le_sum hj_bound
        _ = (P : ℝ) * (MBV * (2 : ℝ) ^ ABV * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(ABV : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    calc
      _ ≤ ∑ _r ∈ Finset.Icc 1 Q,
            ((P : ℝ) * (MBV * (2 : ℝ) ^ ABV * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(ABV : ℝ)))) :=
        Finset.sum_le_sum hinner
      _ = (Q : ℝ) * ((P : ℝ) * (MBV * (2 : ℝ) ^ ABV * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(ABV : ℝ)))) := by
        simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      _ = _ := by ring
  have hmarkov : (badQ.card : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ Eneed) ≤
      (Q0 : ℝ) * (Q : ℝ) * (P : ℝ) *
        (MBV * (2 : ℝ) ^ ABV * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(ABV : ℝ))) := by
    calc
      (badQ.card : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ Eneed)
          = ∑ _q ∈ badQ, ((N : ℝ) / (Real.log (N : ℝ)) ^ Eneed) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ badQ, (q : ℝ) * badVal q :=
            Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2.le
      _ ≤ ∑ q ∈ Finset.Icc 3 Q0, (q : ℝ) * badVal q :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ =>
              mul_nonneg (Nat.cast_nonneg _) (hbadVal_nn q)
      _ ≤ ∑ q ∈ Finset.Icc 3 Q0, (Q0 : ℝ) * badVal q :=
            Finset.sum_le_sum fun q hq =>
              mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_Icc.mp hq).2) (hbadVal_nn q)
      _ = (Q0 : ℝ) * ∑ q ∈ Finset.Icc 3 Q0, badVal q := (Finset.mul_sum _ _ _).symm
      _ ≤ (Q0 : ℝ) * ((Q : ℝ) * (P : ℝ) *
            (MBV * (2 : ℝ) ^ ABV * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(ABV : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsum_bad (Nat.cast_nonneg _)
      _ = _ := by ring
  have hQP_bound : (Q : ℝ) * (P : ℝ) ≤ (4 : ℝ) ^ (K + G) * (Real.log (N : ℝ)) ^ (K + G) := by
    calc
      (Q : ℝ) * (P : ℝ) ≤ ((4 : ℝ) ^ K * (Real.log (N : ℝ)) ^ K) *
            ((4 : ℝ) ^ G * (Real.log (N : ℝ)) ^ G) :=
          mul_le_mul hQ_ub hP_ub (Nat.cast_nonneg _) (by positivity)
      _ = (4 : ℝ) ^ (K + G) * (Real.log (N : ℝ)) ^ (K + G) := by
          rw [pow_add, pow_add]; ring
  let C_markov : ℝ := (4 : ℝ) ^ (K + G) * MBV * (2 : ℝ) ^ ABV
  have hmarkov2 : (badQ.card : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ Eneed) ≤
      (Q0 : ℝ) * (N : ℝ) * C_markov *
        ((Real.log (N : ℝ)) ^ (K + G) * ((Real.log (N : ℝ)) ^ ABV)⁻¹) := by
    have hABV_eq' : (Real.log (N : ℝ)) ^ (-(ABV : ℝ)) = ((Real.log (N : ℝ)) ^ ABV)⁻¹ := by
      rw [Real.rpow_neg hLpos.le, Real.rpow_natCast]
    have h1 := mul_le_mul_of_nonneg_left hQP_bound (Nat.cast_nonneg Q0)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity :
      0 ≤ MBV * (2 : ℝ) ^ ABV * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(ABV : ℝ)))
    have h3 : (badQ.card : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ Eneed) ≤
        (Q0 : ℝ) * ((4 : ℝ) ^ (K + G) * (Real.log (N : ℝ)) ^ (K + G)) *
          (MBV * (2 : ℝ) ^ ABV * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(ABV : ℝ))) := by
      linarith only [hmarkov, h2]
    rw [hABV_eq'] at h3
    have h4 : (Q0 : ℝ) * ((4 : ℝ) ^ (K + G) * (Real.log (N : ℝ)) ^ (K + G)) *
          (MBV * (2 : ℝ) ^ ABV * (N : ℝ) * ((Real.log (N : ℝ)) ^ ABV)⁻¹) =
        (Q0 : ℝ) * (N : ℝ) * C_markov *
          ((Real.log (N : ℝ)) ^ (K + G) * ((Real.log (N : ℝ)) ^ ABV)⁻¹) := by
      dsimp only [C_markov]; ring
    linarith only [h3, h4]
  have hABV_split : (Real.log (N : ℝ)) ^ ABV =
      (Real.log (N : ℝ)) ^ A * (Real.log (N : ℝ)) ^ Eneed *
        (Real.log (N : ℝ)) ^ (K + G) * (Real.log (N : ℝ)) ^ 2 := by
    rw [hABV_eq, ← pow_add, ← pow_add, ← pow_add]
    congr 1; omega
  have hcancel : (badQ.card : ℝ) * (Real.log (N : ℝ)) ^ A * (Real.log (N : ℝ)) ^ 2 ≤
      (Q0 : ℝ) * C_markov := by
    have hNE : (N : ℝ) / (Real.log (N : ℝ)) ^ Eneed = (N : ℝ) * ((Real.log (N : ℝ)) ^ Eneed)⁻¹ :=
      div_eq_mul_inv _ _
    rw [hNE, hABV_split] at hmarkov2
    have hLA : (Real.log (N : ℝ)) ^ A ≠ 0 := (pow_pos hLpos A).ne'
    have hLE : (Real.log (N : ℝ)) ^ Eneed ≠ 0 := (pow_pos hLpos Eneed).ne'
    have hLKG : (Real.log (N : ℝ)) ^ (K + G) ≠ 0 := (pow_pos hLpos (K + G)).ne'
    have hL2 : (Real.log (N : ℝ)) ^ 2 ≠ 0 := (pow_pos hLpos 2).ne'
    have hmul := mul_le_mul_of_nonneg_right hmarkov2
      (by positivity : 0 ≤ (Real.log (N : ℝ)) ^ Eneed * (Real.log (N : ℝ)) ^ A *
        (Real.log (N : ℝ)) ^ 2 / (N : ℝ))
    have hl : (badQ.card : ℝ) * ((N : ℝ) * ((Real.log (N : ℝ)) ^ Eneed)⁻¹) *
          ((Real.log (N : ℝ)) ^ Eneed * (Real.log (N : ℝ)) ^ A * (Real.log (N : ℝ)) ^ 2 / (N : ℝ)) =
        (badQ.card : ℝ) * (Real.log (N : ℝ)) ^ A * (Real.log (N : ℝ)) ^ 2 := by
      field_simp [hNpos.ne', hLE]
    have hr : (Q0 : ℝ) * (N : ℝ) * C_markov *
          ((Real.log (N : ℝ)) ^ (K + G) *
            ((Real.log (N : ℝ)) ^ A * (Real.log (N : ℝ)) ^ Eneed *
              (Real.log (N : ℝ)) ^ (K + G) * (Real.log (N : ℝ)) ^ 2)⁻¹) *
          ((Real.log (N : ℝ)) ^ Eneed * (Real.log (N : ℝ)) ^ A * (Real.log (N : ℝ)) ^ 2 / (N : ℝ)) =
        (Q0 : ℝ) * C_markov := by
      field_simp [hNpos.ne', hLA, hLE, hLKG, hL2]
    linarith only [hmul, hl, hr]
  have hL2_pos : (0 : ℝ) < (Real.log (N : ℝ)) ^ 2 := pow_pos hLpos 2
  have hQ0_nn : (0 : ℝ) ≤ (Q0 : ℝ) := Nat.cast_nonneg Q0
  nlinarith only [hC_markov, hcancel, hL2_pos, hQ0_nn]

private lemma good_q_unif_bound
    {K G Eneed B N q c r t : ℕ} {β : ℝ}
    (hG_eq : G = 5 * K + 10) (hEneed_eq : Eneed = 5 * K + 10) (hB_ge : 4 * K + 8 ≤ B)
    (hN100 : 100 ≤ N) (hL : 2 ≤ Real.log (N : ℝ))
    (hbig_sqrt : 1000 * (4 : ℝ) ^ (K + G) * (Real.log (N : ℝ)) ^ (5 * K + 15) ≤ Real.sqrt (N : ℝ))
    (hC_unif_P : 1000 * (2 : ℝ) ^ (G - K) ≤ (Real.log (N : ℝ)) ^ 2)
    (hC_4K : 1000 * (4 : ℝ) ^ K ≤ (Real.log (N : ℝ)) ^ 2)
    (hq3 : 3 ≤ q) (hq_le_N : q ≤ N) (hc_lt : c < q) (hc_cop : c.Coprime q)
    (hr1 : 1 ≤ r) (hrQ : r ≤ Nat.log 2 (N + 2) ^ K) (ht_cop : t.Coprime r)
    (hqrN : q * r ≤ N)
    (hM_ge_half : (1 / 2 : ℝ) * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ B ≤ ((N / q : ℕ) : ℝ))
    (hM1 : 1 ≤ N / q)
    (hbad_r : (∑ j ∈ Finset.Icc 1 (Nat.log 2 (N + 2) ^ G),
        (OAI.LargePrimeGaps.endpointError (gridPt N (Nat.log 2 (N + 2) ^ G) j : ℝ) (q * r) : ℝ)) ≤
      2 * ((N / q : ℕ) : ℝ) / (Real.log (N : ℝ)) ^ Eneed)
    (hβ : |β| ≤ ((Nat.log 2 (N + 2) ^ K : ℕ) : ℝ) / ((N / q : ℕ) : ℝ)) :
    let M := N / q
    ‖apSum q c M (center r t + β) - uFactor q c r t * kerSum M β‖ ≤
      (M : ℝ) / (Real.log (N : ℝ)) ^ (4 * K + 5) := by
  intro M
  let Q : ℕ := Nat.log 2 (N + 2) ^ K
  let P : ℕ := Nat.log 2 (N + 2) ^ G
  let Eunif : ℝ := (M : ℝ) / (Real.log (N : ℝ)) ^ (4 * K + 5)
  let C_unif_P : ℝ := (2 : ℝ) ^ (G - K)
  have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith only [hL]
  have hLpos : (0 : ℝ) < Real.log (N : ℝ) := by linarith only [hL]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsqrtN_pos : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hMR : (0 : ℝ) < (M : ℝ) := by linarith only [hM1R]
  have hq1 : 1 ≤ q := by omega
  have hlog2_pos : 1 ≤ Nat.log 2 (N + 2) :=
    Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ N + 2)
  have hQ1 : 1 ≤ Q := Nat.one_le_pow K _ hlog2_pos
  have hP1 : 1 ≤ P := Nat.one_le_pow G _ hlog2_pos
  have hnatlog_ub : (Nat.log 2 (N + 2) : ℝ) ≤ 4 * Real.log (N : ℝ) :=
    nat_log2_le_four_log N (by omega)
  have hnatlog_lb : Real.log (N : ℝ) / 2 ≤ (Nat.log 2 (N + 2) : ℝ) :=
    half_log_le_nat_log2 N (by omega)
  have hQ_ub : (Q : ℝ) ≤ (4 : ℝ) ^ K * (Real.log (N : ℝ)) ^ K := by
    dsimp only [Q]; push_cast
    calc
      (Nat.log 2 (N + 2) : ℝ) ^ K ≤ (4 * Real.log (N : ℝ)) ^ K :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hnatlog_ub K
      _ = (4 : ℝ) ^ K * (Real.log (N : ℝ)) ^ K := mul_pow _ _ _
  have hM_ge_half_sqrt : (1 / 2 : ℝ) * Real.sqrt (N : ℝ) ≤ (M : ℝ) := by
    have hLB : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ B := one_le_pow₀ hL1
    nlinarith only [hM_ge_half, hLB, hsqrtN_pos]
  have hpoly_small : (Real.log (N : ℝ)) ^ (5 * K + 15) * (1000 * (4 : ℝ) ^ (K + G)) ≤
      2 * (M : ℝ) := by
    linarith only [hbig_sqrt, hM_ge_half_sqrt]
  have hq_ratio : (q : ℝ) / (q.totient : ℝ) ≤ 5 * Real.log (N : ℝ) := by
    have h1 := totient_ratio_le q hq1
    have h2 : Nat.log 2 q ≤ Nat.log 2 (N + 2) := Nat.log_mono_right (by omega)
    have h2R : (Nat.log 2 q : ℝ) ≤ 4 * Real.log (N : ℝ) :=
      le_trans (by exact_mod_cast h2) hnatlog_ub
    linarith only [h1, h2R, hL1]
  have hraw := pointwise_major_approx (N := N) (q := q) (a := c) (Q := Q) (P := P)
    (r := r) (t := t) (β := β) (by omega) hq3 hq_le_N hc_lt hc_cop hP1 hr1 hrQ ht_cop
    hqrN hM1 hβ
  dsimp only at hraw
  change ‖apSum q c M (center r t + β) - uFactor q c r t * kerSum M β‖ ≤ _ at hraw
  have hlog2N : Real.log ((2 * N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hsq : ((2 * N : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
      push_cast
      have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
      nlinarith only [hN4]
    calc
      Real.log ((2 * N : ℕ) : ℝ) ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log (by positivity) hsq
      _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow]; ring
  have hpi_le : Real.pi ≤ 4 := by linarith only [Real.pi_lt_four]
  have hQP_ratio : (Q : ℝ) / (P : ℝ) ≤ C_unif_P / (Real.log (N : ℝ)) ^ (4 * K + 10) := by
    have hdiv : (Q : ℝ) / (P : ℝ) = ((Nat.log 2 (N + 2) : ℝ) ^ (G - K))⁻¹ := by
      dsimp only [Q, P]; push_cast
      have hGK : G = K + (G - K) := by omega
      have hne : (Nat.log 2 (N + 2) : ℝ) ≠ 0 := by exact_mod_cast (by omega : Nat.log 2 (N + 2) ≠ 0)
      conv_lhs => rw [hGK, pow_add]
      field_simp [hne]
    rw [hdiv]
    have hGsubK : G - K = 4 * K + 10 := by omega
    have hlb : (Real.log (N : ℝ) / 2) ^ (G - K) ≤ (Nat.log 2 (N + 2) : ℝ) ^ (G - K) :=
      pow_le_pow_left₀ (by positivity) hnatlog_lb (G - K)
    calc
      ((Nat.log 2 (N + 2) : ℝ) ^ (G - K))⁻¹
          ≤ ((Real.log (N : ℝ) / 2) ^ (G - K))⁻¹ := inv_anti₀ (pow_pos (by positivity) _) hlb
      _ = (2 : ℝ) ^ (G - K) / (Real.log (N : ℝ)) ^ (G - K) := by rw [div_pow, inv_div]
      _ = C_unif_P / (Real.log (N : ℝ)) ^ (4 * K + 10) := by dsimp only [C_unif_P]; rw [hGsubK]
  -- Term 1
  have ht1 : 4 * Real.sqrt ((2 * N : ℕ) : ℝ) * Real.log ((2 * N : ℕ) : ℝ) ≤ Eunif / 6 := by
    have hsqrt2N : Real.sqrt ((2 * N : ℕ) : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      push_cast
      rw [Real.sqrt_mul (by norm_num)]
      have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hsn : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
      nlinarith only [h2, hsn]
    have hLB_split : (Real.log (N : ℝ)) ^ (4 * K + 5) * (Real.log (N : ℝ)) ^ 3 ≤
        (Real.log (N : ℝ)) ^ B := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hL1 (by omega)
    have hsqrt_le : Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (4 * K + 5) * (Real.log (N : ℝ)) ^ 3 ≤
        2 * (M : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hLB_split hsqrtN_pos.le
      linarith only [hm, hM_ge_half]
    have hL1_le : 192 * Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 3 := by
      have h4K1 : (1 : ℝ) ≤ (4 : ℝ) ^ K := one_le_pow₀ (by norm_num)
      have h1 : (1000 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by linarith only [hC_4K, h4K1]
      nlinarith only [h1, hLpos]
    have hbound1 : 4 * Real.sqrt ((2 * N : ℕ) : ℝ) * Real.log ((2 * N : ℕ) : ℝ) ≤
        16 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
      have h1 := mul_le_mul hsqrt2N hlog2N (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N)))
        (by positivity)
      linarith only [h1]
    dsimp only [Eunif]
    rw [div_div, le_div_iff₀ (by positivity)]
    calc
      4 * Real.sqrt ((2 * N : ℕ) : ℝ) * Real.log ((2 * N : ℕ) : ℝ) *
          ((Real.log (N : ℝ)) ^ (4 * K + 5) * 6)
          ≤ (16 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) * ((Real.log (N : ℝ)) ^ (4 * K + 5) * 6) :=
            mul_le_mul_of_nonneg_right hbound1 (by positivity)
      _ = (1 / 2 : ℝ) * (Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (4 * K + 5) *
            (192 * Real.log (N : ℝ))) := by ring
      _ ≤ (1 / 2 : ℝ) * (Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (4 * K + 5) *
            (Real.log (N : ℝ)) ^ 3) := by gcongr
      _ ≤ (1 / 2 : ℝ) * (2 * (M : ℝ)) := by gcongr
      _ = (M : ℝ) := by ring
  -- Terms 2 & 3
  have ht23 : 2 * Real.log ((2 * N : ℕ) : ℝ) + (Nat.log 2 N : ℝ) * Real.log (N : ℝ) ≤ Eunif / 6 := by
    have hlogN_le : (Nat.log 2 N : ℝ) ≤ 4 * Real.log (N : ℝ) :=
      le_trans (by exact_mod_cast Nat.log_mono_right (by omega : N ≤ N + 2)) hnatlog_ub
    have hsum_le : 2 * Real.log ((2 * N : ℕ) : ℝ) + (Nat.log 2 N : ℝ) * Real.log (N : ℝ) ≤
        8 * (Real.log (N : ℝ)) ^ 2 := by
      nlinarith only [hlog2N, hlogN_le, hL1]
    dsimp only [Eunif]
    rw [div_div, le_div_iff₀ (by positivity)]
    have hpow : (Real.log (N : ℝ)) ^ (4 * K + 7) ≤ (Real.log (N : ℝ)) ^ (5 * K + 15) :=
      pow_le_pow_right₀ hL1 (by omega)
    have h4KG : (1 : ℝ) ≤ (4 : ℝ) ^ (K + G) := one_le_pow₀ (by norm_num)
    have hL5Knn : 0 ≤ (Real.log (N : ℝ)) ^ (5 * K + 15) := pow_nonneg hLpos.le _
    calc
      (2 * Real.log ((2 * N : ℕ) : ℝ) + (Nat.log 2 N : ℝ) * Real.log (N : ℝ)) *
          ((Real.log (N : ℝ)) ^ (4 * K + 5) * 6)
          ≤ (8 * (Real.log (N : ℝ)) ^ 2) * ((Real.log (N : ℝ)) ^ (4 * K + 5) * 6) :=
            mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ = 48 * (Real.log (N : ℝ)) ^ (4 * K + 7) := by
            rw [show (4 * K + 7 : ℕ) = 2 + (4 * K + 5) by omega, pow_add]; ring
      _ ≤ 48 * (Real.log (N : ℝ)) ^ (5 * K + 15) := by gcongr
      _ ≤ (1 / 2 : ℝ) * ((Real.log (N : ℝ)) ^ (5 * K + 15) * (1000 * (4 : ℝ) ^ (K + G))) := by
            nlinarith only [h4KG, hL5Knn]
      _ ≤ (M : ℝ) := by linarith only [hpoly_small]
  -- Term 4
  have ht4 : 8 * Real.pi * ((Q : ℝ) / (P : ℝ) + (Q : ℝ) / (M : ℝ)) * ((M : ℝ) + 1) *
      Real.log (N : ℝ) ≤ Eunif / 6 := by
    have hM2 : (M : ℝ) + 1 ≤ 2 * (M : ℝ) := by linarith only [hM1R]
    have h4a : 8 * Real.pi * ((Q : ℝ) / (P : ℝ)) * ((M : ℝ) + 1) * Real.log (N : ℝ) ≤ Eunif / 12 := by
      have hA := mul_le_mul (show 8 * Real.pi ≤ 32 by linarith only [hpi_le]) hQP_ratio
        (by positivity) (by norm_num)
      have hB := mul_le_mul hA hM2 (by positivity) (by positivity)
      have hC := mul_le_mul_of_nonneg_right hB hLpos.le
      have h1 : 8 * Real.pi * ((Q : ℝ) / (P : ℝ)) * ((M : ℝ) + 1) * Real.log (N : ℝ) ≤
          64 * (M : ℝ) * (C_unif_P / (Real.log (N : ℝ)) ^ (4 * K + 10)) * Real.log (N : ℝ) := by
        linarith only [hC]
      refine h1.trans ?_
      dsimp only [Eunif]
      rw [div_div, le_div_iff₀ (by positivity)]
      have hpow : (Real.log (N : ℝ)) ^ (4 * K + 10) =
          (Real.log (N : ℝ)) ^ (4 * K + 5) * (Real.log (N : ℝ)) ^ 2 *
            (Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ) := by
        rw [← pow_add, ← pow_add, ← pow_succ]
      rw [hpow]
      have hL2 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := one_le_pow₀ hL1
      have hLne1 : (Real.log (N : ℝ)) ^ (4 * K + 5) ≠ 0 := (pow_pos hLpos _).ne'
      have hLne2 : (Real.log (N : ℝ)) ^ 2 ≠ 0 := (pow_pos hLpos 2).ne'
      have heq : 64 * (M : ℝ) *
          (C_unif_P / ((Real.log (N : ℝ)) ^ (4 * K + 5) * (Real.log (N : ℝ)) ^ 2 *
            (Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ))) * Real.log (N : ℝ) *
          ((Real.log (N : ℝ)) ^ (4 * K + 5) * 12) =
          (M : ℝ) * (768 * C_unif_P) / ((Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ 2) := by
        field_simp [hLne1, hLne2, hLpos.ne']; ring
      rw [heq, div_le_iff₀ (by positivity)]
      have hC_pos : 0 ≤ C_unif_P := by dsimp only [C_unif_P]; positivity
      have h768 : 768 * C_unif_P ≤ (Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ 2 := by
        nlinarith only [hC_unif_P, hL2, hC_pos]
      exact mul_le_mul_of_nonneg_left h768 hMR.le
    have h4b : 8 * Real.pi * ((Q : ℝ) / (M : ℝ)) * ((M : ℝ) + 1) * Real.log (N : ℝ) ≤ Eunif / 12 := by
      have hfrac : ((Q : ℝ) / (M : ℝ)) * ((M : ℝ) + 1) ≤ 2 * (Q : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hM2 (show 0 ≤ (Q : ℝ) / (M : ℝ) by positivity)
        have hcancel : (Q : ℝ) / (M : ℝ) * (2 * (M : ℝ)) = 2 * (Q : ℝ) := by field_simp [hMR.ne']
        linarith only [hm, hcancel]
      have hA := mul_le_mul (show 8 * Real.pi ≤ 32 by linarith only [hpi_le]) hfrac
        (by positivity) (by norm_num)
      have hB := mul_le_mul_of_nonneg_right hA hLpos.le
      have h1 : 8 * Real.pi * ((Q : ℝ) / (M : ℝ)) * ((M : ℝ) + 1) * Real.log (N : ℝ) ≤
          64 * (Q : ℝ) * Real.log (N : ℝ) := by linarith only [hB]
      refine h1.trans ?_
      dsimp only [Eunif]
      rw [div_div, le_div_iff₀ (by positivity)]
      have h4K_le : (4 : ℝ) ^ K ≤ (4 : ℝ) ^ (K + G) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hLgap : 2 * (Real.log (N : ℝ)) ^ (5 * K + 6) ≤ (Real.log (N : ℝ)) ^ (5 * K + 15) := by
        have hsp : (Real.log (N : ℝ)) ^ (5 * K + 15) =
            (Real.log (N : ℝ)) ^ (5 * K + 6) * (Real.log (N : ℝ)) ^ 9 := by rw [← pow_add]
        rw [hsp]
        have h2le : (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ 9 := le_trans hL (le_self_pow₀ hL1 (by omega))
        have hnn : 0 ≤ (Real.log (N : ℝ)) ^ (5 * K + 6) := pow_nonneg hLpos.le _
        nlinarith only [h2le, hnn]
      calc
        64 * (Q : ℝ) * Real.log (N : ℝ) * ((Real.log (N : ℝ)) ^ (4 * K + 5) * 12)
            ≤ 64 * ((4 : ℝ) ^ K * (Real.log (N : ℝ)) ^ K) * Real.log (N : ℝ) *
                ((Real.log (N : ℝ)) ^ (4 * K + 5) * 12) := by gcongr
        _ = 384 * (4 : ℝ) ^ K * (2 * (Real.log (N : ℝ)) ^ (5 * K + 6)) := by
              have hp : (Real.log (N : ℝ)) ^ (5 * K + 6) =
                  (Real.log (N : ℝ)) ^ K * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (4 * K + 5) := by
                rw [show (5 * K + 6 : ℕ) = (K + 1) + (4 * K + 5) by omega, pow_add, pow_succ]
              rw [hp]; ring
        _ ≤ 384 * (4 : ℝ) ^ (K + G) * (Real.log (N : ℝ)) ^ (5 * K + 15) := by gcongr
        _ ≤ (1 / 2 : ℝ) * ((Real.log (N : ℝ)) ^ (5 * K + 15) * (1000 * (4 : ℝ) ^ (K + G))) := by
              have hnn : 0 ≤ (Real.log (N : ℝ)) ^ (5 * K + 15) * (4 : ℝ) ^ (K + G) := by positivity
              linarith only [hnn]
        _ ≤ (M : ℝ) := by linarith only [hpoly_small]
    linarith only [h4a, h4b]
  -- Term 5
  have ht5 : 2 * (Q : ℝ) *
      (∑ j ∈ Finset.Icc 1 P, (OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) (q * r) : ℝ)) ≤
      Eunif / 6 := by
    have h1 : 2 * (Q : ℝ) *
        (∑ j ∈ Finset.Icc 1 P, (OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) (q * r) : ℝ)) ≤
        4 * (Q : ℝ) * (M : ℝ) / (Real.log (N : ℝ)) ^ Eneed := by
      have hm := mul_le_mul_of_nonneg_left hbad_r (by positivity : (0 : ℝ) ≤ 2 * (Q : ℝ))
      have heq : 2 * (Q : ℝ) * (2 * (M : ℝ) / (Real.log (N : ℝ)) ^ Eneed) =
          4 * (Q : ℝ) * (M : ℝ) / (Real.log (N : ℝ)) ^ Eneed := by ring
      exact hm.trans_eq heq
    refine h1.trans ?_
    dsimp only [Eunif]
    rw [div_div, le_div_iff₀ (by positivity)]
    have hpow : (Real.log (N : ℝ)) ^ Eneed =
        (Real.log (N : ℝ)) ^ K * (Real.log (N : ℝ)) ^ (4 * K + 5) * (Real.log (N : ℝ)) ^ 5 := by
      rw [hEneed_eq, ← pow_add, ← pow_add]; congr 1; omega
    have hL5 : 24 * (4 : ℝ) ^ K ≤ (Real.log (N : ℝ)) ^ 5 := by
      have h2le : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 5 :=
        pow_le_pow_right₀ hL1 (by omega)
      have h4pos : 0 ≤ (4 : ℝ) ^ K := by positivity
      linarith only [hC_4K, h2le, h4pos]
    have hLne1 : (Real.log (N : ℝ)) ^ K ≠ 0 := (pow_pos hLpos K).ne'
    have hLne2 : (Real.log (N : ℝ)) ^ (4 * K + 5) ≠ 0 := (pow_pos hLpos _).ne'
    have hLne3 : (Real.log (N : ℝ)) ^ 5 ≠ 0 := (pow_pos hLpos 5).ne'
    calc
      4 * (Q : ℝ) * (M : ℝ) / (Real.log (N : ℝ)) ^ Eneed * ((Real.log (N : ℝ)) ^ (4 * K + 5) * 6)
          ≤ 4 * ((4 : ℝ) ^ K * (Real.log (N : ℝ)) ^ K) * (M : ℝ) / (Real.log (N : ℝ)) ^ Eneed *
              ((Real.log (N : ℝ)) ^ (4 * K + 5) * 6) := by gcongr
      _ = (M : ℝ) * (24 * (4 : ℝ) ^ K) / (Real.log (N : ℝ)) ^ 5 := by
            rw [hpow]; field_simp [hLne1, hLne2, hLne3]; ring
      _ ≤ (M : ℝ) * (Real.log (N : ℝ)) ^ 5 / (Real.log (N : ℝ)) ^ 5 := by gcongr
      _ = (M : ℝ) := mul_div_cancel_right₀ _ hLne3
  -- Term 6
  have ht6 : ((q : ℝ) / (q.totient : ℝ)) *
      (8 * Real.pi * ((M : ℝ) * (Q : ℝ) / (P : ℝ) + (Q : ℝ)) + 3) ≤ Eunif / 3 := by
    have h6a : 5 * Real.log (N : ℝ) * (32 * (M : ℝ) * ((Q : ℝ) / (P : ℝ))) ≤ Eunif / 6 := by
      have hm1 := mul_le_mul_of_nonneg_left hQP_ratio (by positivity : 0 ≤ 32 * (M : ℝ))
      have hm2 := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ 5 * Real.log (N : ℝ))
      have h1 : 5 * Real.log (N : ℝ) * (32 * (M : ℝ) * ((Q : ℝ) / (P : ℝ))) ≤
          160 * (M : ℝ) * (C_unif_P / (Real.log (N : ℝ)) ^ (4 * K + 10)) * Real.log (N : ℝ) := by
        linarith only [hm2]
      refine h1.trans ?_
      dsimp only [Eunif]
      rw [div_div, le_div_iff₀ (by positivity)]
      have hpow : (Real.log (N : ℝ)) ^ (4 * K + 10) =
          (Real.log (N : ℝ)) ^ (4 * K + 5) * (Real.log (N : ℝ)) ^ 2 *
            (Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ) := by
        rw [← pow_add, ← pow_add, ← pow_succ]
      rw [hpow]
      have hL2 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := one_le_pow₀ hL1
      have hLne1 : (Real.log (N : ℝ)) ^ (4 * K + 5) ≠ 0 := (pow_pos hLpos _).ne'
      have hLne2 : (Real.log (N : ℝ)) ^ 2 ≠ 0 := (pow_pos hLpos 2).ne'
      have heq : 160 * (M : ℝ) *
          (C_unif_P / ((Real.log (N : ℝ)) ^ (4 * K + 5) * (Real.log (N : ℝ)) ^ 2 *
            (Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ))) * Real.log (N : ℝ) *
          ((Real.log (N : ℝ)) ^ (4 * K + 5) * 6) =
          (M : ℝ) * (960 * C_unif_P) / ((Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ 2) := by
        field_simp [hLne1, hLne2, hLpos.ne']; ring
      rw [heq, div_le_iff₀ (by positivity)]
      have hC_pos : 0 ≤ C_unif_P := by dsimp only [C_unif_P]; positivity
      have h960 : 960 * C_unif_P ≤ (Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ 2 := by
        nlinarith only [hC_unif_P, hL2, hC_pos]
      exact mul_le_mul_of_nonneg_left h960 hMR.le
    have h6b : 5 * Real.log (N : ℝ) * (32 * (Q : ℝ) + 3) ≤ Eunif / 6 := by
      have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
      have h1 : 5 * Real.log (N : ℝ) * (32 * (Q : ℝ) + 3) ≤ 175 * (Q : ℝ) * Real.log (N : ℝ) := by
        nlinarith only [hQ_ge1, hLpos]
      refine h1.trans ?_
      dsimp only [Eunif]
      rw [div_div, le_div_iff₀ (by positivity)]
      have h4K_le : (4 : ℝ) ^ K ≤ (4 : ℝ) ^ (K + G) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hLgap : 4 * (Real.log (N : ℝ)) ^ (5 * K + 6) ≤ (Real.log (N : ℝ)) ^ (5 * K + 15) := by
        have hsp : (Real.log (N : ℝ)) ^ (5 * K + 15) =
            (Real.log (N : ℝ)) ^ (5 * K + 6) * (Real.log (N : ℝ)) ^ 9 := by rw [← pow_add]
        rw [hsp]
        have h2sq : (4 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith only [hL]
        have h4le : (4 : ℝ) ≤ (Real.log (N : ℝ)) ^ 9 := h2sq.trans (pow_le_pow_right₀ hL1 (by omega))
        have hnn : 0 ≤ (Real.log (N : ℝ)) ^ (5 * K + 6) := pow_nonneg hLpos.le _
        nlinarith only [h4le, hnn]
      calc
        175 * (Q : ℝ) * Real.log (N : ℝ) * ((Real.log (N : ℝ)) ^ (4 * K + 5) * 6)
            ≤ 175 * ((4 : ℝ) ^ K * (Real.log (N : ℝ)) ^ K) * Real.log (N : ℝ) *
                ((Real.log (N : ℝ)) ^ (4 * K + 5) * 6) := by gcongr
        _ = (1050 / 4 : ℝ) * (4 : ℝ) ^ K * (4 * (Real.log (N : ℝ)) ^ (5 * K + 6)) := by
              have hp : (Real.log (N : ℝ)) ^ (5 * K + 6) =
                  (Real.log (N : ℝ)) ^ K * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (4 * K + 5) := by
                rw [show (5 * K + 6 : ℕ) = (K + 1) + (4 * K + 5) by omega, pow_add, pow_succ]
              rw [hp]; ring
        _ ≤ (1050 / 4 : ℝ) * (4 : ℝ) ^ (K + G) * (Real.log (N : ℝ)) ^ (5 * K + 15) := by gcongr
        _ ≤ (1 / 2 : ℝ) * ((Real.log (N : ℝ)) ^ (5 * K + 15) * (1000 * (4 : ℝ) ^ (K + G))) := by
              have hnn : 0 ≤ (Real.log (N : ℝ)) ^ (5 * K + 15) * (4 : ℝ) ^ (K + G) := by positivity
              linarith only [hnn]
        _ ≤ (M : ℝ) := by linarith only [hpoly_small]
    have hinner : 8 * Real.pi * ((M : ℝ) * (Q : ℝ) / (P : ℝ) + (Q : ℝ)) + 3 ≤
        32 * (M : ℝ) * ((Q : ℝ) / (P : ℝ)) + (32 * (Q : ℝ) + 3) := by
      have h1 : 8 * Real.pi * ((M : ℝ) * (Q : ℝ) / (P : ℝ) + (Q : ℝ)) ≤
          32 * ((M : ℝ) * (Q : ℝ) / (P : ℝ) + (Q : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hpi_le]) (by positivity)
      have heq : 32 * ((M : ℝ) * (Q : ℝ) / (P : ℝ) + (Q : ℝ)) + 3 =
          32 * (M : ℝ) * ((Q : ℝ) / (P : ℝ)) + (32 * (Q : ℝ) + 3) := by ring
      linarith only [h1, heq]
    have hmul : ((q : ℝ) / (q.totient : ℝ)) *
        (8 * Real.pi * ((M : ℝ) * (Q : ℝ) / (P : ℝ) + (Q : ℝ)) + 3) ≤
        5 * Real.log (N : ℝ) * (32 * (M : ℝ) * ((Q : ℝ) / (P : ℝ)) + (32 * (Q : ℝ) + 3)) :=
      mul_le_mul hq_ratio hinner (by positivity) (by positivity)
    linarith only [hmul, h6a, h6b]
  linarith only [hraw, ht1, ht23, ht4, ht5, ht6]

private lemma good_q_major_floor
    {K N q a b m : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hL : 2 ≤ Real.log (N : ℝ))
    (hq1 : 1 ≤ q) (ha_cop : a.Coprime q) (hb_cop : b.Coprime q)
    (hQ1 : 1 ≤ Nat.log 2 (N + 2) ^ K) (hM1 : 1 ≤ N / q)
    (hsep : 2 * (Nat.log 2 (N + 2) ^ K) ^ 3 < N / q)
    (hQ_ub : ((Nat.log 2 (N + 2) ^ K : ℕ) : ℝ) ≤ (4 : ℝ) ^ K * (Real.log (N : ℝ)) ^ K)
    (hQ_lb : (Real.log (N : ℝ)) ^ K / (2 : ℝ) ^ K ≤ ((Nat.log 2 (N + 2) ^ K : ℕ) : ℝ))
    (hQ_eps : 10 * (2 : ℝ) ^ K / ε ≤ (Real.log (N : ℝ)) ^ K)
    (hC_err : 80 * (4 : ℝ) ^ (3 * K) * 20 / ε ≤ (Real.log (N : ℝ)) ^ (K + 4))
    (hm_le_M : m ≤ N / q) (hmeven : Even (q * m + a + b)) (hm_ge : ε * ((N / q : ℕ) : ℝ) ≤ (m : ℝ))
    (hpt : ∀ r ∈ Finset.Icc 1 (Nat.log 2 (N + 2) ^ K), ∀ t ∈ numerators r, ∀ β : ℝ,
      |β| ≤ delta (Nat.log 2 (N + 2) ^ K) (N / q) →
      ‖apSum q a (N / q) (center r t + β)‖ ≤ 10 * ((N / q : ℕ) : ℝ) * Real.log (N : ℝ) ∧
      ‖uFactor q b r t * kerSum (N / q) β‖ ≤ 10 * ((N / q : ℕ) : ℝ) * Real.log (N : ℝ) ∧
      ‖apSum q a (N / q) (center r t + β) - uFactor q a r t * kerSum (N / q) β‖ ≤
        ((N / q : ℕ) : ℝ) / (Real.log (N : ℝ)) ^ (4 * K + 5) ∧
      ‖apSum q b (N / q) (center r t + β) - uFactor q b r t * kerSum (N / q) β‖ ≤
        ((N / q : ℕ) : ℝ) / (Real.log (N : ℝ)) ^ (4 * K + 5)) :
    (1 / 4 : ℝ) * (m : ℝ) ≤
      (∫ α in (0 : ℝ)..(1 : ℝ),
        (arcs (Nat.log 2 (N + 2) ^ K) (N / q)).indicator (apIntegrand q a b (N / q) m) α).re := by
  let M : ℕ := N / q
  let Q : ℕ := Nat.log 2 (N + 2) ^ K
  let Eunif : ℝ := (M : ℝ) / (Real.log (N : ℝ)) ^ (4 * K + 5)
  let Bsup : ℝ := 10 * (M : ℝ) * Real.log (N : ℝ)
  have hLpos : (0 : ℝ) < Real.log (N : ℝ) := by linarith only [hL]
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have herr := major_error_of_pointwise (q := q) (a := a) (b := b) (M := M) (m := m) (Q := Q)
    hsep (by positivity) (by positivity) ha_cop hb_cop hpt
  have herr_small : 8 * (Q : ℝ) ^ 3 / (M : ℝ) * Bsup * Eunif ≤ (1 / 20 : ℝ) * (m : ℝ) := by
    have hQ3_ub : (Q : ℝ) ^ 3 ≤ (4 : ℝ) ^ (3 * K) * (Real.log (N : ℝ)) ^ (3 * K) := by
      calc
        (Q : ℝ) ^ 3 ≤ ((4 : ℝ) ^ K * (Real.log (N : ℝ)) ^ K) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_ub 3
        _ = (4 : ℝ) ^ (3 * K) * (Real.log (N : ℝ)) ^ (3 * K) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm K 3]
    have hLpow : (Real.log (N : ℝ)) ^ (4 * K + 5) =
        (Real.log (N : ℝ)) ^ (3 * K) * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (K + 4) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    have hC_step : 80 * (4 : ℝ) ^ (3 * K) / (Real.log (N : ℝ)) ^ (K + 4) ≤ ε / 20 := by
      rw [div_le_div_iff₀ (pow_pos hLpos _) (by norm_num)]
      have h1 : 80 * (4 : ℝ) ^ (3 * K) * 20 / ε * ε = 80 * (4 : ℝ) ^ (3 * K) * 20 :=
        div_mul_cancel₀ _ hε.ne'
      have h2 := mul_le_mul_of_nonneg_right hC_err hε.le
      linarith only [h1, h2]
    calc
      8 * (Q : ℝ) ^ 3 / (M : ℝ) * Bsup * Eunif
          ≤ 8 * ((4 : ℝ) ^ (3 * K) * (Real.log (N : ℝ)) ^ (3 * K)) / (M : ℝ) * Bsup * Eunif := by
            gcongr
      _ = (80 * (4 : ℝ) ^ (3 * K) / (Real.log (N : ℝ)) ^ (K + 4)) * (M : ℝ) := by
            dsimp only [Bsup, Eunif]
            rw [hLpow]
            have hL3K : (Real.log (N : ℝ)) ^ (3 * K) ≠ 0 := (pow_pos hLpos _).ne'
            have hLK4 : (Real.log (N : ℝ)) ^ (K + 4) ≠ 0 := (pow_pos hLpos _).ne'
            field_simp [hMR.ne', hL3K, hLK4, hLpos.ne']
            ring
      _ ≤ (ε / 20) * (M : ℝ) := mul_le_mul_of_nonneg_right hC_step hMR.le
      _ ≤ (1 / 20 : ℝ) * (m : ℝ) := by linarith only [hm_ge]
  let arithSum : ℂ := ∑ r ∈ Finset.Icc 1 Q,
    if r.Coprime q then ((q : ℂ) / (q.totient : ℂ)) ^ 2 * coeff r (q * m + a + b) else 0
  let kerVal : ℂ := ∫ β in (-delta Q M)..(delta Q M), kerSum M β ^ 2 * E (-(m : ℝ) * β)
  have harith_im : arithSum.im = 0 := by
    dsimp only [arithSum]
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun r hr => ?_
    split_ifs
    · have hqreal : (((q : ℂ) / (q.totient : ℂ)) ^ 2).im = 0 := by
        have : ((q : ℂ) / (q.totient : ℂ)) ^ 2 = ((((q : ℝ) / (q.totient : ℝ)) ^ 2 : ℝ) : ℂ) := by
          push_cast; rfl
        rw [this, Complex.ofReal_im]
      rw [Complex.mul_im, hqreal, coeff_im_zero (Finset.mem_Icc.mp hr).1, mul_zero, zero_mul, add_zero]
    · exact Complex.zero_im
  have harith_re : (1 / 3 : ℝ) ≤ arithSum.re := by
    dsimp only [arithSum]
    rw [Complex.re_sum]
    have hterm_re : ∀ r ∈ Finset.Icc 1 Q,
        (if r.Coprime q then ((q : ℂ) / (q.totient : ℂ)) ^ 2 * coeff r (q * m + a + b) else 0).re =
          ((q : ℝ) / (q.totient : ℝ)) ^ 2 *
            (if r.Coprime q then (coeff r (q * m + a + b)).re else 0) := by
      intro r _
      split_ifs
      · have hcast : ((q : ℂ) / (q.totient : ℂ)) ^ 2 = ((((q : ℝ) / (q.totient : ℝ)) ^ 2 : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      · simp
    rw [Finset.sum_congr rfl hterm_re, ← Finset.mul_sum]
    have hfloor := arith_floor_coprime (Q := Q) (q := q) (L := q * m + a + b) hQ1 hmeven
    have hratio_ge1 : (1 : ℝ) ≤ ((q : ℝ) / (q.totient : ℝ)) ^ 2 := by
      have htot_le : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
      have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
      have hge1 : (1 : ℝ) ≤ (q : ℝ) / (q.totient : ℝ) := (one_le_div htot_pos).mpr htot_le
      nlinarith only [hge1]
    nlinarith only [hfloor, hratio_ge1]
  have hker_re : (9 / 10 : ℝ) * (m : ℝ) ≤ kerVal.re := by
    have hd0 : 0 < delta Q M := by unfold delta; positivity
    have hd1 : delta Q M ≤ 1 / 2 := by
      unfold delta
      rw [div_le_div_iff₀ hMR (by norm_num)]
      have h2QM : 2 * Q ≤ M := by
        have h1 : 1 ≤ Q * Q := Nat.mul_pos hQ1 hQ1
        have h2 : 2 * Q ≤ 2 * Q ^ 3 := by
          calc 2 * Q = 2 * Q * 1 := by ring
            _ ≤ 2 * Q * (Q * Q) := Nat.mul_le_mul_left (2 * Q) h1
            _ = 2 * Q ^ 3 := by ring
        have hsep' : 2 * Q ^ 3 < M := hsep
        omega
      rw [one_mul, mul_comm]
      exact_mod_cast h2QM
    have hk := kerInt_re_lower M m hm_le_M hd0 hd1
    have htail : 1 / (2 * delta Q M) ≤ (1 / 10 : ℝ) * (m : ℝ) := by
      have h1 : 1 / (2 * delta Q M) = (M : ℝ) / (2 * (Q : ℝ)) := by
        unfold delta; field_simp [hMR.ne', show (Q : ℝ) ≠ 0 by exact_mod_cast (by omega : Q ≠ 0)]
      rw [h1]
      have hQ_ge : 10 / ε ≤ 2 * (Q : ℝ) := by
        have hstep : 10 / ε ≤ (Real.log (N : ℝ)) ^ K / (2 : ℝ) ^ K := by
          rw [le_div_iff₀ (by positivity)]
          have hmul : 10 * (2 : ℝ) ^ K / ε = 10 / ε * (2 : ℝ) ^ K := by ring
          linarith only [hQ_eps, hmul]
        linarith only [hstep, hQ_lb]
      have hdiv : (M : ℝ) / (2 * (Q : ℝ)) ≤ (M : ℝ) / (10 / ε) :=
        div_le_div_of_nonneg_left hMR.le (by positivity) hQ_ge
      have heq : (M : ℝ) / (10 / ε) = (1 / 10 : ℝ) * (ε * (M : ℝ)) := by field_simp [hε.ne']
      linarith only [hdiv, heq, hm_ge]
    linarith only [hk, htail]
  have hmod_re : (3 / 10 : ℝ) * (m : ℝ) ≤ (arithSum * kerVal).re := by
    rw [Complex.mul_re, harith_im, zero_mul, sub_zero]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith only [harith_re, hker_re, hm_nn]
  have hre_diff := Complex.re_le_norm
    ((arithSum * kerVal) - ∫ α in (0 : ℝ)..(1 : ℝ), (arcs Q M).indicator (apIntegrand q a b M m) α)
  rw [Complex.sub_re, norm_sub_rev] at hre_diff
  linarith only [hmod_re, hre_diff, herr, herr_small]

private lemma main_proof :
    ∀ (A : ℕ),
      ∃ (K0 : ℕ),
        ∀ (K : ℕ),
          K0 ≤ K →
            ∃ (B : ℕ),
              ∀ (ε : ℝ),
                0 < ε →
                  ∃ (N0 : ℕ),
                    ∀ (N Q0 : ℕ),
                      N0 ≤ N →
                        3 ≤ Q0 →
                          (Q0 : ℝ) * Real.log (N : ℝ) ^ B ≤ Real.sqrt (N : ℝ) →
                            ∃ badQ ⊆ Finset.Icc 3 Q0,
                              (badQ.card : ℝ) * Real.log (N : ℝ) ^ A ≤ (Q0 : ℝ) ∧
                                ∀ q ∈ Finset.Icc 3 Q0,
                                  q ∉ badQ →
                                    ∀ (a b : ℕ),
                                      a < q →
                                        b < q →
                                          a.Coprime q →
                                            b.Coprime q →
                                              let M : ℕ := N / q
                                              let Q : ℕ := Nat.log 2 (N + 2) ^ K
                                              ∃ exc ⊆ Finset.range (M + 1),
                                                (exc.card : ℝ) ≤ ε * (M : ℝ) ∧
                                                  ∀ m ∈ Finset.range (M + 1),
                                                    m ∉ exc →
                                                      Even (q * m + a + b) →
                                                        ε * (M : ℝ) ≤ (m : ℝ) →
                                                          (1 / 4 : ℝ) * (m : ℝ) ≤
                                                            (∫ α in (0 : ℝ)..(1 : ℝ),
                                                              (arcs Q M).indicator (apIntegrand q a b M m) α).re := by
  intro A
  refine ⟨2, fun K hK2 => ?_⟩
  let G : ℕ := 5 * K + 10
  let Eneed : ℕ := 5 * K + 10
  let ABV : ℕ := A + Eneed + K + G + 2
  have hABV_pos : (0 : ℝ) < (ABV : ℝ) := by exact_mod_cast (by omega : 0 < ABV)
  obtain ⟨bBV, hbBV_pos, MBV, hMBV_pos, x0BV, hx0BV, hBV⟩ :=
    OAI.LargePrimeGaps.roughFifthBV (ABV : ℝ) hABV_pos
  let bNat : ℕ := ⌈bBV⌉₊
  have hb_le : bBV ≤ (bNat : ℝ) := Nat.le_ceil bBV
  let B : ℕ := K + G + bNat + 5
  refine ⟨B, fun ε hε => ?_⟩
  let C_markov : ℝ := (4 : ℝ) ^ (K + G) * MBV * (2 : ℝ) ^ ABV
  let C_bv_range : ℝ := 4 * (4 : ℝ) ^ (K + G)
  let C_unif_P : ℝ := (2 : ℝ) ^ (G - K)
  let C_err : ℝ := 80 * (4 : ℝ) ^ (3 * K) * 20 / ε
  have hev : ∀ᶠ N : ℕ in atTop,
      100 ≤ N ∧
      2 ≤ Real.log (N : ℝ) ∧
      C_markov ≤ (Real.log (N : ℝ)) ^ 2 ∧
      C_bv_range ≤ (Real.log (N : ℝ)) ^ 5 ∧
      2 * (4 : ℝ) ^ G * (Real.log (N : ℝ)) ^ G ≤ Real.sqrt (N : ℝ) ∧
      2 * x0BV * (4 : ℝ) ^ G * (Real.log (N : ℝ)) ^ G ≤ Real.sqrt (N : ℝ) ∧
      8 * (4 : ℝ) ^ (3 * K) * (Real.log (N : ℝ)) ^ (3 * K) ≤ Real.sqrt (N : ℝ) ∧
      1000 * (4 : ℝ) ^ (K + G) * (Real.log (N : ℝ)) ^ (5 * K + 15) ≤ Real.sqrt (N : ℝ) ∧
      1000 * C_unif_P ≤ (Real.log (N : ℝ)) ^ 2 ∧
      1000 * (4 : ℝ) ^ K ≤ (Real.log (N : ℝ)) ^ 2 ∧
      10 * (2 : ℝ) ^ K / ε ≤ (Real.log (N : ℝ)) ^ K ∧
      C_err ≤ (Real.log (N : ℝ)) ^ (K + 4) := by
    filter_upwards
      [eventually_ge_atTop (100 : ℕ),
       eventually_const_le_log_pow 2 1 le_rfl,
       eventually_const_le_log_pow C_markov 2 (by omega),
       eventually_const_le_log_pow C_bv_range 5 (by omega),
       eventually_const_mul_log_pow_le_sqrt (2 * (4 : ℝ) ^ G) G,
       eventually_const_mul_log_pow_le_sqrt (2 * x0BV * (4 : ℝ) ^ G) G,
       eventually_const_mul_log_pow_le_sqrt (8 * (4 : ℝ) ^ (3 * K)) (3 * K),
       eventually_const_mul_log_pow_le_sqrt (1000 * (4 : ℝ) ^ (K + G)) (5 * K + 15),
       eventually_const_le_log_pow (1000 * C_unif_P) 2 (by omega),
       eventually_const_le_log_pow (1000 * (4 : ℝ) ^ K) 2 (by omega),
       eventually_const_le_log_pow (10 * (2 : ℝ) ^ K / ε) K (by omega),
       eventually_const_le_log_pow C_err (K + 4) (by omega)]
      with N h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    exact ⟨h1, by simpa using h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  refine ⟨N0, fun N Q0 hNN0 hQ0_3 hQ0_bound => ?_⟩
  obtain ⟨hN100, hL, hC_markov, hC_bv, hP_sqrt, hx0_sqrt, hQ3_sqrt, hbig_sqrt,
    hC_unif_P, hC_4K, hQ_eps, hC_err⟩ := hN0 N hNN0
  have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith only [hL]
  have hLpos : (0 : ℝ) < Real.log (N : ℝ) := by linarith only [hL]
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith only [hN1R]
  have hsqrtN_pos : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hsqrtN_le_N : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    rw [Real.sqrt_le_left hNpos.le]; nlinarith only [hN1R]
  let Q : ℕ := Nat.log 2 (N + 2) ^ K
  let P : ℕ := Nat.log 2 (N + 2) ^ G
  have hlog2_pos : 1 ≤ Nat.log 2 (N + 2) :=
    Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ N + 2)
  have hQ1 : 1 ≤ Q := Nat.one_le_pow K _ hlog2_pos
  have hP1 : 1 ≤ P := Nat.one_le_pow G _ hlog2_pos
  have hnatlog_ub : (Nat.log 2 (N + 2) : ℝ) ≤ 4 * Real.log (N : ℝ) :=
    nat_log2_le_four_log N (by omega)
  have hnatlog_lb : Real.log (N : ℝ) / 2 ≤ (Nat.log 2 (N + 2) : ℝ) :=
    half_log_le_nat_log2 N (by omega)
  have hQ_ub : (Q : ℝ) ≤ (4 : ℝ) ^ K * (Real.log (N : ℝ)) ^ K := by
    dsimp only [Q]; push_cast
    calc
      (Nat.log 2 (N + 2) : ℝ) ^ K ≤ (4 * Real.log (N : ℝ)) ^ K :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hnatlog_ub K
      _ = (4 : ℝ) ^ K * (Real.log (N : ℝ)) ^ K := mul_pow _ _ _
  have hP_ub : (P : ℝ) ≤ (4 : ℝ) ^ G * (Real.log (N : ℝ)) ^ G := by
    dsimp only [P]; push_cast
    calc
      (Nat.log 2 (N + 2) : ℝ) ^ G ≤ (4 * Real.log (N : ℝ)) ^ G :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hnatlog_ub G
      _ = (4 : ℝ) ^ G * (Real.log (N : ℝ)) ^ G := mul_pow _ _ _
  have hQ_lb : (Real.log (N : ℝ)) ^ K / (2 : ℝ) ^ K ≤ (Q : ℝ) := by
    dsimp only [Q]; push_cast
    calc
      (Real.log (N : ℝ)) ^ K / (2 : ℝ) ^ K = (Real.log (N : ℝ) / 2) ^ K := (div_pow _ _ _).symm
      _ ≤ (Nat.log 2 (N + 2) : ℝ) ^ K := pow_le_pow_left₀ (by positivity) hnatlog_lb K
  have hBV_grid : ∀ j ∈ Finset.Icc 1 P,
      (∑ D ∈ Finset.Icc 1 (Q0 * Q),
          (OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) D : ℝ)) ≤
        MBV * (2 : ℝ) ^ ABV * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(ABV : ℝ)) := fun j hj =>
    bv_grid_bound hbBV_pos hMBV_pos hx0BV hb_le rfl hBV hN100 hL hC_bv hP_sqrt hx0_sqrt
      hQ0_bound hP1 hQ_ub hP_ub hj
  let badVal : ℕ → ℝ := fun q =>
    ∑ r ∈ Finset.Icc 1 Q, ∑ j ∈ Finset.Icc 1 P,
      (OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) (q * r) : ℝ)
  let badQ : Finset ℕ := (Finset.Icc 3 Q0).filter
    (fun q => (N : ℝ) / (Real.log (N : ℝ)) ^ Eneed < (q : ℝ) * badVal q)
  refine ⟨badQ, Finset.filter_subset _ _, ?_, ?_⟩
  · exact badQ_markov_bound rfl hMBV_pos hN100 hL hC_markov hQ_ub hP_ub hBV_grid
  · intro q hq hq_good a b ha_lt hb_lt ha_cop hb_cop M Q'
    have hq3 : 3 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqQ0 : q ≤ Q0 := (Finset.mem_Icc.mp hq).2
    have hq1 : 1 ≤ q := by omega
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hQ0_le_sqrt : (Q0 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      have hLB : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ B := one_le_pow₀ hL1
      have hQ0nn : (0 : ℝ) ≤ (Q0 : ℝ) := Nat.cast_nonneg Q0
      nlinarith only [hQ0_bound, hLB, hQ0nn]
    have hq_le_sqrt : (q : ℝ) ≤ Real.sqrt (N : ℝ) :=
      le_trans (by exact_mod_cast hqQ0) hQ0_le_sqrt
    have hq_le_N : q ≤ N := by
      have : (q : ℝ) ≤ (N : ℝ) := hq_le_sqrt.trans hsqrtN_le_N
      exact_mod_cast this
    have hq_logB : (q : ℝ) * (Real.log (N : ℝ)) ^ B ≤ Real.sqrt (N : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hqQ0) (by positivity)) hQ0_bound
    have hM_ge_half : (1 / 2 : ℝ) * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ B ≤ (M : ℝ) := by
      have h1 : (N : ℝ) / (q : ℝ) - 1 ≤ (M : ℝ) := by
        have hlt : N < (M + 1) * q := by
          have hdm := Nat.div_add_mod N q
          have hml := Nat.mod_lt N hq1
          dsimp only [M]
          nlinarith only [hdm, hml]
        have hltR : (N : ℝ) ≤ ((M : ℝ) + 1) * (q : ℝ) := by exact_mod_cast hlt.le
        rw [sub_le_iff_le_add, div_le_iff₀ hqR]
        exact hltR
      have h2 : Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ B ≤ (N : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ hqR]
        calc
          Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ B * (q : ℝ)
              = Real.sqrt (N : ℝ) * ((q : ℝ) * (Real.log (N : ℝ)) ^ B) := by ring
          _ ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
                mul_le_mul_of_nonneg_left hq_logB hsqrtN_pos.le
          _ = (N : ℝ) := Real.mul_self_sqrt hNpos.le
      have hN4 : (2 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hNpos.le]; exact_mod_cast (by omega : 4 ≤ N)
      have hLB : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ B := one_le_pow₀ hL1
      nlinarith only [h1, h2, hN4, hLB]
    have hM_ge_half_sqrt : (1 / 2 : ℝ) * Real.sqrt (N : ℝ) ≤ (M : ℝ) := by
      have hLB : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ B := one_le_pow₀ hL1
      nlinarith only [hM_ge_half, hLB, hsqrtN_pos]
    have hM1 : 1 ≤ M := by
      have hN4 : (2 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hNpos.le]; exact_mod_cast (by omega : 4 ≤ N)
      have : (1 : ℝ) ≤ (M : ℝ) := by linarith only [hM_ge_half_sqrt, hN4]
      exact_mod_cast this
    have hN_le_2qM : (N : ℝ) ≤ 2 * (q : ℝ) * (M : ℝ) := by
      have hlt : N < q * (M + 1) := by
        have hdm := Nat.div_add_mod N q
        have hml := Nat.mod_lt N hq1
        dsimp only [M]
        nlinarith only [hdm, hml]
      have hM2 : M + 1 ≤ 2 * M := by omega
      exact_mod_cast (show N ≤ 2 * q * M by nlinarith only [hlt, hM2])
    have hbad_q : (q : ℝ) * badVal q ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ Eneed := by
      by_contra hgt
      exact hq_good (Finset.mem_filter.mpr ⟨hq, not_le.mp hgt⟩)
    have hbad_le_2M : badVal q ≤ 2 * (M : ℝ) / (Real.log (N : ℝ)) ^ Eneed := by
      have h1 : (q : ℝ) * badVal q ≤ 2 * (q : ℝ) * (M : ℝ) / (Real.log (N : ℝ)) ^ Eneed :=
        hbad_q.trans (div_le_div_of_nonneg_right hN_le_2qM (by positivity))
      have h2 : (q : ℝ) * badVal q ≤ (q : ℝ) * (2 * (M : ℝ) / (Real.log (N : ℝ)) ^ Eneed) := by
        have heq : 2 * (q : ℝ) * (M : ℝ) / (Real.log (N : ℝ)) ^ Eneed =
            (q : ℝ) * (2 * (M : ℝ) / (Real.log (N : ℝ)) ^ Eneed) := by ring
        linarith only [h1, heq]
      exact le_of_mul_le_mul_left h2 hqR
    have hsep : 2 * Q ^ 3 < M := by
      have hQ3_ub : (Q : ℝ) ^ 3 ≤ (4 : ℝ) ^ (3 * K) * (Real.log (N : ℝ)) ^ (3 * K) := by
        calc
          (Q : ℝ) ^ 3 ≤ ((4 : ℝ) ^ K * (Real.log (N : ℝ)) ^ K) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_ub 3
          _ = (4 : ℝ) ^ (3 * K) * (Real.log (N : ℝ)) ^ (3 * K) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm K 3]
      have hlt : 2 * (Q : ℝ) ^ 3 < (M : ℝ) := by
        linarith only [hQ3_ub, hQ3_sqrt, hM_ge_half_sqrt, hsqrtN_pos]
      exact_mod_cast hlt
    have hq_ratio : (q : ℝ) / (q.totient : ℝ) ≤ 5 * Real.log (N : ℝ) := by
      have h1 := totient_ratio_le q hq1
      have h2 : Nat.log 2 q ≤ Nat.log 2 (N + 2) := Nat.log_mono_right (by omega)
      have h2R : (Nat.log 2 q : ℝ) ≤ 4 * Real.log (N : ℝ) :=
        le_trans (by exact_mod_cast h2) hnatlog_ub
      linarith only [h1, h2R, hL1]
    have hpt : ∀ r ∈ Finset.Icc 1 Q, ∀ t ∈ numerators r, ∀ β : ℝ, |β| ≤ delta Q M →
        ‖apSum q a M (center r t + β)‖ ≤ 10 * (M : ℝ) * Real.log (N : ℝ) ∧
        ‖uFactor q b r t * kerSum M β‖ ≤ 10 * (M : ℝ) * Real.log (N : ℝ) ∧
        ‖apSum q a M (center r t + β) - uFactor q a r t * kerSum M β‖ ≤
          (M : ℝ) / (Real.log (N : ℝ)) ^ (4 * K + 5) ∧
        ‖apSum q b M (center r t + β) - uFactor q b r t * kerSum M β‖ ≤
          (M : ℝ) / (Real.log (N : ℝ)) ^ (4 * K + 5) := by
      intro r hr t ht β hβ
      have hr1 := (Finset.mem_Icc.mp hr).1
      have hrQ := (Finset.mem_Icc.mp hr).2
      have ht_cop := (Finset.mem_filter.mp ht).2
      have hqrN : q * r ≤ N := by
        have h1 : (q : ℝ) * (r : ℝ) ≤ Real.sqrt (N : ℝ) * ((4 : ℝ) ^ K * (Real.log (N : ℝ)) ^ K) :=
          mul_le_mul hq_le_sqrt (le_trans (by exact_mod_cast hrQ) hQ_ub) (Nat.cast_nonneg _) hsqrtN_pos.le
        have h2 : (4 : ℝ) ^ K * (Real.log (N : ℝ)) ^ K ≤ Real.sqrt (N : ℝ) := by
          have hpow1 : (4 : ℝ) ^ K ≤ (4 : ℝ) ^ (3 * K) := pow_le_pow_right₀ (by norm_num) (by omega)
          have hpow2 : (Real.log (N : ℝ)) ^ K ≤ (Real.log (N : ℝ)) ^ (3 * K) :=
            pow_le_pow_right₀ hL1 (by omega)
          have hm := mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
          have hnn : (0 : ℝ) ≤ (4 : ℝ) ^ (3 * K) * (Real.log (N : ℝ)) ^ (3 * K) := by positivity
          linarith only [hQ3_sqrt, hm, hnn]
        have h3 : (q : ℝ) * (r : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hsqrtN_pos.le)
        rw [Real.mul_self_sqrt hNpos.le] at h3
        exact_mod_cast h3
      have hbad_r : (∑ j ∈ Finset.Icc 1 P,
          (OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) (q * r) : ℝ)) ≤
          2 * (M : ℝ) / (Real.log (N : ℝ)) ^ Eneed :=
        (Finset.single_le_sum (f := fun r' => ∑ j ∈ Finset.Icc 1 P,
          (OAI.LargePrimeGaps.endpointError (gridPt N P j : ℝ) (q * r') : ℝ))
          (fun _ _ => Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _) hr).trans hbad_le_2M
      have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      have hS_sup : ‖apSum q a M (center r t + β)‖ ≤ 10 * (M : ℝ) * Real.log (N : ℝ) := by
        unfold apSum
        have hqMa : q * M + a ≤ 2 * N := by
          have := Nat.mul_div_le N q
          dsimp only [M]; omega
        have hlog2N : Real.log ((2 * N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
          have hsq : ((2 * N : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
            push_cast
            have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
            nlinarith only [hN4]
          calc
            Real.log ((2 * N : ℕ) : ℝ) ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log (by positivity) hsq
            _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow]; ring
        calc
          ‖∑ k ∈ Finset.range (M + 1), (primeW (q * k + a) : ℂ) * E ((k : ℝ) * (center r t + β))‖
              ≤ ∑ k ∈ Finset.range (M + 1),
                  ‖(primeW (q * k + a) : ℂ) * E ((k : ℝ) * (center r t + β))‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.range (M + 1), (2 * Real.log (N : ℝ)) := by
                refine Finset.sum_le_sum fun k hk => ?_
                rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs]
                unfold primeW
                split_ifs with hp
                · rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le))]
                  have hkM : k ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
                  have hle2N : q * k + a ≤ 2 * N := by nlinarith only [hkM, hqMa]
                  exact (Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hle2N)).trans hlog2N
                · rw [abs_zero]; positivity
          _ = ((M : ℝ) + 1) * (2 * Real.log (N : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 10 * (M : ℝ) * Real.log (N : ℝ) := by nlinarith only [hM1R, hLpos]
      have hM_sup : ‖uFactor q b r t * kerSum M β‖ ≤ 10 * (M : ℝ) * Real.log (N : ℝ) := by
        rw [norm_mul]
        have hu := (norm_uFactor_le hq1 hr1 hb_cop ht_cop).trans hq_ratio
        have hK := norm_kerSum_le M β
        calc
          ‖uFactor q b r t‖ * ‖kerSum M β‖ ≤ (5 * Real.log (N : ℝ)) * ((M : ℝ) + 1) :=
            mul_le_mul hu hK (norm_nonneg _) (by positivity)
          _ ≤ 10 * (M : ℝ) * Real.log (N : ℝ) := by nlinarith only [hM1R, hLpos]
      exact ⟨hS_sup, hM_sup,
        good_q_unif_bound rfl rfl (by dsimp only [B, G]; omega) hN100 hL hbig_sqrt hC_unif_P hC_4K
          hq3 hq_le_N ha_lt ha_cop hr1 hrQ ht_cop hqrN hM_ge_half hM1 hbad_r hβ,
        good_q_unif_bound rfl rfl (by dsimp only [B, G]; omega) hN100 hL hbig_sqrt hC_unif_P hC_4K
          hq3 hq_le_N hb_lt hb_cop hr1 hrQ ht_cop hqrN hM_ge_half hM1 hbad_r hβ⟩
    refine ⟨∅, Finset.empty_subset _, by simp; positivity, ?_⟩
    intro m hm _ hmeven hm_ge
    exact good_q_major_floor hε hL hq1 ha_cop hb_cop hQ1 hM1 hsep hQ_ub hQ_lb hQ_eps hC_err
      (Nat.le_of_lt_succ (Finset.mem_range.mp hm)) hmeven hm_ge hpt

end

end Conjectures.Cuts.Task3e6fe1ef_aux

theorem Conjectures.Cuts.Task3e6fe1ef52d3de5393fb6ab7 :
  have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℕ → ℕ → ℝ → ℂ := fun (x2 x3 x4 : ℕ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x4 + (1 : ℕ)), ↑(if Nat.Prime (x2 * x6 + x3) then Real.log ↑(x2 * x6 + x3) else (0 : ℝ)) * x1 (↑x6 * x5); have x3 : ℕ → ℕ → Set ℝ := fun (x3 x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑x3 / ↑x4}; ∀ (x4 : ℕ),   ∃ (x5 : ℕ),     ∀ (x6 : ℕ),       x5 ≤ x6 →         ∃ (x8 : ℕ),           ∀ (x9 : ℝ),             (0 : ℝ) < x9 →               ∃ (x11 : ℕ),                 ∀ (x12 x13 : ℕ),                   x11 ≤ x12 →                     (3 : ℕ) ≤ x13 →                       ↑x13 * Real.log ↑x12 ^ x8 ≤ √↑x12 →                         ∃ x17 ⊆ Finset.Icc (3 : ℕ) x13,                           ↑x17.card * Real.log ↑x12 ^ x4 ≤ ↑x13 ∧                             ∀ x18 ∈ Finset.Icc (3 : ℕ) x13,                               x18 ∉ x17 →                                 ∀ (x21 x22 : ℕ),                                   x21 < x18 →                                     x22 < x18 →                                       x21.Coprime x18 →                                         x22.Coprime x18 →                                           have x27 : ℕ := x12 / x18;                                           have x28 : ℕ := Nat.log (2 : ℕ) (x12 + (2 : ℕ)) ^ x6;                                           ∃ x29 ⊆ Finset.range (x27 + (1 : ℕ)), ↑x29.card ≤ x9 * ↑x27 ∧ ∀ x30 ∈ Finset.range (x27 + (1 : ℕ)), x30 ∉ x29 → Even (x18 * x30 + x21 + x22) → x9 * ↑x27 ≤ ↑x30 → (1 / 4 : ℝ) * ↑x30 ≤ (∫ (x35 : ℝ) in (0 : ℝ)..(1 : ℝ), (x3 x28 x27).indicator (fun (x36 : ℝ) => x2 x18 x21 x27 x36 * x2 x18 x22 x27 x36 * x1 (-↑x30 * x36)) x35).re := by
  exact Conjectures.Cuts.Task3e6fe1ef_aux.main_proof
