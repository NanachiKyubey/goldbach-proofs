import Mathlib
import Conjectures.Goldbach.BulkSignedExceptionDensity

/-!
Proof of L-goldbach-cut-71799e0ede6b7191722a0363.
Builds on the circle-method major-arc approximation, minor-arc fourth-moment bound, and
Ramanujan coefficient tail estimates in Conjectures.Goldbach.BulkSignedExceptionDensity,
with Euler-product summability adapted from Conjectures.TwinPrimes.HardCutoff (Apache-2.0).
-/

namespace Conjectures.Cuts.Task71799e0ede6b7191722a0363Aux

open Finset Filter MeasureTheory
open Conjectures.Goldbach.BulkSignedExceptionDensity_aux
open BulkSignedExceptionDensityProof
open scoped Topology

noncomputable section

def baseFactor (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

def singularSeries (n : ℕ) : ℝ :=
  ((2 : ℝ) * ∏' p : ℕ, baseFactor p) *
    ∏ p ∈ n.primeFactors with 2 < p, ((p : ℝ) - 1) / ((p : ℝ) - 2)

def conv (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), w k * w (n - k)

def cReal (n q : ℕ) : ℝ :=
  (GoldbachMajorArc.coefficient q n).re

private lemma hasSum_two_terms (g : ℕ → ℝ) (hg : ∀ k, g (k + 2) = 0) :
    HasSum g (g 0 + g 1) := by
  have hsub : HasSum (g ∘ Subtype.val) (∑ e ∈ Finset.range 2, g e) :=
    (Finset.range 2).hasSum g
  have hind : HasSum ((Finset.range 2 : Set ℕ).indicator g) (∑ e ∈ Finset.range 2, g e) :=
    hasSum_subtype_iff_indicator.mp hsub
  have heq : (Finset.range 2 : Set ℕ).indicator g = g := by
    ext e
    by_cases he : e < 2
    · have hm : e ∈ (Finset.range 2 : Set ℕ) := Finset.mem_coe.mpr (Finset.mem_range.mpr he)
      exact Set.indicator_of_mem hm g
    · have hm : e ∉ (Finset.range 2 : Set ℕ) := by
        simpa [Finset.mem_coe, Finset.mem_range] using he
      rw [Set.indicator_of_notMem hm, show e = (e - 2) + 2 by omega, hg (e - 2)]
  rw [heq, Finset.sum_range_succ, Finset.sum_range_one] at hind
  exact hind

private lemma hasProd_of_outside_one (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ x ∉ s, f x = 1) :
    HasProd f (∏ x ∈ s, f x) := by
  have hsub : HasProd (f ∘ Subtype.val) (∏ x ∈ s, f x) := s.hasProd f
  have hind : HasProd ((s : Set ℕ).mulIndicator f) (∏ x ∈ s, f x) :=
    hasProd_subtype_iff_mulIndicator.mp hsub
  have heq : (s : Set ℕ).mulIndicator f = f := by
    ext x
    by_cases hx : x ∈ s
    · exact Set.mulIndicator_of_mem (Finset.mem_coe.mpr hx) f
    · rw [Set.mulIndicator_of_notMem (by simpa [Finset.mem_coe] using hx), hf x hx]
  rwa [heq] at hind

private lemma coeff_real (n q : ℕ) : ∃ r : ℝ, GoldbachMajorArc.coefficient q n = (r : ℂ) := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => exact ⟨0, by simp [GoldbachMajorArc.coefficient, GoldbachMajorArc.ram]⟩
  | one => exact ⟨1, by simp [GoldbachMajorArc.coefficient_one]⟩
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        refine ⟨GoldbachMajorArc.localCoefficient p n, ?_⟩
        rw [pow_one]
        exact GoldbachMajorArc.coefficient_prime hp n
      | succ j =>
        refine ⟨0, ?_⟩
        rw [show j + 1 + 1 = j + 2 by omega, GoldbachMajorArc.coefficient_higher_power hp j n]
        simp
  | coprime a b ha hb hab ia ib =>
    rcases ia with ⟨ra, hra⟩
    rcases ib with ⟨rb, hrb⟩
    exact ⟨ra * rb, by
      rw [GoldbachMajorArc.coefficient_mul (by omega) (by omega) hab, hra, hrb, Complex.ofReal_mul]⟩

private lemma coeff_eq_cReal (n q : ℕ) :
    GoldbachMajorArc.coefficient q n = (cReal n q : ℂ) := by
  rcases coeff_real n q with ⟨r, hr⟩
  simp [cReal, hr]

private lemma norm_cReal (n q : ℕ) :
    ‖cReal n q‖ = ‖GoldbachMajorArc.coefficient q n‖ := by
  rw [coeff_eq_cReal, Complex.norm_real]

private lemma cReal_zero (n : ℕ) : cReal n 0 = 0 := by
  simp [cReal, GoldbachMajorArc.coefficient, GoldbachMajorArc.ram]

private lemma cReal_one (n : ℕ) : cReal n 1 = 1 := by
  simp [cReal, GoldbachMajorArc.coefficient_one]

private lemma cReal_mul (n : ℕ) {a b : ℕ} (hab : a.Coprime b) :
    cReal n (a * b) = cReal n a * cReal n b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [cReal_zero]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [cReal_zero]
  have h := GoldbachMajorArc.coefficient_mul (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) hab n
  rw [coeff_eq_cReal, coeff_eq_cReal, coeff_eq_cReal, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

private lemma cReal_prime (n : ℕ) {p : ℕ} (hp : p.Prime) :
    cReal n p = GoldbachMajorArc.localCoefficient p n := by
  simp [cReal, GoldbachMajorArc.coefficient_prime hp]

private lemma cReal_higher_power (n : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    cReal n (p ^ (k + 2)) = 0 := by
  simp [cReal, GoldbachMajorArc.coefficient_higher_power hp]

private lemma abs_localCoefficient_le {n p : ℕ} (hn0 : n ≠ 0) (hp : p.Prime) :
    |GoldbachMajorArc.localCoefficient p n| ≤
      (if p ∈ n.primeFactors then (1 : ℝ) else 0) + 4 / (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  unfold GoldbachMajorArc.localCoefficient
  by_cases hpn : p ∣ n
  · have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
    rw [ite_eq_left hpn, ite_eq_left hmem, abs_of_nonneg (by positivity)]
    have hle1 : 1 / ((p : ℝ) - 1) ≤ 1 := by
      rw [div_le_one hp1]
      linarith
    have hnn : 0 ≤ 4 / (p : ℝ) ^ 2 := by positivity
    linarith
  · rw [ite_eq_right hpn, abs_neg, abs_of_nonneg (by positivity)]
    have hle4 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 4 / (p : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hp1) (sq_pos_of_pos hp0)]
      nlinarith
    have hif : 0 ≤ (if p ∈ n.primeFactors then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    linarith

private lemma summable_norm_cReal {n : ℕ} (hn0 : n ≠ 0) :
    Summable (fun q : ℕ => ‖cReal n q‖) := by
  have hpow_has : ∀ {p : ℕ}, p.Prime →
      HasSum (fun e : ℕ => ‖cReal n (p ^ e)‖) (1 + |GoldbachMajorArc.localCoefficient p n|) := by
    intro p hp
    have hh := hasSum_two_terms (fun e : ℕ => ‖cReal n (p ^ e)‖) (fun k => by
      simp [cReal_higher_power n hp k])
    simpa [pow_zero, pow_one, cReal_one, cReal_prime n hp, Real.norm_eq_abs] using hh
  have hpow_norm : ∀ {p : ℕ}, p.Prime → Summable (fun e : ℕ => ‖‖cReal n (p ^ e)‖‖) := by
    intro p hp
    simpa only [norm_norm] using (hpow_has hp).summable
  have h1 : ‖cReal n 1‖ = 1 := by simp [cReal_one]
  have hmul : ∀ {a b : ℕ}, a.Coprime b → ‖cReal n (a * b)‖ = ‖cReal n a‖ * ‖cReal n b‖ := by
    intro a b hab
    rw [cReal_mul n hab, norm_mul]
  apply summable_of_sum_range_le (fun q => norm_nonneg _)
    (c := Real.exp ((n.primeFactors.card : ℝ) + 4 * ∑' m : ℕ, 1 / (m : ℝ) ^ 2))
  intro N
  have hmem : ∀ d ∈ Finset.range N, d ≠ 0 → d ∈ Nat.factoredNumbers (Finset.range N) := by
    intro d hd hdn
    rw [Nat.mem_factoredNumbers']
    intro q _ hqd
    exact Finset.mem_range.mpr
      (lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hdn) hqd) (Finset.mem_range.mp hd))
  obtain ⟨hsum_sub, hHasSum⟩ :=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
      (f := fun d : ℕ => ‖cReal n d‖) h1 hmul hpow_norm (Finset.range N)
  have hsum_sub' : Summable (fun m : Nat.factoredNumbers (Finset.range N) => ‖cReal n (m : ℕ)‖) := by
    simpa only [norm_norm] using hsum_sub
  have hind : Summable ((Nat.factoredNumbers (Finset.range N)).indicator (fun d => ‖cReal n d‖)) :=
    summable_subtype_iff_indicator.mp hsum_sub'
  have hstep1 : ∑ d ∈ Finset.range N, ‖cReal n d‖ ≤
      ∑ d ∈ Finset.range N,
        (Nat.factoredNumbers (Finset.range N)).indicator (fun d => ‖cReal n d‖) d := by
    refine Finset.sum_le_sum fun d hd => ?_
    by_cases hd0 : d = 0
    · subst hd0
      rw [cReal_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) 0
    · rw [Set.indicator_of_mem (hmem d hd hd0)]
  have hstep2 := hind.sum_le_tsum (Finset.range N)
    (fun i _ => Set.indicator_nonneg (fun _ _ => norm_nonneg _) i)
  have hstep3 :
      ∑' d : ℕ, (Nat.factoredNumbers (Finset.range N)).indicator (fun d => ‖cReal n d‖) d =
        ∏ p ∈ Finset.range N with Nat.Prime p, ∑' e : ℕ, ‖cReal n (p ^ e)‖ := by
    rw [← tsum_subtype (Nat.factoredNumbers (Finset.range N)) (fun d => ‖cReal n d‖)]
    exact hHasSum.tsum_eq
  have hstep4 :
      (∏ p ∈ Finset.range N with Nat.Prime p, ∑' e : ℕ, ‖cReal n (p ^ e)‖) ≤
        ∏ p ∈ Finset.range N with Nat.Prime p,
          Real.exp ((if p ∈ n.primeFactors then (1 : ℝ) else 0) + 4 / (p : ℝ) ^ 2) := by
    refine Finset.prod_le_prod₀ (fun p _ => tsum_nonneg fun _ => norm_nonneg _) fun p hp => ?_
    have hpr := (Finset.mem_filter.mp hp).2
    rw [(hpow_has hpr).tsum_eq]
    have hb := abs_localCoefficient_le hn0 hpr
    have hexp := Real.add_one_le_exp ((if p ∈ n.primeFactors then (1 : ℝ) else 0) + 4 / (p : ℝ) ^ 2)
    linarith
  have hstep5 :
      (∏ p ∈ Finset.range N with Nat.Prime p,
          Real.exp ((if p ∈ n.primeFactors then (1 : ℝ) else 0) + 4 / (p : ℝ) ^ 2)) ≤
        Real.exp ((n.primeFactors.card : ℝ) + 4 * ∑' m : ℕ, 1 / (m : ℝ) ^ 2) := by
    rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_add_distrib]
    have hcard :
        (∑ p ∈ Finset.range N with Nat.Prime p,
            (if p ∈ n.primeFactors then (1 : ℝ) else 0)) ≤ (n.primeFactors.card : ℝ) := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_le_card (fun p hp => (Finset.mem_filter.mp hp).2)
    have hsum2 : Summable (fun m : ℕ => 1 / (m : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hsq :
        (∑ p ∈ Finset.range N with Nat.Prime p, 4 / (p : ℝ) ^ 2) ≤
          4 * ∑' m : ℕ, 1 / (m : ℝ) ^ 2 := by
      have hfactor :
          (∑ p ∈ Finset.range N with Nat.Prime p, 4 / (p : ℝ) ^ 2) =
            4 * ∑ p ∈ Finset.range N with Nat.Prime p, 1 / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hfactor]
      exact mul_le_mul_of_nonneg_left
        (hsum2.sum_le_tsum _ fun _ _ => by positivity) (by norm_num)
    linarith
  exact hstep1.trans (hstep2.trans (hstep3.le.trans (hstep4.trans hstep5)))

private lemma summable_cReal {n : ℕ} (hn0 : n ≠ 0) : Summable (cReal n) :=
  (summable_norm_cReal hn0).of_norm

private lemma summable_norm_coeff {n : ℕ} (hn0 : n ≠ 0) :
    Summable (fun q : ℕ => ‖GoldbachMajorArc.coefficient q n‖) := by
  simpa only [norm_cReal] using summable_norm_cReal hn0

private def cOdd (q : ℕ) : ℝ :=
  if Odd q then cReal 2 q else 0

private lemma hasProd_baseFactor : HasProd baseFactor (∏' p : ℕ, baseFactor p) := by
  have h1 : cOdd 1 = 1 := by simp [cOdd, cReal_one]
  have h0 : cOdd 0 = 0 := by simp [cOdd]
  have hmul : ∀ {a b : ℕ}, a.Coprime b → cOdd (a * b) = cOdd a * cOdd b := by
    intro a b hab
    by_cases ha : Odd a <;> by_cases hb : Odd b <;>
      simp [cOdd, Nat.odd_mul, ha, hb, cReal_mul 2 hab]
  have hsum : Summable (fun q : ℕ => ‖cOdd q‖) := by
    refine (summable_norm_cReal (n := 2) (by decide)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun q => ?_
    unfold cOdd
    split_ifs <;> simp
  have heuler := EulerProduct.eulerProduct_hasProd h1 hmul hsum h0
  have hloc : (fun p : Nat.Primes => ∑' e : ℕ, cOdd ((p : ℕ) ^ e)) =
      (baseFactor ∘ Subtype.val) := by
    ext ⟨p, hp⟩
    have hh := hasSum_two_terms (fun e : ℕ => cOdd (p ^ e)) (fun k => by
      unfold cOdd
      simp [cReal_higher_power 2 hp k])
    rw [hh.tsum_eq, pow_zero, pow_one, h1]
    by_cases hp2 : p = 2
    · subst hp2
      simp [cOdd, baseFactor]
    · have hgt2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
      have hodd : Odd p := hp.odd_of_ne_two hp2
      have hndvd : ¬ p ∣ 2 := by
        intro hd
        have := Nat.le_of_dvd (by decide) hd
        omega
      simp only [Function.comp_apply, cOdd, ite_eq_left hodd, cReal_prime 2 hp,
        GoldbachMajorArc.localCoefficient, ite_eq_right hndvd, baseFactor, hp, hgt2, and_self,
        ite_true]
      ring
  rw [hloc] at heuler
  have hind : HasProd ({p : ℕ | Nat.Prime p}.mulIndicator baseFactor) (∑' q : ℕ, cOdd q) :=
    hasProd_subtype_iff_mulIndicator.mp heuler
  have heq : {p : ℕ | Nat.Prime p}.mulIndicator baseFactor = baseFactor := by
    ext p
    by_cases hp : Nat.Prime p <;> simp [Set.mulIndicator, baseFactor, hp]
  rw [heq] at hind
  rwa [hind.tprod_eq]

private def corrFactor (n p : ℕ) : ℝ :=
  if p = 2 then 2
  else if p ∈ n.primeFactors.filter (fun r => 2 < r) then ((p : ℝ) - 1) / ((p : ℝ) - 2)
  else 1

private lemma hasProd_corrFactor (n : ℕ) :
    HasProd (corrFactor n)
      (2 * ∏ p ∈ n.primeFactors with 2 < p, ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  let T := n.primeFactors.filter (fun r => 2 < r)
  let S := insert 2 T
  have hout : ∀ p ∉ S, corrFactor n p = 1 := by
    intro p hp
    simp only [S, Finset.mem_insert, not_or] at hp
    simp [corrFactor, T, hp.1, hp.2]
  have hp := hasProd_of_outside_one S (corrFactor n) hout
  have h2not : 2 ∉ T := by simp [T]
  have hprod : ∏ p ∈ S, corrFactor n p =
      2 * ∏ p ∈ T, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    rw [Finset.prod_insert h2not]
    have h2 : corrFactor n 2 = 2 := by simp [corrFactor]
    rw [h2]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hgt : 2 < p := (Finset.mem_filter.mp hp).2
    have hne : p ≠ 2 := by omega
    simp [corrFactor, hne, T, hp]
  rwa [hprod] at hp

private lemma tsum_cReal_eq_singularSeries {n : ℕ} (hn_even : Even n) (hn0 : n ≠ 0) :
    ∑' q : ℕ, cReal n q = singularSeries n := by
  have heuler := EulerProduct.eulerProduct_hasProd (cReal_one n) (fun {a b} hab => cReal_mul n hab)
    (summable_norm_cReal hn0) (cReal_zero n)
  let fLoc : ℕ → ℝ := fun p => if Nat.Prime p then 1 + GoldbachMajorArc.localCoefficient p n else 1
  have hloc : (fun p : Nat.Primes => ∑' e : ℕ, cReal n ((p : ℕ) ^ e)) = (fLoc ∘ Subtype.val) := by
    ext ⟨p, hp⟩
    have hh := hasSum_two_terms (fun e : ℕ => cReal n (p ^ e)) (cReal_higher_power n hp)
    rw [hh.tsum_eq, pow_zero, pow_one, cReal_one, cReal_prime n hp]
    simp [fLoc, hp]
  rw [hloc] at heuler
  have hind : HasProd ({p : ℕ | Nat.Prime p}.mulIndicator fLoc) (∑' q : ℕ, cReal n q) :=
    hasProd_subtype_iff_mulIndicator.mp heuler
  have hind_eq : {p : ℕ | Nat.Prime p}.mulIndicator fLoc = fLoc := by
    ext p
    by_cases hp : Nat.Prime p <;> simp [Set.mulIndicator, fLoc, hp]
  rw [hind_eq] at hind
  have hfact : fLoc = fun p => baseFactor p * corrFactor n p := by
    ext p
    by_cases hp : Nat.Prime p
    · by_cases hp2 : p = 2
      · subst hp2
        have hd2 : 2 ∣ n := even_iff_two_dvd.mp hn_even
        simp [fLoc, Nat.prime_two, GoldbachMajorArc.localCoefficient, hd2, baseFactor, corrFactor]
        norm_num
      · have hgt2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
        have hgt2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hgt2
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have hp2R : (p : ℝ) - 2 ≠ 0 := by linarith
        by_cases hpn : p ∣ n
        · have hmem : p ∈ n.primeFactors.filter (fun r => 2 < r) :=
            Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩, hgt2⟩
          simp only [fLoc, hp, ite_true, GoldbachMajorArc.localCoefficient, hpn, baseFactor,
            hgt2, and_self, corrFactor, hp2, ite_false, hmem]
          field_simp
          ring
        · have hnmem : p ∉ n.primeFactors.filter (fun r => 2 < r) := by
            intro hm
            exact hpn (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hm).1)
          simp only [fLoc, hp, ite_true, GoldbachMajorArc.localCoefficient, hpn, ite_false,
            baseFactor, hgt2, and_self, corrFactor, hp2, hnmem]
          ring
    · have hp2 : p ≠ 2 := by rintro rfl; exact hp Nat.prime_two
      have hnmem : p ∉ n.primeFactors.filter (fun r => 2 < r) := by
        intro hm
        exact hp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hm).1)
      simp [fLoc, hp, baseFactor, corrFactor, hp2, hnmem]
  rw [hfact] at hind
  have hmul := hasProd_baseFactor.mul (hasProd_corrFactor n)
  have heq := hind.unique hmul
  rw [heq]
  unfold singularSeries
  ring

private lemma sum_Icc_eq_sum_range_cReal (n D : ℕ) :
    ∑ q ∈ Finset.Icc 1 D, cReal n q = ∑ q ∈ Finset.range (D + 1), cReal n q := by
  have hins : Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) := by
    ext q
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hins, Finset.sum_insert (by simp), cReal_zero, zero_add]

private lemma one_third_le_singularSeries {n : ℕ} (hn_even : Even n) (hn0 : n ≠ 0) :
    (1 : ℝ) / 3 ≤ singularSeries n := by
  rw [← tsum_cReal_eq_singularSeries hn_even hn0]
  have htend : Tendsto (fun Q : ℕ => ∑ q ∈ Finset.range (Q + 2), cReal n q)
      atTop (nhds (∑' q : ℕ, cReal n q)) :=
    (summable_cReal hn0).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
  refine ge_of_tendsto' htend fun Q => ?_
  rw [show Q + 2 = (Q + 1) + 1 by omega, ← sum_Icc_eq_sum_range_cReal]
  let W : ℕ → ℝ := fun q => if q ≤ Q + 1 then 1 else 0
  have hfl := GoldbachMajorArc.arithmetic_floor (Q := Q + 1) hn_even W
    (fun k => by dsimp [W]; split_ifs <;> norm_num)
    (fun i j _ hij => by
      by_cases hj : j ≤ Q + 1
      · have hi : i ≤ Q + 1 := hij.trans hj
        simp [W, hi, hj]
      · by_cases hi : i ≤ Q + 1 <;> simp [W, hi, hj])
    (fun q hq => by dsimp [W]; exact ite_eq_right (by omega))
  have hW1 : W 1 = 1 := by simp [W]
  have hsumW : (∑ q ∈ Finset.Icc 1 (Q + 1), (GoldbachMajorArc.coefficient q n).re * W q) =
      ∑ q ∈ Finset.Icc 1 (Q + 1), cReal n q := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hle : q ≤ Q + 1 := (Finset.mem_Icc.mp hq).2
    simp [cReal, W, hle]
  linarith

private def infTail (R n : ℕ) : ℝ :=
  ∑' k : ℕ, ‖GoldbachMajorArc.coefficient (k + (R + 1)) n‖

private lemma infTail_nonneg (R n : ℕ) : 0 ≤ infTail R n :=
  tsum_nonneg fun _ => norm_nonneg _

private lemma sum_range_add_infTail {n : ℕ} (hn0 : n ≠ 0) (R : ℕ) :
    (∑ q ∈ Finset.range (R + 1), ‖GoldbachMajorArc.coefficient q n‖) + infTail R n =
      ∑' q : ℕ, ‖GoldbachMajorArc.coefficient q n‖ :=
  (summable_norm_coeff hn0).sum_add_tsum_nat_add (R + 1)

private lemma infTail_anti {R D n : ℕ} (hn0 : n ≠ 0) (hRD : R ≤ D) :
    infTail D n ≤ infTail R n := by
  have hR := sum_range_add_infTail hn0 R
  have hD := sum_range_add_infTail hn0 D
  have hle : (∑ q ∈ Finset.range (R + 1), ‖GoldbachMajorArc.coefficient q n‖) ≤
      ∑ q ∈ Finset.range (D + 1), ‖GoldbachMajorArc.coefficient q n‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => norm_nonneg _)
  linarith

private lemma sum_Ioc_eq_sub_infTail {R D n : ℕ} (hn0 : n ≠ 0) (hRD : R ≤ D) :
    (∑ q ∈ Finset.Ioc R D, ‖GoldbachMajorArc.coefficient q n‖) =
      infTail R n - infTail D n := by
  have hunion : Finset.range (R + 1) ∪ Finset.Ioc R D = Finset.range (D + 1) := by
    ext q
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.range (R + 1)) (Finset.Ioc R D) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2
    omega
  have hsum := Finset.sum_union hdisj (f := fun q => ‖GoldbachMajorArc.coefficient q n‖)
  rw [hunion] at hsum
  have hR := sum_range_add_infTail hn0 R
  have hD := sum_range_add_infTail hn0 D
  linarith

private lemma sum_Ioc_le_infTail {R D n : ℕ} (hn0 : n ≠ 0) (hRD : R ≤ D) :
    (∑ q ∈ Finset.Ioc R D, ‖GoldbachMajorArc.coefficient q n‖) ≤ infTail R n := by
  rw [sum_Ioc_eq_sub_infTail hn0 hRD]
  linarith [infTail_nonneg D n]

private lemma tendsto_infTail_zero {n : ℕ} (hn0 : n ≠ 0) :
    Tendsto (fun D : ℕ => infTail D n) atTop (nhds 0) := by
  have hs := (summable_norm_coeff hn0).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hcon : Tendsto (fun _ : ℕ => ∑' q : ℕ, ‖GoldbachMajorArc.coefficient q n‖)
      atTop (nhds (∑' q : ℕ, ‖GoldbachMajorArc.coefficient q n‖)) := tendsto_const_nhds
  have hsub := hcon.sub hs
  rw [sub_self] at hsub
  refine hsub.congr fun D => ?_
  have hD := sum_range_add_infTail hn0 D
  dsimp
  linarith

private lemma dyadic_infTail_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℕ, ∀ J : ℕ, 1 ≤ J →
      (∑ i ∈ Finset.Ico J (2 * J), infTail R (2 * i)) ≤ δ * (J : ℝ) := by
  obtain ⟨R, hR⟩ := BulkCoefficientTail.coefficient_tail hδ
  refine ⟨R, fun J hJ => ?_⟩
  have htend_set : ∀ t : Finset ℕ, (∀ i ∈ t, 2 * i ≠ 0) →
      Tendsto
        (fun k : ℕ => ∑ i ∈ t,
          ∑ q ∈ Finset.Ioc R (k + R), ‖GoldbachMajorArc.coefficient q (2 * i)‖)
        atTop (nhds (∑ i ∈ t, infTail R (2 * i))) := by
    intro t ht
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      simp only [Finset.sum_insert his]
      refine Tendsto.add ?_ (ih fun m hm => ht m (Finset.mem_insert_of_mem hm))
      have hi0 : 2 * i ≠ 0 := ht i (Finset.mem_insert_self i s)
      have h0 : Tendsto (fun k : ℕ => infTail R (2 * i) - infTail (k + R) (2 * i))
          atTop (nhds (infTail R (2 * i) - 0)) :=
        tendsto_const_nhds.sub ((tendsto_infTail_zero hi0).comp (tendsto_add_atTop_nat R))
      rw [sub_zero] at h0
      exact h0.congr fun k => (sum_Ioc_eq_sub_infTail hi0 (Nat.le_add_left R k)).symm
  have htend := htend_set (Finset.Ico J (2 * J)) fun i hi => by
    have := (Finset.mem_Ico.mp hi).1
    omega
  exact le_of_tendsto' htend fun k => hR J (k + R)

private lemma singularSeries_sub_partial_le {n : ℕ} (hn_even : Even n) (hn0 : n ≠ 0) (D : ℕ) :
    |singularSeries n - ∑ q ∈ Finset.Icc 1 D, cReal n q| ≤ infTail D n := by
  rw [← tsum_cReal_eq_singularSeries hn_even hn0, sum_Icc_eq_sum_range_cReal]
  have hsplit := (summable_cReal hn0).sum_add_tsum_nat_add (D + 1)
  have hdiff : (∑' q : ℕ, cReal n q) - (∑ q ∈ Finset.range (D + 1), cReal n q) =
      ∑' k : ℕ, cReal n (k + (D + 1)) := by linarith
  rw [hdiff, ← Real.norm_eq_abs]
  have hsum_shift : Summable (fun k : ℕ => ‖cReal n (k + (D + 1))‖) :=
    (summable_nat_add_iff (f := fun q : ℕ => ‖cReal n q‖) (D + 1)).mpr (summable_norm_cReal hn0)
  calc
    ‖∑' k : ℕ, cReal n (k + (D + 1))‖ ≤ ∑' k : ℕ, ‖cReal n (k + (D + 1))‖ :=
      norm_tsum_le_tsum_norm hsum_shift
    _ = infTail D n := by
      unfold infTail
      simp_rw [norm_cReal]

private noncomputable def expMode (m : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ))

private lemma integral_expMode (m : ℤ) :
    (∫ t in (0 : ℝ)..1, expMode m t) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [expMode]
  · simp only [hm, ite_false]
    set c : ℂ := (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
    have hc : c ≠ 0 := by
      dsimp only [c]
      exact mul_ne_zero (Int.cast_ne_zero.mpr hm)
        (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      simpa [mul_div_cancel_right₀ _ hc] using h1.cexp.div_const c
    have hcont : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ))) := by fun_prop
    unfold expMode
    change (∫ t in (0 : ℝ)..1, Complex.exp (c * (t : ℂ))) = 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have hexp1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have hexp0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [hexp1, hexp0, sub_self]

private lemma conv_eq_integral_F (n : ℕ) :
    ((conv n : ℝ) : ℂ) = ∫ t in (0 : ℝ)..1, F n n w t := by
  have expand (t : ℝ) :
      F n n w t = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        ((w j : ℂ) * (w k : ℂ)) * expMode ((j : ℤ) + (k : ℤ) - (n : ℤ)) t := by
    unfold F S
    rw [pow_two, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hm :
        BulkSignedExceptionDensityProof.phase ((j : ℝ) * t) *
            BulkSignedExceptionDensityProof.phase ((k : ℝ) * t) *
            BulkSignedExceptionDensityProof.phase (-(n : ℝ) * t) =
          expMode ((j : ℤ) + (k : ℤ) - (n : ℤ)) t := by
      unfold BulkSignedExceptionDensityProof.phase expMode
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← hm]
    ring
  have hfun (j k : ℕ) : Continuous (fun t : ℝ =>
      ((w j : ℂ) * (w k : ℂ)) * expMode ((j : ℤ) + (k : ℤ) - (n : ℤ)) t) := by
    unfold expMode
    fun_prop
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum
    (fun j _ => (continuous_finsetSum _ fun k _ => hfun j k).intervalIntegrable 0 1)]
  symm
  calc
    (∑ j ∈ Finset.range (n + 1),
        ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range (n + 1),
          ((w j : ℂ) * (w k : ℂ)) * expMode ((j : ℤ) + (k : ℤ) - (n : ℤ)) t) =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        ((w j : ℂ) * (w k : ℂ)) *
          (if (j : ℤ) + (k : ℤ) - (n : ℤ) = 0 then (1 : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_finsetSum fun k _ => (hfun j k).intervalIntegrable 0 1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_expMode]
    _ = ∑ j ∈ Finset.range (n + 1), (w j : ℂ) * (w (n - j) : ℂ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Finset.sum_eq_single (n - j)]
      · have h0 : (j : ℤ) + ((n - j : ℕ) : ℤ) - (n : ℤ) = 0 := by omega
        simp [h0]
      · intro k _ hkne
        have hnz : (j : ℤ) + (k : ℤ) - (n : ℤ) ≠ 0 := by omega
        simp [hnz]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (by omega))).elim
    _ = ((conv n : ℝ) : ℂ) := by
      unfold conv
      push_cast
      rfl

private abbrev Q := GoldbachMajorArc.Polylog.cutoff
private abbrev A (B n : ℕ) := GoldbachBlockGeometry.arcs (Q B n) n

private lemma cutoff_eventually_le (B : ℕ) : ∀ᶠ n : ℕ in atTop, (Nat.log 2 (n + 2)) ^ B ≤ n := by
  have asy := (isLittleO_log_rpow_rpow_atTop (B : ℝ) (by norm_num : (0 : ℝ) < 1)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hbound := asy.bound (show 0 < (4 : ℝ)⁻¹ ^ B by positivity)
  filter_upwards [hbound, eventually_ge_atTop (2 : ℕ)] with n hn hn2
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN : 2 ≤ (n : ℝ) := by exact_mod_cast hn2
  have hlog := Real.log_nonneg (by linarith : 1 ≤ (n : ℝ))
  have hnat := Real.natLog_le_logb (n + 2) 2
  simp only [Nat.cast_ofNat, Nat.cast_add, Real.logb] at hnat
  have h₂ := Real.log_two_gt_d9
  have hlog2 : 0 < Real.log 2 := by linarith
  have hh := (le_div_iff₀ hlog2).mp hnat
  have harg := Real.log_le_log (by positivity : 0 < (n : ℝ) + 2)
    (show (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 by nlinarith)
  rw [Real.log_pow] at harg
  have hcut : (Nat.log 2 (n + 2) : ℝ) ≤ 4 * Real.log n := by
    norm_num1 at harg
    nlinarith only [mul_nonneg (Nat.cast_nonneg (Nat.log 2 (n + 2)) : (0 : ℝ) ≤ _)
      (show 0 ≤ Real.log 2 - 1 / 2 by linarith), hh, harg]
  change ‖(Real.log (n : ℝ)) ^ (B : ℝ)‖ ≤ _ * ‖(n : ℝ) ^ (1 : ℝ)‖ at hn
  simp only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hlog B), abs_of_nonneg hnpos.le] at hn
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) hcut B
  rw [mul_pow] at hpow
  have hpos : 0 < (4 : ℝ) ^ B := by positivity
  rw [inv_pow, inv_mul_eq_div] at hn
  have hlast : (Nat.log 2 (n + 2) : ℝ) ^ B ≤ (n : ℝ) :=
    hpow.trans (by simpa only [mul_comm] using (le_div_iff₀ hpos).mp hn)
  exact_mod_cast hlast

private lemma cutoff_ge_eventually (B : ℕ) (hB : B ≠ 0) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, K ≤ Q B n := by
  filter_upwards [eventually_ge_atTop (2 ^ K : ℕ)] with n hn
  have hlog : K ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  exact hlog.trans (Nat.le_self_pow hB _)

private lemma cutoff_separated (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2 * (Q B n) ^ 2 < n := by
  filter_upwards [eventually_ge_atTop (8 : ℕ), cutoff_eventually_le (B * 2 + 1)] with n hn8 hcut
  let L := Nat.log 2 (n + 2)
  have hL : 2 < L := by
    have : 3 ≤ L := Nat.le_log_of_pow_le (by decide) (by omega)
    omega
  have hLp : 0 < L := by omega
  change 2 * (L ^ B) ^ 2 < n
  calc
    2 * (L ^ B) ^ 2 < L * (L ^ B) ^ 2 :=
      Nat.mul_lt_mul_of_pos_right hL (pow_pos (pow_pos hLp _) _)
    _ = L * L ^ (B * 2) := by rw [pow_mul]
    _ = L ^ (B * 2 + 1) := (pow_succ' L (B * 2)).symm
    _ ≤ n := hcut

private lemma tendsto_four_mul : Tendsto (fun j : ℕ => 4 * j) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop b] with j hj
  omega

private lemma small_radius_budget (R B : ℕ) (hB : B ≠ 0) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ((R : ℝ) / (2 * (Q B n : ℝ))) * (4 * Real.sqrt R) ≤ a := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((R : ℝ) * (4 * Real.sqrt R) / (2 * a) + 1)
  have hKR : (R : ℝ) * (4 * Real.sqrt R) < 2 * a * (K : ℝ) := by
    have h := (div_lt_iff₀ (show 0 < 2 * a by positivity)).mp
      (lt_of_lt_of_le (lt_add_one _) hK.le)
    linarith
  have hKpos : (0 : ℝ) < K := by
    have h : 0 ≤ (R : ℝ) * (4 * Real.sqrt R) / (2 * a) := by positivity
    linarith
  filter_upwards [cutoff_ge_eventually B hB K] with n hn
  have hnR : (K : ℝ) ≤ Q B n := by exact_mod_cast hn
  have hQ : 0 < 2 * (Q B n : ℝ) := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hQ]
  nlinarith only [hKR, mul_le_mul_of_nonneg_left hnR ha.le]

private lemma weight_energy (M : ℕ) :
    (∑ k ∈ Finset.range (M + 1), (w k) ^ 2) ≤ ((M : ℝ) + 1) * (Real.log M) ^ 2 := by
  calc
    (∑ k ∈ Finset.range (M + 1), (w k) ^ 2) ≤
        ∑ _k ∈ Finset.range (M + 1), (Real.log (M : ℝ)) ^ 2 := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hp : Nat.Prime k
      · simp only [w, ite_eq_left hp]
        exact pow_le_pow_left₀ (Real.log_natCast_nonneg k)
          (Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hkM)) 2
      · simpa [w, hp] using sq_nonneg (Real.log (M : ℝ))
    _ = ((M : ℝ) + 1) * (Real.log M) ^ 2 := by simp [Nat.cast_add]

private lemma even_moment_le {j : ℕ} (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    ∑ i ∈ Finset.Ico j (2 * j), g (2 * i) ≤ ∑ n ∈ Finset.range (4 * j + 1), g n := by
  classical
  have hi : Function.Injective (fun i : ℕ => 2 * i) := by
    intro a b h
    dsimp at h
    omega
  rw [← Finset.sum_image hi.injOn]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => hg n)
  intro n hn
  obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hn
  have hin := (Finset.mem_Ico.mp hi').2
  exact Finset.mem_range.mpr (by omega)

set_option maxHeartbeats 800000 in
private lemma fixed_minor_moment {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j : ℕ in atTop,
      (∑ i ∈ Finset.Ico j (2 * j), ‖minor (A 20 (4 * j)) (4 * j) (2 * i) w‖ ^ 2) ≤
        η * (j : ℝ) ^ 3 := by
  obtain ⟨V, hV⟩ := GoldbachEstermann.uniformMinorSum (2 : ℝ) (by norm_num)
  have hExp : 2 * ⌈(2 : ℝ)⌉₊ + 16 = (20 : ℕ) := by norm_num
  simp only [hExp] at hV
  have hlog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).comp tendsto_four_mul
  filter_upwards [tendsto_four_mul.eventually (eventually_ge_atTop V),
    hlog.eventually (eventually_ge_atTop (max (1 : ℝ) (128 / η))),
    eventually_ge_atTop (1 : ℕ)] with j hjV hjlog hj
  let M : ℕ := 4 * j
  let L : ℝ := Real.log (M : ℝ)
  have hL : 1 ≤ L := (le_max_left _ _).trans hjlog
  have hL' : 0 < L := by linarith
  have hsup (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (htA : t ∉ A 20 M) :
      ‖S M w t‖ ≤ (M : ℝ) / L ^ 2 := by
    have hb := (hV M hjV t ht htA).2
    change ‖S M w t‖ ≤ (M : ℝ) * L ^ (-(2 : ℝ)) at hb
    rwa [Real.rpow_neg hL'.le, Real.rpow_ofNat, ← div_eq_mul_inv] at hb
  have hU : 0 ≤ (M : ℝ) / L ^ 2 := by positivity
  have hb := WindowBessel.minorFourthMoment M (M + 1) w (A 20 M) ((M : ℝ) / L ^ 2)
    (GoldbachEstermann.measurable_block_arcs (Q 20 M) M) hU hsup
  change (∑ n ∈ Finset.range (M + 1), ‖minor (A 20 M) M n w‖ ^ 2) ≤
    ((M : ℝ) / L ^ 2) ^ 2 * ∑ k ∈ Finset.range (M + 1), (w k) ^ 2 at hb
  have hMw : (M : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast (show M + 1 ≤ 2 * M by omega)
  have hpos : 0 < L ^ 2 := by positivity
  have hLbig : 128 ≤ η * L := by
    have h := (le_max_right (1 : ℝ) (128 / η)).trans hjlog
    rw [mul_comm η L]
    exact (div_le_iff₀ hη).mp h
  have hLsquared : L ≤ L ^ 2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hL) hL'.le]
  have hsmall : 128 / L ^ 2 ≤ η :=
    (div_le_iff₀ hpos).mpr (hLbig.trans
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hLsquared hη.le))
  calc
    (∑ i ∈ Finset.Ico j (2 * j), ‖minor (A 20 M) M (2 * i) w‖ ^ 2) ≤
        ∑ n ∈ Finset.range (M + 1), ‖minor (A 20 M) M n w‖ ^ 2 :=
      even_moment_le _ (fun _ => sq_nonneg _)
    _ ≤ ((M : ℝ) / L ^ 2) ^ 2 * ∑ k ∈ Finset.range (M + 1), (w k) ^ 2 := hb
    _ ≤ ((M : ℝ) / L ^ 2) ^ 2 * ((2 * (M : ℝ)) * L ^ 2) :=
      mul_le_mul_of_nonneg_left ((weight_energy M).trans (mul_le_mul_of_nonneg_right hMw hpos.le))
        (sq_nonneg _)
    _ = (128 / L ^ 2) * (j : ℝ) ^ 3 := by
      dsimp only [M]
      push_cast
      field_simp
      ring
    _ ≤ η * (j : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hsmall (by positivity)

private lemma count_above {α : Type*} (s : Finset α) (g : α → ℝ)
    (hn : ∀ x ∈ s, 0 ≤ g x) (a : ℝ) :
    ((s.filter (fun x => a ≤ g x)).card : ℝ) * a ≤ ∑ x ∈ s, g x := by
  calc
    ((s.filter (fun x => a ≤ g x)).card : ℝ) * a =
        ∑ _x ∈ s.filter (fun x => a ≤ g x), a := by simp [nsmul_eq_mul]
    _ ≤ ∑ x ∈ s.filter (fun x => a ≤ g x), g x :=
      Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x ∈ s, g x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x hx _ => hn x hx)

def badIdx (ε : ℝ) (J : ℕ) : Finset ℕ :=
  (Finset.Ico J (2 * J)).filter (fun i =>
    ε * singularSeries (2 * i) * ((2 * i : ℕ) : ℝ) <
      |conv (2 * i) - singularSeries (2 * i) * ((2 * i : ℕ) : ℝ)|)

private lemma sqrt_cutoff_le {D J : ℕ} {a : ℝ} (ha : 0 < a) (hJ1 : 1 ≤ J)
    (hsep : 2 * D ^ 2 < 4 * J) (hJbig : 512 / a ^ 4 ≤ (J : ℝ)) :
    4 * Real.sqrt D ≤ a * (J : ℝ) := by
  have hD2 : (D : ℝ) ^ 2 ≤ 2 * (J : ℝ) := by exact_mod_cast (show D ^ 2 ≤ 2 * J by omega)
  have hsqD : (Real.sqrt D) ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
  have hJR1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
  have h512 : 512 ≤ (J : ℝ) * a ^ 4 := (div_le_iff₀ (by positivity)).mp hJbig
  have hJpow : (J : ℝ) ^ 2 ≤ (J : ℝ) ^ 4 := by
    nlinarith [sq_nonneg ((J : ℝ) - 1)]
  have h4 : ((4 * Real.sqrt D) ^ 2) ^ 2 ≤ ((a * (J : ℝ)) ^ 2) ^ 2 := by
    have hlhs : ((4 * Real.sqrt D) ^ 2) ^ 2 = 256 * (D : ℝ) ^ 2 := by
      calc
        ((4 * Real.sqrt D) ^ 2) ^ 2 = (16 * (Real.sqrt D) ^ 2) ^ 2 := by ring
        _ = (16 * (D : ℝ)) ^ 2 := by rw [hsqD]
        _ = 256 * (D : ℝ) ^ 2 := by ring
    rw [hlhs]
    have h1 : 256 * (D : ℝ) ^ 2 ≤ 512 * (J : ℝ) := by linarith
    have h2 : 512 * (J : ℝ) ≤ a ^ 4 * (J : ℝ) ^ 2 := by nlinarith
    have h3 : a ^ 4 * (J : ℝ) ^ 2 ≤ ((a * (J : ℝ)) ^ 2) ^ 2 := by
      have : ((a * (J : ℝ)) ^ 2) ^ 2 = a ^ 4 * (J : ℝ) ^ 4 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hJpow (by positivity)
    linarith
  have h2 : (4 * Real.sqrt D) ^ 2 ≤ (a * (J : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (4 * Real.sqrt D), sq_nonneg (a * (J : ℝ))]
  have hpos1 : 0 ≤ 4 * Real.sqrt D := by positivity
  have hpos2 : 0 ≤ a * (J : ℝ) := by positivity
  nlinarith

set_option maxHeartbeats 1200000 in
private lemma dyadic_bad_bound (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ J₀ : ℕ, 1 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J → ((badIdx ε J).card : ℝ) ≤ η * (J : ℝ) := by
  let a : ℝ := ε / 54
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨R, hR⟩ := dyadic_infTail_bound (δ := η * ε / 48) (by positivity)
  have hMcond := (((cutoff_ge_eventually 20 (by decide) (max 1 R)).and (cutoff_separated 20)).and
    (small_radius_budget R 20 (by decide) ha)).and
    (GoldbachMajorArc.Polylog.eventually_totalArcError_lt 20 0 (by decide) ha)
  have hmom := fixed_minor_moment (η := η * ε ^ 2 / 32) (by positivity)
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp
    (((eventually_ge_atTop (max 1 (⌈512 / a ^ 4⌉₊ + 1))).and
      (tendsto_four_mul.eventually hMcond)).and hmom)
  refine ⟨max 1 J₁, le_max_left _ _, fun J hJ => ?_⟩
  have hJ1 : 1 ≤ J := (le_max_left 1 J₁).trans hJ
  have hJ' : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ1
  obtain ⟨⟨hJbig_nat, ⟨⟨⟨hcutM, hsepM⟩, hradM⟩, herrM⟩⟩, hmoment⟩ :=
    hJ₁ J ((le_max_right 1 J₁).trans hJ)
  have hJbig : 512 / a ^ 4 ≤ (J : ℝ) := by
    have hle : ⌈512 / a ^ 4⌉₊ + 1 ≤ J := (le_max_right _ _).trans hJbig_nat
    have hlt : 512 / a ^ 4 ≤ (⌈512 / a ^ 4⌉₊ : ℝ) := Nat.le_ceil _
    have hcast : (⌈512 / a ^ 4⌉₊ : ℝ) ≤ (J : ℝ) := by exact_mod_cast (by omega : ⌈512 / a ^ 4⌉₊ ≤ J)
    linarith
  let M : ℕ := 4 * J
  let D : ℕ := Q 20 M
  let s := Finset.Ico J (2 * J)
  let f (i : ℕ) : ℝ := ‖minor (A 20 M) M (2 * i) w‖
  let v (i : ℕ) : ℝ := infTail R (2 * i)
  let B₁ := s.filter (fun i => (ε / 4) * (J : ℝ) ≤ f i)
  let B₂ := s.filter (fun i => ε / 24 ≤ v i)
  have hDpos : 0 < D := (le_max_left 1 R).trans hcutM
  have hRD : R ≤ D := (le_max_right 1 R).trans hcutM
  have hsqrtD : 4 * Real.sqrt D ≤ a * (J : ℝ) := sqrt_cutoff_le ha hJ1 hsepM hJbig
  have hrad : ((R : ℝ) / (D : ℝ)) * (4 * Real.sqrt R) ≤ 2 * a := by
    have hD0 : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
    have hre : ((R : ℝ) / (D : ℝ)) * (4 * Real.sqrt R) =
        2 * (((R : ℝ) / (2 * (D : ℝ))) * (4 * Real.sqrt R)) := by field_simp
    linarith [hradM]
  have hsub : badIdx ε J ⊆ B₁ ∪ B₂ := by
    intro i hi
    obtain ⟨his, hbad⟩ := Finset.mem_filter.mp hi
    let n : ℕ := 2 * i
    have hilow := (Finset.mem_Ico.mp his).1
    have hihigh := (Finset.mem_Ico.mp his).2
    have hn_even : Even n := ⟨i, by dsimp [n]; ring⟩
    have hn0 : n ≠ 0 := by dsimp [n]; omega
    have hnM : n ≤ M := by dsimp [n, M]; omega
    have hn4J : (n : ℝ) ≤ 4 * (J : ℝ) := by exact_mod_cast hnM
    have h2Jn : 2 * (J : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * J ≤ n by dsimp [n]; omega)
    have hconvC : ((conv n : ℝ) : ℂ) = minor (A 20 M) M n w + major (A 20 M) M n w := by
      rw [conv_eq_integral_F n, full_truncation hnM w,
        ← minor_add_major (A 20 M) (GoldbachEstermann.measurable_block_arcs D M) M n w]
    let SD : ℂ := ∑ q ∈ Finset.Icc 1 D, GoldbachMajorArc.coefficient q n
    have hSD_mul : (∑ q ∈ Finset.Icc 1 D, GoldbachMajorArc.coefficient q n * ((n : ℂ) + 1)) =
        SD * (n : ℂ) + SD := by
      simp [SD, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
    have hdecomp : ((conv n - singularSeries n * (n : ℝ) : ℝ) : ℂ) =
        (minor (A 20 M) M n w +
          (major (A 20 M) M n w -
            ∑ q ∈ Finset.Icc 1 D, GoldbachMajorArc.coefficient q n * ((n : ℂ) + 1))) +
        (SD + (SD - (singularSeries n : ℂ)) * (n : ℂ)) := by
      push_cast
      rw [hconvC, hSD_mul]
      ring
    have happ := BulkSignedMajor.approximation (Q := D) (M := M) (n := n) hsepM hnM
    change ‖major (A 20 M) M n w -
        ∑ q ∈ Finset.Icc 1 D, GoldbachMajorArc.coefficient q n * ((n : ℂ) + 1)‖ ≤
      GoldbachMajorArc.Polylog.totalArcError D M (n : ℝ) +
        ∑ q ∈ Finset.Icc 1 D, ‖GoldbachMajorArc.coefficient q n‖ *
          ((q : ℝ) * (M : ℝ) / (2 * (D : ℝ))) at happ
    have hwt := BulkSignedMajor.weighted_tail_bound (M := M) (n := n) hRD (le_refl D) hDpos
    have herr_le : GoldbachMajorArc.Polylog.totalArcError D M (n : ℝ) ≤ 4 * a * (J : ℝ) := by
      have hh : GoldbachMajorArc.Polylog.totalArcError D M (n : ℝ) ≤ a * (M : ℝ) := by
        simpa only [pow_zero, one_mul] using (herrM (n : ℝ)).le
      have hMR : (M : ℝ) = 4 * (J : ℝ) := by dsimp [M]; push_cast; ring
      rw [hMR] at hh
      linarith
    have hmaj_le : ‖major (A 20 M) M n w -
          ∑ q ∈ Finset.Icc 1 D, GoldbachMajorArc.coefficient q n * ((n : ℂ) + 1)‖ ≤
        8 * a * (J : ℝ) + 2 * (J : ℝ) * v i := by
      have hMR2 : (M : ℝ) / 2 = 2 * (J : ℝ) := by dsimp [M]; push_cast; ring
      have htail1 : (∑ q ∈ Finset.Ioc R D, ‖GoldbachMajorArc.coefficient q n‖) ≤ v i :=
        sum_Ioc_le_infTail hn0 hRD
      have h1 : ((M : ℝ) / 2) * (((R : ℝ) / (D : ℝ)) * (4 * Real.sqrt R) +
            ∑ q ∈ Finset.Ioc R D, ‖GoldbachMajorArc.coefficient q n‖) ≤
          2 * (J : ℝ) * (2 * a + v i) := by
        rw [hMR2]
        exact mul_le_mul_of_nonneg_left (add_le_add hrad htail1) (by positivity)
      linarith [happ, hwt, herr_le, h1]
    have hSD_le : ‖SD‖ ≤ a * (J : ℝ) := by
      calc
        ‖SD‖ ≤ ∑ q ∈ Finset.Icc 1 D, ‖GoldbachMajorArc.coefficient q n‖ := norm_sum_le _ _
        _ ≤ 4 * Real.sqrt D := GoldbachMajorArc.sum_norm_coefficient_le_sqrt D n
        _ ≤ a * (J : ℝ) := hsqrtD
    have hSD_tail : ‖(SD - (singularSeries n : ℂ)) * (n : ℂ)‖ ≤ 4 * (J : ℝ) * v i := by
      have hSD_real : SD - (singularSeries n : ℂ) =
          (((∑ q ∈ Finset.Icc 1 D, cReal n q) - singularSeries n : ℝ) : ℂ) := by
        dsimp [SD]
        simp_rw [coeff_eq_cReal]
        push_cast
        rfl
      rw [norm_mul, hSD_real, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      have hnn : ‖(n : ℂ)‖ = (n : ℝ) := by
        rw [Complex.norm_natCast]
      rw [hnn]
      have hss : |singularSeries n - ∑ q ∈ Finset.Icc 1 D, cReal n q| ≤ v i :=
        (singularSeries_sub_partial_le hn_even hn0 D).trans (infTail_anti hn0 hRD)
      have hv0 : 0 ≤ v i := infTail_nonneg R n
      calc
        |singularSeries n - ∑ q ∈ Finset.Icc 1 D, cReal n q| * (n : ℝ) ≤ v i * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hss (Nat.cast_nonneg n)
        _ ≤ v i * (4 * (J : ℝ)) := mul_le_mul_of_nonneg_left hn4J hv0
        _ = 4 * (J : ℝ) * v i := by ring
    have htotal : |conv n - singularSeries n * (n : ℝ)| ≤
        f i + 9 * a * (J : ℝ) + 6 * (J : ℝ) * v i := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hdecomp]
      have hn1 := norm_add_le
        (minor (A 20 M) M n w +
          (major (A 20 M) M n w -
            ∑ q ∈ Finset.Icc 1 D, GoldbachMajorArc.coefficient q n * ((n : ℂ) + 1)))
        (SD + (SD - (singularSeries n : ℂ)) * (n : ℂ))
      have hn2 := norm_add_le (minor (A 20 M) M n w)
        (major (A 20 M) M n w -
          ∑ q ∈ Finset.Icc 1 D, GoldbachMajorArc.coefficient q n * ((n : ℂ) + 1))
      have hn3 := norm_add_le SD ((SD - (singularSeries n : ℂ)) * (n : ℂ))
      have hfi : ‖minor (A 20 M) M n w‖ = f i := rfl
      linarith
    have hfloor : (1 : ℝ) / 3 ≤ singularSeries n := one_third_le_singularSeries hn_even hn0
    have hlhs : (2 / 3) * ε * (J : ℝ) ≤ ε * singularSeries n * (n : ℝ) := by
      have hss0 : 0 ≤ singularSeries n := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hfloor hε.le,
        mul_le_mul_of_nonneg_left h2Jn (mul_nonneg hε.le hss0)]
    have hhalf : (1 / 2) * ε * (J : ℝ) < f i + 6 * (J : ℝ) * v i := by
      dsimp [a] at htotal
      linarith [hbad, hlhs, htotal]
    by_contra hfail
    have hn1 : f i < (ε / 4) * (J : ℝ) := by
      apply lt_of_not_ge
      intro h
      exact hfail (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨his, h⟩))
    have hn2 : v i < ε / 24 := by
      apply lt_of_not_ge
      intro h
      exact hfail (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨his, h⟩))
    have hprod := mul_lt_mul_of_pos_left hn2 (show 0 < 6 * (J : ℝ) by positivity)
    linarith
  have hB₁ : (B₁.card : ℝ) ≤ (η / 2) * (J : ℝ) := by
    have hca : (B₁.card : ℝ) * (((ε / 4) * (J : ℝ)) ^ 2) ≤ ∑ i ∈ s, (f i) ^ 2 := by
      refine le_trans ?_ (count_above s (fun i => (f i) ^ 2) (fun _ _ => sq_nonneg _)
        (((ε / 4) * (J : ℝ)) ^ 2))
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast Finset.card_le_card fun i hi => by
        obtain ⟨hi', hi''⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hi', pow_le_pow_left₀ (by positivity) hi'' 2⟩
    apply le_of_mul_le_mul_right _ (show 0 < (((ε / 4) * (J : ℝ)) ^ 2) by positivity)
    calc
      (B₁.card : ℝ) * (((ε / 4) * (J : ℝ)) ^ 2) ≤ ∑ i ∈ s, (f i) ^ 2 := hca
      _ ≤ (η * ε ^ 2 / 32) * (J : ℝ) ^ 3 := hmoment
      _ = ((η / 2) * (J : ℝ)) * (((ε / 4) * (J : ℝ)) ^ 2) := by ring
  have hB₂ : (B₂.card : ℝ) ≤ (η / 2) * (J : ℝ) := by
    have hca := count_above s v (fun i _ => infTail_nonneg R (2 * i)) (ε / 24)
    apply le_of_mul_le_mul_right _ (show 0 < ε / 24 by positivity)
    calc
      (B₂.card : ℝ) * (ε / 24) ≤ ∑ i ∈ s, v i := hca
      _ ≤ (η * ε / 48) * (J : ℝ) := hR J hJ1
      _ = ((η / 2) * (J : ℝ)) * (ε / 24) := by ring
  calc
    ((badIdx ε J).card : ℝ) ≤ ((B₁ ∪ B₂).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ (B₁.card : ℝ) + (B₂.card : ℝ) := by exact_mod_cast Finset.card_union_le B₁ B₂
    _ ≤ η * (J : ℝ) := by linarith

private def dyadicUnion (J₀ K : ℕ) : Finset ℕ :=
  (Finset.range K).biUnion (fun k => Finset.Ico (2 ^ k * J₀) (2 * (2 ^ k * J₀)))

private lemma dyadicUnion_eq (J₀ K : ℕ) :
    dyadicUnion J₀ K = Finset.Ico J₀ (2 ^ K * J₀) := by
  induction K with
  | zero => simp [dyadicUnion]
  | succ K ih =>
    rw [dyadicUnion, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm, ← dyadicUnion, ih]
    have hnext : 2 * (2 ^ K * J₀) = 2 ^ (K + 1) * J₀ := by
      rw [pow_succ']
      ring
    rw [hnext]
    refine Finset.Ico_union_Ico_eq_Ico ?_ ?_
    · exact Nat.le_mul_of_pos_left J₀ (pow_pos (by decide) K)
    · rw [← hnext]
      exact Nat.le_mul_of_pos_left _ (by decide)

private lemma sum_two_pow_le (K : ℕ) : ∑ k ∈ Finset.range K, 2 ^ k ≤ 2 ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, pow_succ']
    omega

private lemma exists_dyadic_scale {J₀ X : ℕ} (hJ₀ : 1 ≤ J₀) (hX : 2 * J₀ ≤ X) :
    ∃ K : ℕ, X / 2 < 2 ^ K * J₀ ∧ 2 ^ K * J₀ ≤ X := by
  classical
  have hex : ∃ k : ℕ, X / 2 < 2 ^ k * J₀ := by
    refine ⟨X + 1, ?_⟩
    have hpow : X + 1 < 2 ^ (X + 1) := Nat.lt_two_pow_self
    have hmul : 2 ^ (X + 1) ≤ 2 ^ (X + 1) * J₀ := Nat.le_mul_of_pos_right _ hJ₀
    omega
  let K := Nat.find hex
  have hKspec : X / 2 < 2 ^ K * J₀ := Nat.find_spec hex
  have hKne : K ≠ 0 := by
    intro h0
    rw [h0] at hKspec
    simp at hKspec
    omega
  have hprev : ¬ (X / 2 < 2 ^ (K - 1) * J₀) := Nat.find_min hex (by omega)
  have hKsucc : 2 ^ K * J₀ = 2 * (2 ^ (K - 1) * J₀) := by
    conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
    ring
  refine ⟨K, hKspec, ?_⟩
  omega

end
end Conjectures.Cuts.Task71799e0ede6b7191722a0363Aux

open Conjectures.Cuts.Task71799e0ede6b7191722a0363Aux in
theorem Conjectures.Cuts.Task71799e0ede6b7191722a0363 : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ((2 : ℝ) * ∏' (x3 : ℕ), if Nat.Prime x3 ∧ (2 : ℕ) < x3 then (1 : ℝ) - (1 : ℝ) / ((↑x3 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * ∏ x3 ∈ x2.primeFactors with (2 : ℕ) < x3, ((↑x3 : ℝ) - (1 : ℝ)) / ((↑x3 : ℝ) - (2 : ℝ)); ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → ∀ x8 ⊆ Finset.Icc (4 : ℕ) x6, (∀ x10 ∈ x8, Even x10 ∧ x3 * x2 x10 * (↑x10 : ℝ) < |∑ x12 ∈ Finset.range (x10 + (1 : ℕ)), x1 x12 * x1 (x10 - x12) - x2 x10 * (↑x10 : ℝ)|) → (↑x8.card : ℝ) ≤ x3 * (↑x6 : ℝ)) := by
  classical
  dsimp only
  intro ε hε
  obtain ⟨J₀, hJ₀, hbadJ⟩ := dyadic_bad_bound ε (ε / 2) hε (by positivity)
  let X₀ : ℕ := max (2 * J₀) (⌈(4 * (J₀ : ℝ)) / ε⌉₊ + 1)
  refine ⟨X₀, fun X hX B hBsub hBbad => ?_⟩
  have hX_twoJ : 2 * J₀ ≤ X := (le_max_left _ _).trans hX
  have hX_ceil : ⌈(4 * (J₀ : ℝ)) / ε⌉₊ + 1 ≤ X := (le_max_right _ _).trans hX
  have hlow_budget : 2 * (J₀ : ℝ) ≤ (ε / 2) * (X : ℝ) := by
    have hc1 : (4 * (J₀ : ℝ)) / ε ≤ (⌈(4 * (J₀ : ℝ)) / ε⌉₊ : ℝ) := Nat.le_ceil _
    have hc2 : (⌈(4 * (J₀ : ℝ)) / ε⌉₊ : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (show ⌈(4 * (J₀ : ℝ)) / ε⌉₊ ≤ X by omega)
    have hc3 : 4 * (J₀ : ℝ) ≤ (X : ℝ) * ε := (div_le_iff₀ hε).mp (hc1.trans hc2)
    linarith
  let Blow := B.filter (fun n => n < 2 * J₀)
  let Bhigh := B.filter (fun n => ¬ (n < 2 * J₀))
  have hcard_split : B.card ≤ Blow.card + Bhigh.card := by
    have hsubB : B ⊆ Blow ∪ Bhigh := by
      intro n hn
      by_cases h : n < 2 * J₀
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, h⟩)
    exact (Finset.card_le_card hsubB).trans (Finset.card_union_le Blow Bhigh)
  have hBlow_le : (Blow.card : ℝ) ≤ (ε / 2) * (X : ℝ) := by
    have hsub : Blow ⊆ Finset.range (2 * J₀) := by
      intro n hn
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    have hc : (Blow.card : ℝ) ≤ 2 * (J₀ : ℝ) := by
      have h1 : Blow.card ≤ (Finset.range (2 * J₀)).card := Finset.card_le_card hsub
      rw [Finset.card_range] at h1
      exact_mod_cast h1
    exact hc.trans hlow_budget
  obtain ⟨K, hKgt, hKle⟩ := exists_dyadic_scale hJ₀ hX_twoJ
  have hinj : Set.InjOn (fun n : ℕ => n / 2) (Bhigh : Set ℕ) := by
    intro a ha b hb hab
    have hae : Even a := (hBbad a (Finset.mem_filter.mp ha).1).1
    have hbe : Even b := (hBbad b (Finset.mem_filter.mp hb).1).1
    rcases hae with ⟨ia, rfl⟩
    rcases hbe with ⟨ib, rfl⟩
    change (ia + ia) / 2 = (ib + ib) / 2 at hab
    omega
  have himg_sub : Bhigh.image (fun n => n / 2) ⊆
      (Finset.range K).biUnion (fun k => badIdx ε (2 ^ k * J₀)) := by
    intro i hi
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hnB, hn_ge⟩ := Finset.mem_filter.mp hn
    have hnX : n ≤ X := (Finset.mem_Icc.mp (hBsub hnB)).2
    obtain ⟨hneven, hnbad⟩ := hBbad n hnB
    have h2div : 2 * (n / 2) = n := by
      rcases hneven with ⟨m, rfl⟩
      omega
    have hi_mem : n / 2 ∈ dyadicUnion J₀ K := by
      rw [dyadicUnion_eq]
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    obtain ⟨k, hkK, hik⟩ := Finset.mem_biUnion.mp hi_mem
    refine Finset.mem_biUnion.mpr ⟨k, hkK, Finset.mem_filter.mpr ⟨hik, ?_⟩⟩
    rw [h2div]
    exact hnbad
  have hBhigh_le : (Bhigh.card : ℝ) ≤ (ε / 2) * (X : ℝ) := by
    have hc1 : Bhigh.card ≤ ((Finset.range K).biUnion (fun k => badIdx ε (2 ^ k * J₀))).card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card himg_sub
    have hc2 := hc1.trans (Finset.card_biUnion_le)
    have hc2R : (Bhigh.card : ℝ) ≤
        ∑ k ∈ Finset.range K, ((badIdx ε (2 ^ k * J₀)).card : ℝ) := by
      exact_mod_cast hc2
    have hsum_le : (∑ k ∈ Finset.range K, ((badIdx ε (2 ^ k * J₀)).card : ℝ)) ≤
        ∑ k ∈ Finset.range K, (ε / 2) * ((2 ^ k * J₀ : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun k _ => ?_
      refine hbadJ (2 ^ k * J₀) ?_
      exact Nat.le_mul_of_pos_left J₀ (pow_pos (by decide) k)
    have hgeom : (∑ k ∈ Finset.range K, (ε / 2) * ((2 ^ k * J₀ : ℕ) : ℝ)) ≤
        (ε / 2) * (X : ℝ) := by
      have hpull : (∑ k ∈ Finset.range K, (ε / 2) * ((2 ^ k * J₀ : ℕ) : ℝ)) =
          (ε / 2) * (((∑ k ∈ Finset.range K, 2 ^ k) * J₀ : ℕ) : ℝ) := by
        rw [Finset.sum_mul]
        push_cast
        rw [← Finset.mul_sum]
      rw [hpull]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hnat : (∑ k ∈ Finset.range K, 2 ^ k) * J₀ ≤ X :=
        (Nat.mul_le_mul_right J₀ (sum_two_pow_le K)).trans hKle
      exact_mod_cast hnat
    exact hc2R.trans (hsum_le.trans hgeom)
  have hcardR : (B.card : ℝ) ≤ (Blow.card : ℝ) + (Bhigh.card : ℝ) := by
    exact_mod_cast hcard_split
  linarith
