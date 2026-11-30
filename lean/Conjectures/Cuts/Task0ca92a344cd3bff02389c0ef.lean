import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

namespace Task0ca92a344cd3bff02389c0efAux

open Finset Filter
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open OAI.Problem337
open CentralSelberg

noncomputable section

/-! ### Part 1: Covering system tower of period `24 * 2^R` -/

/-- Prime factor of `2^(24 * 2^r) + 1`, giving `2^(24 * 2^r) ≡ -1` mod `q r`. -/
def towerPrime (r : ℕ) : ℕ :=
  (2 ^ (24 * 2 ^ r) + 1).minFac

lemma towerPrime_prime (r : ℕ) : (towerPrime r).Prime := by
  apply Nat.minFac_prime
  have h1 : 1 ≤ 2 ^ (24 * 2 ^ r) := Nat.one_le_two_pow
  omega

lemma towerPrime_dvd (r : ℕ) : towerPrime r ∣ 2 ^ (24 * 2 ^ r) + 1 :=
  Nat.minFac_dvd _

lemma towerPrime_odd (r : ℕ) : Odd (towerPrime r) := by
  have hp := towerPrime_prime r
  have hne2 : towerPrime r ≠ 2 := by
    intro h2
    have hdvd : 2 ∣ 2 ^ (24 * 2 ^ r) + 1 := h2 ▸ towerPrime_dvd r
    have heven : 2 ∣ 2 ^ (24 * 2 ^ r) :=
      dvd_pow_self 2 (by positivity : 24 * 2 ^ r ≠ 0)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right heven).mp hdvd
    omega
  exact hp.odd_of_ne_two hne2

lemma towerPrime_pow_half (r : ℕ) :
    (2 : ZMod (towerPrime r)) ^ (24 * 2 ^ r) = -1 := by
  have hdvd := towerPrime_dvd r
  have h0 : ((2 ^ (24 * 2 ^ r) + 1 : ℕ) : ZMod (towerPrime r)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at h0
  exact eq_neg_of_add_eq_zero_left h0

lemma towerPrime_pow_full (r : ℕ) :
    (2 : ZMod (towerPrime r)) ^ (48 * 2 ^ r) = 1 := by
  have hsq : 48 * 2 ^ r = (24 * 2 ^ r) * 2 := by ring
  rw [hsq, pow_mul, towerPrime_pow_half]
  norm_num

lemma towerPrime_two_pow_dvd_ord (r : ℕ) :
    2 ^ (4 + r) ∣ orderOf (2 : ZMod (towerPrime r)) := by
  let d := orderOf (2 : ZMod (towerPrime r))
  have hd1 : d ∣ 48 * 2 ^ r := orderOf_dvd_of_pow_eq_one (towerPrime_pow_full r)
  have hne : (-1 : ZMod (towerPrime r)) ≠ 1 := by
    intro heq
    have h20 : (2 : ZMod (towerPrime r)) = 0 := by
      have : (1 : ZMod (towerPrime r)) + 1 = 0 := by
        calc (1 : ZMod (towerPrime r)) + 1 = 1 + (-1) := by rw [heq]
          _ = 0 := by ring
      simpa [one_add_one_eq_two] using this
    have hd2 : towerPrime r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (towerPrime r)).mp h20
    have hodd := towerPrime_odd r
    have hle := Nat.le_of_dvd (by decide) hd2
    have h2le := (towerPrime_prime r).two_le
    rcases hodd with ⟨k, hk⟩
    omega
  have hd2 : ¬ d ∣ 24 * 2 ^ r := by
    intro hd
    have h1 := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [towerPrime_pow_half] at h1
    exact hne h1
  have hdpos : d ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hd1
    have : 0 < 48 * 2 ^ r := by positivity
    omega
  have h48 : 48 * 2 ^ r = 3 * 2 ^ (4 + r) := by
    rw [pow_add]
    ring
  have h24 : 24 * 2 ^ r = 3 * 2 ^ (3 + r) := by
    rw [pow_add]
    ring
  rw [h48] at hd1
  rw [h24] at hd2
  have hcop : Nat.Coprime (2 ^ (4 + r)) 3 :=
    (Nat.coprime_two_left.mpr (by decide)).pow_left _
  by_contra hndvd
  have hfac : d.factorization 2 ≤ 3 + r := by
    by_contra hgt
    push Not at hgt
    have hpowdvd : 2 ^ (4 + r) ∣ d := by
      have hle : 4 + r ≤ d.factorization 2 := by omega
      exact (Nat.pow_dvd_pow 2 hle).trans (Nat.ordProj_dvd d 2)
    exact hndvd hpowdvd
  have hd_dvd_3 : d / 2 ^ (d.factorization 2) ∣ 3 := by
    have hdiv : d / 2 ^ (d.factorization 2) ∣ 3 * 2 ^ (4 + r) :=
      (Nat.div_dvd_of_dvd (Nat.ordProj_dvd d 2)).trans hd1
    have hcop' : Nat.Coprime (d / 2 ^ (d.factorization 2)) (2 ^ (4 + r)) := by
      apply Nat.Coprime.pow_right
      apply Nat.coprime_two_right.mpr
      exact Nat.odd_iff.mpr (by
        have hnot2 : ¬ 2 ∣ d / 2 ^ (d.factorization 2) :=
          Nat.not_dvd_ordCompl Nat.prime_two hdpos
        omega)
    exact (hcop'.dvd_of_dvd_mul_right hdiv)
  have hmul : d = (d / 2 ^ (d.factorization 2)) * 2 ^ (d.factorization 2) :=
    (Nat.div_mul_cancel (Nat.ordProj_dvd d 2)).symm
  have hpowle : 2 ^ (d.factorization 2) ∣ 2 ^ (3 + r) := Nat.pow_dvd_pow 2 hfac
  exact hd2 (hmul ▸ mul_dvd_mul hd_dvd_3 hpowle)

lemma towerPrime_ge (r : ℕ) : 16 * 2 ^ r + 1 ≤ towerPrime r := by
  have hp := towerPrime_prime r
  have : Fact (towerPrime r).Prime := ⟨hp⟩
  have h2ne : (2 : ZMod (towerPrime r)) ≠ 0 := by
    intro h0
    have hd2 : towerPrime r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 _).mp h0
    have hodd := towerPrime_odd r
    have hle := Nat.le_of_dvd (by decide) hd2
    have h2le := hp.two_le
    rcases hodd with ⟨k, hk⟩
    omega
  have hflt : (2 : ZMod (towerPrime r)) ^ (towerPrime r - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one h2ne
  have hord_dvd : orderOf (2 : ZMod (towerPrime r)) ∣ towerPrime r - 1 :=
    orderOf_dvd_of_pow_eq_one hflt
  have hdvd : 2 ^ (4 + r) ∣ towerPrime r - 1 :=
    (towerPrime_two_pow_dvd_ord r).trans hord_dvd
  have hpos : 0 < towerPrime r - 1 := by
    have := hp.two_le
    omega
  have hle := Nat.le_of_dvd hpos hdvd
  have hpow : 2 ^ (4 + r) = 16 * 2 ^ r := by rw [pow_add]; ring
  omega

lemma towerPrime_injective : Function.Injective towerPrime := by
  intro r₁ r₂ heq
  by_contra hne
  wlog hlt : r₁ < r₂ generalizing r₁ r₂
  · exact this heq.symm (Ne.symm hne) (by omega)
  have h1 : (2 : ZMod (towerPrime r₁)) ^ (48 * 2 ^ r₁) = 1 := towerPrime_pow_full r₁
  have h2 : (2 : ZMod (towerPrime r₁)) ^ (24 * 2 ^ r₂) = -1 := by
    rw [heq]
    exact towerPrime_pow_half r₂
  have hdiv : 48 * 2 ^ r₁ ∣ 24 * 2 ^ r₂ := by
    have hpow : 2 ^ (r₁ + 1) ∣ 2 ^ r₂ := Nat.pow_dvd_pow 2 (by omega)
    rcases hpow with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc 24 * 2 ^ r₂ = 24 * (2 ^ (r₁ + 1) * k) := by rw [hk]
      _ = 48 * 2 ^ r₁ * k := by rw [pow_succ]; ring
  rcases hdiv with ⟨k, hk⟩
  rw [hk, pow_mul, h1, one_pow] at h2
  have h20 : (2 : ZMod (towerPrime r₁)) = 0 := by
    have : (1 : ZMod (towerPrime r₁)) + 1 = 0 := by
      calc (1 : ZMod (towerPrime r₁)) + 1 = 1 + (-1) := congrArg (1 + ·) h2
        _ = 0 := by ring
    simpa [one_add_one_eq_two] using this
  have hd2 : towerPrime r₁ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 _).mp h20
  have hodd := towerPrime_odd r₁
  have hle := Nat.le_of_dvd (by decide) hd2
  have h2le := (towerPrime_prime r₁).two_le
  rcases hodd with ⟨m, hm⟩
  omega

def baseOddPrimes : Finset ℕ := {3, 5, 7, 13, 17}

lemma towerPrime_not_mem_base (r : ℕ) : towerPrime r ∉ baseOddPrimes := by
  intro hmem
  have h24 : ∀ p ∈ baseOddPrimes, (2 : ZMod p) ^ 24 = 1 := by
    intro p hp
    simp only [baseOddPrimes, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  have h1 : (2 : ZMod (towerPrime r)) ^ 24 = 1 := h24 _ hmem
  have h2 := towerPrime_pow_half r
  rw [pow_mul, h1, one_pow] at h2
  have h20 : (2 : ZMod (towerPrime r)) = 0 := by
    have : (1 : ZMod (towerPrime r)) + 1 = 0 := by
      calc (1 : ZMod (towerPrime r)) + 1 = 1 + (-1) := congrArg (1 + ·) h2
        _ = 0 := by ring
    simpa [one_add_one_eq_two] using this
  have hd2 : towerPrime r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 _).mp h20
  have hodd := towerPrime_odd r
  have hle := Nat.le_of_dvd (by decide) hd2
  have h2le := (towerPrime_prime r).two_le
  rcases hodd with ⟨m, hm⟩
  omega

def oddPrimes (R : ℕ) : Finset ℕ :=
  baseOddPrimes ∪ (range R).image towerPrime

def coverMod (R : ℕ) : ℕ :=
  2 * ∏ p ∈ oddPrimes R, p

def coverPeriod (R : ℕ) : ℕ :=
  24 * 2 ^ R

lemma oddPrimes_prime {R p : ℕ} (hp : p ∈ oddPrimes R) : p.Prime ∧ Odd p := by
  simp only [oddPrimes, mem_union, mem_image, mem_range] at hp
  rcases hp with hb | ⟨r, _, rfl⟩
  · simp only [baseOddPrimes, mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide⟩
  · exact ⟨towerPrime_prime r, towerPrime_odd r⟩

lemma coverMod_pos (R : ℕ) : 0 < coverMod R := by
  unfold coverMod
  have hprod : 0 < ∏ p ∈ oddPrimes R, p :=
    prod_pos fun p hp => (oddPrimes_prime hp).1.pos
  omega

lemma two_dvd_coverMod (R : ℕ) : 2 ∣ coverMod R :=
  dvd_mul_right 2 _

lemma coverMod_squarefree (R : ℕ) : Squarefree (coverMod R) := by
  have hall : ∀ p ∈ insert 2 (oddPrimes R), p.Prime := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hodd
    · decide
    · exact (oddPrimes_prime hodd).1
  have h2not : (2 : ℕ) ∉ oddPrimes R := by
    intro hmem
    have hodd := (oddPrimes_prime hmem).2
    rcases hodd with ⟨k, hk⟩
    omega
  have heq : coverMod R = ∏ p ∈ insert 2 (oddPrimes R), p := by
    rw [coverMod, prod_insert h2not]
  rw [heq]
  have hfac := Nat.primeFactors_prod hall
  have hpf : ∏ p ∈ (∏ p ∈ insert 2 (oddPrimes R), p).primeFactors, p =
      ∏ p ∈ insert 2 (oddPrimes R), p := by
    rw [hfac]
  simpa only [hpf] using Nat.squarefree_prod_primeFactors (∏ p ∈ insert 2 (oddPrimes R), p)

lemma coverMod_pow_period {R p : ℕ} (hp : p ∈ oddPrimes R) :
    (2 : ZMod p) ^ coverPeriod R = 1 := by
  simp only [oddPrimes, mem_union, mem_image, mem_range] at hp
  rcases hp with hb | ⟨r, hr, rfl⟩
  · have h24 : (2 : ZMod p) ^ 24 = 1 := by
      simp only [baseOddPrimes, mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
    unfold coverPeriod
    rw [pow_mul, h24, one_pow]
  · have hdiv : 48 * 2 ^ r ∣ coverPeriod R := by
      unfold coverPeriod
      have hpow : 2 ^ (r + 1) ∣ 2 ^ R := Nat.pow_dvd_pow 2 (by omega)
      rcases hpow with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      calc 24 * 2 ^ R = 24 * (2 ^ (r + 1) * k) := by rw [hk]
        _ = 48 * 2 ^ r * k := by rw [pow_succ]; ring
    rcases hdiv with ⟨k, hk⟩
    rw [hk, pow_mul, towerPrime_pow_full r, one_pow]

lemma nat_prod_dvd_of_coprime (s : Finset ℕ) (n : ℕ)
    (hcop : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Nat.Coprime p q)
    (hdvd : ∀ p ∈ s, p ∣ n) : (∏ p ∈ s, p) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    have ha_cop : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact hcop a (mem_insert_self a s) p (mem_insert_of_mem hp) (fun h => ha (h ▸ hp))
    have hs_dvd : (∏ p ∈ s, p) ∣ n :=
      ih (fun p hp q hq hpq => hcop p (mem_insert_of_mem hp) q (mem_insert_of_mem hq) hpq)
        (fun p hp => hdvd p (mem_insert_of_mem hp))
    exact ha_cop.mul_dvd_of_dvd_of_dvd (hdvd a (mem_insert_self a s)) hs_dvd

lemma coverMod_dvd_pow_diff {R j₁ j₂ : ℕ} (h1 : 1 ≤ j₁) (h12 : j₁ < j₂) :
    coverMod R ∣ 2 ^ (coverPeriod R * j₂) - 2 ^ (coverPeriod R * j₁) := by
  have hle : 2 ^ (coverPeriod R * j₁) ≤ 2 ^ (coverPeriod R * j₂) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h12.le)
  have h2not : (2 : ℕ) ∉ oddPrimes R := by
    intro hmem
    rcases (oddPrimes_prime hmem).2 with ⟨k, hk⟩
    omega
  have hmod : coverMod R = ∏ p ∈ insert 2 (oddPrimes R), p := by
    rw [coverMod, prod_insert h2not]
  rw [hmod]
  apply nat_prod_dvd_of_coprime
  · intro p hp q hq hpq
    have hpP : p.Prime := by
      rcases mem_insert.mp hp with rfl | hodd
      · decide
      · exact (oddPrimes_prime hodd).1
    have hqP : q.Prime := by
      rcases mem_insert.mp hq with rfl | hodd
      · decide
      · exact (oddPrimes_prime hodd).1
    exact (Nat.coprime_primes hpP hqP).mpr hpq
  · intro p hp
    rcases mem_insert.mp hp with rfl | hodd
    · have hper_pos : 0 < coverPeriod R := by unfold coverPeriod; positivity
      have hpos2 : coverPeriod R * j₂ ≠ 0 := (Nat.mul_pos hper_pos (by omega)).ne'
      have hpos1 : coverPeriod R * j₁ ≠ 0 := (Nat.mul_pos hper_pos (by omega)).ne'
      exact Nat.dvd_sub (dvd_pow_self 2 hpos2) (dvd_pow_self 2 hpos1)
    · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow,
        Nat.cast_ofNat, pow_mul, pow_mul, coverMod_pow_period hodd, one_pow, one_pow, sub_self]

lemma prod_totient_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have haP : a.Prime := hs a (mem_insert_self a s)
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => hs p (mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes haP (hsP p hp)).mpr (fun h => ha (h ▸ hp))
    rw [prod_insert ha, prod_insert ha, Nat.totient_mul hcop, Nat.totient_prime haP, ih hsP]

lemma coverMod_euler_ratio_le (R : ℕ) :
    (coverMod R : ℝ) / ((coverMod R).totient : ℝ) ≤ 12 := by
  have h2not : (2 : ℕ) ∉ oddPrimes R := by
    intro hmem
    rcases (oddPrimes_prime hmem).2 with ⟨k, hk⟩
    omega
  have hdisj : Disjoint baseOddPrimes ((range R).image towerPrime) := by
    rw [Finset.disjoint_left]
    intro p hp himg
    obtain ⟨r, _, rfl⟩ := mem_image.mp himg
    exact towerPrime_not_mem_base r hp
  have htot_odd : (∏ p ∈ oddPrimes R, p).totient = ∏ p ∈ oddPrimes R, (p - 1) :=
    prod_totient_primes _ (fun p hp => (oddPrimes_prime hp).1)
  have hcop2 : Nat.Coprime 2 (∏ p ∈ oddPrimes R, p) := by
    apply Nat.Coprime.prod_right
    intro p hp
    exact Nat.coprime_two_left.mpr (oddPrimes_prime hp).2
  have htot_M : (coverMod R).totient = ∏ p ∈ oddPrimes R, (p - 1) := by
    rw [coverMod, Nat.totient_mul hcop2, Nat.totient_two, one_mul, htot_odd]
  have hdiv : (coverMod R : ℝ) / ((coverMod R).totient : ℝ) =
      2 * (∏ p ∈ oddPrimes R, ((p : ℝ) / ((p - 1 : ℕ) : ℝ))) := by
    rw [htot_M, coverMod]
    push_cast
    rw [mul_div_assoc, prod_div_distrib]
  rw [hdiv, oddPrimes, prod_union hdisj]
  have hbase : ∏ p ∈ baseOddPrimes, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) ≤ 3 := by
    simp only [baseOddPrimes]
    norm_num
  have htail : ∏ p ∈ (range R).image towerPrime, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) ≤ 2 := by
    rw [prod_image (fun a _ b _ h => towerPrime_injective h)]
    have hstep (r : ℕ) :
        ((towerPrime r : ℝ) / ((towerPrime r - 1 : ℕ) : ℝ)) ≤
          Real.exp (1 / (16 * (2 : ℝ) ^ r)) := by
      have hge := towerPrime_ge r
      have hgeR : (16 : ℝ) * (2 : ℝ) ^ r ≤ ((towerPrime r - 1 : ℕ) : ℝ) := by
        have : 16 * 2 ^ r ≤ towerPrime r - 1 := by omega
        exact_mod_cast this
      have hpos : (0 : ℝ) < ((towerPrime r - 1 : ℕ) : ℝ) := by
        have : (0 : ℝ) < 16 * (2 : ℝ) ^ r := by positivity
        linarith
      have hsplit : (towerPrime r : ℝ) / ((towerPrime r - 1 : ℕ) : ℝ) =
          1 + 1 / ((towerPrime r - 1 : ℕ) : ℝ) := by
        have h1 : (towerPrime r : ℝ) = ((towerPrime r - 1 : ℕ) : ℝ) + 1 := by
          have : 1 ≤ towerPrime r := (towerPrime_prime r).one_le
          exact_mod_cast (Nat.sub_add_cancel this).symm
        rw [h1, add_div, div_self hpos.ne']
      rw [hsplit]
      have hinv : 1 / ((towerPrime r - 1 : ℕ) : ℝ) ≤ 1 / (16 * (2 : ℝ) ^ r) :=
        one_div_le_one_div_of_le (by positivity) hgeR
      linarith [Real.add_one_le_exp (1 / (16 * (2 : ℝ) ^ r))]
    calc ∏ r ∈ range R, ((towerPrime r : ℝ) / ((towerPrime r - 1 : ℕ) : ℝ))
        ≤ ∏ r ∈ range R, Real.exp (1 / (16 * (2 : ℝ) ^ r)) :=
          Finset.prod_le_prod₀ (fun r _ => by positivity) (fun r _ => hstep r)
      _ = Real.exp (∑ r ∈ range R, (1 / 16 : ℝ) * ((1 / 2 : ℝ) ^ r)) := by
          rw [← Real.exp_sum]
          congr 1
          apply sum_congr rfl
          intro r _
          rw [one_div_pow]
          ring
      _ ≤ Real.exp (1 / 8 : ℝ) := by
          apply Real.exp_le_exp.mpr
          rw [← mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ R := by positivity
          have hgeom : (1 / 16 : ℝ) * (((1 / 2 : ℝ) ^ R - 1) / ((1 / 2 : ℝ) - 1)) =
              (1 / 8 : ℝ) * (1 - (1 / 2 : ℝ) ^ R) := by ring
          linarith
      _ ≤ 2 := by
          have h := Real.exp_one_lt_d9
          have hpow : Real.exp (1 / 8 : ℝ) ^ 8 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]
            norm_num
          have h2 : Real.exp (1 / 8 : ℝ) ^ 8 ≤ (2 : ℝ) ^ 8 := by
            rw [hpow]
            linarith
          by_contra hgt
          push Not at hgt
          have : (2 : ℝ) ^ 8 < Real.exp (1 / 8 : ℝ) ^ 8 :=
            pow_lt_pow_left₀ hgt (by norm_num) (by decide)
          linarith
  have hbase_nn : 0 ≤ ∏ p ∈ baseOddPrimes, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) :=
    prod_nonneg fun _ _ => by positivity
  have htail_nn : 0 ≤ ∏ p ∈ (range R).image towerPrime, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) :=
    prod_nonneg fun _ _ => by positivity
  nlinarith

/-- Chinese Remainder Theorem over a finset of pairwise coprime moduli. -/
lemma finset_crt (s : Finset ℕ) (res : ℕ → ℕ)
    (hcop : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Nat.Coprime p q) :
    ∃ a : ℕ, ∀ p ∈ s, a ≡ res p [MOD p] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert m s hm ih =>
    obtain ⟨a₀, ha₀⟩ := ih (fun p hp q hq hpq =>
      hcop p (mem_insert_of_mem hp) q (mem_insert_of_mem hq) hpq)
    have hmcop : Nat.Coprime m (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact hcop m (mem_insert_self m s) p (mem_insert_of_mem hp) (fun h => hm (h ▸ hp))
    let c := Nat.chineseRemainder hmcop (res m) a₀
    refine ⟨c.val, fun p hp => ?_⟩
    rcases mem_insert.mp hp with rfl | hps
    · exact c.property.1
    · exact (c.property.2.of_dvd (dvd_prod_of_mem _ hps)).trans (ha₀ p hps)

def coverTarget (p : ℕ) : ℕ :=
  if p = 2 then 1
  else if p = 3 then 2
  else if p = 5 then 4
  else if p = 7 then 2
  else if p = 13 then 9
  else if p = 17 then 16
  else p - 1

/-- Existence of covering residue `a` and shifted coprime residue `b` modulo `coverMod R`. -/
lemma exists_cover_residues (R : ℕ) :
    ∃ a b : ℕ,
      a < coverMod R ∧ b < coverMod R ∧ b.Coprime (coverMod R) ∧
      Odd a ∧
      (∀ n e : ℕ, n ≡ a [MOD coverMod R] → 1 ≤ e → 2 ^ e < n → ¬ coverPeriod R ∣ e →
        ∃ p ∈ oddPrimes R, p ∣ n - 2 ^ e) ∧
      (∀ n j : ℕ, n ≡ a [MOD coverMod R] → 1 ≤ j → 2 ^ (coverPeriod R * j) ≤ n →
        n - 2 ^ (coverPeriod R * j) ≡ b [MOD coverMod R]) := by
  let S := insert 2 (oddPrimes R)
  have h2not : (2 : ℕ) ∉ oddPrimes R := by
    intro hmem
    rcases (oddPrimes_prime hmem).2 with ⟨k, hk⟩
    omega
  have hSprime : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hodd
    · decide
    · exact (oddPrimes_prime hodd).1
  have hMprod : coverMod R = ∏ p ∈ S, p := by
    rw [coverMod, prod_insert h2not]
  obtain ⟨a₀, ha₀⟩ := finset_crt S coverTarget (fun p hp q hq hpq =>
    (Nat.coprime_primes (hSprime p hp) (hSprime q hq)).mpr hpq)
  let a := Nat.mod a₀ (coverMod R)
  have ha_lt : a < coverMod R := Nat.mod_lt _ (coverMod_pos R)
  have ha_mod : ∀ p ∈ S, a ≡ coverTarget p [MOD p] := by
    intro p hp
    have hdvd : p ∣ coverMod R := hMprod ▸ dvd_prod_of_mem _ hp
    exact ((Nat.mod_modEq a₀ (coverMod R)).of_dvd hdvd).trans (ha₀ p hp)
  have ha_odd : Odd a := by
    have h2 := ha_mod 2 (mem_insert_self 2 _)
    rw [Nat.ModEq] at h2
    simp only [coverTarget, ↓reduceIte] at h2
    exact Nat.odd_iff.mpr (h2.trans (by decide))
  let bTarget : ℕ → ℕ := fun p => if p = 2 then 1 else coverTarget p - 1
  obtain ⟨b₀, hb₀⟩ := finset_crt S bTarget (fun p hp q hq hpq =>
    (Nat.coprime_primes (hSprime p hp) (hSprime q hq)).mpr hpq)
  let b := Nat.mod b₀ (coverMod R)
  have hb_lt : b < coverMod R := Nat.mod_lt _ (coverMod_pos R)
  have hb_mod : ∀ p ∈ S, b ≡ bTarget p [MOD p] := by
    intro p hp
    have hdvd : p ∣ coverMod R := hMprod ▸ dvd_prod_of_mem _ hp
    exact ((Nat.mod_modEq b₀ (coverMod R)).of_dvd hdvd).trans (hb₀ p hp)
  have hb_cop : b.Coprime (coverMod R) := by
    rw [hMprod]
    apply Nat.Coprime.prod_right
    intro p hp
    have hpP := hSprime p hp
    rw [Nat.coprime_comm]
    apply hpP.coprime_iff_not_dvd.mpr
    intro hdvd
    have h0 : Nat.mod b p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hbm := hb_mod p hp
    change Nat.mod b p = Nat.mod (bTarget p) p at hbm
    rw [h0] at hbm
    have hbt_nz : ¬ p ∣ bTarget p := by
      rcases mem_insert.mp hp with rfl | hodd
      · simp [bTarget]
      · simp only [oddPrimes, mem_union, mem_image, mem_range] at hodd
        rcases hodd with hbase | ⟨r, _, rfl⟩
        · simp only [baseOddPrimes, mem_insert, mem_singleton] at hbase
          rcases hbase with rfl | rfl | rfl | rfl | rfl <;> decide
        · have hnb := towerPrime_not_mem_base r
          have hge := towerPrime_ge r
          have hpow1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
          have hne2 : towerPrime r ≠ 2 := by omega
          have hne3 : towerPrime r ≠ 3 := fun h => hnb (by simp [baseOddPrimes, h])
          have hne5 : towerPrime r ≠ 5 := fun h => hnb (by simp [baseOddPrimes, h])
          have hne7 : towerPrime r ≠ 7 := fun h => hnb (by simp [baseOddPrimes, h])
          have hne13 : towerPrime r ≠ 13 := fun h => hnb (by simp [baseOddPrimes, h])
          have hne17 : towerPrime r ≠ 17 := fun h => hnb (by simp [baseOddPrimes, h])
          simp only [bTarget, coverTarget, hne2, hne3, hne5, hne7, hne13, hne17, ↓reduceIte]
          intro hdiv
          have hpos : 0 < towerPrime r - 1 - 1 := by omega
          have hle := Nat.le_of_dvd hpos hdiv
          omega
    exact hbt_nz (Nat.dvd_of_mod_eq_zero hbm.symm)
  refine ⟨a, b, ha_lt, hb_lt, hb_cop, ha_odd, ?_, ?_⟩
  · intro n e hna he hlt hndvd
    have hna_p : ∀ p ∈ oddPrimes R, (n : ZMod p) = (coverTarget p : ZMod p) := by
      intro p hp
      have hdvd : p ∣ coverMod R := hMprod ▸ dvd_prod_of_mem _ (mem_insert_of_mem hp)
      have hme := (hna.of_dvd hdvd).trans (ha_mod p (mem_insert_of_mem hp))
      exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr hme
    by_cases h24 : 24 ∣ e
    · rcases h24 with ⟨k, rfl⟩
      have hkpos : k ≠ 0 := by omega
      have hnotR : ¬ 2 ^ R ∣ k := by
        intro h
        rcases h with ⟨m, rfl⟩
        exact hndvd ⟨m, by unfold coverPeriod; ring⟩
      let r := k.factorization 2
      have hr : r < R := by
        by_contra hge
        push_neg at hge
        exact hnotR ((Nat.pow_dvd_pow 2 hge).trans (Nat.ordProj_dvd k 2))
      have hqr_mem : towerPrime r ∈ oddPrimes R :=
        mem_union_right _ (mem_image.mpr ⟨r, mem_range.mpr hr, rfl⟩)
      refine ⟨towerPrime r, hqr_mem, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hlt.le, hna_p _ hqr_mem]
      have hnb := towerPrime_not_mem_base r
      have hge := towerPrime_ge r
      have hpow1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have hne2 : towerPrime r ≠ 2 := by omega
      have hne3 : towerPrime r ≠ 3 := fun h => hnb (by simp [baseOddPrimes, h])
      have hne5 : towerPrime r ≠ 5 := fun h => hnb (by simp [baseOddPrimes, h])
      have hne7 : towerPrime r ≠ 7 := fun h => hnb (by simp [baseOddPrimes, h])
      have hne13 : towerPrime r ≠ 13 := fun h => hnb (by simp [baseOddPrimes, h])
      have hne17 : towerPrime r ≠ 17 := fun h => hnb (by simp [baseOddPrimes, h])
      have hct : (coverTarget (towerPrime r) : ZMod (towerPrime r)) = -1 := by
        simp only [coverTarget, hne2, hne3, hne5, hne7, hne13, hne17, ↓reduceIte]
        rw [Nat.cast_sub (towerPrime_prime r).one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
      rw [hct]
      have hk_split : k = 2 ^ r * (k / 2 ^ r) := (Nat.mul_div_cancel' (Nat.ordProj_dvd k 2)).symm
      have hodd_q : Odd (k / 2 ^ r) := by
        have hnot2 : ¬ 2 ∣ k / 2 ^ r := Nat.not_dvd_ordCompl Nat.prime_two hkpos
        exact Nat.odd_iff.mpr (by omega)
      have hpow : ((2 ^ (24 * k) : ℕ) : ZMod (towerPrime r)) = -1 := by
        rw [hk_split, show 24 * (2 ^ r * (k / 2 ^ r)) = (24 * 2 ^ r) * (k / 2 ^ r) by ring,
          Nat.cast_pow, Nat.cast_ofNat, pow_mul, towerPrime_pow_half r, hodd_q.neg_one_pow]
      rw [hpow, sub_self]
    · have hcase : ∃ p ∈ baseOddPrimes, (2 : ZMod p) ^ e = (coverTarget p : ZMod p) := by
        have hlt24 : Nat.mod e 24 < 24 := Nat.mod_lt e (by decide)
        have hne0 : Nat.mod e 24 ≠ 0 := fun h => h24 (Nat.dvd_of_mod_eq_zero h)
        have heq : e = 24 * (e / 24) + Nat.mod e 24 := (Nat.div_add_mod e 24).symm
        have hpow_mod : ∀ p ∈ baseOddPrimes,
            (2 : ZMod p) ^ e = (2 : ZMod p) ^ (Nat.mod e 24) := by
          intro p hp
          have h24p : (2 : ZMod p) ^ 24 = 1 := by
            simp only [baseOddPrimes, mem_insert, mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
          conv_lhs => rw [heq]
          rw [pow_add, pow_mul, h24p, one_pow, one_mul]
        set rem := Nat.mod e 24
        interval_cases rem
        · omega
        · exact ⟨3, by simp [baseOddPrimes], by rw [hpow_mod 3 (by simp [baseOddPrimes])]; decide⟩
        · exact ⟨5, by simp [baseOddPrimes], by rw [hpow_mod 5 (by simp [baseOddPrimes])]; decide⟩
        · exact ⟨3, by simp [baseOddPrimes], by rw [hpow_mod 3 (by simp [baseOddPrimes])]; decide⟩
        · exact ⟨7, by simp [baseOddPrimes], by rw [hpow_mod 7 (by simp [baseOddPrimes])]; decide⟩
        · exact ⟨3, by simp [baseOddPrimes], by rw [hpow_mod 3 (by simp [baseOddPrimes])]; decide⟩
        · exact ⟨5, by simp [baseOddPrimes], by rw [hpow_mod 5 (by simp [baseOddPrimes])]; decide⟩
        · exact ⟨3, by simp [baseOddPrimes], by rw [hpow_mod 3 (by simp [baseOddPrimes])]; decide⟩
        · exact ⟨13, by simp [baseOddPrimes], by rw [hpow_mod 13 (by simp [baseOddPrimes])]; decide⟩
        · exact ⟨3, by simp [baseOddPrimes], by rw [hpow_mod 3 (by simp [baseOddPrimes])]; decide⟩
        · exact ⟨5, by simp [baseOddPrimes], by rw [hpow_mod 5 (by simp [baseOddPrimes])]; decide⟩
        · exact ⟨3, by simp [baseOddPrimes], by rw [hpow_mod 3 (by simp [baseOddPrimes])]; decide⟩
        · exact ⟨17, by simp [baseOddPrimes], by rw [hpow_mod 17 (by simp [baseOddPrimes])]; decide⟩
        · exact ⟨3, by simp [baseOddPrimes], by rw [hpow_mod 3 (by simp [baseOddPrimes])]; decide⟩
        · exact ⟨5, by simp [baseOddPrimes], by rw [hpow_mod 5 (by simp [baseOddPrimes])]; decide⟩
        · exact ⟨3, by simp [baseOddPrimes], by rw [hpow_mod 3 (by simp [baseOddPrimes])]; decide⟩
        · exact ⟨7, by simp [baseOddPrimes], by rw [hpow_mod 7 (by simp [baseOddPrimes])]; decide⟩
        · exact ⟨3, by simp [baseOddPrimes], by rw [hpow_mod 3 (by simp [baseOddPrimes])]; decide⟩
        · exact ⟨5, by simp [baseOddPrimes], by rw [hpow_mod 5 (by simp [baseOddPrimes])]; decide⟩
        · exact ⟨3, by simp [baseOddPrimes], by rw [hpow_mod 3 (by simp [baseOddPrimes])]; decide⟩
        · exact ⟨17, by simp [baseOddPrimes], by rw [hpow_mod 17 (by simp [baseOddPrimes])]; decide⟩
        · exact ⟨3, by simp [baseOddPrimes], by rw [hpow_mod 3 (by simp [baseOddPrimes])]; decide⟩
        · exact ⟨5, by simp [baseOddPrimes], by rw [hpow_mod 5 (by simp [baseOddPrimes])]; decide⟩
        · exact ⟨3, by simp [baseOddPrimes], by rw [hpow_mod 3 (by simp [baseOddPrimes])]; decide⟩
      obtain ⟨p, hpbase, hpeq⟩ := hcase
      refine ⟨p, mem_union_left _ hpbase, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hlt.le, hna_p p (mem_union_left _ hpbase),
        Nat.cast_pow, Nat.cast_ofNat, hpeq, sub_self]
  · intro n j hna hj hle
    rw [hMprod, ← ZMod.natCast_eq_natCast_iff]
    have hmod_each : ∀ p ∈ S,
        ((n - 2 ^ (coverPeriod R * j) : ℕ) : ZMod p) = (b : ZMod p) := by
      intro p hp
      have hdvd : p ∣ coverMod R := hMprod ▸ dvd_prod_of_mem _ hp
      have hn_p : (n : ZMod p) = (coverTarget p : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff _ _ p).mpr ((hna.of_dvd hdvd).trans (ha_mod p hp))
      have hb_p : (b : ZMod p) = (bTarget p : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff _ _ p).mpr (hb_mod p hp)
      rw [Nat.cast_sub hle, hn_p, hb_p, Nat.cast_pow, Nat.cast_ofNat]
      rcases mem_insert.mp hp with rfl | hodd
      · have h2e : (2 : ZMod 2) ^ (coverPeriod R * j) = 0 := by
          have hpos : 0 < coverPeriod R * j := by unfold coverPeriod; positivity
          rw [show (2 : ZMod 2) = 0 by decide, zero_pow hpos.ne']
        simp [coverTarget, bTarget, h2e]
      · have hne2 : p ≠ 2 := by
          rcases (oddPrimes_prime hodd).2 with ⟨k, hk⟩
          omega
        have hct_pos : 1 ≤ coverTarget p := by
          simp only [oddPrimes, mem_union, mem_image, mem_range] at hodd
          rcases hodd with hbase | ⟨r, _, rfl⟩
          · simp only [baseOddPrimes, mem_insert, mem_singleton] at hbase
            rcases hbase with rfl | rfl | rfl | rfl | rfl <;> decide
          · have hnb := towerPrime_not_mem_base r
            have hge := towerPrime_ge r
            have hpow1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
            have h3 : towerPrime r ≠ 3 := fun h => hnb (by simp [baseOddPrimes, h])
            have h5 : towerPrime r ≠ 5 := fun h => hnb (by simp [baseOddPrimes, h])
            have h7 : towerPrime r ≠ 7 := fun h => hnb (by simp [baseOddPrimes, h])
            have h13 : towerPrime r ≠ 13 := fun h => hnb (by simp [baseOddPrimes, h])
            have h17 : towerPrime r ≠ 17 := fun h => hnb (by simp [baseOddPrimes, h])
            simp only [coverTarget, hne2, h3, h5, h7, h13, h17, ↓reduceIte]
            omega
        rw [pow_mul, coverMod_pow_period hodd, one_pow]
        simp only [bTarget, hne2, ↓reduceIte, Nat.cast_sub hct_pos, Nat.cast_one]
    have hcop_all : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Nat.Coprime p q :=
      fun p hp q hq hpq => (Nat.coprime_primes (hSprime p hp) (hSprime q hq)).mpr hpq
    rw [ZMod.natCast_eq_natCast_iff]
    rw [Nat.modEq_iff_dvd, Nat.cast_prod]
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hpq
      exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_all p hp q hq hpq)
    · intro p hp
      have hme := (ZMod.natCast_eq_natCast_iff _ _ p).mp (hmod_each p hp)
      exact Nat.modEq_iff_dvd.mp hme

/-! ### Part 2: First moment lower bound in arithmetic progressions via Siegel-Walfisz -/

lemma primes_in_ap_Ico_lower (q b : ℕ) (hq : 0 < q) (hb : b < q) (hcop : b.Coprime q) :
    ∃ X₀ : ℕ, ∀ X H : ℕ, X₀ ≤ X → X / 250 ≤ H → H ≤ 2 * X →
      (H : ℝ) / (2 * (q.totient : ℝ) * Real.log (3 * (X : ℝ))) ≤
        (((Ico X (X + H)).filter (fun p => p.Prime ∧ p ≡ b [MOD q])).card : ℝ) := by
  obtain ⟨C, hC, x₀, hx₀, herr⟩ := GoldbachMajorArc.prime_progression_error 2 1 (by norm_num) (by norm_num)
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hev1 : ∀ᶠ X : ℕ in atTop,
      x₀ ≤ (X : ℝ) - 1 ∧
      (q : ℝ) ≤ Real.log ((X : ℝ) - 1) ∧
      1000 ≤ X ∧
      (C * (3 * (X : ℝ)) * (Real.log ((X : ℝ) - 1)) ^ (-2 : ℝ) +
        (Nat.log 2 (3 * X) : ℝ) * Real.log q +
        2 * Real.sqrt (3 * (X : ℝ)) * Real.log (3 * (X : ℝ))) ≤
        ((X : ℝ) / 250) / (8 * (q.totient : ℝ)) := by
    have hlog_inf : Tendsto (fun X : ℕ => Real.log ((X : ℝ) - 1)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hterm1 : Tendsto (fun X : ℕ => C * 3 * (Real.log ((X : ℝ) - 1)) ^ (-2 : ℝ)) atTop (nhds 0) := by
      have hpow : Tendsto (fun t : ℝ => t ^ (-2 : ℝ)) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      simpa [mul_zero] using (hpow.comp hlog_inf).const_mul (C * 3)
    have hterm2 : Tendsto (fun X : ℕ => ((Nat.log 2 (3 * X) : ℝ) * Real.log q) / (X : ℝ)) atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun X : ℕ => (2 * Real.log (3 * (X : ℝ)) * |Real.log q|) / (X : ℝ)) ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with X hX
        rw [Real.norm_eq_abs, abs_div, abs_mul]
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
        have hBabs : |Real.log (q : ℝ)| = Real.log (q : ℝ) := abs_of_nonneg (Real.log_nonneg hq1)
        have hCabs : |(X : ℝ)| = (X : ℝ) := abs_of_nonneg (Nat.cast_nonneg X)
        rw [hBabs, hCabs]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
        apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hq1)
        rw [abs_of_nonneg (Nat.cast_nonneg (Nat.log 2 (3 * X)))]
        have h1 : (2 : ℝ) ^ (Nat.log 2 (3 * X)) ≤ (3 * X : ℕ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h2
        have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (3 * X))]
      · have hlo : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        have h3 : Tendsto (fun X : ℕ => Real.log (3 * (X : ℝ)) / (3 * (X : ℝ))) atTop (nhds 0) :=
          hlo.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
        have hmul := h3.const_mul (6 * |Real.log q|)
        simp only [mul_zero] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with X hX
        have hX0 : (X : ℝ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
        field_simp [hX0]
        ring
    have hterm3 : Tendsto (fun X : ℕ => 2 * Real.sqrt (3 * (X : ℝ)) * Real.log (3 * (X : ℝ)) / (X : ℝ)) atTop (nhds 0) := by
      have hlo := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      have h3 : Tendsto (fun X : ℕ => Real.log (3 * (X : ℝ)) ^ (1 : ℝ) / (3 * (X : ℝ)) ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
        hlo.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
      have hmul := h3.const_mul (6 : ℝ)
      simp only [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with X hX
      have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
      rw [Real.rpow_one, ← Real.sqrt_eq_rpow]
      have hsr : Real.sqrt (3 * (X : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsr, hXpos.ne']
      rw [Real.sq_sqrt (by positivity)]
      ring
    have htot := (hterm1.add hterm2).add hterm3
    simp only [add_zero] at htot
    have htarget : (0 : ℝ) < (1 / 250 : ℝ) / (8 * (q.totient : ℝ)) := by positivity
    filter_upwards [
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually_ge_atTop x₀,
      hlog_inf.eventually_ge_atTop (q : ℝ),
      eventually_ge_atTop 1000,
      htot.eventually (gt_mem_nhds htarget)] with X hX1 hX2 hX3 hX4
    refine ⟨hX1, hX2, hX3, ?_⟩
    have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hmul := mul_le_mul_of_nonneg_right hX4.le hXpos.le
    have hleft :
        ((C * 3 * (Real.log ((X : ℝ) - 1)) ^ (-2 : ℝ) +
          (Nat.log 2 (3 * X) : ℝ) * Real.log q / (X : ℝ)) +
          2 * Real.sqrt (3 * (X : ℝ)) * Real.log (3 * (X : ℝ)) / (X : ℝ)) * (X : ℝ) =
        C * (3 * (X : ℝ)) * (Real.log ((X : ℝ) - 1)) ^ (-2 : ℝ) +
          (Nat.log 2 (3 * X) : ℝ) * Real.log q +
          2 * Real.sqrt (3 * (X : ℝ)) * Real.log (3 * (X : ℝ)) := by
      field_simp [hXpos.ne']
    have hright : ((1 / 250 : ℝ) / (8 * (q.totient : ℝ))) * (X : ℝ) =
        ((X : ℝ) / 250) / (8 * (q.totient : ℝ)) := by ring
    linarith
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev1
  refine ⟨X₀, ?_⟩
  intro X H hX hHlow hHhigh
  obtain ⟨hx1, hqlog1, hX1000, hbudget⟩ := hX₀ X hX
  have hN1_cast : ((X - 1 : ℕ) : ℝ) = (X : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hN2_le : X + H - 1 ≤ 3 * X := by omega
  have hN1_le : X - 1 ≤ 3 * X := by omega
  have hN1_le_N2 : X - 1 ≤ X + H - 1 := by omega
  have hlog_pos1 : 0 < Real.log ((X - 1 : ℕ) : ℝ) := by
    rw [hN1_cast]
    exact Real.log_pos (by linarith)
  have hlog_mono : Real.log ((X - 1 : ℕ) : ℝ) ≤ Real.log ((X + H - 1 : ℕ) : ℝ) :=
    Real.log_le_log (by rw [hN1_cast]; linarith) (by exact_mod_cast hN1_le_N2)
  have he1 := herr (X - 1) q b (by rw [hN1_cast]; exact hx1) hq
    (by rw [Real.rpow_one, hN1_cast]; exact hqlog1) hb hcop
  have he2 := herr (X + H - 1) q b
    ((by rw [hN1_cast]; exact hx1 : x₀ ≤ ((X - 1 : ℕ) : ℝ)).trans (by exact_mod_cast hN1_le_N2))
    hq (by rw [Real.rpow_one]; exact (by rw [hN1_cast]; exact hqlog1 : (q : ℝ) ≤ _).trans hlog_mono)
    hb hcop
  have hE1_le :
      C * ((X - 1 : ℕ) : ℝ) * (Real.log ((X - 1 : ℕ) : ℝ)) ^ (-2 : ℝ) +
        (Nat.log 2 (X - 1) : ℝ) * Real.log q +
        2 * Real.sqrt ((X - 1 : ℕ) : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) ≤
      ((X : ℝ) / 250) / (8 * (q.totient : ℝ)) := by
    apply le_trans _ hbudget
    have h1 : C * ((X - 1 : ℕ) : ℝ) * (Real.log ((X - 1 : ℕ) : ℝ)) ^ (-2 : ℝ) ≤
        C * (3 * (X : ℝ)) * (Real.log ((X : ℝ) - 1)) ^ (-2 : ℝ) := by
      rw [hN1_cast]
      have hpow_nn : 0 ≤ (Real.log ((X : ℝ) - 1)) ^ (-2 : ℝ) :=
        Real.rpow_nonneg (by rw [← hN1_cast]; exact hlog_pos1.le) _
      have hXle : (X : ℝ) - 1 ≤ 3 * (X : ℝ) := by
        calc (X : ℝ) - 1 = ((X - 1 : ℕ) : ℝ) := hN1_cast.symm
          _ ≤ ((3 * X : ℕ) : ℝ) := by exact_mod_cast hN1_le
          _ = 3 * (X : ℝ) := by push_cast; ring
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXle hC.le) hpow_nn
    have h2 : (Nat.log 2 (X - 1) : ℝ) * Real.log q ≤ (Nat.log 2 (3 * X) : ℝ) * Real.log q := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast Nat.log_mono_right hN1_le
      · exact Real.log_nonneg (by exact_mod_cast hq)
    have h3 : 2 * Real.sqrt ((X - 1 : ℕ) : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt (3 * (X : ℝ)) * Real.log (3 * (X : ℝ)) := by
      have hleR : ((X - 1 : ℕ) : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast hN1_le
      have hs := Real.sqrt_le_sqrt hleR
      have hl := Real.log_le_log (by rw [hN1_cast]; linarith) hleR
      nlinarith [Real.sqrt_nonneg ((X - 1 : ℕ) : ℝ), hlog_pos1]
    linarith
  have hE2_le :
      C * ((X + H - 1 : ℕ) : ℝ) * (Real.log ((X + H - 1 : ℕ) : ℝ)) ^ (-2 : ℝ) +
        (Nat.log 2 (X + H - 1) : ℝ) * Real.log q +
        2 * Real.sqrt ((X + H - 1 : ℕ) : ℝ) * Real.log ((X + H - 1 : ℕ) : ℝ) ≤
      ((X : ℝ) / 250) / (8 * (q.totient : ℝ)) := by
    apply le_trans _ hbudget
    have h1 : C * ((X + H - 1 : ℕ) : ℝ) * (Real.log ((X + H - 1 : ℕ) : ℝ)) ^ (-2 : ℝ) ≤
        C * (3 * (X : ℝ)) * (Real.log ((X : ℝ) - 1)) ^ (-2 : ℝ) := by
      have hleR : ((X + H - 1 : ℕ) : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast hN2_le
      have hpow_le : (Real.log ((X + H - 1 : ℕ) : ℝ)) ^ (-2 : ℝ) ≤
          (Real.log ((X : ℝ) - 1)) ^ (-2 : ℝ) := by
        rw [← hN1_cast]
        exact Real.rpow_le_rpow_of_nonpos hlog_pos1 hlog_mono (by norm_num)
      have hpow_nn : 0 ≤ (Real.log ((X + H - 1 : ℕ) : ℝ)) ^ (-2 : ℝ) :=
        Real.rpow_nonneg (hlog_pos1.le.trans hlog_mono) _
      calc C * ((X + H - 1 : ℕ) : ℝ) * (Real.log ((X + H - 1 : ℕ) : ℝ)) ^ (-2 : ℝ)
          ≤ C * (3 * (X : ℝ)) * (Real.log ((X + H - 1 : ℕ) : ℝ)) ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hleR hC.le) hpow_nn
        _ ≤ C * (3 * (X : ℝ)) * (Real.log ((X : ℝ) - 1)) ^ (-2 : ℝ) := by
            exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have h2 : (Nat.log 2 (X + H - 1) : ℝ) * Real.log q ≤ (Nat.log 2 (3 * X) : ℝ) * Real.log q := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast Nat.log_mono_right hN2_le
      · exact Real.log_nonneg (by exact_mod_cast hq)
    have h3 : 2 * Real.sqrt ((X + H - 1 : ℕ) : ℝ) * Real.log ((X + H - 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt (3 * (X : ℝ)) * Real.log (3 * (X : ℝ)) := by
      have hleR : ((X + H - 1 : ℕ) : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast hN2_le
      have hs := Real.sqrt_le_sqrt hleR
      have hl := Real.log_le_log (by linarith [hN1_cast, hx1,
        (by exact_mod_cast hN1_le_N2 : ((X - 1 : ℕ) : ℝ) ≤ ((X + H - 1 : ℕ) : ℝ))]) hleR
      have hlpos : 0 ≤ Real.log ((X + H - 1 : ℕ) : ℝ) := hlog_pos1.le.trans hlog_mono
      nlinarith [Real.sqrt_nonneg ((X + H - 1 : ℕ) : ℝ)]
    linarith
  have hdiff_eq : GoldbachMajorArc.classMass (X + H) q b - GoldbachMajorArc.classMass X q b =
      ∑ k ∈ (Ico X (X + H)).filter (fun k => Nat.mod k q = b), GoldbachMajorArc.primeWeight k := by
    unfold GoldbachMajorArc.classMass
    have hdisj : Disjoint ((range X).filter (fun k => Nat.mod k q = b))
        ((Ico X (X + H)).filter (fun k => Nat.mod k q = b)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h1 := mem_range.mp (mem_filter.mp hk1).1
      have h2 := (mem_Ico.mp (mem_filter.mp hk2).1).1
      omega
    have hunion : (range (X + H)).filter (fun k => Nat.mod k q = b) =
        (range X).filter (fun k => Nat.mod k q = b) ∪
          (Ico X (X + H)).filter (fun k => Nat.mod k q = b) := by
      ext k
      simp only [mem_filter, mem_range, mem_union, mem_Ico]
      omega
    have hsum : ∑ k ∈ (range (X + H)).filter (fun k => Nat.mod k q = b),
          GoldbachMajorArc.primeWeight k =
        (∑ k ∈ (range X).filter (fun k => Nat.mod k q = b), GoldbachMajorArc.primeWeight k) +
        (∑ k ∈ (Ico X (X + H)).filter (fun k => Nat.mod k q = b), GoldbachMajorArc.primeWeight k) := by
      rw [hunion, sum_union hdisj]
    have hmod_eq : ∀ s : Finset ℕ,
        s.filter (fun k => HMod.hMod k q = b) = s.filter (fun k => Nat.mod k q = b) := fun _ => rfl
    rw [hmod_eq, hmod_eq, hsum]
    ring
  have hN1_succ : X - 1 + 1 = X := by omega
  have hN2_succ : X + H - 1 + 1 = X + H := by omega
  rw [hN1_succ] at he1
  rw [hN2_succ] at he2
  have hmain : ((X + H - 1 : ℕ) : ℝ) / q.totient - ((X - 1 : ℕ) : ℝ) / q.totient =
      (H : ℝ) / q.totient := by
    have hsub : ((X + H - 1 : ℕ) : ℝ) - ((X - 1 : ℕ) : ℝ) = (H : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      ring
    rw [← sub_div, hsub]
  have hH_ge : (X : ℝ) / 250 - 1 ≤ (H : ℝ) := by
    have h1 : (X / 250 : ℕ) ≤ H := hHlow
    have h2 : (X : ℝ) / 250 - 1 ≤ ((X / 250 : ℕ) : ℝ) := by
      have := Nat.div_add_mod X 250
      have hlt := Nat.mod_lt X (by decide : 0 < 250)
      have hcast : (250 : ℝ) * ((X / 250 : ℕ) : ℝ) + ((Nat.mod X 250 : ℕ) : ℝ) = (X : ℝ) := by
        exact_mod_cast this
      have hltR : ((Nat.mod X 250 : ℕ) : ℝ) < 250 := by exact_mod_cast hlt
      linarith
    have h1R : ((X / 250 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast h1
    linarith
  have hH_big : (X : ℝ) / 250 ≤ 2 * (H : ℝ) := by
    have hX1000R : (1000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1000
    linarith
  have htheta_lower : (H : ℝ) / (2 * (q.totient : ℝ)) ≤
      ∑ k ∈ (Ico X (X + H)).filter (fun k => Nat.mod k q = b), GoldbachMajorArc.primeWeight k := by
    rw [← hdiff_eq]
    have hab1 := (abs_sub_le_iff.mp (he1.trans hE1_le)).1
    have hab2 := (abs_sub_le_iff.mp (he2.trans hE2_le)).2
    have hstep : (H : ℝ) / (q.totient : ℝ) - 2 * (((X : ℝ) / 250) / (8 * (q.totient : ℝ))) ≤
        GoldbachMajorArc.classMass (X + H) q b - GoldbachMajorArc.classMass X q b := by
      linarith [hmain]
    have hhalve : 2 * (((X : ℝ) / 250) / (8 * (q.totient : ℝ))) ≤ (H : ℝ) / (2 * (q.totient : ℝ)) := by
      have h1 : 2 * (((X : ℝ) / 250) / (8 * (q.totient : ℝ))) =
          ((X : ℝ) / 250) / (4 * (q.totient : ℝ)) := by ring
      have h2 : (H : ℝ) / (2 * (q.totient : ℝ)) = (2 * (H : ℝ)) / (4 * (q.totient : ℝ)) := by ring
      rw [h1, h2]
      exact div_le_div_of_nonneg_right hH_big (by positivity)
    have hsplitH : (H : ℝ) / (q.totient : ℝ) - (H : ℝ) / (2 * (q.totient : ℝ)) =
        (H : ℝ) / (2 * (q.totient : ℝ)) := by ring
    linarith
  have hlog3X : 0 < Real.log (3 * (X : ℝ)) := by
    apply Real.log_pos
    have : (1000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1000
    linarith
  have htheta_upper :
      (∑ k ∈ (Ico X (X + H)).filter (fun k => Nat.mod k q = b), GoldbachMajorArc.primeWeight k) ≤
      (((Ico X (X + H)).filter (fun p => p.Prime ∧ p ≡ b [MOD q])).card : ℝ) *
        Real.log (3 * (X : ℝ)) := by
    calc ∑ k ∈ (Ico X (X + H)).filter (fun k => Nat.mod k q = b), GoldbachMajorArc.primeWeight k
        = ∑ k ∈ (Ico X (X + H)).filter (fun p => p.Prime ∧ p ≡ b [MOD q]), Real.log (k : ℝ) := by
          rw [sum_filter, sum_filter]
          apply sum_congr rfl
          intro k _
          have hmod_iff : Nat.mod k q = b ↔ k ≡ b [MOD q] := by
            have hbq : Nat.mod b q = b := Nat.mod_eq_of_lt hb
            change Nat.mod k q = b ↔ Nat.mod k q = Nat.mod b q
            rw [hbq]
          unfold GoldbachMajorArc.primeWeight
          by_cases hk : k.Prime <;> by_cases hm : Nat.mod k q = b
          · simp [hk, hm, hmod_iff.mp hm]
          · have hnm : ¬ k ≡ b [MOD q] := fun h => hm (hmod_iff.mpr h)
            simp [hk, hm, hnm]
          · simp [hk, hm]
          · simp [hk, hm]
      _ ≤ ∑ _k ∈ (Ico X (X + H)).filter (fun p => p.Prime ∧ p ≡ b [MOD q]),
            Real.log (3 * (X : ℝ)) := by
          apply sum_le_sum
          intro k hk
          have hkmem := mem_Ico.mp (mem_filter.mp hk).1
          have hkP := (mem_filter.mp hk).2.1
          apply Real.log_le_log (by exact_mod_cast hkP.pos)
          have hk_le : k ≤ 3 * X := by omega
          exact_mod_cast hk_le
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [div_le_iff₀ (by positivity : 0 < 2 * (q.totient : ℝ) * Real.log (3 * (X : ℝ)))]
  have hmul := mul_le_mul_of_nonneg_right htheta_lower (by positivity : 0 ≤ 2 * (q.totient : ℝ))
  have hlhs : (H : ℝ) / (2 * (q.totient : ℝ)) * (2 * (q.totient : ℝ)) = (H : ℝ) := by
    field_simp [hφ.ne']
  rw [hlhs] at hmul
  calc (H : ℝ) ≤ (∑ k ∈ (Ico X (X + H)).filter (fun k => Nat.mod k q = b),
          GoldbachMajorArc.primeWeight k) * (2 * (q.totient : ℝ)) := hmul
    _ ≤ ((((Ico X (X + H)).filter (fun p => p.Prime ∧ p ≡ b [MOD q])).card : ℝ) *
          Real.log (3 * (X : ℝ))) * (2 * (q.totient : ℝ)) :=
        mul_le_mul_of_nonneg_right htheta_upper (by positivity)
    _ = _ := by ring

/-! ### Part 3: Two-prime Selberg upper bound sieve in arithmetic progressions -/

/-- Product of all primes up to `y` that do not divide `M`. -/
def coprimePrimorial (M y : ℕ) : ℕ :=
  ∏ p ∈ y.primesLE.filter (fun p => ¬ p ∣ M), p

lemma coprimePrimorial_ne_zero (M y : ℕ) : coprimePrimorial M y ≠ 0 :=
  (prod_pos fun _p hp => (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos).ne'

lemma coprimePrimorial_squarefree (M y : ℕ) : Squarefree (coprimePrimorial M y) := by
  have hprime : ∀ p ∈ y.primesLE.filter (fun p => ¬ p ∣ M), p.Prime :=
    fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have hfac := Nat.primeFactors_prod hprime
  have hpf : ∏ p ∈ (coprimePrimorial M y).primeFactors, p = coprimePrimorial M y := by
    unfold coprimePrimorial
    rw [hfac]
  simpa only [hpf] using Nat.squarefree_prod_primeFactors (coprimePrimorial M y)

lemma coprimePrimorial_coprime (M y : ℕ) : (coprimePrimorial M y).Coprime M := by
  unfold coprimePrimorial
  apply Nat.Coprime.prod_left
  intro p hp
  have hpP := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  exact hpP.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2

lemma coprimePrimorial_primeFactors (M y : ℕ) :
    (coprimePrimorial M y).primeFactors = y.primesLE.filter (fun p => ¬ p ∣ M) :=
  Nat.primeFactors_prod fun _p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1

/-- Bounding sieve for `(M * u + b) * (M * (u + Δ) + b)` on `Ico u₀ (u₀ + L)`. -/
def apShiftSieve (M b Δ u₀ L y : ℕ) (hMeven : 2 ∣ M) : BoundingSieve :=
  PrimePairSieve.imageSieve (Ico u₀ (u₀ + L))
    (fun u => (M * u + b) * (M * (u + Δ) + b))
    (coprimePrimorial M y) (coprimePrimorial_squarefree M y)
    (goldbachSieveDensity (M * Δ)) (goldbachSieveDensity_isMultiplicative (M * Δ))
    (fun p hp _ => goldbachSieveDensity_prime_pos (M * Δ) p hp)
    (fun p hp _ => goldbachSieveDensity_prime_lt_one (M * Δ) p hp (fun _ => dvd_mul_of_dvd_left hMeven Δ))

lemma ap_root_card_eq (M b Δ j : ℕ) [NeZero j] (hcop : j.Coprime M) :
    (Finset.univ.filter (fun u : ZMod j =>
      ((M : ZMod j) * u + (b : ZMod j)) *
        ((M : ZMod j) * (u + (Δ : ZMod j)) + (b : ZMod j)) = 0)).card =
      goldbachSieveRootCount (M * Δ) j := by
  classical
  rw [goldbachSieveRootCount_eq_filter_card]
  let uM : (ZMod j)ˣ := ZMod.unitOfCoprime M hcop.symm
  have huM : (uM : ZMod j) = (M : ZMod j) := ZMod.coe_unitOfCoprime M hcop.symm
  let φ : ZMod j ≃ ZMod j :=
    { toFun := fun u => (uM : ZMod j) * (u + (Δ : ZMod j)) + (b : ZMod j)
      invFun := fun x => (((uM⁻¹ : (ZMod j)ˣ) : ZMod j)) * (x - (b : ZMod j)) - (Δ : ZMod j)
      left_inv := fun u => by
        dsimp only
        have h1 : (((uM⁻¹ : (ZMod j)ˣ) : ZMod j)) * ((uM : ZMod j) * (u + (Δ : ZMod j)) + (b : ZMod j) - (b : ZMod j)) - (Δ : ZMod j) =
            ((((uM⁻¹ : (ZMod j)ˣ) : ZMod j)) * (uM : ZMod j)) * (u + (Δ : ZMod j)) - (Δ : ZMod j) := by ring
        rw [h1, Units.inv_mul, one_mul, add_sub_cancel_right]
      right_inv := fun x => by
        dsimp only
        have h1 : (uM : ZMod j) * ((((uM⁻¹ : (ZMod j)ˣ) : ZMod j)) * (x - (b : ZMod j)) - (Δ : ZMod j) + (Δ : ZMod j)) + (b : ZMod j) =
            ((uM : ZMod j) * (((uM⁻¹ : (ZMod j)ˣ) : ZMod j))) * (x - (b : ZMod j)) + (b : ZMod j) := by ring
        rw [h1, Units.mul_inv, one_mul, sub_add_cancel] }
  apply Finset.card_bij (fun u _ => φ u)
  · intro u hu
    have h0 := (mem_filter.mp hu).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hφ : φ u = (M : ZMod j) * (u + (Δ : ZMod j)) + (b : ZMod j) := by
      change (uM : ZMod j) * (u + (Δ : ZMod j)) + (b : ZMod j) = _
      rw [huM]
    have hsub : ((M * Δ : ℕ) : ZMod j) - φ u = -((M : ZMod j) * u + (b : ZMod j)) := by
      rw [hφ, Nat.cast_mul]
      ring
    rw [hsub, hφ]
    linear_combination -h0
  · intro u₁ _ u₂ _ heq
    exact φ.injective heq
  · intro x hx
    refine ⟨φ.symm x, mem_filter.mpr ⟨mem_univ _, ?_⟩, φ.apply_symm_apply x⟩
    have h0 := (mem_filter.mp hx).2
    have hφ : (M : ZMod j) * (φ.symm x + (Δ : ZMod j)) + (b : ZMod j) = x := by
      have := φ.apply_symm_apply x
      change (uM : ZMod j) * (φ.symm x + (Δ : ZMod j)) + (b : ZMod j) = x at this
      rwa [huM] at this
    have h1 : (M : ZMod j) * φ.symm x + (b : ZMod j) = x - ((M * Δ : ℕ) : ZMod j) := by
      rw [Nat.cast_mul]
      linear_combination hφ
    rw [hφ, h1]
    linear_combination -h0

lemma apShiftSieve_remainder (M b Δ u₀ L y j : ℕ) (hMeven : 2 ∣ M) [NeZero j] (hcop : j.Coprime M) :
    |(apShiftSieve M b Δ u₀ L y hMeven).rem j| ≤ goldbachSieveRootCount (M * Δ) j := by
  classical
  have hf : (Ico u₀ (u₀ + L)).filter (fun u => j ∣ (M * u + b) * (M * (u + Δ) + b)) =
      (Ico u₀ (u₀ + L)).filter (fun u : ℕ =>
        ((M : ZMod j) * (u : ZMod j) + (b : ZMod j)) *
          ((M : ZMod j) * ((u : ZMod j) + (Δ : ZMod j)) + (b : ZMod j)) = 0) := by
    apply filter_congr
    intro u _
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rfl
  unfold apShiftSieve
  rw [PrimePairSieve.imageSieve_rem, hf, Nat.card_Ico, Nat.add_sub_cancel_left]
  have h := zmod_predicate_Ico_discrepancy j
    (fun u : ZMod j => ((M : ZMod j) * u + (b : ZMod j)) *
      ((M : ZMod j) * (u + (Δ : ZMod j)) + (b : ZMod j)) = 0) u₀ L
  rw [ap_root_card_eq M b Δ j hcop] at h
  simpa only [goldbachSieveDensity_apply, div_mul_eq_mul_div, ← mul_div_assoc, mul_comm] using h

lemma ap_denominator_as_sum (M n y z : ℕ) :
    GoldbachSelberg.denominator n (coprimePrimorial M y) z =
      ∑ t ∈ (y.primesLE.filter (fun p => ¬ p ∣ M)).powerset,
        if index t ≤ z then weight n t else 0 := by
  classical
  let S := y.primesLE.filter (fun p => ¬ p ∣ M)
  let P := coprimePrimorial M y
  have hprime (t : Finset ℕ) (ht : t ∈ S.powerset) : ∀ p ∈ t, p.Prime :=
    fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp ((mem_powerset.mp ht) hp)).1
  have hfac (t : Finset ℕ) (ht : t ∈ S.powerset) : (index t).primeFactors = t :=
    Nat.primeFactors_prod (hprime t ht)
  have hmap : P.divisors = S.powerset.image index := by
    ext d
    constructor
    · intro hd
      have hsq := (coprimePrimorial_squarefree M y).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
      have hmono := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) (coprimePrimorial_ne_zero M y)
      rw [coprimePrimorial_primeFactors] at hmono
      exact mem_image.mpr ⟨d.primeFactors, mem_powerset.mpr hmono, Nat.prod_primeFactors_of_squarefree hsq⟩
    · intro hd
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
      exact Nat.mem_divisors.mpr
        ⟨Finset.prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp ht), coprimePrimorial_ne_zero M y⟩
  unfold GoldbachSelberg.denominator
  change (∑ d ∈ P.divisors, _) = _
  rw [hmap, Finset.sum_image (fun a ha b hb hh =>
    (hfac a ha).symm.trans ((congrArg Nat.primeFactors hh).trans (hfac b hb)))]
  refine Finset.sum_congr rfl fun t ht => ?_
  split_ifs
  · rw [hfac t ht, index, (goldbachSieveDensity_isMultiplicative n).map_prod_of_prime t (hprime t ht)]
    exact (Finset.prod_mul_distrib).symm
  · rfl

lemma ap_retained (M n y : ℕ) (hn : 2 ∣ n) (hy : 2 ≤ y) :
    (∏ p ∈ y.primesLE.filter (fun p => ¬ p ∣ M), (1 + wgt n p)) ≤
      2 * GoldbachSelberg.denominator n (coprimePrimorial M y) (y ^ 8) := by
  let S := y.primesLE.filter (fun p => ¬ p ∣ M)
  let T := S.powerset
  let W := weight n
  let D := GoldbachSelberg.denominator n (coprimePrimorial M y) (y ^ 8)
  let massS := ∏ p ∈ S, (1 + wgt n p)
  have hSprime (p : ℕ) (hp : p ∈ S) : p.Prime :=
    Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have wp (t : Finset ℕ) (ht : t ∈ T) : 0 ≤ W t :=
    Finset.prod_nonneg fun p hp => (wgt_pos n hn p (hSprime p ((mem_powerset.mp ht) hp))).le
  have htotal : (∑ t ∈ T, W t) = massS := (Finset.prod_one_add _).symm
  have heavy_point (t : Finset ℕ) (ht : t ∈ T) :
      (if y ^ 8 < index t then W t else 0) * (8 * Real.log y) ≤ W t * Real.log (index t) := by
    have hip : 0 < index t := Finset.prod_pos fun p hp => (hSprime p ((mem_powerset.mp ht) hp)).pos
    split
    · rename_i hl
      apply mul_le_mul_of_nonneg_left _ (wp t ht)
      have hlog := Real.log_le_log (show (0 : ℝ) < ((y ^ 8 : ℕ) : ℝ) by positivity)
        (show ((y ^ 8 : ℕ) : ℝ) ≤ index t by exact_mod_cast hl.le)
      simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using hlog
    · rw [zero_mul]
      exact mul_nonneg (wp t ht) (Real.log_nonneg (by exact_mod_cast hip))
  have mean := powerset_moment S (wgt n) (fun p => Real.log (p : ℝ))
    (fun p hp => (wgt_pos n hn p (hSprime p hp)).le)
  have hsumlog (t : Finset ℕ) (ht : t ∈ T) :
      Real.log (index t) = ∑ p ∈ t, Real.log (p : ℝ) := by
    unfold index
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (hSprime p ((mem_powerset.mp ht) hp)).ne_zero
  have bound : (∑ p ∈ S, wgt n p / (1 + wgt n p) * Real.log p) ≤ 4 * Real.log y := by
    calc ∑ p ∈ S, wgt n p / (1 + wgt n p) * Real.log p
        ≤ ∑ p ∈ y.primesLE, wgt n p / (1 + wgt n p) * Real.log p :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p hp _ => by
            have hpP := Nat.prime_of_mem_primesLE hp
            have h1 := wgt_pos n hn p hpP
            have h2 := Real.log_nonneg (by exact_mod_cast hpP.one_le : (1 : ℝ) ≤ p)
            positivity)
      _ ≤ ∑ p ∈ y.primesLE, 2 * (Real.log p / p) := by
          refine sum_le_sum fun p hp => ?_
          have hpP := Nat.prime_of_mem_primesLE hp
          have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpP.one_le)
          rw [wgt_ratio n hn p hpP]
          unfold rho
          rw [goldbachSieveDensity_prime n p hpP]
          split <;> ring_nf <;>
            first | rfl | nlinarith [mul_nonneg hlog (inv_nonneg.mpr (Nat.cast_nonneg p : (0 : ℝ) ≤ _))]
      _ ≤ _ := by rw [← Finset.mul_sum]; linarith [weighted_harmonic y (by omega)]
  have hmass : 0 ≤ massS := Finset.prod_nonneg (fun p hp => by linarith [wgt_pos n hn p (hSprime p hp)])
  have moment : (∑ t ∈ T, W t * Real.log (index t)) ≤ massS * (4 * Real.log y) := by
    calc ∑ t ∈ T, W t * Real.log (index t)
        = ∑ t ∈ S.powerset, (∏ p ∈ t, wgt n p) * (∑ p ∈ t, Real.log p) :=
          sum_congr rfl (fun t ht => by rw [hsumlog t ht]; rfl)
      _ = _ := mean
      _ ≤ _ := mul_le_mul_of_nonneg_left bound hmass
  have hdiff : (∑ t ∈ T, if y ^ 8 < index t then W t else 0) = massS - D := by
    rw [← htotal, show D = _ from ap_denominator_as_sum M n y (y ^ 8), ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    by_cases h : index t ≤ y ^ 8 <;> simp [h, not_lt.mpr, lt_of_not_ge, W]
  have hh := (sum_le_sum heavy_point).trans moment
  rw [← Finset.sum_mul, hdiff] at hh
  have hl : 0 < Real.log y := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  apply (le_of_mul_le_mul_right (a := Real.log y) ?_ hl)
  linarith only [hh]

lemma mass_le_euler_mul_coprime (M Δ y : ℕ) (hM : 0 < M) (hMeven : 2 ∣ M) (hMsq : Squarefree M) :
    mass (M * Δ) y ≤
      ((M : ℝ) / (M.totient : ℝ)) *
        (∏ p ∈ y.primesLE.filter (fun p => ¬ p ∣ M), (1 + wgt (M * Δ) p)) := by
  have hsplit : mass (M * Δ) y =
      (∏ p ∈ y.primesLE.filter (fun p => p ∣ M), (1 + wgt (M * Δ) p)) *
      (∏ p ∈ y.primesLE.filter (fun p => ¬ p ∣ M), (1 + wgt (M * Δ) p)) := by
    unfold mass
    exact (Finset.prod_filter_mul_prod_filter_not y.primesLE (fun p => p ∣ M)
      (fun p => 1 + wgt (M * Δ) p)).symm
  rw [hsplit]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun p hp => by
    have hpP := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
    linarith [wgt_pos (M * Δ) (dvd_mul_of_dvd_left hMeven Δ) p hpP])
  have hsub : y.primesLE.filter (fun p => p ∣ M) ⊆ M.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hp).1, (mem_filter.mp hp).2, hM.ne'⟩
  have hval : ∀ p ∈ M.primeFactors,
      1 + wgt (M * Δ) p = (p : ℝ) / ((p - 1 : ℕ) : ℝ) := by
    intro p hp
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hpM := Nat.dvd_of_mem_primeFactors hp
    have hpdvd : p ∣ M * Δ := dvd_mul_of_dvd_left hpM Δ
    unfold wgt rho
    rw [goldbachSieveDensity_prime (M * Δ) p hpP]
    simp only [hpdvd, ↓reduceIte]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
    have hsub1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpP.one_le, Nat.cast_one]
    rw [hsub1]
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    ring
  have hMprod : ∏ p ∈ M.primeFactors, p = M := Nat.prod_primeFactors_of_squarefree hMsq
  have hMtot : M.totient = ∏ p ∈ M.primeFactors, (p - 1) := by
    conv_lhs => rw [← hMprod]
    exact prod_totient_primes _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have heuler_eq : (M : ℝ) / (M.totient : ℝ) =
      ∏ p ∈ M.primeFactors, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
    have hnum : (M : ℝ) = ∏ p ∈ M.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← hMprod]
      push_cast
      rfl
    have hden : (M.totient : ℝ) = ∏ p ∈ M.primeFactors, ((p - 1 : ℕ) : ℝ) := by
      rw [hMtot]
      push_cast
      rfl
    rw [hnum, hden, ← Finset.prod_div_distrib]
  calc ∏ p ∈ y.primesLE.filter (fun p => p ∣ M), (1 + wgt (M * Δ) p)
      ≤ ∏ p ∈ M.primeFactors, (1 + wgt (M * Δ) p) := by
        rw [← Finset.prod_sdiff hsub]
        apply le_mul_of_one_le_left
        · exact prod_nonneg fun p hp => by
            have hpP := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
            linarith [wgt_pos (M * Δ) (dvd_mul_of_dvd_left hMeven Δ) p hpP]
        · exact Finset.one_le_prod₀ fun p hp => by
            have hpP := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
            linarith [wgt_pos (M * Δ) (dvd_mul_of_dvd_left hMeven Δ) p hpP]
    _ = ∏ p ∈ M.primeFactors, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) := prod_congr rfl hval
    _ = (M : ℝ) / (M.totient : ℝ) := heuler_eq.symm

lemma ap_sifted_bound (M b Δ u₀ L y : ℕ) (hMeven : 2 ∣ M) (hz : 1 ≤ y ^ 8) :
    (((Ico u₀ (u₀ + L)).filter (fun u =>
        (coprimePrimorial M y).Coprime ((M * u + b) * (M * (u + Δ) + b)))).card : ℝ) ≤
      (L : ℝ) / GoldbachSelberg.denominator (M * Δ) (coprimePrimorial M y) (y ^ 8) +
        ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log (y ^ 8 : ℕ)) ^ 4 := by
  let s := apShiftSieve M b Δ u₀ L y hMeven
  have hnorm : SelbergOptimal.normalizer s (y ^ 8) =
      GoldbachSelberg.denominator (M * Δ) (coprimePrimorial M y) (y ^ 8) := by
    unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
    apply sum_congr rfl
    intro l _
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  have h := SelbergOptimal.siftedSum_le_log_error s hz (by
    intro a ha c hc
    change a ∈ (coprimePrimorial M y).divisors at ha
    change c ∈ (coprimePrimorial M y).divisors at hc
    let : NeZero a := ⟨(Nat.pos_of_mem_divisors ha).ne'⟩
    let : NeZero c := ⟨(Nat.pos_of_mem_divisors hc).ne'⟩
    let : NeZero (a.lcm c) := ⟨Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne c)⟩
    have haP : a ∣ coprimePrimorial M y := Nat.dvd_of_mem_divisors ha
    have hcP : c ∣ coprimePrimorial M y := Nat.dvd_of_mem_divisors hc
    have hlcmP : a.lcm c ∣ coprimePrimorial M y := Nat.lcm_dvd haP hcP
    have hcop : (a.lcm c).Coprime M :=
      (coprimePrimorial_coprime M y).coprime_dvd_left hlcmP
    have ha' := goldbachSieveRootCount_le_two_pow (M * Δ) a
      ((coprimePrimorial_squarefree M y).squarefree_of_dvd haP)
    have hc' := goldbachSieveRootCount_le_two_pow (M * Δ) c
      ((coprimePrimorial_squarefree M y).squarefree_of_dvd hcP)
    calc _ ≤ (goldbachSieveRootCount (M * Δ) (a.lcm c) : ℝ) :=
          apShiftSieve_remainder M b Δ u₀ L y _ hMeven hcop
      _ ≤ _ := by
          exact_mod_cast (goldbachSieveRootCount_lcm_le (M * Δ) a c).trans (Nat.mul_le_mul ha' hc'))
  rw [hnorm] at h
  have hs : s.siftedSum = _ := PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
  rw [hs] at h
  have hm : s.totalMass = L := by change ((Ico u₀ (u₀ + L)).card : ℝ) = L; simp
  rwa [hm] at h

lemma ap_raw (M b Δ u₀ L y : ℕ) (hM : 0 < M) :
    (((Ico u₀ (u₀ + L)).filter (fun u =>
        Nat.Prime (M * u + b) ∧ Nat.Prime (M * (u + Δ) + b))).card : ℝ) ≤
      (((Ico u₀ (u₀ + L)).filter (fun u =>
        (coprimePrimorial M y).Coprime ((M * u + b) * (M * (u + Δ) + b)))).card : ℝ) + y := by
  let I := Ico u₀ (u₀ + L)
  let S := I.filter (fun u => Nat.Prime (M * u + b) ∧ Nat.Prime (M * (u + Δ) + b))
  have hsplit := card_filter_add_card_filter_not (fun u => M * u + b ≤ y) (s := S)
  have hsmall : (S.filter (fun u => M * u + b ≤ y)).card ≤ y := by
    have h := card_le_card_of_injOn (s := S.filter (fun u => M * u + b ≤ y)) (t := Icc 1 y)
      (fun u => M * u + b) (by
        intro u hu
        exact mem_Icc.mpr ⟨(mem_filter.mp (mem_filter.mp hu).1).2.1.one_le, (mem_filter.mp hu).2⟩)
      (by
        intro u₁ _ u₂ _ heq
        change M * u₁ + b = M * u₂ + b at heq
        exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_right_cancel heq))
    simpa using h
  have hbig : S.filter (fun u => ¬ M * u + b ≤ y) ⊆
      I.filter (fun u => (coprimePrimorial M y).Coprime ((M * u + b) * (M * (u + Δ) + b))) := by
    intro u hu
    obtain ⟨huS, hgt⟩ := mem_filter.mp hu
    obtain ⟨hmem, h1, h2⟩ := mem_filter.mp huS
    refine mem_filter.mpr ⟨hmem, ?_⟩
    have hcop1 : (coprimePrimorial M y).Coprime (M * u + b) := by
      rw [Nat.coprime_comm]
      apply h1.coprime_iff_not_dvd.mpr
      intro hdvd
      have hp_mem : M * u + b ∈ (coprimePrimorial M y).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨h1, hdvd, coprimePrimorial_ne_zero M y⟩
      rw [coprimePrimorial_primeFactors] at hp_mem
      have hle := (Nat.mem_primesLE.mp (mem_filter.mp hp_mem).1).1
      omega
    have hcop2 : (coprimePrimorial M y).Coprime (M * (u + Δ) + b) := by
      rw [Nat.coprime_comm]
      apply h2.coprime_iff_not_dvd.mpr
      intro hdvd
      have hp_mem : M * (u + Δ) + b ∈ (coprimePrimorial M y).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨h2, hdvd, coprimePrimorial_ne_zero M y⟩
      rw [coprimePrimorial_primeFactors] at hp_mem
      have hle := (Nat.mem_primesLE.mp (mem_filter.mp hp_mem).1).1
      have hmono : M * u + b ≤ M * (u + Δ) + b := by nlinarith
      omega
    exact hcop1.mul_right hcop2
  exact_mod_cast (show S.card ≤ (I.filter (fun u =>
      (coprimePrimorial M y).Coprime ((M * u + b) * (M * (u + Δ) + b)))).card + y by
    have hb := card_le_card hbig
    omega)

lemma ap_pairs_bound (M b : ℕ) (hM : 0 < M) (hMeven : 2 ∣ M) (hMsq : Squarefree M) :
    ∃ N : ℕ, ∀ L ≥ N, ∀ Δ u₀ : ℕ, 0 < Δ →
      (((Ico u₀ (u₀ + L)).filter (fun u =>
          Nat.Prime (M * u + b) ∧ Nat.Prime (M * (u + Δ) + b))).card : ℝ) * (Real.log L) ^ 2 ≤
        4114 * (L : ℝ) * ((M : ℝ) / (M.totient : ℝ)) * singular (M * Δ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp scales
  refine ⟨max N 2, ?_⟩
  intro L hL Δ u₀ hΔ
  have h2 : 2 ≤ L := (le_max_right ..).trans hL
  obtain ⟨y, hy, hlog, herr⟩ := hN L ((le_max_left ..).trans hL)
  let D := GoldbachSelberg.denominator (M * Δ) (coprimePrimorial M y) (y ^ 8)
  have hz : 1 ≤ y ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hMD_even : 2 ∣ M * Δ := dvd_mul_of_dvd_left hMeven Δ
  have hMD_pos : 0 < M * Δ := Nat.mul_pos hM hΔ
  have hD : 0 < D :=
    GoldbachSelberg.denominator_pos (M * Δ) (coprimePrimorial M y) hMD_even
      (coprimePrimorial_squarefree M y) hz
  have hsing := singular_one_le (M * Δ)
  have hφ_pos : (0 : ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr hM
  have heuler_ge1 : (1 : ℝ) ≤ (M : ℝ) / (M.totient : ℝ) := by
    rw [one_le_div hφ_pos]
    exact_mod_cast Nat.totient_le M
  have hLpos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hDen : (Real.log L) ^ 2 ≤ 4096 * singular (M * Δ) * ((M : ℝ) / (M.totient : ℝ)) * D := by
    have hsq := pow_le_pow_left₀ hLpos.le hlog 2
    have hEu : Real.log ((y : ℝ) + 1) ^ 2 ≤ 2 * singular (M * Δ) * mass (M * Δ) y :=
      euler_mass (M * Δ) y hMD_even hMD_pos
    have hmc := mass_le_euler_mul_coprime M Δ y hM hMeven hMsq
    have hcut := ap_retained M (M * Δ) y hMD_even hy
    have hmass_le : mass (M * Δ) y ≤ ((M : ℝ) / (M.totient : ℝ)) * (2 * D) :=
      hmc.trans (mul_le_mul_of_nonneg_left hcut (by positivity))
    nlinarith only [hsq, hEu, mul_le_mul_of_nonneg_left hmass_le
      (a := singular (M * Δ)) (by linarith)]
  have hmain : ((L : ℝ) / D) * (Real.log L) ^ 2 ≤
      4096 * (L : ℝ) * ((M : ℝ) / (M.totient : ℝ)) * singular (M * Δ) := by
    calc ((L : ℝ) / D) * (Real.log L) ^ 2
        ≤ ((L : ℝ) / D) * (4096 * singular (M * Δ) * ((M : ℝ) / (M.totient : ℝ)) * D) :=
          mul_le_mul_of_nonneg_left hDen (by positivity)
      _ = _ := by field_simp [hD.ne']
  have hs := ap_sifted_bound M b Δ u₀ L y hMeven hz
  have hr := (ap_raw M b Δ u₀ L y hM).trans (add_le_add_left hs (y : ℝ))
  have hK := mul_le_mul_of_nonneg_right hr (sq_nonneg (Real.log L))
  have h1le : (1 : ℝ) ≤ ((M : ℝ) / (M.totient : ℝ)) * singular (M * Δ) := by nlinarith
  have h18 : 18 * (L : ℝ) ≤ 18 * (L : ℝ) * (((M : ℝ) / (M.totient : ℝ)) * singular (M * Δ)) :=
    le_mul_of_one_le_right (by positivity) h1le
  nlinarith only [hmain, hK, herr, h18,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) y) (sq_nonneg (Real.log L))]

/-! ### Part 4: Romanov step sum for multiples of `T` -/

lemma romanov_step_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ T J : ℕ, 2 ≤ T →
      (∑ h ∈ Icc 1 J, Goldbach.ShortShift.A (T * h)) ≤ C * Real.log (2 * (T : ℝ)) * (J : ℝ) := by
  classical
  obtain ⟨K, hK, hcomp⟩ := Goldbach.BinarySieve.compare
  obtain ⟨A₀, hA₀, hEuler⟩ := Goldbach.OrderTail.euler_bound
  obtain ⟨C₀, hC₀, hGen⟩ := Goldbach.OrderTail.generic
  refine ⟨K * (A₀ + C₀), by positivity, ?_⟩
  intro T J hT
  let S := (Icc 1 (2 ^ (T * J))).filter (fun d => Squarefree d ∧ 0 < Goldbach.OrderTail.ord d)
  let v (d h : ℕ) : ℝ := if Goldbach.OrderTail.ord d ∣ T * h then 1 / (d : ℝ) else 0
  have hr (h : ℕ) (hh : h ∈ Icc 1 J) :
      (∏ p ∈ Goldbach.BinarySieve.primes (T * h), (1 + 1 / (p : ℝ))) ≤ ∑ d ∈ S, v d h := by
    rw [Finset.prod_one_add]
    let f := fun (a : Finset ℕ) => ∏ p ∈ a, p
    have hprime (a : Finset ℕ) (ha : a ∈ (Goldbach.BinarySieve.primes (T * h)).powerset)
        (p : ℕ) (hp : p ∈ a) : p.Prime :=
      Nat.prime_of_mem_primeFactors (mem_filter.mp ((mem_powerset.mp ha) hp)).1
    have hf (a : Finset ℕ) (ha : a ∈ (Goldbach.BinarySieve.primes (T * h)).powerset) :
        (f a).primeFactors = a := Nat.primeFactors_prod (hprime a ha)
    have hTh_pos : 0 < T * h := Nat.mul_pos (by omega) (mem_Icc.mp hh).1
    have hm : 0 < (2 ^ (T * h) - 1 : ℕ) := by
      have : 1 < (2 : ℕ) ^ (T * h) := Nat.one_lt_pow hTh_pos.ne' (by decide)
      omega
    have facts (a : Finset ℕ) (ha : a ∈ (Goldbach.BinarySieve.primes (T * h)).powerset) :
        f a ∈ S ∧ Goldbach.OrderTail.ord (f a) ∣ T * h := by
      have hsq : Squarefree (f a) := by
        have hf' : ∏ p ∈ (f a).primeFactors, p = f a := by rw [hf a ha]
        simpa only [hf'] using Nat.squarefree_prod_primeFactors (f a)
      have hdvd : f a ∣ 2 ^ (T * h) - 1 := by
        calc f a ∣ ∏ p ∈ (2 ^ (T * h) - 1 : ℕ).primeFactors, p :=
              prod_dvd_prod_of_subset a _ _ (fun _ hp => (mem_filter.mp ((mem_powerset.mp ha) hp)).1)
          _ ∣ _ := Nat.prod_primeFactors_dvd _
      have hmod : 1 ≡ 2 ^ (T * h) [MOD f a] :=
        (Nat.modEq_iff_dvd' (by have := Nat.two_pow_pos (T * h); omega)).mpr hdvd
      have hpow : (2 : ZMod (f a)) ^ (T * h) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod.symm
      have hord : Goldbach.OrderTail.ord (f a) ∣ T * h := orderOf_dvd_of_pow_eq_one hpow
      refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hsq.ne_zero, ?_⟩, hsq, ?_⟩, hord⟩
      · exact (Nat.le_of_dvd hm hdvd).trans
          ((Nat.sub_le ..).trans (Nat.pow_le_pow_right (by decide)
            (Nat.mul_le_mul_left T (mem_Icc.mp hh).2)))
      · by_contra! hz
        have h0 : Goldbach.OrderTail.ord (f a) = 0 := by omega
        rw [h0, zero_dvd_iff] at hord
        omega
    have hinj : Set.InjOn f (Goldbach.BinarySieve.primes (T * h)).powerset := fun a ha b hb heq =>
      (hf a ha).symm.trans ((congrArg Nat.primeFactors heq).trans (hf b hb))
    calc ∑ a ∈ (Goldbach.BinarySieve.primes (T * h)).powerset, ∏ p ∈ a, 1 / (p : ℝ)
        = ∑ a ∈ (Goldbach.BinarySieve.primes (T * h)).powerset, v (f a) h := by
          apply sum_congr rfl
          intro a ha
          simp only [v, (facts a ha).2, ↓reduceIte, f, Nat.cast_prod, one_div, prod_inv_distrib]
      _ = ∑ d ∈ (Goldbach.BinarySieve.primes (T * h)).powerset.image f, v d h :=
          (Finset.sum_image (f := fun d => v d h) hinj).symm
      _ ≤ ∑ d ∈ S, v d h := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro d hd
            obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
            exact (facts a ha).1
          · intro d _ _
            unfold v
            split_ifs <;> positivity
  have hinner (d : ℕ) (hd : d ∈ S) :
      (∑ h ∈ Icc 1 J, v d h) ≤
        if Goldbach.OrderTail.ord d ≤ T then (J : ℝ) / (d : ℝ)
        else ((T : ℝ) * (J : ℝ)) / ((d : ℝ) * (Goldbach.OrderTail.ord d : ℝ)) := by
    have hord_pos : 0 < Goldbach.OrderTail.ord d := (mem_filter.mp hd).2.2
    let g := Nat.gcd (Goldbach.OrderTail.ord d) T
    let step := Goldbach.OrderTail.ord d / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left T hord_pos
    have hstep_pos : 0 < step := Nat.div_pos (Nat.gcd_le_left T hord_pos) hg_pos
    have hstep_mul : step * g = Goldbach.OrderTail.ord d := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hiff (h : ℕ) : Goldbach.OrderTail.ord d ∣ T * h ↔ step ∣ h := by
      have hTg : T = (T / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
      have hcop : step.Coprime (T / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      constructor
      · intro hdvd
        have h1 : step * g ∣ ((T / g) * h) * g := by
          rw [hstep_mul]
          convert hdvd using 1
          rw [mul_right_comm, ← hTg]
        have h2 : step ∣ (T / g) * h := (Nat.mul_dvd_mul_iff_right hg_pos).mp h1
        exact hcop.dvd_of_dvd_mul_left h2
      · intro hdvd
        rcases hdvd with ⟨k, rfl⟩
        refine ⟨(T / g) * k, ?_⟩
        calc T * (step * k) = ((T / g) * g) * (step * k) := by rw [← hTg]
          _ = (step * g) * ((T / g) * k) := by ring
          _ = Goldbach.OrderTail.ord d * ((T / g) * k) := by rw [hstep_mul]
    have hsum_v : (∑ h ∈ Icc 1 J, v d h) = ((J / step : ℕ) : ℝ) * (1 / (d : ℝ)) := by
      unfold v
      simp_rw [hiff]
      rw [← sum_filter, sum_const, Goldbach.BinarySieve.multiples J step, nsmul_eq_mul]
    rw [hsum_v]
    split_ifs with hle
    · have hdiv_le : ((J / step : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.div_le_self J step
      calc ((J / step : ℕ) : ℝ) * (1 / (d : ℝ)) ≤ (J : ℝ) * (1 / (d : ℝ)) :=
            mul_le_mul_of_nonneg_right hdiv_le (by positivity)
        _ = (J : ℝ) / (d : ℝ) := by ring
    · have hdiv_le : ((J / step : ℕ) : ℝ) ≤ (J : ℝ) / (step : ℝ) :=
        Nat.cast_div_le
      have hstep_ge : (Goldbach.OrderTail.ord d : ℝ) / (T : ℝ) ≤ (step : ℝ) := by
        have hg_le : (g : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.gcd_le_right _ (by omega)
        have hmulR : (step : ℝ) * (g : ℝ) = (Goldbach.OrderTail.ord d : ℝ) := by exact_mod_cast hstep_mul
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < T)]
        nlinarith [show (0 : ℝ) ≤ step by positivity]
      have hJdiv : (J : ℝ) / (step : ℝ) ≤ (T : ℝ) * (J : ℝ) / (Goldbach.OrderTail.ord d : ℝ) := by
        have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg J)
          (by positivity : (0 : ℝ) < (Goldbach.OrderTail.ord d : ℝ) / (T : ℝ)) hstep_ge
        calc (J : ℝ) / (step : ℝ) ≤ (J : ℝ) / ((Goldbach.OrderTail.ord d : ℝ) / (T : ℝ)) := h1
          _ = (T : ℝ) * (J : ℝ) / (Goldbach.OrderTail.ord d : ℝ) := by
              have hT0 : (T : ℝ) ≠ 0 := by positivity
              have ho0 : (Goldbach.OrderTail.ord d : ℝ) ≠ 0 := by positivity
              field_simp [hT0, ho0]
      calc ((J / step : ℕ) : ℝ) * (1 / (d : ℝ))
          ≤ ((T : ℝ) * (J : ℝ) / (Goldbach.OrderTail.ord d : ℝ)) * (1 / (d : ℝ)) :=
            mul_le_mul_of_nonneg_right (hdiv_le.trans hJdiv) (by positivity)
        _ = ((T : ℝ) * (J : ℝ)) / ((d : ℝ) * (Goldbach.OrderTail.ord d : ℝ)) := by ring
  let Slow := S.filter (fun d => Goldbach.OrderTail.ord d ≤ T)
  let Shigh := S.filter (fun d => ¬ Goldbach.OrderTail.ord d ≤ T)
  have hlow : (∑ d ∈ Slow, 1 / (d : ℝ)) ≤ A₀ * Real.log (2 * (T : ℝ)) := by
    have hrec := Goldbach.OrderTail.reciprocal_divisors Slow (Goldbach.OrderTail.common T)
      (Goldbach.OrderTail.common_pos T) (fun d hd =>
        ⟨(mem_filter.mp (mem_filter.mp hd).1).2.1,
          Goldbach.OrderTail.dvd_common (mem_filter.mp (mem_filter.mp hd).1).2.2
            (mem_filter.mp hd).2⟩)
    exact hrec.trans (hEuler T hT)
  have hhigh : (∑ d ∈ Shigh, 1 / ((d : ℝ) * (Goldbach.OrderTail.ord d : ℝ))) ≤
      C₀ * Real.log (2 * (T : ℝ)) / (T : ℝ) := by
    apply hGen T Shigh hT
    intro d hd
    exact ⟨(mem_filter.mp (mem_filter.mp hd).1).2.1, lt_of_not_ge (mem_filter.mp hd).2⟩
  have hsum_all : (∑ h ∈ Icc 1 J, ∏ p ∈ Goldbach.BinarySieve.primes (T * h), (1 + 1 / (p : ℝ))) ≤
      (A₀ + C₀) * Real.log (2 * (T : ℝ)) * (J : ℝ) := by
    calc ∑ h ∈ Icc 1 J, ∏ p ∈ Goldbach.BinarySieve.primes (T * h), (1 + 1 / (p : ℝ))
        ≤ ∑ h ∈ Icc 1 J, ∑ d ∈ S, v d h := sum_le_sum hr
      _ = ∑ d ∈ S, ∑ h ∈ Icc 1 J, v d h := sum_comm
      _ ≤ ∑ d ∈ S, (if Goldbach.OrderTail.ord d ≤ T then (J : ℝ) / (d : ℝ)
            else ((T : ℝ) * (J : ℝ)) / ((d : ℝ) * (Goldbach.OrderTail.ord d : ℝ))) :=
          sum_le_sum hinner
      _ = (∑ d ∈ Slow, (J : ℝ) / (d : ℝ)) +
          (∑ d ∈ Shigh, ((T : ℝ) * (J : ℝ)) / ((d : ℝ) * (Goldbach.OrderTail.ord d : ℝ))) := by
          rw [← sum_filter_add_sum_filter_not S (fun d => Goldbach.OrderTail.ord d ≤ T)]
          congr 1
          · apply sum_congr rfl; intro d hd; simp [(mem_filter.mp hd).2]
          · apply sum_congr rfl; intro d hd; simp [(mem_filter.mp hd).2]
      _ = (J : ℝ) * (∑ d ∈ Slow, 1 / (d : ℝ)) +
          ((T : ℝ) * (J : ℝ)) * (∑ d ∈ Shigh, 1 / ((d : ℝ) * (Goldbach.OrderTail.ord d : ℝ))) := by
          rw [mul_sum, mul_sum]
          congr 1 <;> (apply sum_congr rfl; intro d _; ring)
      _ ≤ (J : ℝ) * (A₀ * Real.log (2 * (T : ℝ))) +
          ((T : ℝ) * (J : ℝ)) * (C₀ * Real.log (2 * (T : ℝ)) / (T : ℝ)) :=
          (add_le_add (mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg J))
            (mul_le_mul_of_nonneg_left hhigh (by positivity)))
      _ = (A₀ + C₀) * Real.log (2 * (T : ℝ)) * (J : ℝ) := by
          have hT0 : (T : ℝ) ≠ 0 := by positivity
          field_simp [hT0]
  calc ∑ h ∈ Icc 1 J, Goldbach.ShortShift.A (T * h)
      ≤ ∑ h ∈ Icc 1 J, K * ∏ p ∈ Goldbach.BinarySieve.primes (T * h), (1 + 1 / (p : ℝ)) :=
        sum_le_sum fun h _ => hcomp (T * h)
    _ = K * ∑ h ∈ Icc 1 J, ∏ p ∈ Goldbach.BinarySieve.primes (T * h), (1 + 1 / (p : ℝ)) :=
        (mul_sum ..).symm
    _ ≤ K * ((A₀ + C₀) * Real.log (2 * (T : ℝ)) * (J : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_all hK.le
    _ = (K * (A₀ + C₀)) * Real.log (2 * (T : ℝ)) * (J : ℝ) := by ring

/-! ### Part 5: Assembly for `L-goldbach-cut-0ca92a344cd3bff02389c0ef` -/

lemma unique_from_moments (s : Finset ℕ) (f : ℕ → ℕ) :
    (∑ n ∈ s, f n) ≤ (s.filter (fun n => f n = 1)).card + ∑ n ∈ s, f n * (f n - 1) := by
  rw [Finset.card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro n _
  rcases h : f n with _ | _ | k
  · simp
  · simp
  · simp only [Nat.add_eq_right, Nat.reduceEqDiff, ↓reduceIte, zero_add, add_tsub_cancel_right]
    nlinarith

lemma choose_tower_level (C : ℝ) (hC : 0 < C) :
    ∃ R : ℕ, 1600000 * C * Real.log (2 * (coverPeriod R : ℝ)) ≤ (coverPeriod R : ℝ) := by
  have hlo : Tendsto (fun x : ℝ => Real.log (2 * x) / x) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun x : ℝ => 2 * (Real.log (2 * x) / (2 * x))) atTop (nhds 0) := by
      simpa [mul_zero] using (h1.comp (tendsto_id.const_mul_atTop (by norm_num))).const_mul 2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne']
  have hper : Tendsto (fun R : ℕ => (coverPeriod R : ℝ)) atTop atTop := by
    have hpow : Tendsto (fun R : ℕ => (2 : ℝ) ^ R) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have h24 := hpow.const_mul_atTop (by norm_num : (0 : ℝ) < 24)
    refine h24.congr fun R => ?_
    unfold coverPeriod
    push_cast
    rfl
  have hlim : Tendsto (fun R : ℕ => 1600000 * C * (Real.log (2 * (coverPeriod R : ℝ)) / (coverPeriod R : ℝ)))
      atTop (nhds 0) := by
    simpa [mul_zero] using (hlo.comp hper).const_mul (1600000 * C)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨R, ?_⟩
  have hTR : (0 : ℝ) < coverPeriod R := by unfold coverPeriod; positivity
  have h1 := hR R le_rfl
  have h2 := mul_le_mul_of_nonneg_right h1.le hTR.le
  have h3 : 1600000 * C * (Real.log (2 * (coverPeriod R : ℝ)) / (coverPeriod R : ℝ)) * (coverPeriod R : ℝ) =
      1600000 * C * Real.log (2 * (coverPeriod R : ℝ)) := by
    field_simp [hTR.ne']
  linarith

end

end Task0ca92a344cd3bff02389c0efAux

namespace Task0ca92a344cd3bff02389c0efAux

open Finset Filter
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open OAI.Problem337
open CentralSelberg

noncomputable section

lemma exists_threshold_X (R T M X_ap N_sieve : ℕ) (hT_pos : 0 < T) (hM_pos : 0 < M) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      2 * X_ap + 10000 ≤ X ∧
      205 * M * (N_sieve + 10) ≤ X ∧
      (3 * (X : ℝ)) ≤ (((X / (205 * M) : ℕ) : ℝ)) ^ 2 ∧
      Real.log (3 * (X : ℝ)) ≤ (T : ℝ) * ((Nat.log 2 (X / 2) / T : ℕ) : ℝ) ∧
      ((oddPrimes R).card : ℝ) * ((Nat.log 2 (2 * X) : ℝ) + 1) ≤
        ((X : ℝ) / 100) / (20 * (T : ℝ) * (M.totient : ℝ)) := by
  have hφ_pos : (0 : ℝ) < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM_pos
  have hT_posR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  have h1 : ∀ᶠ X : ℕ in atTop, 2 * X_ap + 10000 ≤ X := eventually_ge_atTop _
  have h2 : ∀ᶠ X : ℕ in atTop, 205 * M * (N_sieve + 10) ≤ X := eventually_ge_atTop _
  have h3 : ∀ᶠ X : ℕ in atTop, (3 * (X : ℝ)) ≤ (((X / (205 * M) : ℕ) : ℝ)) ^ 2 := by
    let D := 205 * M
    have hD_pos : 0 < D := by positivity
    have hD_posR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    filter_upwards [eventually_ge_atTop (12 * D ^ 2 + 4 * D)] with X hX
    have hdiv_ge : (X : ℝ) / (D : ℝ) - 1 ≤ ((X / D : ℕ) : ℝ) := by
      have hdm := Nat.div_add_mod X D
      have hmlt := Nat.mod_lt X hD_pos
      have hcast : (D : ℝ) * ((X / D : ℕ) : ℝ) + ((Nat.mod X D : ℕ) : ℝ) = (X : ℝ) := by
        exact_mod_cast hdm
      have hmltR : ((Nat.mod X D : ℕ) : ℝ) < (D : ℝ) := by exact_mod_cast hmlt
      rw [sub_le_iff_le_add, div_le_iff₀ hD_posR]
      nlinarith
    have hXr : 12 * (D : ℝ) ^ 2 + 4 * (D : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hhalf : (X : ℝ) / (2 * (D : ℝ)) ≤ ((X / D : ℕ) : ℝ) := by
      have h1le : (1 : ℝ) ≤ (X : ℝ) / (2 * (D : ℝ)) := by
        rw [one_le_div (by positivity)]
        nlinarith
      have hsplit : (X : ℝ) / (D : ℝ) = 2 * ((X : ℝ) / (2 * (D : ℝ))) := by
        field_simp [hD_posR.ne']
      linarith
    have hsq : ((X : ℝ) / (2 * (D : ℝ))) ^ 2 ≤ (((X / D : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hhalf 2
    have h3le : 3 * (X : ℝ) ≤ ((X : ℝ) / (2 * (D : ℝ))) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith
    exact h3le.trans hsq
  have h4 : ∀ᶠ X : ℕ in atTop,
      Real.log (3 * (X : ℝ)) ≤ (T : ℝ) * ((Nat.log 2 (X / 2) / T : ℕ) : ℝ) := by
    have hlog_inf : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 100,
      hlog_inf.eventually_ge_atTop (10 * ((T : ℝ) + 10))] with X hX hlogX
    have hlt_pow : (X / 2 : ℕ) < 2 ^ (Nat.log 2 (X / 2) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (X / 2)
    have hX2 : (X : ℝ) / 3 ≤ ((X / 2 : ℕ) : ℝ) := by
      have hdm := Nat.div_add_mod X 2
      have hmlt := Nat.mod_lt X (by decide : 0 < 2)
      have : (2 : ℝ) * ((X / 2 : ℕ) : ℝ) + ((Nat.mod X 2 : ℕ) : ℝ) = (X : ℝ) := by exact_mod_cast hdm
      have : ((Nat.mod X 2 : ℕ) : ℝ) < 2 := by exact_mod_cast hmlt
      have : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have hlog_pow : Real.log ((X : ℝ) / 3) ≤ ((Nat.log 2 (X / 2) : ℝ) + 1) * Real.log 2 := by
      have hleR : ((X / 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (X / 2) + 1) := by
        exact_mod_cast hlt_pow.le
      have hl := Real.log_le_log (by positivity : (0 : ℝ) < (X : ℝ) / 3) (hX2.trans hleR)
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hl
      exact hl
    have hdiv_T : (Nat.log 2 (X / 2) : ℝ) - (T : ℝ) ≤ (T : ℝ) * ((Nat.log 2 (X / 2) / T : ℕ) : ℝ) := by
      have hdm := Nat.div_add_mod (Nat.log 2 (X / 2)) T
      have hmlt := Nat.mod_lt (Nat.log 2 (X / 2)) hT_pos
      have hcast : (T : ℝ) * ((Nat.log 2 (X / 2) / T : ℕ) : ℝ) +
          ((Nat.mod (Nat.log 2 (X / 2)) T : ℕ) : ℝ) = (Nat.log 2 (X / 2) : ℝ) := by
        exact_mod_cast hdm
      have hmltR : ((Nat.mod (Nat.log 2 (X / 2)) T : ℕ) : ℝ) < (T : ℝ) := by exact_mod_cast hmlt
      linarith
    have hl2_le : Real.log 2 ≤ (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
    have hl3_le : Real.log 3 ≤ 2 := by
      have h1 : (3 : ℝ) ≤ Real.exp 2 := by
        have := Real.exp_one_gt_d9
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith
      calc Real.log 3 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h1
        _ = 2 := Real.log_exp 2
    have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hlog3X : Real.log (3 * (X : ℝ)) = Real.log 3 + Real.log (X : ℝ) :=
      Real.log_mul (by norm_num) hXpos.ne'
    have hlogX3 : Real.log ((X : ℝ) / 3) = Real.log (X : ℝ) - Real.log 3 :=
      Real.log_div hXpos.ne' (by norm_num)
    rw [hlogX3] at hlog_pow
    rw [hlog3X]
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have h5 : ∀ᶠ X : ℕ in atTop,
      ((oddPrimes R).card : ℝ) * ((Nat.log 2 (2 * X) : ℝ) + 1) ≤
        ((X : ℝ) / 100) / (20 * (T : ℝ) * (M.totient : ℝ)) := by
    have hlo : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2x : Tendsto (fun X : ℕ => Real.log (2 * (X : ℝ)) / (2 * (X : ℝ))) atTop (nhds 0) :=
      hlo.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    have hinv : Tendsto (fun X : ℕ => (1 : ℝ) / (X : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hcomb : Tendsto (fun X : ℕ =>
        ((oddPrimes R).card : ℝ) * (4 * (Real.log (2 * (X : ℝ)) / (2 * (X : ℝ))) + 1 / (X : ℝ)))
        atTop (nhds 0) := by
      simpa [mul_zero, add_zero] using
        ((h2x.const_mul 4).add hinv).const_mul ((oddPrimes R).card : ℝ)
    have hpos : (0 : ℝ) < (1 / 100 : ℝ) / (20 * (T : ℝ) * (M.totient : ℝ)) := by positivity
    filter_upwards [eventually_ge_atTop 2, hcomb.eventually (gt_mem_nhds hpos)] with X hX hlt
    have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hlog_le : (Nat.log 2 (2 * X) : ℝ) ≤ 2 * Real.log (2 * (X : ℝ)) := by
      have h1 : (2 : ℝ) ^ (Nat.log 2 (2 * X)) ≤ (2 * X : ℕ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h2
      have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (2 * X))]
    have hmul := mul_le_mul_of_nonneg_right hlt.le hXpos.le
    have hstep : ((oddPrimes R).card : ℝ) * ((Nat.log 2 (2 * X) : ℝ) + 1) ≤
        ((oddPrimes R).card : ℝ) * (4 * (Real.log (2 * (X : ℝ)) / (2 * (X : ℝ))) + 1 / (X : ℝ)) * (X : ℝ) := by
      have hEq : (4 * (Real.log (2 * (X : ℝ)) / (2 * (X : ℝ))) + 1 / (X : ℝ)) * (X : ℝ) =
          2 * Real.log (2 * (X : ℝ)) + 1 := by
        field_simp [hXpos.ne']
        ring
      rw [mul_assoc, hEq]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hright : ((1 / 100 : ℝ) / (20 * (T : ℝ) * (M.totient : ℝ))) * (X : ℝ) =
        ((X : ℝ) / 100) / (20 * (T : ℝ) * (M.totient : ℝ)) := by ring
    linarith
  have hev : ∀ᶠ X : ℕ in atTop,
      2 * X_ap + 10000 ≤ X ∧
      205 * M * (N_sieve + 10) ≤ X ∧
      (3 * (X : ℝ)) ≤ (((X / (205 * M) : ℕ) : ℝ)) ^ 2 ∧
      Real.log (3 * (X : ℝ)) ≤ (T : ℝ) * ((Nat.log 2 (X / 2) / T : ℕ) : ℝ) ∧
      ((oddPrimes R).card : ℝ) * ((Nat.log 2 (2 * X) : ℝ) + 1) ≤
        ((X : ℝ) / 100) / (20 * (T : ℝ) * (M.totient : ℝ)) := by
    filter_upwards [h1, h2, h3, h4, h5] with X a1 a2 a3 a4 a5
    exact ⟨a1, a2, a3, a4, a5⟩
  exact eventually_atTop.mp hev

lemma first_moment_lower_for (T M a b X_ap X H : ℕ)
    (hT_pos : 0 < T) (hM_pos : 0 < M)
    (hshift : ∀ n j : ℕ, n ≡ a [MOD M] → 1 ≤ j → 2 ^ (T * j) ≤ n → n - 2 ^ (T * j) ≡ b [MOD M])
    (hX_ap : ∀ X' H' : ℕ, X_ap ≤ X' → X' / 250 ≤ H' → H' ≤ 2 * X' →
      (H' : ℝ) / (2 * (M.totient : ℝ) * Real.log (3 * (X' : ℝ))) ≤
        (((Ico X' (X' + H')).filter (fun p => p.Prime ∧ p ≡ b [MOD M])).card : ℝ))
    (hX_ap_ge : 2 * X_ap + 10000 ≤ X)
    (hJ1_ge : Real.log (3 * (X : ℝ)) ≤ (T : ℝ) * ((Nat.log 2 (X / 2) / T : ℕ) : ℝ))
    (hHX : H ≤ X) (hH_gt : X / 100 < H) :
    (H : ℝ) / (5 * (T : ℝ) * (M.totient : ℝ)) ≤
      ((∑ n ∈ (Ico X (X + H / 2)).filter (fun n => n ≡ a [MOD M]),
          ((Icc 1 (Nat.log 2 n / T)).filter (fun j => Nat.Prime (n - 2 ^ (T * j)))).card : ℕ) : ℝ) := by
  classical
  have hφ_pos : (0 : ℝ) < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM_pos
  have hT_posR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  let Ia := (Ico X (X + H / 2)).filter (fun n => n ≡ a [MOD M])
  let rT (n : ℕ) : ℕ :=
    ((Icc 1 (Nat.log 2 n / T)).filter (fun j => Nat.Prime (n - 2 ^ (T * j)))).card
  let J₁ := Nat.log 2 (X / 2) / T
  have hb_add_mod (j : ℕ) (hj : 1 ≤ j) : b + 2 ^ (T * j) ≡ a [MOD M] := by
    let n₀ := a + M * 2 ^ (T * j)
    have hn₀_mod : n₀ ≡ a [MOD M] := by
      rw [Nat.ModEq, Nat.add_mul_mod_self_left]
    have hn₀_ge : 2 ^ (T * j) ≤ n₀ := by
      have : 1 * 2 ^ (T * j) ≤ M * 2 ^ (T * j) := Nat.mul_le_mul_right _ hM_pos
      omega
    have hsub_mod := hshift n₀ j hn₀_mod hj hn₀_ge
    have hadd := hsub_mod.symm.add_right (2 ^ (T * j))
    rw [Nat.sub_add_cancel hn₀_ge] at hadd
    exact hadd.trans hn₀_mod
  have hlow_sum : (∑ j ∈ Icc 1 J₁, (Ia.filter (fun n => Nat.Prime (n - 2 ^ (T * j)))).card) ≤
      ∑ n ∈ Ia, rT n := by
    calc ∑ j ∈ Icc 1 J₁, (Ia.filter (fun n => Nat.Prime (n - 2 ^ (T * j)))).card
        = ∑ j ∈ Icc 1 J₁, ∑ n ∈ Ia, if Nat.Prime (n - 2 ^ (T * j)) then 1 else 0 := by
          apply sum_congr rfl; intro j _; rw [Finset.card_filter]
      _ = ∑ n ∈ Ia, ∑ j ∈ Icc 1 J₁, if Nat.Prime (n - 2 ^ (T * j)) then 1 else 0 := sum_comm
      _ ≤ ∑ n ∈ Ia, rT n := by
          apply sum_le_sum
          intro n hn
          unfold rT
          rw [Finset.card_filter]
          apply sum_le_sum_of_subset
          have hn_ge : X ≤ n := (mem_Ico.mp (mem_filter.mp hn).1).1
          have hJ1_le : J₁ ≤ Nat.log 2 n / T :=
            Nat.div_le_div_right (Nat.log_mono_right (by omega))
          intro j hj
          exact mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans hJ1_le⟩
  have hterm_ge (j : ℕ) (hj : j ∈ Icc 1 J₁) :
      ((H / 2 : ℕ) : ℝ) / (2 * (M.totient : ℝ) * Real.log (3 * (X : ℝ))) ≤
        ((Ia.filter (fun n => Nat.Prime (n - 2 ^ (T * j)))).card : ℝ) := by
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hj2 : j ≤ J₁ := (mem_Icc.mp hj).2
    have hTj_le : T * j ≤ Nat.log 2 (X / 2) :=
      (Nat.mul_le_mul_left T hj2).trans (Nat.mul_div_le _ _)
    have hpow_le : 2 ^ (T * j) ≤ X / 2 :=
      (Nat.pow_le_pow_right (by decide) hTj_le).trans (Nat.pow_log_le_self 2 (by omega))
    let X' := X - 2 ^ (T * j)
    have hX'_ge : X_ap ≤ X' := by omega
    have hX'_le : X' ≤ X := Nat.sub_le _ _
    have hH'_low : X' / 250 ≤ H / 2 := by omega
    have hH'_high : H / 2 ≤ 2 * X' := by omega
    have hap := hX_ap X' (H / 2) hX'_ge hH'_low hH'_high
    have hlog_le : Real.log (3 * (X' : ℝ)) ≤ Real.log (3 * (X : ℝ)) := by
      have hX'pos : (0 : ℝ) < (X' : ℝ) := by exact_mod_cast (show 0 < X' by omega)
      exact Real.log_le_log (by nlinarith) (by exact_mod_cast Nat.mul_le_mul_left 3 hX'_le)
    have hlog_pos' : 0 < Real.log (3 * (X' : ℝ)) := by
      apply Real.log_pos
      have : 10 ≤ X' := by omega
      have : (10 : ℝ) ≤ (X' : ℝ) := by exact_mod_cast this
      linarith
    have hdiv_ge : ((H / 2 : ℕ) : ℝ) / (2 * (M.totient : ℝ) * Real.log (3 * (X : ℝ))) ≤
        ((H / 2 : ℕ) : ℝ) / (2 * (M.totient : ℝ) * Real.log (3 * (X' : ℝ))) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hlog_le (by positivity))
    have hinj : ((Ico X' (X' + H / 2)).filter (fun p => p.Prime ∧ p ≡ b [MOD M])).card ≤
        (Ia.filter (fun n => Nat.Prime (n - 2 ^ (T * j)))).card := by
      apply card_le_card_of_injOn (fun p => p + 2 ^ (T * j))
      · intro p hp
        obtain ⟨hpI, hpP, hpb⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := mem_Ico.mp hpI
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · show X ≤ p + 2 ^ (T * j)
          omega
        · show p + 2 ^ (T * j) < X + H / 2
          omega
        · exact (hpb.add_right (2 ^ (T * j))).trans (hb_add_mod j hj1)
        · simpa only [Nat.add_sub_cancel] using hpP
      · intro p₁ _ p₂ _ heq
        exact Nat.add_right_cancel heq
    exact hdiv_ge.trans (hap.trans (by exact_mod_cast hinj))
  have hsum_ge : (J₁ : ℝ) * (((H / 2 : ℕ) : ℝ) / (2 * (M.totient : ℝ) * Real.log (3 * (X : ℝ)))) ≤
      ((∑ n ∈ Ia, rT n : ℕ) : ℝ) := by
    have h1 : (J₁ : ℝ) * (((H / 2 : ℕ) : ℝ) / (2 * (M.totient : ℝ) * Real.log (3 * (X : ℝ)))) ≤
        ∑ j ∈ Icc 1 J₁, ((Ia.filter (fun n => Nat.Prime (n - 2 ^ (T * j)))).card : ℝ) := by
      calc (J₁ : ℝ) * (((H / 2 : ℕ) : ℝ) / (2 * (M.totient : ℝ) * Real.log (3 * (X : ℝ))))
          = ∑ _j ∈ Icc 1 J₁, (((H / 2 : ℕ) : ℝ) / (2 * (M.totient : ℝ) * Real.log (3 * (X : ℝ)))) := by
            rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum hterm_ge
    have h2 : (∑ j ∈ Icc 1 J₁, ((Ia.filter (fun n => Nat.Prime (n - 2 ^ (T * j)))).card : ℝ)) ≤
        ((∑ n ∈ Ia, rT n : ℕ) : ℝ) := by exact_mod_cast hlow_sum
    exact h1.trans h2
  have hH2_ge : (2 / 5 : ℝ) * (H : ℝ) ≤ ((H / 2 : ℕ) : ℝ) := by
    have hH_big : 50 ≤ H := by omega
    have hdm := Nat.div_add_mod H 2
    have hmlt := Nat.mod_lt H (by decide : 0 < 2)
    have hcast : (2 : ℝ) * ((H / 2 : ℕ) : ℝ) + ((Nat.mod H 2 : ℕ) : ℝ) = (H : ℝ) := by exact_mod_cast hdm
    have hmltR : ((Nat.mod H 2 : ℕ) : ℝ) < 2 := by exact_mod_cast hmlt
    have h50R : (50 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_big
    linarith
  have hlog3X_pos : 0 < Real.log (3 * (X : ℝ)) := by
    apply Real.log_pos
    have : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 100 ≤ X by omega)
    linarith
  have hJ1_div : Real.log (3 * (X : ℝ)) / (T : ℝ) ≤ (J₁ : ℝ) :=
    (div_le_iff₀ hT_posR).mpr (by linarith [hJ1_ge])
  calc (H : ℝ) / (5 * (T : ℝ) * (M.totient : ℝ))
      = (Real.log (3 * (X : ℝ)) / (T : ℝ)) *
          (((2 / 5 : ℝ) * (H : ℝ)) / (2 * (M.totient : ℝ) * Real.log (3 * (X : ℝ)))) := by
        field_simp [hT_posR.ne', hφ_pos.ne', hlog3X_pos.ne']
    _ ≤ (J₁ : ℝ) * (((H / 2 : ℕ) : ℝ) / (2 * (M.totient : ℝ) * Real.log (3 * (X : ℝ)))) := by
        apply mul_le_mul hJ1_div
          (div_le_div_of_nonneg_right hH2_ge (by positivity))
          (by positivity) (Nat.cast_nonneg J₁)
    _ ≤ ((∑ n ∈ Ia, rT n : ℕ) : ℝ) := hsum_ge

set_option maxHeartbeats 4000000 in
lemma second_moment_upper_for (T M a b N_sieve X H : ℕ) (C_ord : ℝ)
    (hC_ord : 0 < C_ord)
    (hT_ge : 24 ≤ T) (hM_pos : 0 < M) (hb_lt : b < M)
    (hR_lvl : 1600000 * C_ord * Real.log (2 * (T : ℝ)) ≤ (T : ℝ))
    (hStep : ∀ T' J : ℕ, 2 ≤ T' →
      (∑ h ∈ Icc 1 J, Goldbach.ShortShift.A (T' * h)) ≤ C_ord * Real.log (2 * (T' : ℝ)) * (J : ℝ))
    (hdvd_diff : ∀ j₁ j₂ : ℕ, 1 ≤ j₁ → j₁ < j₂ → M ∣ 2 ^ (T * j₂) - 2 ^ (T * j₁))
    (hshift : ∀ n j : ℕ, n ≡ a [MOD M] → 1 ≤ j → 2 ^ (T * j) ≤ n → n - 2 ^ (T * j) ≡ b [MOD M])
    (hN_sieve : ∀ L ≥ N_sieve, ∀ Δ u₀ : ℕ, 0 < Δ →
      (((Ico u₀ (u₀ + L)).filter (fun u =>
          Nat.Prime (M * u + b) ∧ Nat.Prime (M * (u + Δ) + b))).card : ℝ) * (Real.log L) ^ 2 ≤
        4114 * (L : ℝ) * ((M : ℝ) / (M.totient : ℝ)) * singular (M * Δ))
    (hX_big : 10000 ≤ X)
    (hX_sieve_ge : 205 * M * (N_sieve + 10) ≤ X)
    (hX_sq : (3 * (X : ℝ)) ≤ (((X / (205 * M) : ℕ) : ℝ)) ^ 2)
    (hHX : H ≤ X) (hH_gt : X / 100 < H) :
    ((∑ n ∈ (Ico X (X + H / 2)).filter (fun n => n ≡ a [MOD M]),
        let r := ((Icc 1 (Nat.log 2 n / T)).filter (fun j => Nat.Prime (n - 2 ^ (T * j)))).card
        r * (r - 1) : ℕ) : ℝ) ≤
      (H : ℝ) / (10 * (T : ℝ) * (M.totient : ℝ)) := by
  classical
  have hT_pos : 0 < T := by omega
  have hT_posR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  have hφ_pos : (0 : ℝ) < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM_pos
  let Ia := (Ico X (X + H / 2)).filter (fun n => n ≡ a [MOD M])
  let rT (n : ℕ) : ℕ :=
    ((Icc 1 (Nat.log 2 n / T)).filter (fun j => Nat.Prime (n - 2 ^ (T * j)))).card
  let J₂ := Nat.log 2 (2 * X) / T
  let Lu := H / (2 * M) + 2
  have hLu_ge_sieve : N_sieve ≤ Lu := by
    have : X / (205 * M) ≤ H / (2 * M) := by
      have h1 : X ≤ 100 * H := by omega
      have h2 : 2 * M * (X / (205 * M)) ≤ H := by
        have h3 : 205 * M * (X / (205 * M)) ≤ X := Nat.mul_div_le _ _
        nlinarith
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith)
    have h4 : N_sieve + 10 ≤ X / (205 * M) :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith)
    omega
  have hLu_le : (Lu : ℝ) ≤ (H : ℝ) / (M : ℝ) := by
    have hH_big : 10 * M ≤ H := by
      have : 205 * M * 10 ≤ X := by nlinarith
      omega
    have hdiv_le : ((H / (2 * M) : ℕ) : ℝ) ≤ (H : ℝ) / (2 * (M : ℝ)) := by
      have := Nat.cast_div_le (m := H) (n := 2 * M) (α := ℝ)
      simpa [Nat.cast_mul, Nat.cast_ofNat] using this
    have hH_bigR : (10 : ℝ) * (M : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_big
    have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have h2le : (2 : ℝ) ≤ (H : ℝ) / (2 * (M : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hLu_cast : (Lu : ℝ) = ((H / (2 * M) : ℕ) : ℝ) + 2 := by
      unfold Lu; push_cast; rfl
    linarith [show (H : ℝ) / (2 * (M : ℝ)) + (H : ℝ) / (2 * (M : ℝ)) = (H : ℝ) / (M : ℝ) by ring]
  have hlog_Lu_ge : Real.log (3 * (X : ℝ)) ≤ 2 * Real.log (Lu : ℝ) := by
    have h1 : X / (205 * M) ≤ Lu := by
      have h1' : X ≤ 100 * H := by omega
      have h2 : 2 * M * (X / (205 * M)) ≤ H := by
        have h3 : 205 * M * (X / (205 * M)) ≤ X := Nat.mul_div_le _ _
        nlinarith
      have h3 : X / (205 * M) ≤ H / (2 * M) :=
        (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith)
      omega
    have h1R : ((X / (205 * M) : ℕ) : ℝ) ≤ (Lu : ℝ) := by exact_mod_cast h1
    have h3X_le : 3 * (X : ℝ) ≤ (Lu : ℝ) ^ 2 :=
      hX_sq.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h1R 2)
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 3 * (X : ℝ)) h3X_le
    rwa [Real.log_pow, Nat.cast_ofNat] at hlog
  have hlog_Lu_pos : 0 < Real.log (Lu : ℝ) := by
    have hlog3X_pos : 0 < Real.log (3 * (X : ℝ)) := by
      apply Real.log_pos
      have : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 100 ≤ X by omega)
      linarith
    linarith
  have hpair_bound (j₁ j₂ : ℕ) (hj1 : 1 ≤ j₁) (hj12 : j₁ < j₂) :
      ((Ia.filter (fun n => Nat.Prime (n - 2 ^ (T * j₁)) ∧ Nat.Prime (n - 2 ^ (T * j₂)))).card : ℝ) *
          (Real.log (Lu : ℝ)) ^ 2 ≤
        4114 * (Lu : ℝ) * ((M : ℝ) / (M.totient : ℝ)) * Goldbach.ShortShift.A (T * (j₂ - j₁)) := by
    let Δ := (2 ^ (T * j₂) - 2 ^ (T * j₁)) / M
    have hdvdM : M ∣ 2 ^ (T * j₂) - 2 ^ (T * j₁) := hdvd_diff j₁ j₂ hj1 hj12
    have hMD : M * Δ = 2 ^ (T * j₂) - 2 ^ (T * j₁) := Nat.mul_div_cancel' hdvdM
    have hΔ_pos : 0 < Δ := by
      have hlt : 2 ^ (T * j₁) < 2 ^ (T * j₂) :=
        Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left hj12 hT_pos)
      have hpos : 0 < 2 ^ (T * j₂) - 2 ^ (T * j₁) := Nat.sub_pos_of_lt hlt
      rw [← hMD] at hpos
      rcases Nat.eq_zero_or_pos Δ with h0 | h0
      · rw [h0, mul_zero] at hpos
        exact absurd hpos (Nat.lt_irrefl 0)
      · exact h0
    let s := max X (2 ^ (T * j₂))
    let u₀ := (s - 2 ^ (T * j₂)) / M
    have hinj : (Ia.filter (fun n => Nat.Prime (n - 2 ^ (T * j₁)) ∧ Nat.Prime (n - 2 ^ (T * j₂)))).card ≤
        ((Ico u₀ (u₀ + Lu)).filter (fun u => Nat.Prime (M * u + b) ∧ Nat.Prime (M * (u + Δ) + b))).card := by
      apply card_le_card_of_injOn (fun n => (n - 2 ^ (T * j₂)) / M)
      · intro n hn
        obtain ⟨hnIa, hp1, hp2⟩ := mem_filter.mp hn
        obtain ⟨hnI, hna⟩ := mem_filter.mp hnIa
        obtain ⟨hnX, hnXH⟩ := mem_Ico.mp hnI
        have hpow_le : 2 ^ (T * j₂) ≤ n := by
          by_contra hgt
          push Not at hgt
          have h0 : n - 2 ^ (T * j₂) = 0 := Nat.sub_eq_zero_of_le hgt.le
          rw [h0] at hp2
          exact Nat.not_prime_zero hp2
        have hmod_b : n - 2 ^ (T * j₂) ≡ b [MOD M] := hshift n j₂ hna (by omega) hpow_le
        rw [Nat.ModEq, Nat.mod_eq_of_lt hb_lt] at hmod_b
        have hdecomp : M * ((n - 2 ^ (T * j₂)) / M) + b = n - 2 ^ (T * j₂) := by
          rw [← hmod_b]
          exact Nat.div_add_mod (n - 2 ^ (T * j₂)) M
        have hdecomp1 : M * (((n - 2 ^ (T * j₂)) / M) + Δ) + b = n - 2 ^ (T * j₁) := by
          have hpow12 : 2 ^ (T * j₁) ≤ 2 ^ (T * j₂) :=
            Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left T hj12.le)
          calc M * (((n - 2 ^ (T * j₂)) / M) + Δ) + b
              = (M * ((n - 2 ^ (T * j₂)) / M) + b) + M * Δ := by ring
            _ = (n - 2 ^ (T * j₂)) + (2 ^ (T * j₂) - 2 ^ (T * j₁)) := by rw [hdecomp, hMD]
            _ = n - 2 ^ (T * j₁) := by omega
        refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, by rw [hdecomp]; exact hp2, by rw [hdecomp1]; exact hp1⟩
        · exact Nat.div_le_div_right (by have : s ≤ n := max_le hnX hpow_le; omega)
        · have hs_ge : X ≤ s := le_max_left _ _
          have hsub_lt : n - 2 ^ (T * j₂) < (s - 2 ^ (T * j₂)) + H / 2 := by omega
          have hq_le : (n - 2 ^ (T * j₂)) / M ≤ (s - 2 ^ (T * j₂)) / M + (H / 2) / M + 1 := by
            have h1 := Nat.div_add_mod (s - 2 ^ (T * j₂)) M
            have h2 := Nat.div_add_mod (H / 2) M
            have h3 := Nat.mod_lt (s - 2 ^ (T * j₂)) hM_pos
            have h4 := Nat.mod_lt (H / 2) hM_pos
            have h5 : n - 2 ^ (T * j₂) < M * ((s - 2 ^ (T * j₂)) / M + (H / 2) / M + 2) := by
              nlinarith
            have h6 := (Nat.div_lt_iff_lt_mul hM_pos).mpr (by simpa [mul_comm] using h5)
            omega
          have hdiv2M : (H / 2) / M = H / (2 * M) := by rw [Nat.div_div_eq_div_mul]
          dsimp only [u₀, Lu]
          omega
      · intro n₁ hn₁ n₂ hn₂ heq
        obtain ⟨hnIa1, _, hp2_1⟩ := mem_filter.mp hn₁
        obtain ⟨hnIa2, _, hp2_2⟩ := mem_filter.mp hn₂
        have hpow1 : 2 ^ (T * j₂) ≤ n₁ := by
          by_contra hgt; push Not at hgt
          rw [Nat.sub_eq_zero_of_le hgt.le] at hp2_1; exact Nat.not_prime_zero hp2_1
        have hpow2 : 2 ^ (T * j₂) ≤ n₂ := by
          by_contra hgt; push Not at hgt
          rw [Nat.sub_eq_zero_of_le hgt.le] at hp2_2; exact Nat.not_prime_zero hp2_2
        have hm1 : n₁ - 2 ^ (T * j₂) ≡ b [MOD M] := hshift n₁ j₂ (mem_filter.mp hnIa1).2 (by omega) hpow1
        have hm2 : n₂ - 2 ^ (T * j₂) ≡ b [MOD M] := hshift n₂ j₂ (mem_filter.mp hnIa2).2 (by omega) hpow2
        rw [Nat.ModEq, Nat.mod_eq_of_lt hb_lt] at hm1 hm2
        have hd1 : M * ((n₁ - 2 ^ (T * j₂)) / M) + b = n₁ - 2 ^ (T * j₂) := by
          rw [← hm1]; exact Nat.div_add_mod _ M
        have hd2 : M * ((n₂ - 2 ^ (T * j₂)) / M) + b = n₂ - 2 ^ (T * j₂) := by
          rw [← hm2]; exact Nat.div_add_mod _ M
        change (n₁ - 2 ^ (T * j₂)) / M = (n₂ - 2 ^ (T * j₂)) / M at heq
        have hmul : n₁ - 2 ^ (T * j₂) = n₂ - 2 ^ (T * j₂) := by
          have h := congrArg (fun z => M * z + b) heq
          simpa [hd1, hd2] using h
        omega
    have hgap : singular (M * Δ) = Goldbach.ShortShift.A (T * (j₂ - j₁)) := by
      rw [hMD, Goldbach.ShortShift.gap (T * j₁) (T * j₂) (by nlinarith)
        (Nat.mul_lt_mul_of_pos_left hj12 hT_pos), ← Nat.mul_sub_left_distrib]
    have hsieve := hN_sieve Lu hLu_ge_sieve Δ u₀ hΔ_pos
    rw [hgap] at hsieve
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hinj) (sq_nonneg _)).trans hsieve
  let pairsSet := Goldbach.ShortComb.increasing (Icc 1 J₂)
  have hcomb : (∑ n ∈ Ia, rT n * (rT n - 1)) ≤
      2 * ∑ u ∈ pairsSet,
        (Ia.filter (fun n => Nat.Prime (n - 2 ^ (T * u.1)) ∧ Nat.Prime (n - 2 ^ (T * u.2)))).card := by
    have hpoint (n : ℕ) (hn : n ∈ Ia) :
        rT n * (rT n - 1) ≤
          2 * ∑ u ∈ pairsSet, if Nat.Prime (n - 2 ^ (T * u.1)) ∧ Nat.Prime (n - 2 ^ (T * u.2)) then 1 else 0 := by
      let Sn := (Icc 1 (Nat.log 2 n / T)).filter (fun j => Nat.Prime (n - 2 ^ (T * j)))
      have hcard : rT n = Sn.card := rfl
      have hn_lt : n < 2 * X := by
        have := (mem_Ico.mp (mem_filter.mp hn).1).2
        omega
      have hSn_sub : Sn ⊆ Icc 1 J₂ := by
        intro j hj
        obtain ⟨hjm, _⟩ := mem_filter.mp hj
        exact mem_Icc.mpr ⟨(mem_Icc.mp hjm).1,
          (mem_Icc.mp hjm).2.trans (Nat.div_le_div_right (Nat.log_mono_right hn_lt.le))⟩
      have hprod_split : Sn.card * (Sn.card - 1) =
          ((Sn ×ˢ Sn).filter (fun u => u.1 ≠ u.2)).card := by
        have htot : (Sn ×ˢ Sn).card = Sn.card * Sn.card := card_product Sn Sn
        have hdiag : ((Sn ×ˢ Sn).filter (fun u => u.1 = u.2)).card = Sn.card := by
          apply Finset.card_bij (fun u _ => u.1)
          · intro u hu; exact (mem_product.mp (mem_filter.mp hu).1).1
          · intro u₁ hu₁ u₂ hu₂ heq
            exact Prod.ext heq ((mem_filter.mp hu₁).2.symm.trans (heq.trans (mem_filter.mp hu₂).2))
          · intro j hj
            exact ⟨(j, j), mem_filter.mpr ⟨mem_product.mpr ⟨hj, hj⟩, rfl⟩, rfl⟩
        have hadd := card_filter_add_card_filter_not (fun u : ℕ × ℕ => u.1 = u.2) (s := Sn ×ˢ Sn)
        rw [htot, hdiag] at hadd
        have hmul : Sn.card * (Sn.card - 1) + Sn.card = Sn.card * Sn.card := by
          rcases h : Sn.card with _ | k
          · simp
          · simp [Nat.mul_succ, Nat.add_comm]
        have hadd' : ((Sn ×ˢ Sn).filter (fun u => u.1 ≠ u.2)).card + Sn.card =
            Sn.card * (Sn.card - 1) + Sn.card := by
          calc ((Sn ×ˢ Sn).filter (fun u => u.1 ≠ u.2)).card + Sn.card
              = Sn.card + ((Sn ×ˢ Sn).filter (fun u => u.1 ≠ u.2)).card := Nat.add_comm _ _
            _ = Sn.card * Sn.card := hadd
            _ = Sn.card * (Sn.card - 1) + Sn.card := hmul.symm
        exact (Nat.add_right_cancel hadd').symm
      have hneq_eq : ((Sn ×ˢ Sn).filter (fun u => u.1 ≠ u.2)).card =
          2 * ((Sn ×ˢ Sn).filter (fun u => u.1 < u.2)).card := by
        have hdisj : Disjoint ((Sn ×ˢ Sn).filter (fun u => u.1 < u.2))
            ((Sn ×ˢ Sn).filter (fun u => u.2 < u.1)) := by
          rw [Finset.disjoint_left]
          intro u h1 h2
          have := (mem_filter.mp h1).2
          have := (mem_filter.mp h2).2
          omega
        have hunion : (Sn ×ˢ Sn).filter (fun u => u.1 ≠ u.2) =
            (Sn ×ˢ Sn).filter (fun u => u.1 < u.2) ∪ (Sn ×ˢ Sn).filter (fun u => u.2 < u.1) := by
          ext u
          simp only [mem_filter, mem_union]
          constructor
          · rintro ⟨hm, hne⟩; exact (lt_or_gt_of_ne hne).elim (fun h => Or.inl ⟨hm, h⟩) (fun h => Or.inr ⟨hm, h⟩)
          · rintro (⟨hm, h⟩ | ⟨hm, h⟩) <;> exact ⟨hm, by omega⟩
        have hsym : ((Sn ×ˢ Sn).filter (fun u => u.2 < u.1)).card =
            ((Sn ×ˢ Sn).filter (fun u => u.1 < u.2)).card := by
          apply Finset.card_bij (fun u _ => (u.2, u.1))
          · intro u hu
            obtain ⟨hp, hlt⟩ := mem_filter.mp hu
            obtain ⟨h1, h2⟩ := mem_product.mp hp
            exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hlt⟩
          · intro u₁ _ u₂ _ heq
            exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
          · intro u hu
            obtain ⟨hp, hlt⟩ := mem_filter.mp hu
            obtain ⟨h1, h2⟩ := mem_product.mp hp
            exact ⟨(u.2, u.1), mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩
        rw [hunion, card_union_of_disjoint hdisj, hsym, two_mul]
      rw [hcard, hprod_split, hneq_eq]
      apply Nat.mul_le_mul_left 2
      rw [← Finset.card_filter]
      apply card_le_card
      intro u hu
      obtain ⟨hp, hlt⟩ := mem_filter.mp hu
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hSn_sub h1, hSn_sub h2⟩, hlt⟩,
        (mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
    calc ∑ n ∈ Ia, rT n * (rT n - 1)
        ≤ ∑ n ∈ Ia, 2 * ∑ u ∈ pairsSet,
            if Nat.Prime (n - 2 ^ (T * u.1)) ∧ Nat.Prime (n - 2 ^ (T * u.2)) then 1 else 0 :=
          sum_le_sum hpoint
      _ = 2 * ∑ n ∈ Ia, ∑ u ∈ pairsSet,
            if Nat.Prime (n - 2 ^ (T * u.1)) ∧ Nat.Prime (n - 2 ^ (T * u.2)) then 1 else 0 := by
          rw [← mul_sum]
      _ = 2 * ∑ u ∈ pairsSet, ∑ n ∈ Ia,
            if Nat.Prime (n - 2 ^ (T * u.1)) ∧ Nat.Prime (n - 2 ^ (T * u.2)) then 1 else 0 := by
          rw [sum_comm]
      _ = _ := by
          congr 1; apply sum_congr rfl; intro u _; rw [Finset.card_filter]
  have hA_nn : ∀ h : ℕ, 0 ≤ Goldbach.ShortShift.A (T * h) := fun h => by
    unfold Goldbach.ShortShift.A
    apply prod_nonneg
    intro p hp
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2
    positivity
  have hsum_A : (∑ u ∈ pairsSet, Goldbach.ShortShift.A (T * (u.2 - u.1))) ≤
      C_ord * Real.log (2 * (T : ℝ)) * (J₂ : ℝ) ^ 2 := by
    have hgm := Goldbach.ShortComb.gap_mass J₂ (fun h => Goldbach.ShortShift.A (T * h)) hA_nn
    have hst := hStep T J₂ (by omega)
    calc ∑ u ∈ pairsSet, Goldbach.ShortShift.A (T * (u.2 - u.1))
        ≤ (J₂ : ℝ) * ∑ h ∈ Icc 1 J₂, Goldbach.ShortShift.A (T * h) := hgm
      _ ≤ (J₂ : ℝ) * (C_ord * Real.log (2 * (T : ℝ)) * (J₂ : ℝ)) :=
          mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg J₂)
      _ = C_ord * Real.log (2 * (T : ℝ)) * (J₂ : ℝ) ^ 2 := by ring
  have hsum_pairs_mul :
      ((∑ u ∈ pairsSet,
          (Ia.filter (fun n => Nat.Prime (n - 2 ^ (T * u.1)) ∧ Nat.Prime (n - 2 ^ (T * u.2)))).card : ℕ) : ℝ) *
        (Real.log (Lu : ℝ)) ^ 2 ≤
      4114 * (Lu : ℝ) * ((M : ℝ) / (M.totient : ℝ)) * (C_ord * Real.log (2 * (T : ℝ)) * (J₂ : ℝ) ^ 2) := by
    push_cast
    rw [sum_mul]
    calc ∑ u ∈ pairsSet,
          ((Ia.filter (fun n => Nat.Prime (n - 2 ^ (T * u.1)) ∧ Nat.Prime (n - 2 ^ (T * u.2)))).card : ℝ) *
            (Real.log (Lu : ℝ)) ^ 2
        ≤ ∑ u ∈ pairsSet,
            4114 * (Lu : ℝ) * ((M : ℝ) / (M.totient : ℝ)) * Goldbach.ShortShift.A (T * (u.2 - u.1)) := by
          apply sum_le_sum
          intro u hu
          obtain ⟨hup, hlt⟩ := mem_filter.mp hu
          exact hpair_bound u.1 u.2 (mem_Icc.mp (mem_product.mp hup).1).1 hlt
      _ = 4114 * (Lu : ℝ) * ((M : ℝ) / (M.totient : ℝ)) *
            ∑ u ∈ pairsSet, Goldbach.ShortShift.A (T * (u.2 - u.1)) := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_A (by positivity)
  have hJ2_le : (J₂ : ℝ) ≤ 2 * Real.log (3 * (X : ℝ)) / (T : ℝ) := by
    have h1 : T * J₂ ≤ Nat.log 2 (2 * X) := Nat.mul_div_le _ _
    have h2 : (2 : ℝ) ^ (T * J₂) ≤ (3 * X : ℕ) := by
      have h2a : 2 ^ (T * J₂) ≤ 2 * X :=
        (Nat.pow_le_pow_right (by decide) h1).trans (Nat.pow_log_le_self 2 (by omega))
      exact_mod_cast (h2a.trans (by omega : 2 * X ≤ 3 * X))
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at h3
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [le_div_iff₀ hT_posR]
    have hTJ_nn : (0 : ℝ) ≤ (T : ℝ) * (J₂ : ℝ) := mul_nonneg hT_posR.le (Nat.cast_nonneg _)
    nlinarith [h3, hl2, hTJ_nn]
  have hJ2_div_log : (J₂ : ℝ) ^ 2 / (Real.log (Lu : ℝ)) ^ 2 ≤ 16 / (T : ℝ) ^ 2 := by
    have h1 : (J₂ : ℝ) ≤ 4 * Real.log (Lu : ℝ) / (T : ℝ) := by
      calc (J₂ : ℝ) ≤ 2 * Real.log (3 * (X : ℝ)) / (T : ℝ) := hJ2_le
        _ ≤ 2 * (2 * Real.log (Lu : ℝ)) / (T : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hT_posR.le
        _ = 4 * Real.log (Lu : ℝ) / (T : ℝ) := by ring
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg J₂) h1 2
    rw [div_le_iff₀ (sq_pos_of_pos hlog_Lu_pos)]
    calc (J₂ : ℝ) ^ 2 ≤ (4 * Real.log (Lu : ℝ) / (T : ℝ)) ^ 2 := hsq
      _ = 16 / (T : ℝ) ^ 2 * (Real.log (Lu : ℝ)) ^ 2 := by ring
  have hLu_euler : (Lu : ℝ) * ((M : ℝ) / (M.totient : ℝ)) ≤ (H : ℝ) / (M.totient : ℝ) := by
    have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    calc (Lu : ℝ) * ((M : ℝ) / (M.totient : ℝ))
        ≤ ((H : ℝ) / (M : ℝ)) * ((M : ℝ) / (M.totient : ℝ)) :=
          mul_le_mul_of_nonneg_right hLu_le (by positivity)
      _ = (H : ℝ) / (M.totient : ℝ) := by field_simp [hMposR.ne', hφ_pos.ne']
  have hcombR : ((∑ n ∈ Ia, rT n * (rT n - 1) : ℕ) : ℝ) ≤
      2 * ((∑ u ∈ pairsSet,
          (Ia.filter (fun n => Nat.Prime (n - 2 ^ (T * u.1)) ∧ Nat.Prime (n - 2 ^ (T * u.2)))).card : ℕ) : ℝ) := by
    exact_mod_cast hcomb
  have hdiv_pairs :
      ((∑ u ∈ pairsSet,
          (Ia.filter (fun n => Nat.Prime (n - 2 ^ (T * u.1)) ∧ Nat.Prime (n - 2 ^ (T * u.2)))).card : ℕ) : ℝ) ≤
      4114 * ((H : ℝ) / (M.totient : ℝ)) * (C_ord * Real.log (2 * (T : ℝ))) * (16 / (T : ℝ) ^ 2) := by
    have h1 := (le_div_iff₀ (sq_pos_of_pos hlog_Lu_pos)).mpr hsum_pairs_mul
    have hlogT_nn : 0 ≤ Real.log (2 * (T : ℝ)) :=
      Real.log_nonneg (by linarith [show (24 : ℝ) ≤ T by exact_mod_cast hT_ge])
    calc _ ≤ 4114 * (Lu : ℝ) * ((M : ℝ) / (M.totient : ℝ)) * (C_ord * Real.log (2 * (T : ℝ)) * (J₂ : ℝ) ^ 2) /
            (Real.log (Lu : ℝ)) ^ 2 := h1
      _ = 4114 * ((Lu : ℝ) * ((M : ℝ) / (M.totient : ℝ))) * (C_ord * Real.log (2 * (T : ℝ))) *
            ((J₂ : ℝ) ^ 2 / (Real.log (Lu : ℝ)) ^ 2) := by ring
      _ ≤ 4114 * ((H : ℝ) / (M.totient : ℝ)) * (C_ord * Real.log (2 * (T : ℝ))) * (16 / (T : ℝ) ^ 2) := by
          have hstep1 : 4114 * ((Lu : ℝ) * ((M : ℝ) / (M.totient : ℝ))) * (C_ord * Real.log (2 * (T : ℝ))) ≤
              4114 * ((H : ℝ) / (M.totient : ℝ)) * (C_ord * Real.log (2 * (T : ℝ))) := by
            have h4 := mul_le_mul_of_nonneg_left hLu_euler (by norm_num : (0 : ℝ) ≤ 4114)
            exact mul_le_mul_of_nonneg_right h4 (by positivity)
          exact mul_le_mul hstep1 hJ2_div_log (by positivity) (by positivity)
  have hcoeff : 2 * 4114 * 16 * C_ord * Real.log (2 * (T : ℝ)) ≤ (T : ℝ) / 10 := by
    have : 1600000 * C_ord * Real.log (2 * (T : ℝ)) ≤ (T : ℝ) := hR_lvl
    have hlogT_nn : 0 ≤ Real.log (2 * (T : ℝ)) :=
      Real.log_nonneg (by linarith [show (24 : ℝ) ≤ T by exact_mod_cast hT_ge])
    nlinarith
  calc ((∑ n ∈ Ia, rT n * (rT n - 1) : ℕ) : ℝ)
      ≤ 2 * (4114 * ((H : ℝ) / (M.totient : ℝ)) * (C_ord * Real.log (2 * (T : ℝ))) * (16 / (T : ℝ) ^ 2)) :=
        hcombR.trans (mul_le_mul_of_nonneg_left hdiv_pairs (by norm_num))
    _ = (2 * 4114 * 16 * C_ord * Real.log (2 * (T : ℝ))) * ((H : ℝ) / ((T : ℝ) ^ 2 * (M.totient : ℝ))) := by
        ring
    _ ≤ ((T : ℝ) / 10) * ((H : ℝ) / ((T : ℝ) ^ 2 * (M.totient : ℝ))) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = (H : ℝ) / (10 * (T : ℝ) * (M.totient : ℝ)) := by
        field_simp [hT_posR.ne', hφ_pos.ne']

set_option maxHeartbeats 4000000 in
lemma main_result :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧
      ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), x2 ≤ x3 → x3 ≤ x4 ^ (2 : ℕ) → x4 ≤ x3 → ¬x4 ≤ x3 / (100 : ℕ) →
        x1 * ↑x4 ≤ ↑{x9 ∈ Finset.Ico x3 (x3 + x4 / (2 : ℕ)) |
          Odd x9 ∧ {x10 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x9) |
            Nat.Prime (x9 - (2 : ℕ) ^ x10)}.card = (1 : ℕ)}.card := by
  classical
  obtain ⟨C_ord, hC_ord, hStep⟩ := romanov_step_sum
  obtain ⟨R, hR_lvl⟩ := choose_tower_level C_ord hC_ord
  set T := coverPeriod R
  set M := coverMod R
  have hT_ge : 24 ≤ T := by
    change 24 ≤ coverPeriod R
    unfold coverPeriod
    have : 1 ≤ 2 ^ R := Nat.one_le_two_pow
    omega
  have hT_pos : 0 < T := by omega
  have hM_pos : 0 < M := coverMod_pos R
  have hM_even : 2 ∣ M := two_dvd_coverMod R
  have hM_sq : Squarefree M := coverMod_squarefree R
  have hφ_pos : (0 : ℝ) < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM_pos
  have hT_posR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  obtain ⟨a, b, _ha_lt, hb_lt, hb_cop, ha_odd, hcov, hshift⟩ := exists_cover_residues R
  obtain ⟨X_ap, hX_ap⟩ := primes_in_ap_Ico_lower M b hM_pos hb_lt hb_cop
  obtain ⟨N_sieve, hN_sieve⟩ := ap_pairs_bound M b hM_pos hM_even hM_sq
  obtain ⟨X₀, hX₀⟩ := exists_threshold_X R T M X_ap N_sieve hT_pos hM_pos
  refine ⟨1 / (20 * (T : ℝ) * (M.totient : ℝ)), by positivity, X₀, ?_⟩
  intro X H hX _hXH2 hHX hHnot
  obtain ⟨hX_ap_ge, hX_sieve_ge, hX_sq, hJ1_ge, hBad_le⟩ := hX₀ X hX
  have hH_gt : X / 100 < H := Nat.lt_of_not_ge hHnot
  have hH_ge_real : (X : ℝ) / 100 ≤ (H : ℝ) := by
    have hdm := Nat.div_add_mod X 100
    have hmlt := Nat.mod_lt X (by decide : 0 < 100)
    have h1 : X / 100 + 1 ≤ H := hH_gt
    have hcast : (100 : ℝ) * ((X / 100 : ℕ) : ℝ) + ((Nat.mod X 100 : ℕ) : ℝ) = (X : ℝ) := by
      exact_mod_cast hdm
    have hmltR : ((Nat.mod X 100 : ℕ) : ℝ) < 100 := by exact_mod_cast hmlt
    have h1R : ((X / 100 : ℕ) : ℝ) + 1 ≤ (H : ℝ) := by exact_mod_cast h1
    linarith
  let I := Ico X (X + H / 2)
  let Ia := I.filter (fun n => n ≡ a [MOD M])
  let rFull (n : ℕ) : ℕ := ((Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n - 2 ^ e))).card
  let rT (n : ℕ) : ℕ :=
    ((Icc 1 (Nat.log 2 n / T)).filter (fun j => Nat.Prime (n - 2 ^ (T * j)))).card
  let Ebad := Ia.filter (fun n => ∃ e ∈ Icc 1 (Nat.log 2 n), ¬ T ∣ e ∧ Nat.Prime (n - 2 ^ e))
  have hEbad_card : (Ebad.card : ℝ) ≤ ((oddPrimes R).card : ℝ) * ((Nat.log 2 (2 * X) : ℝ) + 1) := by
    let P_set := (oddPrimes R) ×ˢ (Icc 1 (Nat.log 2 (2 * X)))
    have hsub : Ebad ⊆ P_set.image (fun x => x.1 + 2 ^ x.2) := by
      intro n hn
      obtain ⟨hnIa, e, he_mem, hndvd, hprime⟩ := mem_filter.mp hn
      obtain ⟨hnI, hna⟩ := mem_filter.mp hnIa
      have he1 : 1 ≤ e := (mem_Icc.mp he_mem).1
      have he_le : e ≤ Nat.log 2 n := (mem_Icc.mp he_mem).2
      have hn_lt : n < 2 * X := by
        have := (mem_Ico.mp hnI).2
        omega
      have he_le2X : e ≤ Nat.log 2 (2 * X) := he_le.trans (Nat.log_mono_right hn_lt.le)
      have hpow_lt : 2 ^ e < n := by
        have hle : 2 ^ e ≤ n := (Nat.pow_le_pow_right (by decide) he_le).trans
          (Nat.pow_log_le_self 2 (by have := (mem_Ico.mp hnI).1; omega))
        have hpos : 2 ≤ n - 2 ^ e := hprime.two_le
        omega
      obtain ⟨p, hp_mem, hp_dvd⟩ := hcov n e hna he1 hpow_lt hndvd
      have hp_prime := (oddPrimes_prime hp_mem).1
      have hpeq : n - 2 ^ e = p := (hprime.eq_one_or_self_of_dvd p hp_dvd).resolve_left hp_prime.ne_one |>.symm
      refine mem_image.mpr ⟨(p, e), mem_product.mpr ⟨hp_mem, mem_Icc.mpr ⟨he1, he_le2X⟩⟩, ?_⟩
      show p + 2 ^ e = n
      rw [← hpeq, Nat.sub_add_cancel hpow_lt.le]
    have hle_card : Ebad.card ≤ P_set.card := (card_le_card hsub).trans card_image_le
    have hPcard : P_set.card = (oddPrimes R).card * (Nat.log 2 (2 * X)) := by
      simp [P_set, Nat.card_Icc]
    have hcast : (Ebad.card : ℝ) ≤ ((oddPrimes R).card : ℝ) * (Nat.log 2 (2 * X) : ℝ) := by
      exact_mod_cast hPcard ▸ hle_card
    nlinarith [Nat.cast_nonneg (α := ℝ) (oddPrimes R).card]
  have hr_eq (n : ℕ) (hnIa : n ∈ Ia) (hnotbad : n ∉ Ebad) : rFull n = rT n := by
    unfold rFull rT
    apply Finset.card_bij (fun e _ => e / T)
    · intro e he
      obtain ⟨he_mem, hprime⟩ := mem_filter.mp he
      have hdvd : T ∣ e := by
        by_contra hndvd
        exact hnotbad (mem_filter.mpr ⟨hnIa, e, he_mem, hndvd, hprime⟩)
      have he1 : 1 ≤ e := (mem_Icc.mp he_mem).1
      have he2 : e ≤ Nat.log 2 n := (mem_Icc.mp he_mem).2
      have hmul : T * (e / T) = e := Nat.mul_div_cancel' hdvd
      have hkpos : 1 ≤ e / T := by
        rcases Nat.eq_zero_or_pos (e / T) with h | h
        · rw [h, mul_zero] at hmul
          omega
        · exact Nat.succ_le_of_lt h
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hkpos, Nat.div_le_div_right he2⟩, by rwa [hmul]⟩
    · intro e₁ he₁ e₂ he₂ heq
      obtain ⟨h1m, h1p⟩ := mem_filter.mp he₁
      obtain ⟨h2m, h2p⟩ := mem_filter.mp he₂
      have hd1 : T ∣ e₁ := by
        by_contra hnd; exact hnotbad (mem_filter.mpr ⟨hnIa, e₁, h1m, hnd, h1p⟩)
      have hd2 : T ∣ e₂ := by
        by_contra hnd; exact hnotbad (mem_filter.mpr ⟨hnIa, e₂, h2m, hnd, h2p⟩)
      calc e₁ = T * (e₁ / T) := (Nat.mul_div_cancel' hd1).symm
        _ = T * (e₂ / T) := by rw [heq]
        _ = e₂ := Nat.mul_div_cancel' hd2
    · intro j hj
      obtain ⟨hj_mem, hprime⟩ := mem_filter.mp hj
      have hj1 : 1 ≤ j := (mem_Icc.mp hj_mem).1
      have hj2 : j ≤ Nat.log 2 n / T := (mem_Icc.mp hj_mem).2
      refine ⟨T * j, mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, ?_⟩, hprime⟩,
        Nat.mul_div_cancel_left j hT_pos⟩
      calc T * j ≤ T * (Nat.log 2 n / T) := Nat.mul_le_mul_left T hj2
        _ ≤ Nat.log 2 n := Nat.mul_div_le _ _
  have htarget_ge : ((Ia.filter (fun n => rT n = 1)).card : ℝ) - (Ebad.card : ℝ) ≤
      (((I.filter (fun n => Odd n ∧ rFull n = 1)).card) : ℝ) := by
    have hsub : (Ia.filter (fun n => rT n = 1)) \ Ebad ⊆ I.filter (fun n => Odd n ∧ rFull n = 1) := by
      intro n hn
      obtain ⟨hn1, hnb⟩ := mem_sdiff.mp hn
      obtain ⟨hnIa, hrT1⟩ := mem_filter.mp hn1
      obtain ⟨hnI, hna⟩ := mem_filter.mp hnIa
      have hodd_n : Odd n := by
        have h2 : n ≡ a [MOD 2] := hna.of_dvd hM_even
        rw [Nat.ModEq, Nat.odd_iff.mp ha_odd] at h2
        exact Nat.odd_iff.mpr h2
      refine mem_filter.mpr ⟨hnI, hodd_n, ?_⟩
      rw [hr_eq n hnIa hnb, hrT1]
    have h1 : (Ia.filter (fun n => rT n = 1)).card ≤
        ((Ia.filter (fun n => rT n = 1)) \ Ebad).card + Ebad.card := by
      have := card_sdiff_add_card_inter (Ia.filter (fun n => rT n = 1)) Ebad
      have hle : ((Ia.filter (fun n => rT n = 1)) ∩ Ebad).card ≤ Ebad.card :=
        card_le_card inter_subset_right
      omega
    have h2 : ((Ia.filter (fun n => rT n = 1)) \ Ebad).card ≤
        (I.filter (fun n => Odd n ∧ rFull n = 1)).card := card_le_card hsub
    have hnat : (Ia.filter (fun n => rT n = 1)).card ≤
        (I.filter (fun n => Odd n ∧ rFull n = 1)).card + Ebad.card := by omega
    have hcast : ((Ia.filter (fun n => rT n = 1)).card : ℝ) ≤
        ((I.filter (fun n => Odd n ∧ rFull n = 1)).card : ℝ) + (Ebad.card : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hfirst_moment : (H : ℝ) / (5 * (T : ℝ) * (M.totient : ℝ)) ≤
      ((∑ n ∈ Ia, rT n : ℕ) : ℝ) :=
    first_moment_lower_for T M a b X_ap X H hT_pos hM_pos hshift hX_ap hX_ap_ge hJ1_ge hHX hH_gt
  have hsecond_moment : ((∑ n ∈ Ia, rT n * (rT n - 1) : ℕ) : ℝ) ≤
      (H : ℝ) / (10 * (T : ℝ) * (M.totient : ℝ)) :=
    second_moment_upper_for T M a b N_sieve X H C_ord hC_ord hT_ge hM_pos hb_lt
      hR_lvl hStep (fun j₁ j₂ h1 h12 => coverMod_dvd_pow_diff h1 h12)
      hshift hN_sieve (by omega) hX_sieve_ge hX_sq hHX hH_gt
  have hmom := unique_from_moments Ia rT
  have hmomR : ((∑ n ∈ Ia, rT n : ℕ) : ℝ) ≤
      ((Ia.filter (fun n => rT n = 1)).card : ℝ) + ((∑ n ∈ Ia, rT n * (rT n - 1) : ℕ) : ℝ) := by
    exact_mod_cast hmom
  have hEbad_H : (Ebad.card : ℝ) ≤ (H : ℝ) / (20 * (T : ℝ) * (M.totient : ℝ)) := by
    calc (Ebad.card : ℝ) ≤ ((oddPrimes R).card : ℝ) * ((Nat.log 2 (2 * X) : ℝ) + 1) := hEbad_card
      _ ≤ ((X : ℝ) / 100) / (20 * (T : ℝ) * (M.totient : ℝ)) := hBad_le
      _ ≤ (H : ℝ) / (20 * (T : ℝ) * (M.totient : ℝ)) :=
          div_le_div_of_nonneg_right hH_ge_real (by positivity)
  have hfinal : (1 / (20 * (T : ℝ) * (M.totient : ℝ))) * (H : ℝ) ≤
      ((I.filter (fun n => Odd n ∧ rFull n = 1)).card : ℝ) := by
    have h1 : (1 / (20 * (T : ℝ) * (M.totient : ℝ))) * (H : ℝ) =
        (H : ℝ) / (20 * (T : ℝ) * (M.totient : ℝ)) := by ring
    have h2 : (H : ℝ) / (5 * (T : ℝ) * (M.totient : ℝ)) -
        (H : ℝ) / (10 * (T : ℝ) * (M.totient : ℝ)) -
        (H : ℝ) / (20 * (T : ℝ) * (M.totient : ℝ)) =
        (H : ℝ) / (20 * (T : ℝ) * (M.totient : ℝ)) := by ring
    linarith [htarget_ge, hmomR, hfirst_moment, hsecond_moment, hEbad_H]
  simpa only [I, rFull] using hfinal

end

end Task0ca92a344cd3bff02389c0efAux

theorem Conjectures.Cuts.Task0ca92a344cd3bff02389c0ef : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 x4 : ℕ), x2 ≤ x3 → x3 ≤ x4 ^ (2 : ℕ) → x4 ≤ x3 → ¬x4 ≤ x3 / (100 : ℕ) → x1 * ↑x4 ≤ ↑{x9 ∈ Finset.Ico x3 (x3 + x4 / (2 : ℕ)) | Odd x9 ∧ {x10 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x9) | Nat.Prime (x9 - (2 : ℕ) ^ x10)}.card = (1 : ℕ)}.card) :=
  Task0ca92a344cd3bff02389c0efAux.main_result
