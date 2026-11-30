import Mathlib.Data.Nat.Totient
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open Finset
namespace LinnikTotientBound

private theorem prod_compare {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R]
    (S T : Finset ℕ) (f : ℕ → R) (c : R) (hc : 1 ≤ c)
    (hn : ∀ i ∈ S ∪ T, 0 ≤ f i)
    (hcard : S.card ≤ T.card)
    (hl : ∀ i ∈ S \ T, f i ≤ c)
    (hr : ∀ i ∈ T \ S, c ≤ f i) :
    ∏ i ∈ S, f i ≤ ∏ i ∈ T, f i := by
  have hd := Finset.card_sdiff_le_card_sdiff_iff.mpr hcard
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hk : (∏ i ∈ S \ T, f i) ≤ ∏ i ∈ T \ S, f i := calc
    _ ≤ ∏ _i ∈ S \ T, c := Finset.prod_le_prod₀ (fun i hi => hn i
      (mem_union_left _ (mem_sdiff.mp hi).1)) hl
    _ ≤ ∏ _i ∈ T \ S, c := by simpa only [Finset.prod_const] using pow_le_pow_right₀ hc hd
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hc0) hr
  rw [← S.prod_inter_mul_prod_sdiff T f, ← T.prod_inter_mul_prod_sdiff S f, inter_comm T S]
  exact mul_le_mul_of_nonneg_left hk (Finset.prod_nonneg fun i hi =>
    hn i (mem_union_left _ (mem_inter.mp hi).1))

private def smallPrimes (b : ℕ) : Finset ℕ := (range (b+1)).filter Nat.Prime

private theorem small_mem {b p : ℕ} : p ∈ smallPrimes b ↔ p ≤ b ∧ p.Prime := by
  simp [smallPrimes]

private theorem primeCard_bound {q b : ℕ} (hq : 0 < q)
    (hb : 1 ≤ b) (hbig : q < ∏ p ∈ smallPrimes b, p) :
    q.primeFactors.card < (smallPrimes b).card := by
  by_contra! he
  have hcomp : (∏ p ∈ smallPrimes b, p) ≤ ∏ p ∈ q.primeFactors, p :=
    prod_compare _ _ id b hb (fun _ _ => Nat.zero_le _) he
      (fun _ h => (small_mem.mp (mem_sdiff.mp h).1).1)
      (fun p h => by
        have hp := Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1
        by_contra! hlt
        exact (mem_sdiff.mp h).2 (small_mem.mpr ⟨hlt.le,hp⟩))
  exact (not_lt_of_ge (hcomp.trans (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)))) hbig

private theorem ratio_factor_bound {q b : ℕ} (hb : 2 ≤ b)
    (hcard : q.primeFactors.card ≤ (smallPrimes b).card) :
    (∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) ≤
      ∏ p ∈ smallPrimes b, (p : ℝ) / ((p : ℝ) - 1) := by
  let f : ℕ → ℝ := fun p => (p : ℝ) / ((p : ℝ) - 1)
  have hmono {a c : ℕ} (ha : 2 ≤ a) (hac : a ≤ c) : f c ≤ f a := by
    have hA : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have hAC : (a : ℝ) ≤ c := by exact_mod_cast hac
    have ha' : (0 : ℝ) < a - 1 := by linarith
    have hc' : (0 : ℝ) < c - 1 := by linarith
    dsimp [f]
    rw [div_le_div_iff₀ hc' ha']
    nlinarith
  have h2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb1 : 1 ≤ f b := by
    dsimp [f]
    rw [le_div_iff₀ (show (0:ℝ) < b-1 by linarith)]
    linarith
  refine prod_compare _ _ f (f b) hb1 ?_ hcard ?_ ?_
  · intro p hp
    have hp2 : 2 ≤ p := (show p.Prime from (mem_union.mp hp).elim
      Nat.prime_of_mem_primeFactors (fun h => (small_mem.mp h).2)).two_le
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    dsimp [f]
    exact div_nonneg (by linarith) (by linarith)
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
    apply hmono hb
    by_contra! hlt
    exact (mem_sdiff.mp hp).2 (small_mem.mpr ⟨hlt.le,hp'⟩)
  · intro p hp
    have hp' := small_mem.mp (mem_sdiff.mp hp).1
    exact hmono hp'.2.two_le hp'.1

private theorem ratio_eq {q : ℕ} (hq : 0 < q) :
    (q : ℝ) / (q.totient : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  rw [Finset.prod_div_distrib]
  have ht : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hp : 0 < ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    have h : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  rw [div_eq_div_iff ht.ne' hp.ne']
  have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.totient_mul_prod_primeFactors q)
  push_cast at h
  rw [mul_comm _ (q.totient : ℝ), h]
  congr 1
  exact Finset.prod_congr rfl fun p hp =>
    (Nat.cast_sub ((Nat.prime_of_mem_primeFactors hp).one_lt.le)).symm

private theorem bound_of_primorial {q u v : ℕ} {C : ℝ}
    (hq : 0 < q) (hu : 1 ≤ u) (hv : 2 ≤ v)
    (hprod : q < ∏ p ∈ smallPrimes u, p)
    (hcard : (smallPrimes u).card = (smallPrimes v).card + 1)
    (hcomp : (∏ p ∈ smallPrimes v, (p : ℝ) / ((p : ℝ) - 1)) ≤ C) :
    (q : ℝ) / q.totient ≤ C := by
  rw [ratio_eq hq]
  have h := primeCard_bound hq hu hprod
  exact (ratio_factor_bound hv (by omega)).trans hcomp

private theorem primes59 : smallPrimes 59 =
    {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59} := by decide
private theorem primes41 : smallPrimes 41 =
    {2,3,5,7,11,13,17,19,23,29,31,37,41} := by decide

theorem ratio_le_primorial_exact {q : ℕ} (hq : 0 < q) (hQ : q ≤ 2^74) :
    (q : ℝ) / q.totient ≤ 95993978542907/12842119987200 := by
  apply bound_of_primorial (u := 61) (v := 59) hq (by decide) (by decide)
  · exact hQ.trans_lt (by decide)
  · decide
  · rw [primes59]
    norm_num [Finset.prod_insert, Finset.prod_singleton]

theorem ratio_le_seven_half {q : ℕ} (hq : 0 < q) (hQ : q ≤ 2^74) :
    (q : ℝ) / q.totient ≤ 15/2 := by
  exact (ratio_le_primorial_exact hq hQ).trans (by norm_num)

theorem ratio_le_299_over_40 {q : ℕ} (hq : 0 < q) (hQ : q ≤ 2^74) :
    (q : ℝ) / q.totient ≤ 299/40 := by
  exact (ratio_le_primorial_exact hq hQ).trans (by norm_num)

theorem ratio_le_seven {q : ℕ} (hq : 0 < q) (hQ : q ≤ 2^50) :
    (q : ℝ) / q.totient ≤ 7 := by
  apply bound_of_primorial (u := 43) (v := 41) hq (by decide) (by decide)
  · exact hQ.trans_lt (by decide)
  · decide
  · rw [primes41]
    norm_num [Finset.prod_insert, Finset.prod_singleton]

end LinnikTotientBound
#print axioms LinnikTotientBound.ratio_le_seven_half
#print axioms LinnikTotientBound.ratio_le_seven

#print axioms LinnikTotientBound.ratio_le_299_over_40
