import Goldbach.LinnikConstantsAuxDivisors
import Mathlib.FieldTheory.Finite.Basic

/-! Integer recurrences for the prime products. -/

namespace Goldbach.Linnik

open Finset

def productGrid : ℕ := 1000000000

def roundUp (a b : ℕ) : ℕ := (a + b - 1) / b

lemma le_roundUp_mul (a b : ℕ) (hb : 0 < b) : a ≤ roundUp a b * b := by
  have h := Nat.div_add_mod (a + b - 1) b
  have hm := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm b] at h
  unfold roundUp
  omega

/-- Try odd divisors up to the square root, with structural recursion on the fuel. -/
private def trialFactor (n k : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel + 1 =>
    if n < k * k then n else if n % k = 0 then k else trialFactor n (k + 2) fuel

private lemma trialFactor_eq (n k fuel : ℕ) (h : n < (k + 2 * fuel) ^ 2) :
    trialFactor n k fuel = Nat.minFacAux n k := by
  induction fuel generalizing k with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, pow_two] at h
    rw [trialFactor, Nat.minFacAux, if_pos h]
  | succ fuel ih =>
    rw [trialFactor, Nat.minFacAux]
    simp only [Nat.dvd_iff_mod_eq_zero]
    split_ifs
    · rfl
    · rfl
    · apply ih
      convert h using 2 <;> omega

private def leastFactor (n : ℕ) : ℕ :=
  if n ≤ 131072 then
    if n % 2 = 0 then 2 else trialFactor n 3 181
  else Nat.minFac n

private lemma leastFactor_eq (n : ℕ) : leastFactor n = Nat.minFac n := by
  by_cases h : n ≤ 131072
  · rw [leastFactor, if_pos h, Nat.minFac]
    simp only [Nat.dvd_iff_mod_eq_zero]
    split_ifs
    · rfl
    · apply trialFactor_eq
      norm_num
      omega
  · exact if_neg h

def primeTest (n : ℕ) : Bool := decide (2 ≤ n ∧ leastFactor n = n)

lemma primeTest_eq (n : ℕ) : primeTest n = true ↔ n.Prime := by
  simp [primeTest, leastFactor_eq, Nat.prime_def_minFac]

private def factorList (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | fuel + 1 =>
    if n < 2 then [] else
      let q := leastFactor n
      q :: factorList (n / q) fuel

private lemma factorList_eq (n fuel : ℕ) (h : n ≤ 2 ^ fuel) :
    factorList n fuel = n.primeFactorsList := by
  induction fuel generalizing n with
  | zero =>
    have : n ≤ 1 := by simpa using h
    interval_cases n <;> simp [factorList]
  | succ fuel ih =>
    rw [factorList]
    split_ifs with hs
    · exact ((Nat.primeFactorsList_eq_nil n).mpr (by omega)).symm
    · rw [leastFactor_eq]
      have hn : n = (n - 2) + 2 := by omega
      have hfac : n.primeFactorsList = n.minFac :: (n / n.minFac).primeFactorsList := by
        convert Nat.primeFactorsList_add_two (n - 2) using 1 <;> rw [← hn]
      rw [hfac]
      dsimp only
      rw [ih]
      have hq : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
      apply (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr
      rw [pow_succ] at h
      nlinarith

/-- Binary powering with reduction after each multiplication. -/
def powTwoMod (p k : ℕ) : ℕ :=
  Nat.binaryRec (1 % p) (fun b _ u => if b then (2 * u * u) % p else (u * u) % p) k

lemma powTwoMod_eq (p k : ℕ) : powTwoMod p k = 2 ^ k % p := by
  unfold powTwoMod
  induction k using Nat.binaryRec with
  | zero => rfl
  | bit b k ih =>
    have hz : ((1 % p) * (1 % p)) % p = 1 % p := by
      rw [← Nat.mul_mod, one_mul]
    rw [Nat.binaryRec_eq b k (Or.inl hz), ih]
    have hm := Nat.mod_modEq (2 ^ k) p
    cases b
    · simpa [Nat.bit, two_mul, pow_add, Nat.ModEq] using hm.mul hm
    · change (2 * (2 ^ k % p) * (2 ^ k % p)) % p = 2 ^ (2 * k + 1) % p
      rw [pow_succ, two_mul k, pow_add]
      simpa [Nat.ModEq, mul_assoc, mul_left_comm, mul_comm] using
        ((Nat.ModEq.refl 2).mul hm).mul hm

def stripOrder (p : ℕ) : List ℕ → ℕ → ℕ
  | [], m => m
  | q :: qs, m =>
    stripOrder p qs (if m % q = 0 ∧ powTwoMod p (m / q) = 1 then m / q else m)

def primeOrder (p : ℕ) : ℕ :=
  let n := p - 1
  let factors := if n ≤ 131072 then factorList n 17 else n.primeFactorsList
  stripOrder p factors n

private lemma stripOrder_eq {p : ℕ} (hp : 2 < p) (ho : 0 < ord p) (qs : List ℕ)
    (hqs : ∀ q ∈ qs, q.Prime) (r : ℕ) (hr : r ∣ qs.prod) :
    stripOrder p qs (ord p * r) = ord p := by
  have htest (m : ℕ) : powTwoMod p m = 1 ↔ ord p ∣ m := by
    rw [powTwoMod_eq, ord_dvd_iff, ← Nat.modEq_iff_dvd'
       (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide)) : 1 ≤ 2 ^ m),
       Nat.ModEq, Nat.mod_eq_of_lt (show 1 < p by omega), eq_comm]
  induction qs generalizing r with
  | nil =>
    have h : r = 1 := Nat.dvd_one.mp hr
    simp [stripOrder, h]
  | cons q qs ih =>
    have hq := hqs q (by simp)
    have htail : ∀ a ∈ qs, Nat.Prime a := fun a ha => hqs a (by simp [ha])
    simp only [List.prod_cons] at hr
    have hdiv (hd : q ∣ ord p * r) :
        ord p ∣ ord p * r / q ↔ q ∣ r := by
      rw [Nat.dvd_div_iff_mul_dvd hd, mul_comm q (ord p), Nat.mul_dvd_mul_iff_left ho]
    by_cases hd : q ∣ r
    · have hmul : q ∣ ord p * r := dvd_mul_of_dvd_right hd _
      have hquot : ord p * r / q = ord p * (r / q) := by
        calc
          _ = ord p * (r / q * q) / q := by rw [Nat.div_mul_cancel hd]
          _ = ord p * (r / q) := by rw [← mul_assoc, Nat.mul_div_cancel _ hq.pos]
      rw [stripOrder, if_pos ⟨Nat.dvd_iff_mod_eq_zero.mp hmul, (htest _).mpr ((hdiv hmul).mpr hd)⟩,
        hquot]
      apply ih htail
      exact (Nat.mul_dvd_mul_iff_left hq.pos).mp (by rwa [Nat.mul_div_cancel' hd])
    · rw [stripOrder, if_neg (fun h =>
        hd ((hdiv (Nat.dvd_iff_mod_eq_zero.mpr h.1)).mp ((htest _).mp h.2)))]
      exact ih htail r ((hq.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_left hr)

lemma primeOrder_eq {p : ℕ} (hp : p.Prime) (hp₂ : 2 < p) : primeOrder p = ord p := by
  have ho := ord_pos (hp.odd_iff.mpr hp₂)
  have hd : ord p ∣ p - 1 := by
    rw [ord_dvd_iff, Nat.dvd_iff_mod_eq_zero]
    exact Nat.pow_card_sub_one_sub_one_mod_card (n := 2) hp
      ((hp.odd_iff.mpr hp₂).coprime_two_left)
  obtain ⟨r, hr⟩ := hd
  have hfac : (if p - 1 ≤ 131072 then factorList (p - 1) 17 else (p - 1).primeFactorsList) =
      (p - 1).primeFactorsList := by
    split_ifs with h
    · exact factorList_eq _ _ h
    · rfl
  change stripOrder p _ (p - 1) = ord p
  rw [hfac]
  have he : stripOrder p (p - 1).primeFactorsList (p - 1) =
      stripOrder p (p - 1).primeFactorsList (ord p * r) :=
    congrArg (stripOrder p (p - 1).primeFactorsList) hr
  rw [he]
  refine stripOrder_eq hp₂ ho _ (fun _ h => Nat.prime_of_mem_primeFactorsList h) r ?_
  rw [Nat.prod_primeFactorsList (by omega), hr]
  exact dvd_mul_left r (ord p)

/-- Fold over the odd numbers indexed by a dyadic interval, in ascending order. -/
def foldOdds {α : Type} (step : α → ℕ → α) : ℕ → ℕ → α → α
  | 0, i, a => step a (2 * i + 1)
  | n + 1, i, a =>
    foldOdds step n (i + 2 ^ n) (foldOdds step n i a)

def twinStep (upper : Bool) (u p : ℕ) : ℕ :=
  if 2 < p ∧ primeTest p = true then
    let b := (p - 1) ^ 2
    let a := u * (b - 1)
    if upper then roundUp a b else a / b
  else u

def twinGridValue (upper : Bool) : ℕ := foldOdds (twinStep upper) 12 0 productGrid

/-- Complete dyadic tree holding the grid values for a consecutive interval of orders. -/
inductive OrderGrid : ℕ → Type
  | value : ℕ → OrderGrid 0
  | halves {d : ℕ} : OrderGrid d → OrderGrid d → OrderGrid (d + 1)

namespace OrderGrid

def constant (u : ℕ) : (d : ℕ) → OrderGrid d
  | 0 => value u
  | d + 1 => halves (constant u d) (constant u d)

def get : {d : ℕ} → OrderGrid d → ℕ → ℕ
  | 0, value u, _ => u
  | d + 1, halves l r, i => if i < 2 ^ d then get l i else get r (i - 2 ^ d)

/-- Skip an interval if its endpoint quotients agree, so no multiple occurs in it. -/
def update (p o : ℕ) : {d : ℕ} → OrderGrid d → (first : ℕ) → OrderGrid d
  | 0, value u, first =>
      value (if first % o = 0 then roundUp (u * (p - 1)) (p - 2) else u)
  | d + 1, halves l r, first =>
      if (first + 2 ^ (d + 1) - 1) / o = (first - 1) / o then halves l r
      else halves (update p o l first) (update p o r (first + 2 ^ d))

def moments : {d : ℕ} → OrderGrid d → (first : ℕ) → ℕ × ℕ
  | 0, value u, first => (u, first * u)
  | d + 1, halves l r, first =>
    let (a, b) := moments l first
    let (c, e) := moments r (first + 2 ^ d)
    (a + c, b + e)

end OrderGrid

def sampleEntry (p : ℕ) : Option (ℕ × ℕ) :=
  if 2 < p ∧ primeTest p = true then
    let o := primeOrder p
    if o ≤ 2 ^ 14 then some (p, o) else none
  else none

def orderEntries (start length : ℕ) : List (ℕ × ℕ) :=
  (List.range' start length).filterMap fun i => sampleEntry (2 * i + 1)

def orderTile (blocks : List (List (ℕ × ℕ))) (i : ℕ) : OrderGrid 8 :=
  blocks.foldl (fun g block => block.foldl (fun g (p, o) => g.update p o (256 * i + 1)) g)
    (OrderGrid.constant productGrid 8)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem twinGridValues : twinGridValue false = 660169406 ∧ twinGridValue true = 660170430 := by
  decide +kernel

end Goldbach.Linnik
