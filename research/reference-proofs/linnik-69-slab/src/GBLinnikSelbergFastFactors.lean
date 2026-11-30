import GBLinnikSelbergFiniteBlocks
open Finset

namespace GBLinnikSelbergFiniteReference

private def primeTable : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467]

private theorem primeTable_sound : ∀ p ∈ primeTable, p.Prime := by decide +kernel
private theorem primeTable_sorted : primeTable.Pairwise (· ≤ ·) := by decide +kernel
private theorem primeTable_complete :
    ∀ p : Fin 470, p.val.Prime → p.val ∈ primeTable := by
  decide +kernel

private def fastMinFac (n : ℕ) : ℕ :=
  (primeTable.find? (fun p => n % p == 0)).getD n

private theorem list_find_min (n : ℕ) {ps : List ℕ} (hs : ps.Pairwise (· ≤ ·)) {p : ℕ}
    (he : ps.find? (fun q => n % q == 0) = some p) :
    p ∈ ps ∧ p ∣ n ∧ ∀ q ∈ ps, q ∣ n → p ≤ q := by
  induction ps with
  | nil => simp at he
  | cons a as ih =>
    have ⟨hsa,hs'⟩ := List.pairwise_cons.mp hs
    simp only [List.find?_cons] at he
    by_cases hh : a ∣ n
    · have hf : (n % a == 0) = true := by simpa using Nat.mod_eq_zero_of_dvd hh
      rw [hf] at he
      change some a = some p at he
      injection he with he
      subst p
      refine ⟨by simp, hh, ?_⟩
      intro q hq hqd
      rcases List.mem_cons.mp hq with rfl|ht
      · rfl
      · exact hsa _ ht
    · have hf : (n % a == 0) = false := by
        simp [Nat.dvd_iff_mod_eq_zero] at hh
        simpa using hh
      rw [hf] at he
      change as.find? (fun q => n % q == 0) = some p at he
      obtain ⟨hm,hd,hmin⟩ := ih hs' he
      refine ⟨List.mem_cons_of_mem _ hm,hd,?_⟩
      intro q hq hqd
      rcases List.mem_cons.mp hq with rfl|ht
      · contradiction
      · exact hmin _ ht hqd

private theorem fastMinFac_eq {n : ℕ} (hn : 2 ≤ n) (hmax : n ≤ 220000) :
    fastMinFac n = n.minFac := by
  unfold fastMinFac
  by_cases hp : n.Prime
  · rw [hp.minFac_eq]
    rcases e : primeTable.find? (fun p => n % p == 0) with _|a
    · rfl
    · obtain ⟨ha,had,_⟩ := list_find_min n primeTable_sorted e
      exact ((Nat.dvd_prime hp).mp had).resolve_left (primeTable_sound _ ha).ne_one
  · have hs := (Nat.minFac_sq_le_self (by omega : 0<n) hp).trans hmax
    have hlt : n.minFac < 470 := by
      by_contra! hh
      have hh' : 470^2 ≤ n.minFac^2 := Nat.pow_le_pow_left hh _
      omega
    have hpri : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hpt := primeTable_complete ⟨n.minFac,hlt⟩ hpri
    rcases e : primeTable.find? (fun p => n % p == 0) with _|a
    · have hf := (List.find?_eq_none.mp e) n.minFac hpt
      exact (hf (by simpa using Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))).elim
    · obtain ⟨ha,had,ham⟩ := list_find_min n primeTable_sorted e
      exact (ham _ hpt (Nat.minFac_dvd n)).antisymm
        (Nat.minFac_le_of_dvd (primeTable_sound _ ha).two_le had)

/-- Only fixed fuel and bounded trial divisors are used in the evaluator. -/
def fastFactors : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n => if n ≤ 1 then [] else
      let p := fastMinFac n
      p :: fastFactors k (n/p)

theorem fastFactors_eq (fuel n : ℕ) (hn : n < 2^fuel) (hmax : n ≤ 220000) :
    fastFactors fuel n = n.primeFactorsList := by
  induction fuel generalizing n with
  | zero =>
    have h0 : n = 0 := by simpa using hn
    simp [fastFactors,h0]
  | succ fuel ih =>
    by_cases h : n ≤ 1
    · have h01 : n=0 ∨ n=1 := by omega
      rcases h01 with rfl|rfl <;> simp [fastFactors]
    · have h2 : 2 ≤ n := by omega
      have hp : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
      have hlt : n/n.minFac < 2^fuel := by
        apply (Nat.div_lt_iff_lt_mul (by omega)).2
        exact (by simpa [pow_succ] using hn : n < 2^fuel*2).trans_le (Nat.mul_le_mul_left _ hp)
      have hnmax : n/n.minFac ≤ 220000 := (Nat.div_le_self _ _).trans hmax
      rw [fastFactors, ite_eq_right h, fastMinFac_eq h2 hmax]
      dsimp only
      rw [ih _ hlt hnmax]
      obtain ⟨i, rfl⟩ : ∃ i, n=i+2 := ⟨n-2,by omega⟩
      exact (Nat.primeFactorsList_add_two i).symm

end GBLinnikSelbergFiniteReference

#print axioms GBLinnikSelbergFiniteReference.fastFactors_eq

namespace GBLinnikSelbergFiniteReference
open GBLinnikSelbergWeighted

private def fastContrib (n : ℕ) : Vector ℕ 10 :=
  if Odd n then
    let factors := fastFactors 18 n
    if factors.Nodup then
      let d := (factors.map (·-2)).prod
      Vector.ofFn fun i =>
        if i.val = 0 then 1 else if i.val = 1 then scale/d else
          let m := (selbergMaskRows[i.val-2]?.getD (1,1,1)).1
          if m.Coprime n then (scale*n+d-1)/d else 0
    else Vector.replicate 10 0
  else Vector.replicate 10 0

private theorem fastContrib_eq {n : ℕ} (hn : n ≤ 220000) :
    fastContrib n = contribVector n := by
  unfold fastContrib contribVector
  rw [fastFactors_eq 18 n (by exact hn.trans_lt (by decide)) hn]
  rfl

def fastBatchVector (a b : ℕ) : Vector ℕ 10 :=
  (List.range' a (b-a)).foldl (fun v n => v.zipWith (·+·) (fastContrib n))
    (Vector.replicate 10 0)

private theorem fastFold_eq (xs : List ℕ) (ini : Vector ℕ 10)
    (h : ∀ n ∈ xs, n ≤ 220000) :
    xs.foldl (fun v n => v.zipWith (·+·) (fastContrib n)) ini =
      xs.foldl (fun v n => v.zipWith (·+·) (contribVector n)) ini := by
  induction xs generalizing ini with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldl_cons, fastContrib_eq (h a (by simp))]
    exact ih _ fun n hn => h n (List.mem_cons_of_mem _ hn)

theorem fastBatchVector_eq {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 220000) :
    fastBatchVector a b = batchVector a b := by
  apply fastFold_eq
  intro n hn
  have hn' := (List.mem_range'_1.mp hn).2
  omega

end GBLinnikSelbergFiniteReference

#print axioms GBLinnikSelbergFiniteReference.fastBatchVector_eq
