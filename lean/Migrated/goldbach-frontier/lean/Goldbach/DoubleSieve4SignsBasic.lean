import Goldbach.DoubleSieve4Defs
import Goldbach.SieveRange2Mean

/-! # Double sieve 4, module M2s: divisor bookkeeping

Copy of `DoubleSieveSignsBasic` for the double sieve at `83/641` (`d ^ 641 ≤ n ^ 362`, tables `ds4Num τ`
over `10^8`, root bands `dsRoot` with exponents `2..7`, polarity sign in front of the deductions).

All declarations live in `Goldbach.Ds4Signs` (no clash with the DS copies in `Goldbach.DsM1`). -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace Ds4Signs

open SieveRangeMean (phi_eq_one_iff)

lemma theta_pos : 0 < ds4Theta := by norm_num [ds4Theta]

lemma ds4Num_nil (τ : DSTable) : ds4Num τ [] = 0 := by
  have h : ds4Eligible ([] : List ℕ) = false := by decide
  simp [ds4Num, h]

lemma ds4Num_abs_le {τ : DSTable} (hτ : ds4TableOK τ) (cells : List ℕ) :
    |ds4Num τ cells| ≤ 500000000 := by
  unfold ds4Num
  dsimp only
  split_ifs
  · exact hτ _
  · simp

/-- The sorted list of distinct primes of `n`. -/
def primeList (n : ℕ) : List ℕ := n.primeFactors.sort (· ≤ ·)

/-- The cell list of the distinct primes of `n`, in increasing prime order. -/
def cellList (n : ℕ) : List ℕ := (primeList n).map (ds4Cell n)

lemma primeList_nodup (n : ℕ) : (primeList n).Nodup := Finset.sort_nodup _ _

lemma primeList_pairwise (n : ℕ) : (primeList n).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _

lemma mem_primeList {n p : ℕ} : p ∈ primeList n ↔ p ∈ n.primeFactors := Finset.mem_sort _

lemma primeList_toFinset (n : ℕ) : (primeList n).toFinset = n.primeFactors :=
  Finset.sort_toFinset _ _

lemma primeList_length (n : ℕ) : (primeList n).length = n.primeFactors.card :=
  Finset.length_sort _

lemma sum_primeList {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((primeList n).map f).sum = ∑ p ∈ n.primeFactors, f p := by
  rw [← List.sum_toFinset f (primeList_nodup n), primeList_toFinset]

lemma sublist_prod_primeFactorsList {L l : List ℕ} (hL : L.Pairwise (· ≤ ·))
    (hp : ∀ p ∈ L, p.Prime) (hl : l.Sublist L) : (l.prod).primeFactorsList = l := by
  have hlp : ∀ p ∈ l, p.Prime := fun p h => hp p (hl.subset h)
  have hsorted : l.SortedLE := List.sortedLE_iff_pairwise.mpr (hL.sublist hl)
  exact List.Perm.eq_of_sortedLE (Nat.primeFactorsList_sorted _) hsorted
    (Nat.primeFactorsList_unique rfl hlp).symm

/-- Squarefree divisors correspond to sublists of the sorted distinct primes. -/
lemma sum_squarefree_divisors {n : ℕ} (hn : n ≠ 0) {M : Type*} [AddCommMonoid M]
    (F : List ℕ → M) :
    ∑ d ∈ n.divisors.filter Squarefree, F d.primeFactorsList =
      ((primeList n).sublists.map F).sum := by
  set L := primeList n with hLdef
  have hLnd : L.Nodup := primeList_nodup n
  have hLs : L.Pairwise (· ≤ ·) := primeList_pairwise n
  have hprime : ∀ p ∈ L, p.Prime := fun p h =>
    Nat.prime_of_mem_primeFactors (mem_primeList.mp h)
  have hpf : ∀ l ∈ L.sublists, (l.prod).primeFactorsList = l := fun l hl =>
    sublist_prod_primeFactorsList hLs hprime (List.mem_sublists.mp hl)
  have hnodup : (L.sublists.map List.prod).Nodup := by
    refine (List.nodup_sublists.mpr hLnd).map_on ?_
    intro l₁ h₁ l₂ h₂ he
    rw [← hpf l₁ h₁, ← hpf l₂ h₂, he]
  have hLprod : L.prod ∣ n := by
    have h := List.prod_toFinset (fun p : ℕ => p) hLnd
    rw [primeList_toFinset, List.map_id'] at h
    rw [← h]
    exact Nat.prod_primeFactors_dvd n
  have hset : (L.sublists.map List.prod).toFinset = n.divisors.filter Squarefree := by
    ext d
    simp only [List.mem_toFinset, List.mem_map, List.mem_sublists, mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨l, hl, rfl⟩
      have hlp : ∀ p ∈ l, p.Prime := fun p h => hprime p (hl.subset h)
      have hl0 : l.prod ≠ 0 := by
        rw [Ne, List.prod_eq_zero_iff]
        intro h0
        exact Nat.not_prime_zero (hlp 0 h0)
      refine ⟨⟨hl.prod_dvd_prod.trans hLprod, hn⟩, ?_⟩
      rw [Nat.squarefree_iff_nodup_primeFactorsList hl0, hpf l (List.mem_sublists.mpr hl)]
      exact hLnd.sublist hl
    · rintro ⟨⟨hd, -⟩, hsq⟩
      have hd0 : d ≠ 0 := by
        rintro rfl
        exact hn (zero_dvd_iff.mp hd)
      refine ⟨d.primeFactorsList, ?_, Nat.prod_primeFactorsList hd0⟩
      apply List.sublist_of_subperm_of_sortedLE _ (Nat.primeFactorsList_sorted d)
        (List.sortedLE_iff_pairwise.mpr hLs)
      apply ((Nat.squarefree_iff_nodup_primeFactorsList hd0).mp hsq).subperm
      intro p hp
      rw [hLdef, mem_primeList]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactorsList hp,
        (Nat.dvd_of_mem_primeFactorsList hp).trans hd, hn⟩
  calc ∑ d ∈ n.divisors.filter Squarefree, F d.primeFactorsList
      = ∑ d ∈ (L.sublists.map List.prod).toFinset, F d.primeFactorsList := by rw [hset]
    _ = ((L.sublists.map List.prod).map (fun d => F d.primeFactorsList)).sum :=
        List.sum_toFinset _ hnodup
    _ = (L.sublists.map F).sum := by
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro l hl
      simp only [Function.comp_apply, hpf l hl]

/-- Number of root deductions. -/
def rootCount (X n : ℕ) : ℕ := (n.divisors.filter fun d => d.Prime ∧ dsRoot X d).card

/-- Number of square deductions. -/
def squareCount (n : ℕ) : ℕ :=
  (n.divisors.filter fun d => d.sqrt.Prime ∧ d.sqrt ^ 2 = d ∧ 2 * (ds4Cell n d.sqrt + 1) ≤ 362).card

/-- The sign of the deductions: `+1` for the majorant, `-1` for the minorant. -/
def sgn (plus : Bool) : ℝ := if plus then 1 else -1

lemma coeff_eq {τ : DSTable} {plus : Bool} {X n d : ℕ} (hn : 1 < n) (hd : d ∣ n)
    (hrough : ∀ q ∈ n.primeFactors, sr2Z X ds4Theta ≤ q) :
    ds4Coeff τ plus X n d =
      (if d = 1 then 1 else 0) +
      (if Squarefree d ∧ d ^ 641 ≤ n ^ 362 then
        (ds4Num τ (d.primeFactorsList.map (ds4Cell n)) : ℝ) / 100000000 else 0) +
      sgn plus * ((if d.Prime ∧ dsRoot X d then 1024 else 0) +
        (if d.sqrt.Prime ∧ d.sqrt ^ 2 = d ∧ 2 * (ds4Cell n d.sqrt + 1) ≤ 362 then 1024 else 0)) := by
  have hn0 : n ≠ 0 := by omega
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hn0 (zero_dvd_iff.mp hd)
  have hcond : ¬ (n ≤ 1 ∨ d = 0 ∨ ∃ q ∈ d.primeFactors, q < sr2Z X ds4Theta) := by
    rintro (h | h | ⟨q, hq, hlt⟩)
    · omega
    · exact hd0 h
    · exact (hrough q (Nat.primeFactors_mono hd hn0 hq)).not_gt hlt
  unfold ds4Coeff
  rw [if_neg hcond]
  by_cases h1 : d = 1
  · subst h1
    simp [ds4Num_nil, Nat.not_prime_one, sgn]
  · rw [if_neg h1, if_neg h1, zero_add, sgn]

lemma rootCount_le (X n : ℕ) (hn : n ≠ 0) : rootCount X n ≤ n.primeFactors.card := by
  apply card_le_card
  intro d hd
  obtain ⟨hdn, hp, -⟩ := mem_filter.mp hd
  exact Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_of_mem_divisors hdn, hn⟩

lemma squareCount_le (n : ℕ) (hn : n ≠ 0) : squareCount n ≤ n.primeFactors.card := by
  apply card_le_card_of_injOn Nat.sqrt
  · intro d hd
    obtain ⟨hdn, hp, hsq, -⟩ := mem_filter.mp hd
    refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hn⟩
    exact (Dvd.intro (d.sqrt) (by rw [← pow_two]; exact hsq)).trans (Nat.dvd_of_mem_divisors hdn)
  · intro d₁ h₁ d₂ h₂ he
    have hs₁ := (mem_filter.mp h₁).2.2.1
    have hs₂ := (mem_filter.mp h₂).2.2.1
    rw [← hs₁, ← hs₂, he]

lemma sum_ite_card {s : Finset ℕ} (P : ℕ → Prop) [DecidablePred P] (c : ℝ) :
    (∑ d ∈ s, if P d then c else 0) = c * ((s.filter P).card : ℝ) := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- The divisor sum of the coefficient, with every prime of `n` above the cutoff. The marks run
over the eligible squarefree divisors `d ^ 641 ≤ n ^ 362`. -/
lemma coeff_sum_eq {τ : DSTable} {plus : Bool} {X n : ℕ} (hn : 1 < n)
    (hrough : ∀ q ∈ n.primeFactors, sr2Z X ds4Theta ≤ q) :
    ∑ d ∈ n.divisors, ds4Coeff τ plus X n d =
      1 + (∑ d ∈ n.divisors.filter (fun d => Squarefree d ∧ d ^ 641 ≤ n ^ 362),
            (ds4Num τ (d.primeFactorsList.map (ds4Cell n)) : ℝ)) / 100000000 +
        sgn plus * (1024 * (rootCount X n : ℝ) + 1024 * (squareCount n : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  rw [sum_congr rfl fun d hd => coeff_eq hn (Nat.dvd_of_mem_divisors hd) hrough,
    sum_add_distrib, sum_add_distrib, sum_ite_eq' n.divisors 1,
    if_pos (Nat.one_mem_divisors.mpr hn0), ← mul_sum, sum_add_distrib, sum_ite_card,
    sum_ite_card, ← sum_filter, ← sum_div]
  rw [rootCount, squareCount]

/-- The eligible numerator sum as a sum over the sublists of the sorted distinct primes. -/
lemma elig_sum_eq {τ : DSTable} {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors.filter (fun d => Squarefree d ∧ d ^ 641 ≤ n ^ 362),
        (ds4Num τ (d.primeFactorsList.map (ds4Cell n)) : ℝ)) =
      (((primeList n).sublists.map (fun l =>
        if l.prod ^ 641 ≤ n ^ 362 then ds4Num τ (l.map (ds4Cell n)) else 0)).sum : ℝ) := by
  have h := sum_squarefree_divisors hn (M := ℤ)
    (fun l => if l.prod ^ 641 ≤ n ^ 362 then ds4Num τ (l.map (ds4Cell n)) else 0)
  have h2 : (∑ d ∈ n.divisors.filter (fun d => Squarefree d ∧ d ^ 641 ≤ n ^ 362),
        ds4Num τ (d.primeFactorsList.map (ds4Cell n))) =
      ∑ d ∈ n.divisors.filter Squarefree,
        (if d.primeFactorsList.prod ^ 641 ≤ n ^ 362
          then ds4Num τ (d.primeFactorsList.map (ds4Cell n)) else 0) := by
    rw [← filter_filter, sum_filter]
    refine sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := by
      have := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
      omega
    rw [Nat.prod_primeFactorsList hd0]
  rw [← Int.cast_sum, h2, h]

lemma abs_list_sum_le {α : Type*} (l : List α) (f : α → ℤ) (M : ℤ) (h : ∀ a, |f a| ≤ M) :
    |(l.map f).sum| ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc |f a + (l.map f).sum| ≤ |f a| + |(l.map f).sum| := abs_add_le _ _
      _ ≤ M + l.length * M := add_le_add (h a) ih
      _ = _ := by ring

end Ds4Signs

end
end Goldbach
