import Goldbach.DoubleSieve4SignsCells

/-! # Double sieve 4, module M2s: the three statuses of a mark and the sign certificates

For a sublist `l` of the sorted distinct primes of a rough composite `n`, the contribution
`[∏ l ^ 641 ≤ n ^ 362] · ds4Num` is bounded by `ds4MarkValue` of the label list from below (minorant,
`worst = max a 0`) and from above (majorant, `worst = min a 0`). Summed over the sublists this gives
`ds4Poly τ false v ≥ 10⁸ + A` and `ds4Poly τ true v ≤ 10⁸ + A`, where `A` is the eligible numerator
sum of `n`. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace Ds4Signs

open SieveRangeMean (phi_eq_one_iff)

/-- Label of a prime of `n`: its cell and its multiplicity. -/
def label (n p : ℕ) : ℕ × ℕ := (ds4Cell n p, n.factorization p)

/-- The label list of `n` (distinct primes in increasing order). -/
def labels (n : ℕ) : List (ℕ × ℕ) := (primeList n).map (label n)

/-- The contribution of a sublist of primes: its numerator if the mark is eligible. -/
def elig (τ : DSTable) (n : ℕ) (l : List ℕ) : ℤ :=
  if l.prod ^ 641 ≤ n ^ 362 then ds4Num τ (l.map (ds4Cell n)) else 0

lemma mark_cases (B j s nf a : ℤ) (E : Prop) [Decidable E]
    (hsure : min (B + j) (641 - s + B) ≤ 362 → E)
    (habs : ¬ min (B + j) (641 - s + B) ≤ 362 → 362 ≤ max B (641 - s + B - (nf - j)) → ¬ E) :
    (if E then a else 0) ≤
      (if min (B + j) (641 - s + B) ≤ 362 then a
        else if 362 ≤ max B (641 - s + B - (nf - j)) then 0 else max a 0) := by
  by_cases h1 : min (B + j) (641 - s + B) ≤ 362
  · rw [if_pos h1, if_pos (hsure h1)]
  · rw [if_neg h1]
    by_cases h2 : 362 ≤ max B (641 - s + B - (nf - j))
    · rw [if_pos h2, if_neg (habs h1 h2)]
    · rw [if_neg h2]
      by_cases hE : E
      · rw [if_pos hE]; exact le_max_left _ _
      · rw [if_neg hE]; exact le_max_right _ _

lemma mark_cases_plus (B j s nf a : ℤ) (E : Prop) [Decidable E]
    (hsure : min (B + j) (641 - s + B) ≤ 362 → E)
    (habs : ¬ min (B + j) (641 - s + B) ≤ 362 → 362 ≤ max B (641 - s + B - (nf - j)) → ¬ E) :
    (if min (B + j) (641 - s + B) ≤ 362 then a
        else if 362 ≤ max B (641 - s + B - (nf - j)) then 0 else min a 0) ≤
      (if E then a else 0) := by
  by_cases h1 : min (B + j) (641 - s + B) ≤ 362
  · rw [if_pos h1, if_pos (hsure h1)]
  · rw [if_neg h1]
    by_cases h2 : 362 ≤ max B (641 - s + B - (nf - j))
    · rw [if_pos h2, if_neg (habs h1 h2)]
    · rw [if_neg h2]
      by_cases hE : E
      · rw [if_pos hE]; exact min_le_left _ _
      · rw [if_neg hE]; exact min_le_right _ _

/-- Atomic form of the status logic. -/
lemma mark_status (lam : ℝ) (B s nf j : ℕ) (E : Prop)
    (h1 : (B : ℝ) ≤ lam) (h2 : lam ≤ B + j) (h3 : lam ≤ 641 - s + B)
    (h4 : 641 - (s : ℝ) + B - (nf - j) ≤ lam)
    (hj0 : j = 0 → B = 0)
    (hsure : lam ≤ 362 → E) (habs : 362 ≤ lam → 1 ≤ j → ¬ E) :
    (min ((B : ℤ) + (j : ℤ)) (641 - (s : ℤ) + (B : ℤ)) ≤ 362 → E) ∧
    (¬ min ((B : ℤ) + (j : ℤ)) (641 - (s : ℤ) + (B : ℤ)) ≤ 362 →
      362 ≤ max (B : ℤ) (641 - (s : ℤ) + (B : ℤ) - ((nf : ℤ) - (j : ℤ))) → ¬ E) := by
  constructor
  · intro h
    apply hsure
    rcases min_le_iff.mp h with h | h
    · have h' : (B : ℝ) + j ≤ 362 := by exact_mod_cast h
      linarith
    · have h' : 641 - (s : ℝ) + B ≤ 362 := by exact_mod_cast h
      linarith
  · intro hhi hlo
    have hj : 1 ≤ j := by
      by_contra hj
      have hj' : j = 0 := by omega
      have hB := hj0 hj'
      apply hhi
      refine (min_le_left _ _).trans ?_
      subst hj' hB
      norm_num
    apply habs _ hj
    rcases le_max_iff.mp hlo with h | h
    · have h' : (362 : ℝ) ≤ B := by exact_mod_cast h
      linarith
    · have h' : (362 : ℝ) ≤ 641 - (s : ℝ) + B - ((nf : ℝ) - j) := by exact_mod_cast h
      linarith

/-- The status of the mark `l` of `n`. -/
lemma mark_facts {n : ℕ} (hn : 1 < n) {l : List ℕ} (hl : l.Sublist (primeList n)) :
    (min ((((l.map (label n)).map Prod.fst).sum : ℕ) + (((l.map (label n)).length : ℕ) : ℤ))
        (641 - (((((primeList n).map (label n)).map (fun e => e.1 * e.2)).sum : ℕ) : ℤ) +
          ((((l.map (label n)).map Prod.fst).sum : ℕ) : ℤ)) ≤ 362 → l.prod ^ 641 ≤ n ^ 362) ∧
    (¬ min ((((l.map (label n)).map Prod.fst).sum : ℕ) + (((l.map (label n)).length : ℕ) : ℤ))
        (641 - (((((primeList n).map (label n)).map (fun e => e.1 * e.2)).sum : ℕ) : ℤ) +
          ((((l.map (label n)).map Prod.fst).sum : ℕ) : ℤ)) ≤ 362 →
      362 ≤ max ((((l.map (label n)).map Prod.fst).sum : ℕ) : ℤ)
        (641 - (((((primeList n).map (label n)).map (fun e => e.1 * e.2)).sum : ℕ) : ℤ) +
          ((((l.map (label n)).map Prod.fst).sum : ℕ) : ℤ) -
          (((((primeList n).map (label n)).map Prod.snd).sum : ℕ) -
            (((l.map (label n)).length : ℕ) : ℤ))) → ¬ l.prod ^ 641 ≤ n ^ 362) := by
  obtain ⟨hnd, hlp, hT, hdn, hsq, hpf⟩ := sublist_facts hl
  have hB : ((l.map (label n)).map Prod.fst).sum = ∑ p ∈ l.toFinset, ds4Cell n p := by
    rw [List.sum_toFinset (ds4Cell n) hnd, List.map_map]
    rfl
  have hs : ((((primeList n).map (label n)).map (fun e => e.1 * e.2))).sum =
      ∑ p ∈ n.primeFactors, ds4Cell n p * n.factorization p := by
    rw [List.map_map]
    exact sum_primeList n (fun p => ds4Cell n p * n.factorization p)
  have hnf : ((((primeList n).map (label n)).map Prod.snd)).sum =
      ∑ p ∈ n.primeFactors, n.factorization p := by
    rw [List.map_map]
    exact sum_primeList n (fun p => n.factorization p)
  have hj : (l.map (label n)).length = l.toFinset.card := by
    rw [List.length_map, List.toFinset_card_of_nodup hnd]
  have hprod_pos : 0 < l.prod := List.prod_pos (fun p hp => (hlp p hp).pos)
  have h1 := lam_ge_head hn hT
  have h2 := lam_le_head (n := n) (T := l.toFinset)
  have h3 := lam_le_tail hn hT
  have h4 := lam_ge_tail hn hT
  rw [← lam_prod hnd hlp] at h1 h2 h3 h4
  have hBr : ((((l.map (label n)).map Prod.fst).sum : ℕ) : ℝ) =
      ∑ p ∈ l.toFinset, (ds4Cell n p : ℝ) := by
    rw [hB]; push_cast; rfl
  have hsr : (((((primeList n).map (label n)).map (fun e => e.1 * e.2)).sum : ℕ) : ℝ) =
      ∑ p ∈ n.primeFactors, (ds4Cell n p : ℝ) * n.factorization p := by
    rw [hs]; push_cast; rfl
  have hnfr : (((((primeList n).map (label n)).map Prod.snd).sum : ℕ) : ℝ) =
      ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) := by
    rw [hnf]; push_cast; rfl
  have hjr : (((l.map (label n)).length : ℕ) : ℝ) = l.toFinset.card := by
    rw [hj]
  exact mark_status (641 * Real.log ((l.prod : ℕ) : ℝ) / Real.log n) _ _ _ _ _
    (by rw [hBr]; exact h1) (by rw [hBr, hjr]; exact h2) (by rw [hBr, hsr]; exact h3)
    (by rw [hBr, hsr, hnfr, hjr]; exact h4)
    (by
      intro h0
      have : l = [] := List.length_eq_zero_iff.mp (by simpa using h0)
      subst this
      simp)
    (lam_elig hn hprod_pos)
    (by
      intro hlam hj1
      have hne : l ≠ [] := by
        rintro rfl
        simp at hj1
      have hd1 : 1 < l.prod := by
        obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil l hne
        have hdvd : p ∣ l.prod := List.dvd_prod hp
        have : p ≤ l.prod := Nat.le_of_dvd hprod_pos hdvd
        have := (hlp p hp).two_le
        omega
      exact lam_not_elig hn hprod_pos (pow_ne_of_squarefree hsq hd1) hlam)

/-- Minorant: the eligible contribution of a sublist is at most its mark value. -/
lemma mark_le_minus (τ : DSTable) {n : ℕ} (hn : 1 < n) {l : List ℕ}
    (hl : l.Sublist (primeList n)) :
    elig τ n l ≤ ds4MarkValue τ false (labels n) (l.map (label n)) := by
  obtain ⟨hs, ha⟩ := mark_facts hn hl
  have hnum : ds4Num τ ((l.map (label n)).map Prod.fst) = ds4Num τ (l.map (ds4Cell n)) := by
    rw [List.map_map]
    rfl
  unfold ds4MarkValue elig labels
  simp only [ds4H, ds4U, Nat.cast_ofNat, hnum, Bool.false_eq_true, if_false]
  exact mark_cases _ _ _ _ _ _ hs ha

/-- Majorant: the eligible contribution of a sublist is at least its mark value. -/
lemma mark_ge_plus (τ : DSTable) {n : ℕ} (hn : 1 < n) {l : List ℕ}
    (hl : l.Sublist (primeList n)) :
    ds4MarkValue τ true (labels n) (l.map (label n)) ≤ elig τ n l := by
  obtain ⟨hs, ha⟩ := mark_facts hn hl
  have hnum : ds4Num τ ((l.map (label n)).map Prod.fst) = ds4Num τ (l.map (ds4Cell n)) := by
    rw [List.map_map]
    rfl
  unfold ds4MarkValue elig labels
  simp only [ds4H, ds4U, Nat.cast_ofNat, hnum, if_true]
  exact mark_cases_plus _ _ _ _ _ _ hs ha

/-- `ds4Poly` against the eligible numerator sum (minorant). -/
lemma poly_ge_minus (τ : DSTable) {n : ℕ} (hn : 1 < n) :
    (((primeList n).sublists.map (elig τ n)).sum) + 100000000 ≤ ds4Poly τ false (labels n) := by
  unfold ds4Poly
  have h : (labels n).sublists = (primeList n).sublists.map (List.map (label n)) := by
    unfold labels
    exact List.sublists_map (label n) (primeList n)
  rw [h, List.map_map]
  have : (((primeList n).sublists.map (elig τ n)).sum) ≤
      ((primeList n).sublists.map ((ds4MarkValue τ false (labels n)) ∘ List.map (label n))).sum := by
    apply List.sum_le_sum
    intro l hl
    exact mark_le_minus τ hn (List.mem_sublists.mp hl)
  have e : (ds4Q : ℤ) = 100000000 := rfl
  rw [e]
  linarith

/-- `ds4Poly` against the eligible numerator sum (majorant). -/
lemma poly_le_plus (τ : DSTable) {n : ℕ} (hn : 1 < n) :
    ds4Poly τ true (labels n) ≤ (((primeList n).sublists.map (elig τ n)).sum) + 100000000 := by
  unfold ds4Poly
  have h : (labels n).sublists = (primeList n).sublists.map (List.map (label n)) := by
    unfold labels
    exact List.sublists_map (label n) (primeList n)
  rw [h, List.map_map]
  have : ((primeList n).sublists.map ((ds4MarkValue τ true (labels n)) ∘ List.map (label n))).sum ≤
      (((primeList n).sublists.map (elig τ n)).sum) := by
    apply List.sum_le_sum
    intro l hl
    exact mark_ge_plus τ hn (List.mem_sublists.mp hl)
  have e : (ds4Q : ℤ) = 100000000 := rfl
  rw [e]
  linarith

end Ds4Signs

end
end Goldbach
