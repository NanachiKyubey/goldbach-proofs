import Goldbach.DoubleSieve6Defs
import Goldbach.DoubleSieve5PiecesColumns
import Batteries.Tactic.OpenPrivate

/-! The frozen X2 score as a sum of one-cofactor and ordered two-cofactor
columns. Prime and divisor labels are normalized by the actual output. -/

namespace Goldbach.DS6.Pieces

open Finset DS5Pieces
open scoped Classical

noncomputable section

open private sort_map_of_perm proper_groups_image from Goldbach.DoubleSieve5PiecesColumns

def relative (n : ℝ) (d : ℕ) : ℝ := Real.log d / Real.log n

def arithmeticType (n : ℕ) : RoughType :=
  if n.Prime then .prime
  else .composite n.primeFactorsList.length (fun i => relative n (labelPrime n i))

def below (g : Grid) (knot : ℕ) (n : ℝ) (d : ℕ) : Prop :=
  (g.denominator : ℝ) * relative n d < knot

def markCells (g : Grid) (n : ℝ) (d : ℕ) : List ℕ :=
  (d.primeFactorsList.map fun q => g.primeCell (relative n q)).insertionSort (· ≤ ·)

def aggregateCell (g : Grid) (n : ℝ) (d : ℕ) : Option ℕ :=
  if d.primeFactorsList.length = 1 ∨ g.aggregateKnots = [] then none
  else some (g.bin g.aggregateKnots (relative n d))

def typeIMark (g : Grid) (D : Table) (n d : ℕ) : ℤ :=
  if below g g.typeILimit n d then D.coeff (.typeI (markCells g n d) (aggregateCell g n d))
  else 0

def markedPrimes (g : Grid) (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p => below g g.shortLimit n p

def orderedSides (l : ℕ) : Finset ℕ :=
  l.divisors.filter fun u => 1 < u ∧ 1 < l / u

def splitCoeff (D : Table) (cell a b : ℕ) : ℤ :=
  D.coeff (.split cell (min a b) none) + D.coeff (.split cell (min a b) (some (max a b)))

def splitMark (g : Grid) (D : Table) (n : ℝ) (p u v : ℕ) : ℤ :=
  splitCoeff D (g.primeCell (relative n p)) (g.bin g.sideKnots (relative n u))
    (g.bin g.sideKnots (relative n v))

theorem bin_eq_filter (g : Grid) (knots : List ℕ) (u : ℝ) :
    g.bin knots u = (knots.filter fun b : ℕ => decide ((b : ℝ) ≤ g.denominator * u)).length := by
  induction knots with
  | nil => rfl
  | cons b knots ih =>
    change (List.filter _ ((b : ℝ) :: (knots : List ℝ))).length = _
    by_cases h : (b : ℝ) ≤ g.denominator * u <;> simpa [List.filter_cons, h, Grid.bin] using ih

theorem bin_mono (g : Grid) (knots : List ℕ) : Monotone (g.bin knots) := by
  intro u v huv
  rw [bin_eq_filter, bin_eq_filter]
  induction knots with
  | nil => simp
  | cons b knots ih =>
    have hmono : ((b : ℝ) ≤ g.denominator * u) → (b : ℝ) ≤ g.denominator * v :=
      fun h => h.trans (mul_le_mul_of_nonneg_left huv (Nat.cast_nonneg _))
    by_cases hu : (b : ℝ) ≤ g.denominator * u
    · simpa [hu, hmono hu] using ih
    · by_cases hv : (b : ℝ) ≤ g.denominator * v
      · simpa [hu, hv] using ih.trans (Nat.le_succ _)
      · simpa [hu, hv] using ih

theorem bin_le_length (g : Grid) (knots : List ℕ) (u : ℝ) :
    g.bin knots u ≤ knots.length := by
  rw [bin_eq_filter]
  exact List.length_filter_le _ _

theorem bin_min (g : Grid) (knots : List ℕ) (u v : ℝ) :
    g.bin knots (min u v) = min (g.bin knots u) (g.bin knots v) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, min_eq_left (bin_mono g knots h)]
  · rw [min_eq_right h, min_eq_right (bin_mono g knots h)]

theorem bin_max (g : Grid) (knots : List ℕ) (u v : ℝ) :
    g.bin knots (max u v) = max (g.bin knots u) (g.bin knots v) := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, max_eq_right (bin_mono g knots h)]
  · rw [max_eq_left h, max_eq_left (bin_mono g knots h)]

theorem splitMark_swap (g : Grid) (D : Table) (n : ℝ) (p u v : ℕ) :
    splitMark g D n p u v = splitMark g D n p v u := by
  simp only [splitMark, splitCoeff, min_comm, max_comm]

private theorem relative_labelProduct (n : ℕ) (s : Finset (PrimeLabel n)) :
    (∑ i ∈ s, relative n (labelPrime n i)) = relative n (labelProduct n s) := by
  simp only [relative]
  rw [← sum_div, labelProduct, Nat.cast_prod, Real.log_prod]
  exact fun i _ => Nat.cast_ne_zero.mpr (labelPrime_prime n i).ne_zero

private theorem typeI_group {n : ℕ} (hn : Squarefree n) (g : Grid) (D : Table)
    (s : Finset (PrimeLabel n)) :
    (if (g.denominator : ℝ) * (∑ i ∈ s, relative n (labelPrime n i)) < g.typeILimit then
      let cells := (s.toList.map fun i => g.primeCell (relative n (labelPrime n i))).insertionSort (· ≤ ·)
      let aggregate := if s.card = 1 ∨ g.aggregateKnots = [] then none
        else some (g.bin g.aggregateKnots (∑ i ∈ s, relative n (labelPrime n i)))
      D.coeff (.typeI cells aggregate)
    else 0) = typeIMark g D n (labelProduct n s) := by
  have hperm := labelProduct_primeFactorsList hn s
  have hlen : (labelProduct n s).primeFactorsList.length = s.card := by
    simpa using hperm.length_eq.symm
  have hsort := sort_map_of_perm hperm (fun q => g.primeCell (relative n q))
  rw [List.map_map] at hsort
  simp only [Function.comp_def] at hsort
  simp only [relative_labelProduct, typeIMark, below, markCells, aggregateCell, hlen, hsort]

theorem typeI_columns {n : ℕ} (hn : Squarefree n) (g : Grid) (D : Table) :
    (∑ s ∈ (DS5Plan.properGroups : Finset (Finset (PrimeLabel n))),
      if (g.denominator : ℝ) * (∑ i ∈ s, relative n (labelPrime n i)) < g.typeILimit then
        let cells := (s.toList.map fun i => g.primeCell (relative n (labelPrime n i))).insertionSort (· ≤ ·)
        let aggregate := if s.card = 1 ∨ g.aggregateKnots = [] then none
          else some (g.bin g.aggregateKnots (∑ i ∈ s, relative n (labelPrime n i)))
        D.coeff (.typeI cells aggregate)
      else 0) =
      ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n), typeIMark g D n d := by
  simp only [typeI_group hn]
  rw [← proper_groups_image hn, sum_image (fun _ _ _ _ he => labelProduct_injective hn he)]

private theorem marked_map {n : ℕ} (hn : Squarefree n) (g : Grid) :
    (univ.filter fun i => below g g.shortLimit n (labelPrime n i)).map (labelEmbedding hn) =
      markedPrimes g n := by
  rw [markedPrimes, ← labelEmbedding_univ hn]
  ext p
  simp only [mem_map, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, rfl⟩, hi⟩
  · rintro ⟨⟨i, rfl⟩, hi⟩
    exact ⟨i, hi, rfl⟩

private theorem side_columns {R : Type*} [AddCommMonoid R] {n : ℕ} (hn : Squarefree n)
    (i : PrimeLabel n) (F : ℕ → ℕ → R) :
    (∑ s ∈ (univ.erase i).powerset.filter (fun s => s.Nonempty ∧ s ≠ univ.erase i),
      F (labelProduct n s) (labelProduct n (univ.erase i \ s))) =
      ∑ u ∈ orderedSides (n / labelPrime n i), F u (n / labelPrime n i / u) := by
  let rest : Finset (PrimeLabel n) := univ.erase i
  have hrest : labelProduct n rest = n / labelPrime n i := labelProduct_erase hn i
  have hnonempty (s : Finset (PrimeLabel n)) : s.Nonempty ↔ 1 < labelProduct n s := by
    have := labelProduct_pos n s
    exact nonempty_iff_ne_empty.trans
      ((not_congr (labelProduct_eq_one_iff hn s).symm).trans (by omega))
  let G (d : ℕ) := if 1 < d ∧ 1 < (n / labelPrime n i) / d
    then F d ((n / labelPrime n i) / d) else 0
  calc
    _ = ∑ s ∈ rest.powerset, G (labelProduct n s) := by
      rw [sum_filter]
      refine sum_congr rfl fun s hs => ?_
      have hsub : s ⊆ rest := mem_powerset.mp hs
      have hnon : (rest \ s).Nonempty ↔ s ≠ rest := by
        refine nonempty_iff_ne_empty.trans (not_congr (sdiff_eq_empty_iff_subset.trans ?_))
        exact ⟨fun h => hsub.antisymm h, fun h => h ▸ Subset.rfl⟩
      have hcol := labelProduct_sdiff (n := n) hsub
      rw [hrest] at hcol
      have hside : s ≠ rest ↔ 1 < (n / labelPrime n i) / labelProduct n s :=
        hnon.symm.trans ((hnonempty _).trans (by rw [hcol]))
      change labelProduct n (univ.erase i \ s) = _ at hcol
      simp only [G, hcol, show s.Nonempty ∧ s ≠ univ.erase i ↔
        1 < labelProduct n s ∧ 1 < (n / labelPrime n i) / labelProduct n s from
          and_congr (hnonempty s) hside]
    _ = _ := by
      rw [sum_labelProduct_divisors hn rest G, hrest, orderedSides, sum_filter]

/-- On a squarefree product, the marked prime and the two nontrivial sides
can be summed as ordinary divisors. -/
theorem paired_columns {R : Type*} [AddCommMonoid R] {n : ℕ} (hn : Squarefree n) (g : Grid)
    (F : ℕ → ℕ → ℕ → R) :
    (∑ i ∈ univ.filter (fun i => below g g.shortLimit n (labelPrime n i)),
      ∑ s ∈ (univ.erase i).powerset.filter (fun s => s.Nonempty ∧ s ≠ univ.erase i),
        F (labelPrime n i) (labelProduct n s) (labelProduct n (univ.erase i \ s))) =
      ∑ p ∈ markedPrimes g n, ∑ u ∈ orderedSides (n / p), F p u (n / p / u) := by
  simp_rw [side_columns hn]
  rw [← marked_map hn, sum_map]
  rfl

def scoreByDivisors (g : Grid) (D : Table) (n : ℕ) : ℝ :=
  let old := ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n), typeIMark g D n d
  let full := ∑ p ∈ markedPrimes g n, ∑ _u ∈ orderedSides (n / p),
    D.coeff (.full (g.primeCell (relative n p)))
  let split := ∑ p ∈ markedPrimes g n, ∑ u ∈ orderedSides (n / p), splitMark g D n p u (n / p / u)
  (((D.coeff .constant + old + full : ℤ) : ℝ) + (split : ℝ) / 2) / D.scale

theorem score_composite_eq {n : ℕ} (hn : Squarefree n) (g : Grid) (D : Table) :
    D.score g (.composite n.primeFactorsList.length (fun i => relative n (labelPrime n i))) =
      scoreByDivisors g D n := by
  unfold Table.score scoreByDivisors
  dsimp only
  rw [typeI_columns hn]
  have hfull := paired_columns hn g (fun p _ _ => D.coeff (.full (g.primeCell (relative n p))))
  conv at hfull =>
    lhs
    simp only [sum_const, nsmul_eq_mul, below]
  have hsplit := paired_columns hn g (splitMark g D n)
  simp only [splitMark, splitCoeff, below] at hsplit
  simp only [bin_min, bin_max]
  erw [hfull]
  simp_rw [relative_labelProduct]
  erw [hsplit]
  rfl

theorem score_arithmetic_eq {n : ℕ} (hn : Squarefree n) (g : Grid) (D : Table) :
    D.score g (arithmeticType n) = scoreByDivisors g D n := by
  by_cases hp : n.Prime
  · have hI : (n.divisors.filter fun d => 1 < d ∧ d < n) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨hd, hlo, hhi⟩ := mem_filter.mp hd
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mem_divisors hd) with h | h <;> omega
    have hF (p : ℕ) (hm : p ∈ markedPrimes g n) : orderedSides (n / p) = ∅ := by
      have he : p = n := by simpa [hp.primeFactors] using (mem_filter.mp hm).1
      subst p
      simp [Nat.div_self hp.pos, orderedSides]
    simp only [arithmeticType, hp, if_true, Table.score, scoreByDivisors, hI, sum_empty, add_zero]
    have h1 : (∑ p ∈ markedPrimes g n, ∑ _u ∈ orderedSides (n / p),
        D.coeff (.full (g.primeCell (relative n p)))) = 0 :=
      sum_eq_zero fun p hm => by rw [hF p hm, sum_empty]
    have h2 : (∑ p ∈ markedPrimes g n, ∑ u ∈ orderedSides (n / p),
        splitMark g D n p u (n / p / u)) = 0 :=
      sum_eq_zero fun p hm => by rw [hF p hm, sum_empty]
    rw [h1, h2]
    simp
  · rw [arithmeticType, if_neg hp, score_composite_eq hn]

end

end Goldbach.DS6.Pieces
