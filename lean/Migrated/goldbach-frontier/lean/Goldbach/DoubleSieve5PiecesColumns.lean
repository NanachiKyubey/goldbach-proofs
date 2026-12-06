import Goldbach.DoubleSieve5PiecesFactors
import Goldbach.DoubleSieve5PiecesIntervals

/-! Convert the frozen labelled score into a single-divisor column and ordered
prime–cofactor–cofactor columns. -/

namespace Goldbach.DS5Pieces
open Finset DS5Plan
open scoped Classical
noncomputable section

def relativeCell (g : Layout) (n d : ℕ) : ℕ := g.floor (Real.log d / Real.log n)

def ordinaryMark (g : Layout) (τ : Table) (n d : ℕ) : ℤ :=
  if 2 * relativeCell g n d < g.H + g.L₀ then
    let k := d.primeFactorsList.length
    let step := if k = 1 then 1 else if k = 2 then g.pairStep else g.oldStep
    τ.coeff (.I ((d.primeFactorsList.map fun q =>
      g.L₀ + (relativeCell g n q - g.L₀) / step * step).insertionSort (· ≤ ·)))
  else 0

def markedPrimes (g : Layout) (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p => g.admit (relativeCell g n p)

def bandMark (g : Layout) (τ : Table) (n p u : ℕ) : ℤ :=
  let f := relativeCell g n u
  if g.H / 4 ≤ f ∧ f < g.H / 2 then
    τ.coeff (.B (g.primeBucket (relativeCell g n p)) (g.groupBucket f))
  else 0

def jointMark (g : Layout) (τ : Table) (n p u v : ℕ) : ℤ :=
  let f := relativeCell g n u
  let f' := relativeCell g n v
  let b := g.groupBucket f
  let b' := g.groupBucket f'
  if 1 < v ∧ g.H / 4 ≤ min f f' ∧ max f f' < 3 * g.H / 5 then
    τ.coeff (.J (g.primeBucket (relativeCell g n p)) (min b b') (max b b'))
  else 0

private def labelY (n : ℕ) (i : PrimeLabel n) : ℝ :=
  Real.log (labelPrime n i) / Real.log n

private def markedLabels (g : Layout) (n : ℕ) : Finset (PrimeLabel n) :=
  univ.filter fun i => g.admit (relativeCell g n (labelPrime n i))

private theorem label_cell (g : Layout) (n : ℕ) (s : Finset (PrimeLabel n)) :
    groupFloor g (labelY n) s = relativeCell g n (labelProduct n s) :=
  groupFloor_labelProduct g n s

private theorem sort_map_of_perm {l l' : List ℕ} (h : l.Perm l') (f : ℕ → ℕ) :
    (l.map f).insertionSort (· ≤ ·) = (l'.map f).insertionSort (· ≤ ·) := by
  exact ((List.perm_insertionSort (· ≤ ·) (l.map f)).trans
    ((h.map f).trans (List.perm_insertionSort (· ≤ ·) (l'.map f)).symm)).eq_of_pairwise'
      (List.pairwise_insertionSort (· ≤ ·) _) (List.pairwise_insertionSort (· ≤ ·) _)

private theorem proper_groups_image {n : ℕ} (hn : Squarefree n) :
    (properGroups : Finset (Finset (PrimeLabel n))).image (labelProduct n) =
      n.divisors.filter fun d => 1 < d ∧ d < n := by
  have hAll := labelProduct_divisors hn univ
  rw [labelProduct_univ hn] at hAll
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn.ne_zero
  ext d
  simp only [mem_image, mem_filter, properGroups, mem_powerset, subset_univ, true_and]
  constructor
  · rintro ⟨s, ⟨hse, hsu⟩, rfl⟩
    have hd : labelProduct n s ∈ n.divisors := hAll ▸
      mem_image.mpr ⟨s, mem_powerset.mpr (subset_univ _), rfl⟩
    have hpos := labelProduct_pos n s
    have hne1 : labelProduct n s ≠ 1 := fun he =>
      hse.ne_empty ((labelProduct_eq_one_iff hn s).mp he)
    have hne2 : labelProduct n s ≠ n := fun he =>
      hsu (labelProduct_injective hn (he.trans (labelProduct_univ hn).symm))
    have hle := Nat.le_of_dvd hn0 (Nat.dvd_of_mem_divisors hd)
    exact ⟨hd, by omega, by omega⟩
  · rintro ⟨hd, h1, h2⟩
    obtain ⟨s, hs, rfl⟩ := mem_image.mp (hAll.symm ▸ hd)
    refine ⟨s, ⟨nonempty_iff_ne_empty.mpr ?_, ?_⟩, rfl⟩
    · rintro rfl
      simp [labelProduct] at h1
    · rintro rfl
      exact h2.ne (labelProduct_univ hn)

private theorem old_group_eq {n : ℕ} (hn : Squarefree n) (g : Layout) (τ : Table)
    (s : Finset (PrimeLabel n)) :
    (if 2 * groupFloor g (labelY n) s < g.H + g.L₀ then
        let step := if s.card = 1 then 1 else if s.card = 2 then g.pairStep else g.oldStep
        τ.coeff (.I ((s.toList.map fun i =>
          g.L₀ + (g.floor (labelY n i) - g.L₀) / step * step).insertionSort (· ≤ ·)))
      else 0) = ordinaryMark g τ n (labelProduct n s) := by
  have hperm := labelProduct_primeFactorsList hn s
  have hlen : (labelProduct n s).primeFactorsList.length = s.card := by
    simpa using hperm.length_eq.symm
  rw [ordinaryMark, hlen, label_cell]
  by_cases h : 2 * relativeCell g n (labelProduct n s) < g.H + g.L₀
  · simp only [if_pos h]
    let step := if s.card = 1 then 1 else if s.card = 2 then g.pairStep else g.oldStep
    let f := fun q => g.L₀ + (relativeCell g n q - g.L₀) / step * step
    have hs := sort_map_of_perm hperm f
    rw [List.map_map] at hs
    exact congrArg (fun l => τ.coeff (.I l)) hs
  · simp only [if_neg h]

/-- The old contribution uses the exact divisor cell before selecting the bucketed key. -/
theorem old_columns_of_score {n : ℕ} (hn : Squarefree n) (g : Layout) (τ : Table) :
    (∑ s ∈ (properGroups : Finset (Finset (PrimeLabel n))),
      if 2 * groupFloor g (labelY n) s < g.H + g.L₀ then
        let step := if s.card = 1 then 1 else if s.card = 2 then g.pairStep else g.oldStep
        τ.coeff (.I ((s.toList.map fun i =>
          g.L₀ + (g.floor (labelY n i) - g.L₀) / step * step).insertionSort (· ≤ ·)))
      else 0) =
      ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n), ordinaryMark g τ n d := by
  simp_rw [old_group_eq hn]
  rw [← proper_groups_image hn, sum_image (fun _ _ _ _ he => labelProduct_injective hn he)]

private theorem marked_map {n : ℕ} (hn : Squarefree n) (g : Layout) :
    (markedLabels g n).map (labelEmbedding hn) = markedPrimes g n := by
  ext p
  have hp : p ∈ n.primeFactors ↔ ∃ i : PrimeLabel n, labelPrime n i = p := by
    rw [← labelEmbedding_univ hn, mem_map]
    simp only [mem_univ, true_and]
    rfl
  simp only [markedLabels, markedPrimes, mem_map, mem_filter, mem_univ, true_and, hp]
  constructor
  · rintro ⟨i, hi, he⟩
    change labelPrime n i = p at he
    exact ⟨⟨i, he⟩, he ▸ hi⟩
  · rintro ⟨⟨i, rfl⟩, hi⟩
    exact ⟨i, hi, rfl⟩

private theorem marked_group_sum {R : Type*} [AddCommMonoid R] {n : ℕ} (i : PrimeLabel n)
    (F : Finset (PrimeLabel n) → R) (hF : F ∅ = 0) :
    (∑ s ∈ (properGroups : Finset (Finset (PrimeLabel n))), if i ∉ s then F s else 0) =
      ∑ s ∈ (univ.erase i).powerset, F s := by
  let S := (univ : Finset (PrimeLabel n)).erase i
  have hset : (properGroups.filter fun s : Finset (PrimeLabel n) => i ∉ s) =
      S.powerset.erase ∅ := by
    ext s
    simp only [S, properGroups, mem_filter, mem_powerset, mem_erase, subset_univ, true_and,
      nonempty_iff_ne_empty, subset_erase]
    have h : s = univ → i ∈ s := fun he => he.symm ▸ mem_univ i
    tauto
  rw [← sum_filter, hset]
  apply sum_subset (erase_subset _ _)
  intro s hs hns
  have he : s = ∅ := by
    by_contra hne
    exact hns (mem_erase.mpr ⟨hne, hs⟩)
  rwa [he]

private theorem band_by_divisor {n : ℕ} (hn : Squarefree n) (g : Layout) (τ : Table)
    (hg : 0 < g.H / 4) (i : PrimeLabel n) :
    (∑ s ∈ (properGroups : Finset (Finset (PrimeLabel n))),
      if i ∉ s ∧ g.H / 4 ≤ groupFloor g (labelY n) s ∧ groupFloor g (labelY n) s < g.H / 2 then
        τ.coeff (.B (g.primeBucket (relativeCell g n (labelPrime n i)))
          (g.groupBucket (groupFloor g (labelY n) s))) else 0) =
      ∑ u ∈ (n / labelPrime n i).divisors, bandMark g τ n (labelPrime n i) u := by
  let F := fun s => bandMark g τ n (labelPrime n i) (labelProduct n s)
  have hF : F ∅ = 0 := by
    simp [F, labelProduct, bandMark, relativeCell, Layout.floor, not_le_of_gt hg]
  calc
    _ = ∑ s ∈ (properGroups : Finset (Finset (PrimeLabel n))), if i ∉ s then F s else 0 := by
      refine sum_congr rfl fun s _ => ?_
      rw [label_cell]
      by_cases h : i ∉ s <;> simp [F, bandMark, h]
    _ = ∑ s ∈ (univ.erase i).powerset, F s := marked_group_sum i F hF
    _ = _ := by
      rw [show F = (fun s => bandMark g τ n (labelPrime n i) (labelProduct n s)) by rfl,
        sum_labelProduct_divisors hn, labelProduct_erase hn]

private theorem joint_by_divisor {n : ℕ} (hn : Squarefree n) (g : Layout) (τ : Table)
    (hg : 0 < g.H / 4) (i : PrimeLabel n) :
    (∑ s ∈ (properGroups : Finset (Finset (PrimeLabel n))),
      let z := (univ : Finset (PrimeLabel n)) \ insert i s
      let f := groupFloor g (labelY n)
      let u := g.groupBucket (f s)
      let v := g.groupBucket (f z)
      if i ∉ s ∧ z.Nonempty ∧ g.H / 4 ≤ min (f s) (f z) ∧ max (f s) (f z) < 3 * g.H / 5 then
        τ.coeff (.J (g.primeBucket (relativeCell g n (labelPrime n i))) (min u v) (max u v)) else 0) =
      ∑ u ∈ (n / labelPrime n i).divisors,
        jointMark g τ n (labelPrime n i) u (n / labelPrime n i / u) := by
  let S := (univ : Finset (PrimeLabel n)).erase i
  let F := fun s => jointMark g τ n (labelPrime n i) (labelProduct n s) (labelProduct n (S \ s))
  have hF : F ∅ = 0 := by
    simp [F, jointMark, relativeCell, labelProduct, Layout.floor, not_le_of_gt hg]
  have hset (s : Finset (PrimeLabel n)) : (univ : Finset (PrimeLabel n)) \ insert i s = S \ s := by
    ext j
    simp only [S, mem_sdiff, mem_univ, mem_insert, mem_erase, true_and]
    tauto
  have hne (T : Finset (PrimeLabel n)) : T.Nonempty ↔ 1 < labelProduct n T := by
    have hpos := labelProduct_pos n T
    rw [nonempty_iff_ne_empty]
    exact (not_congr (labelProduct_eq_one_iff hn T).symm).trans (by omega)
  calc
    _ = ∑ s ∈ (properGroups : Finset (Finset (PrimeLabel n))), if i ∉ s then F s else 0 := by
      refine sum_congr rfl fun s _ => ?_
      dsimp only
      simp only [hset, label_cell, hne]
      by_cases h : i ∉ s <;> simp [F, jointMark, h]
    _ = ∑ s ∈ S.powerset, F s := marked_group_sum i F hF
    _ = ∑ s ∈ S.powerset, jointMark g τ n (labelPrime n i) (labelProduct n s)
          (n / labelPrime n i / labelProduct n s) := by
      refine sum_congr rfl fun s hs => ?_
      dsimp only [F]
      rw [labelProduct_sdiff (mem_powerset.mp hs),
        show labelProduct n S = n / labelPrime n i from labelProduct_erase hn i]
    _ = _ := by
      have he := sum_labelProduct_divisors hn S
        (fun u => jointMark g τ n (labelPrime n i) u (n / labelPrime n i / u))
      rwa [show labelProduct n S = n / labelPrime n i from labelProduct_erase hn i] at he

private theorem direct_by_divisor {n : ℕ} (hn : Squarefree n) (g : Layout) (τ : Table)
    (i : PrimeLabel n) :
    (2 : ℤ) ^ (n.primeFactorsList.length - 1) * τ.coeff (.D (relativeCell g n (labelPrime n i))) =
      ∑ _u ∈ (n / labelPrime n i).divisors, τ.coeff (.D (relativeCell g n (labelPrime n i))) := by
  rw [sum_const, nsmul_eq_mul, ← labelProduct_erase hn, labelProduct_card_divisors hn,
    card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

/-- Exact sum over ordered factorizations, before restoring the physical log scale. -/
def scoreByDivisors (g : Layout) (τ : Table) (n : ℕ) : ℝ :=
  let old := ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n), ordinaryMark g τ n d
  let direct := ∑ p ∈ markedPrimes g n, ∑ _u ∈ (n / p).divisors, τ.coeff (.D (relativeCell g n p))
  let bands := ∑ p ∈ markedPrimes g n, ∑ u ∈ (n / p).divisors, bandMark g τ n p u
  let joint := ∑ p ∈ markedPrimes g n, ∑ u ∈ (n / p).divisors, jointMark g τ n p u (n / p / u)
  (((τ.constant + old + direct + bands : ℤ) : ℝ) + (joint : ℝ) / 2) / 10 ^ 8

/-- The D column includes the unit cofactors and the J sum keeps both orientations
with the exact factor one half. -/
theorem score_eq_scoreByDivisors {n : ℕ} (hn : Squarefree n) (g : Layout) (τ : Table)
    (hg : 0 < g.H / 4) :
    score g τ (fun i : PrimeLabel n => Real.log (n.primeFactorsList.get i) / Real.log n) =
      scoreByDivisors g τ n := by
  change score g τ (labelY n) = _
  unfold score scoreByDivisors
  dsimp only
  rw [old_columns_of_score hn, ← marked_map hn g]
  simp only [sum_map]
  change (((τ.constant + _ +
    (∑ i ∈ markedLabels g n, (2 : ℤ) ^ (n.primeFactorsList.length - 1) *
      τ.coeff (.D (relativeCell g n (labelPrime n i)))) + _ : ℤ) : ℝ) + _ / 2) / 10 ^ 8 = _
  have hD := sum_congr (rfl : markedLabels g n = markedLabels g n)
    (fun i _ => direct_by_divisor hn g τ i)
  have hB := sum_congr (rfl : markedLabels g n = markedLabels g n)
    (fun i _ => band_by_divisor hn g τ hg i)
  have hJ := sum_congr (rfl : markedLabels g n = markedLabels g n)
    (fun i _ => joint_by_divisor hn g τ hg i)
  erw [hD, hB, hJ]
  rfl

end
end Goldbach.DS5Pieces
