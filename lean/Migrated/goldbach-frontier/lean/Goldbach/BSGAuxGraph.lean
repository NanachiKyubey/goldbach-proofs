import Goldbach.Defs4

/-! # Dependent random choice for finite relations -/

namespace Goldbach.BSG

open Finset

variable {α : Type*}

/-- Right vertices joined to both `x` and `y` by the relation `R`. -/
def commonNeighbors (A : Finset α) (R : α → α → Prop) [DecidableRel R] (x y : α) : Finset α :=
  A.filter (fun z => R x z ∧ R y z)

private def badPairs (U : Finset α) (P : α → α → Prop) [DecidableRel P] : Finset (α × α) :=
  (U ×ˢ U).filter (fun p => ¬ P p.1 p.2)

/-- If at most one eighth of the ordered pairs are bad, keep the vertices with at most a
quarter of their partners bad. Any two retained vertices share at least half of their partners. -/
private theorem thinBadPairs [DecidableEq α] (U : Finset α) (P : α → α → Prop) [DecidableRel P]
    (hU : U.Nonempty) (hbad : 8 * ((badPairs U P).card : ℝ) ≤ (U.card : ℝ) ^ 2) :
    ∃ B ⊆ U, (U.card : ℝ) ≤ 2 * (B.card : ℝ) ∧
      ∀ x ∈ B, ∀ y ∈ B, (U.card : ℝ) ≤ 2 * ((U.filter (fun z => P x z ∧ P y z)).card : ℝ) := by
  let badDegree (x : α) : ℝ := (U.filter (fun y => ¬ P x y)).card
  let keep (x : α) : Prop := 4 * badDegree x ≤ (U.card : ℝ)
  let B := U.filter keep
  let T := U.filter (fun x => ¬ keep x)
  have hUpos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hU.card_pos
  have hrows : (∑ x ∈ U, badDegree x) = ((badPairs U P).card : ℝ) := by
    unfold badDegree badPairs
    norm_cast
    simp only [card_eq_sum_ones, sum_filter, sum_product]
  have hT : (U.card : ℝ) * T.card ≤ 4 * ((badPairs U P).card : ℝ) := by
    calc
      _ = ∑ _ ∈ T, (U.card : ℝ) := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ T, 4 * badDegree x := sum_le_sum fun x hx =>
        (lt_of_not_ge (mem_filter.mp hx).2).le
      _ ≤ ∑ x ∈ U, 4 * badDegree x :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => by
          unfold badDegree
          positivity
      _ = _ := by rw [← mul_sum, hrows]
  have hThalf : 2 * (T.card : ℝ) ≤ U.card := by
    apply le_of_mul_le_mul_right ?_ hUpos
    linarith only [hT, hbad]
  have hpartition : (B.card : ℝ) + T.card = U.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := U) keep
  refine ⟨B, filter_subset _ _, by linarith only [hpartition, hThalf], ?_⟩
  intro x hx y hy
  have hx' : 4 * badDegree x ≤ (U.card : ℝ) := (mem_filter.mp hx).2
  have hy' : 4 * badDegree y ≤ (U.card : ℝ) := (mem_filter.mp hy).2
  let C := U.filter (fun z => P x z ∧ P y z)
  let D := U.filter (fun z => ¬ (P x z ∧ P y z))
  have hCD : (C.card : ℝ) + D.card = U.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := U) (fun z => P x z ∧ P y z)
  have hD : (D.card : ℝ) ≤ badDegree x + badDegree y := by
    have heq : D = U.filter (fun z => ¬ P x z) ∪ U.filter (fun z => ¬ P y z) := by
      ext z
      simp only [D, mem_filter, mem_union]
      tauto
    rw [heq]
    unfold badDegree
    exact_mod_cast card_union_le (U.filter (fun z => ¬ P x z)) (U.filter (fun z => ¬ P y z))
  change (U.card : ℝ) ≤ 2 * C.card
  linarith only [hCD, hD, hx', hy']

/-- Averaging a squared degree with a penalty for bad pairs yields a large right-vertex
neighborhood with few pairs of small common degree. -/
private theorem existsDenseNeighborhood (A : Finset α) (R : α → α → Prop) [DecidableRel R]
    {L : ℝ} (hA : A.Nonempty) (hL : 0 < L)
    (hdense : (A.card : ℝ) ^ 2 ≤ L * (((A ×ˢ A).filter (fun p => R p.1 p.2)).card : ℝ)) :
    ∃ U ⊆ A, (A.card : ℝ) ≤ 2 * L ^ 2 * (U.card : ℝ) ∧
      8 * ((badPairs U (fun x y =>
        (A.card : ℝ) ≤ 16 * L ^ 2 * ((commonNeighbors A R x y).card : ℝ))).card : ℝ) ≤
          (U.card : ℝ) ^ 2 := by
  let n : ℝ := A.card
  let U (z : α) := A.filter (fun x => R x z)
  let d (z : α) : ℝ := (U z).card
  let P (x y : α) : Prop := n ≤ 16 * L ^ 2 * ((commonNeighbors A R x y).card : ℝ)
  let bad (z : α) : ℝ := (badPairs (U z) P).card
  let score (z : α) : ℝ := L ^ 2 * d z ^ 2 - (8 * L ^ 2) * bad z
  have hn : 0 < n := Nat.cast_pos.mpr hA.card_pos
  have hDegrees : (∑ z ∈ A, d z) = (((A ×ˢ A).filter (fun p => R p.1 p.2)).card : ℝ) := by
    unfold d U
    norm_cast
    simp only [card_eq_sum_ones, sum_filter, sum_product_right]
  have hcs : (∑ z ∈ A, d z) ^ 2 ≤ n * (∑ z ∈ A, d z ^ 2) := by
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, n] using
      sum_mul_sq_le_sq_mul_sq (R := ℝ) A (fun _ => 1) d
  have hSq : n ^ 3 ≤ L ^ 2 * (∑ z ∈ A, d z ^ 2) := by
    apply le_of_mul_le_mul_left ?_ hn
    calc
      n * n ^ 3 = (n ^ 2) ^ 2 := by ring
      _ ≤ (L * (∑ z ∈ A, d z)) ^ 2 := by
        rw [hDegrees]
        exact pow_le_pow_left₀ (sq_nonneg _) hdense _
      _ = L ^ 2 * (∑ z ∈ A, d z) ^ 2 := by rw [mul_pow]
      _ ≤ L ^ 2 * (n * (∑ z ∈ A, d z ^ 2)) := mul_le_mul_of_nonneg_left hcs (sq_nonneg L)
      _ = n * (L ^ 2 * (∑ z ∈ A, d z ^ 2)) := by ring
  have hBadAt (z : α) : badPairs (U z) P =
      (badPairs A P).filter (fun p => R p.1 z ∧ R p.2 z) := by
    ext p
    simp only [badPairs, U, mem_filter, mem_product]
    tauto
  have hBadSum : (∑ z ∈ A, bad z) =
      ∑ p ∈ badPairs A P, ((commonNeighbors A R p.1 p.2).card : ℝ) := by
    simp_rw [bad, hBadAt]
    unfold commonNeighbors
    norm_cast
    exact (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := badPairs A P) (t := A) (fun p z => R p.1 z ∧ R p.2 z)).symm
  have hBadCount : ((badPairs A P).card : ℝ) ≤ n ^ 2 := by
    change ((badPairs A P).card : ℝ) ≤ (A.card : ℝ) ^ 2
    norm_cast
    simpa only [badPairs, card_product, pow_two] using
      card_filter_le (A ×ˢ A) (fun p => ¬ P p.1 p.2)
  have hBad : (16 * L ^ 2) * (∑ z ∈ A, bad z) ≤ n ^ 3 := by
    rw [hBadSum, mul_sum]
    calc
      _ ≤ ∑ _ ∈ badPairs A P, n := sum_le_sum fun p hp =>
        (lt_of_not_ge (mem_filter.mp hp).2).le
      _ = ((badPairs A P).card : ℝ) * n := by simp [nsmul_eq_mul]
      _ ≤ n ^ 2 * n := mul_le_mul_of_nonneg_right hBadCount hn.le
      _ = n ^ 3 := by ring
  have hScore : (∑ _ ∈ A, n ^ 2 / 2) ≤ ∑ z ∈ A, score z := by
    simp only [score, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    change n * (n ^ 2 / 2) ≤ _
    linarith only [hSq, hBad]
  obtain ⟨z, _, hz⟩ := exists_le_of_sum_le hA hScore
  change n ^ 2 / 2 ≤ L ^ 2 * d z ^ 2 - (8 * L ^ 2) * bad z at hz
  have hgain : n ^ 2 ≤ 2 * L ^ 2 * d z ^ 2 := by
    have hnonneg : 0 ≤ (8 * L ^ 2) * bad z := by
      unfold bad
      positivity
    linarith only [hz, hnonneg]
  have hdeg : d z ≤ n := Nat.cast_le.mpr (card_filter_le A (fun x => R x z))
  have hsize : n ≤ 2 * L ^ 2 * d z := by
    apply le_of_mul_le_mul_left ?_ hn
    calc
      n * n = n ^ 2 := by rw [pow_two]
      _ ≤ 2 * L ^ 2 * d z ^ 2 := hgain
      _ = (2 * L ^ 2 * d z) * d z := by ring
      _ ≤ (2 * L ^ 2 * d z) * n := by
        apply mul_le_mul_of_nonneg_left hdeg
        unfold d
        positivity
      _ = _ := mul_comm _ _
  refine ⟨U z, filter_subset _ _, hsize, ?_⟩
  change 8 * bad z ≤ d z ^ 2
  apply le_of_mul_le_mul_left ?_ (pow_pos hL 2)
  linarith only [hz, show 0 ≤ n ^ 2 / 2 by positivity]

/-- A dense relation has a large subset `B` whose pairs share many partners in `U`.
Each partner has many common right neighbors with each of the two vertices. -/
theorem denseRelation [DecidableEq α] (A : Finset α) (R : α → α → Prop) [DecidableRel R]
    {L : ℝ} (hA : A.Nonempty) (hL : 0 < L)
    (hdense : (A.card : ℝ) ^ 2 ≤ L * (((A ×ˢ A).filter (fun p => R p.1 p.2)).card : ℝ)) :
    ∃ U ⊆ A, ∃ B ⊆ U,
      (A.card : ℝ) ≤ 2 * L ^ 2 * (U.card : ℝ) ∧ (U.card : ℝ) ≤ 2 * (B.card : ℝ) ∧
      ∀ x ∈ B, ∀ y ∈ B, (U.card : ℝ) ≤ 2 * ((U.filter (fun z =>
        (A.card : ℝ) ≤ 16 * L ^ 2 * ((commonNeighbors A R x z).card : ℝ) ∧
        (A.card : ℝ) ≤ 16 * L ^ 2 * ((commonNeighbors A R y z).card : ℝ))).card : ℝ) := by
  obtain ⟨U, hUA, hUsize, hbad⟩ := existsDenseNeighborhood A R hA hL hdense
  have hU : U.Nonempty := by
    by_contra! hz
    have hzero : (A.card : ℝ) ≤ 0 := by simpa [hz] using hUsize
    exact (not_le_of_gt (Nat.cast_pos.mpr hA.card_pos : (0 : ℝ) < A.card)) hzero
  obtain ⟨B, hBU, hBsize, hgood⟩ := thinBadPairs U _ hU hbad
  exact ⟨U, hUA, B, hBU, hUsize, hBsize, hgood⟩

end Goldbach.BSG
