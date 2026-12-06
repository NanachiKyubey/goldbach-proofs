import Goldbach.DoubleSieve7PieceBins
import Goldbach.DoubleSieve6ProfilesScore
import Batteries.Tactic.OpenPrivate

/-! Geometry grids retain the score walls and permit the DS6 profile lemmas.
The actual table is evaluated on its own grid. -/

namespace Goldbach.DS7

open Finset DS6
open DS6.Finite
open DS5Score (Lanes)
open scoped Classical

noncomputable section

open private binCode_eq bin_monotone side_proper cellList_eq
  from Goldbach.DoubleSieve6Score
open private tagBelow tag_comparisons Table.toNatTable Table.toNatTable_table
  from Goldbach.DoubleSieve6ProfilesScore

private theorem eval_score_of_walls {k : ℕ} (g : DS6.Grid)
    (hTypeI : g.typeILimit ∈ g.groupKnots) (hAggregate : ∀ b ∈ g.aggregateKnots, b ∈ g.groupKnots)
    (hSide : ∀ b ∈ g.sideKnots, b ∈ g.groupKnots) (D : NatTable)
    (below : Finset (Fin k) → ℕ → Bool) (u : Fin k → ℝ) (h : Comparisons g below u) :
    ((eval g D below).value : ℝ) / (2 * D.scale) = D.table.score g (.composite k u) := by
  classical
  have hcell (i : Fin k) : binCode (below {i}) g.primeKnots - 1 = g.primeCell (u i) := by
    rw [Grid.primeCell, binCode_eq g _ _ (u i) fun b hb => h.singleton i b (List.mem_cons_of_mem _ hb)]
  have hmarked : (univ.filter fun i => below {i} g.shortLimit) =
      univ.filter (fun i => g.denominator * u i < (g.shortLimit : ℝ)) := by
    ext i
    simpa only [Finset.mem_filter, mem_univ, true_and] using h.singleton i g.shortLimit (by simp)
  let w := fun s : Finset (Fin k) => ∑ i ∈ s, u i
  have hbin (s : Finset (Fin k)) (hs : s ∈ DS5Plan.properGroups) (walls : List ℕ)
      (hw : ∀ b ∈ walls, b ∈ g.groupKnots) : binCode (below s) walls = g.bin walls (w s) :=
    binCode_eq g _ _ _ fun b hb => h.proper s hs b (hw b hb)
  have hOld : (∑ s ∈ DS5Plan.properGroups,
      (if below s g.typeILimit then
        D.coeff (.typeI (cellList s fun i => binCode (below {i}) g.primeKnots - 1)
          (if s.card = 1 ∨ g.aggregateKnots = [] then none else some (binCode (below s) g.aggregateKnots)))
        else ⟨0, 0⟩).value) =
      ∑ s ∈ DS5Plan.properGroups,
        if g.denominator * w s < (g.typeILimit : ℝ) then
          D.table.coeff (.typeI ((s.toList.map fun i => g.primeCell (u i)).insertionSort (· ≤ ·))
            (if s.card = 1 ∨ g.aggregateKnots = [] then none else some (g.bin g.aggregateKnots (w s))))
        else 0 := by
    apply sum_congr rfl
    intro s hs
    rw [hbin s hs _ hAggregate]
    have hp := h.proper s hs _ hTypeI
    change _ ↔ g.denominator * w s < (g.typeILimit : ℝ) at hp
    by_cases ha : below s g.typeILimit = true
    · simp [ha, hp.mp ha, hcell, cellList_eq]
    · simp [ha, mt hp.mpr ha, Lanes.value]
  let splitValue := fun (i : Fin k) (s : Finset (Fin k)) =>
    let a := w s
    let b := w (univ.erase i \ s)
    D.table.coeff (.split (g.primeCell (u i)) (g.bin g.sideKnots (min a b)) none) +
      D.table.coeff (.split (g.primeCell (u i)) (g.bin g.sideKnots (min a b))
        (some (g.bin g.sideKnots (max a b))))
  have hSplit (i : Fin k) (s : Finset (Fin k)) (hs : s ∈ sides i) :
      (splitTerm g D below (binCode (below {i}) g.primeKnots - 1) i s).value = splitValue i s := by
    simp only [splitTerm, splitValue, Lanes.value_add, hcell, coeff_value]
    rw [hbin s (side_proper hs).1 _ hSide, hbin _ (side_proper hs).2 _ hSide]
    rw [(bin_monotone g _).map_min, (bin_monotone g _).map_max]
  have hSplits : (∑ i ∈ univ.filter (fun i => g.denominator * u i < (g.shortLimit : ℝ)),
      ∑ s ∈ sides i, (splitTerm g D below (binCode (below {i}) g.primeKnots - 1) i s).value) =
      ∑ i ∈ univ.filter (fun i => g.denominator * u i < (g.shortLimit : ℝ)),
        ∑ s ∈ sides i, splitValue i s :=
    sum_congr rfl fun i _ => sum_congr rfl fun s hs => hSplit i s hs
  simp only [eval, Table.score, show D.table.scale = D.scale from rfl, Lanes.value_add, Lanes.value_scale,
    sumLanes_value, hmarked]
  rw [hOld, hSplits]
  simp only [hcell, coeff_value, sides, splitValue, w]
  push_cast
  ring


/-- A short gate above roughness is moved into the list of singleton walls.
The original roughness remains the first knot. -/
def geometryGrid (g : DS6.Grid) (z : ℕ) : DS6.Grid :=
  { g with
    shortLimit := min z g.rough
    primeKnots := g.rough :: ((insert z g.primeKnots.toFinset).filter (g.rough < ·)).sort }

private theorem rough_le_of_prime {g : DS6.Grid} {t : ℚ} (hg : Grid.Valid g t)
    {b : ℕ} (hb : b ∈ g.primeKnots) : g.rough ≤ b := by
  cases h : g.primeKnots with
  | nil => simp [h] at hb
  | cons a l =>
    have ha : a = g.rough := by simpa [h] using hg.first_prime
    have horder := List.pairwise_cons.mp (h ▸ hg.prime_order)
    rw [h, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ha.ge
    · exact ha.ge.trans (horder.1 _ hb).le

theorem short_le_denominator {g : DS6.Grid} {t : ℚ} (hg : Grid.Valid g t) :
    g.shortLimit ≤ g.denominator := by
  have h : (0 : ℚ) < g.denominator := by exact_mod_cast hg.denominator_pos
  have hs := (div_le_iff₀ h).mp (hg.short.trans (by norm_num : (1 / 4 : ℚ) ≤ 1))
  exact_mod_cast (by simpa using hs : (g.shortLimit : ℚ) ≤ g.denominator)

theorem geometryGrid_valid {g : DS6.Grid} {t : ℚ} (hg : Grid.Valid g t)
    (ht : t ≤ 1 / 6) {z : ℕ} (hz : z ≤ g.denominator) : (geometryGrid g z).Valid t := by
  have hcut : ((min z g.rough : ℕ) : ℚ) / g.denominator ≤ 1 / 8 + t / 4 :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) (by positivity)).trans
      (typeIGrid_valid hg ht).short
  refine ⟨hg.denominator_pos, hg.exponent_eq, hg.typeI, hcut, ?_, hg.group_order,
    hg.aggregate_order, hg.side_order, rfl, ?_, hg.typeI_wall, Or.inl (min_le_right _ _),
    hg.aggregate_walls, hg.side_walls⟩
  · let S := (insert z g.primeKnots.toFinset).filter (g.rough < ·)
    change (g.rough :: S.sort).Pairwise (· < ·)
    exact List.pairwise_cons.mpr
      ⟨fun b hb => (mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hb)).2,
        (Finset.pairwise_sort S (· ≤ ·)).sortedLE.sortedLT_of_nodup (Finset.sort_nodup _ _) |>.pairwise⟩
  · intro b hb
    change b ∈ (g.rough :: _) ++ g.groupKnots at hb
    rcases List.mem_append.mp hb with hp | hGroup
    · rcases List.mem_cons.mp hp with rfl | hp
      · have hr : g.rough ∈ g.primeKnots := by
          cases hp : g.primeKnots with
          | nil => have h := hg.first_prime; simp [hp] at h
          | cons a l => simp [show a = g.rough by simpa [hp] using hg.first_prime]
        exact hg.knots_le _ (List.mem_append_left _ hr)
      · rcases mem_insert.mp (mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hp)).1 with rfl | hp
        · exact hz
        · exact hg.knots_le _ (List.mem_append_left _ (List.mem_toFinset.mp hp))
    · exact hg.knots_le _ (List.mem_append_right _ hGroup)

theorem geometryGrid_prime_mem {g : DS6.Grid} {t : ℚ} (hg : Grid.Valid g t) (z : ℕ)
    {b : ℕ} (hb : b ∈ g.primeKnots) : b ∈ (geometryGrid g z).primeKnots := by
  rcases (rough_le_of_prime hg hb).eq_or_lt with he | hl
  · exact List.mem_cons.mpr (Or.inl he.symm)
  · exact List.mem_cons_of_mem _ ((Finset.mem_sort (· ≤ ·)).mpr
      (mem_filter.mpr ⟨mem_insert_of_mem (List.mem_toFinset.mpr hb), hl⟩))

theorem geometryGrid_singleton_mem (g : DS6.Grid) (z : ℕ) :
    z ∈ (geometryGrid g z).shortLimit :: (geometryGrid g z).primeKnots := by
  by_cases h : z ≤ g.rough
  · simp [geometryGrid, min_eq_left h]
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((Finset.mem_sort (· ≤ ·)).mpr
      (mem_filter.mpr ⟨mem_insert_self _ _, lt_of_not_ge h⟩)))

theorem geometryGrid_openType {g : DS6.Grid} {t : ℚ} (hg : Grid.Valid g t)
    {u : RoughType} (hu : (geometryGrid g g.shortLimit).openType u) : g.openType u := by
  cases u with
  | prime => trivial
  | composite k v =>
    rcases hu with ⟨hk, hm, hs, hr, hp, hG⟩
    refine ⟨hk, hm, hs, hr, fun i b hb => hp i b ?_, hG⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact geometryGrid_singleton_mem _ _
    · exact List.mem_cons_of_mem _ (geometryGrid_prime_mem hg _ hb)

private theorem table_chamberScore_of_gate {g : DS6.Grid} {t : ℚ} (hg : Grid.Valid g t)
    (z : ℕ) (D : Table) :
    ChamberScore (geometryGrid g z) (D.score { g with shortLimit := z }) := by
  intro k u v hTag
  let a : DS6.Grid := {g with shortLimit := z}
  let G := geometryGrid g z
  let b := tagBelow G (G.chamberTag u)
  have hu := tag_comparisons G u
  have hv := tag_comparisons G v
  rw [← hTag] at hv
  have transfer (w : Fin k → ℝ) (h : Comparisons G b w) : Comparisons a b w := by
    refine ⟨fun i c hc => h.singleton i c ?_, fun S hS c hc => h.proper S hS c hc⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact geometryGrid_singleton_mem _ _
    · exact List.mem_cons_of_mem _ (geometryGrid_prime_mem hg _ hc)
  have hU := eval_score_of_walls a hg.typeI_wall hg.aggregate_walls hg.side_walls (Table.toNatTable D) b u
    (transfer u hu)
  have hV := eval_score_of_walls a hg.typeI_wall hg.aggregate_walls hg.side_walls (Table.toNatTable D) b v
    (transfer v hv)
  rw [Table.toNatTable_table] at hU hV
  exact hU.symm.trans hV

theorem table_chamberScore {g : DS6.Grid} {t : ℚ} (hg : Grid.Valid g t) (D : Table) :
    ChamberScore (geometryGrid g g.shortLimit) (D.score g) := by
  cases g
  exact table_chamberScore_of_gate hg _ D

def trimGeometry (N : ℕ) (g : DS6.Grid) : DS6.Grid :=
  geometryGrid (scaleGrid N g) (trimGrid N g).shortLimit

theorem trimGeometry_valid {N : ℕ} (hN : 0 < N) {g : DS6.Grid} {t : ℚ}
    (hg : Grid.Valid g t) (ht : t ≤ 1 / 6) : (trimGeometry N g).Valid t := by
  have hS := scaleGrid_valid hN hg
  exact geometryGrid_valid hS ht ((Nat.sub_le _ _).trans (short_le_denominator hS))

theorem trimGrid_chamberScore {N : ℕ} (hN : 0 < N) {g : DS6.Grid} {t : ℚ}
    (hg : Grid.Valid g t) (D : Table) :
    ChamberScore (trimGeometry N g) (D.score (trimGrid N g)) :=
  table_chamberScore_of_gate (scaleGrid_valid hN hg) _ D

end

end Goldbach.DS7
