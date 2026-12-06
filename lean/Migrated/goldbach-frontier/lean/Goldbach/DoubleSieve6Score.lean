import Goldbach.DoubleSieve6Defs
import Goldbach.DoubleSieve5Score

/-! Reflection of grid comparisons and table evaluation. The evaluator returns
an integer numerator in two natural-number lanes at twice the table scale. -/

namespace Goldbach.DS6.Finite

open Finset
open DS5Score (Lanes)

/-- Coordinates in grid units, stored with a common denominator. -/
structure Point (k : ℕ) where
  num : Fin k → ℕ
  den : ℕ

def Point.below {k : ℕ} (p : Point k) (s : Finset (Fin k)) (wall : ℕ) : Bool :=
  decide ((∑ i ∈ s, p.num i) < wall * p.den)

structure NatTable where
  scale : ℕ
  entries : List (Key × Lanes)

def NatTable.coeff (D : NatTable) (b : Key) : Lanes :=
  Lanes.sum (D.entries.map fun entry => if entry.1 = b then entry.2 else ⟨0, 0⟩)

def NatTable.table (D : NatTable) : Table :=
  ⟨D.scale, D.entries.map fun entry => (entry.1, entry.2.value)⟩

open scoped Classical in
@[simp] theorem coeff_value (D : NatTable) (b : Key) : (D.coeff b).value = D.table.coeff b := by
  simp only [NatTable.coeff, NatTable.table, Table.coeff, Lanes.value_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  by_cases h : entry.1 = b <;> simp [h, Lanes.value]

/-- The comparison inputs consumed by the evaluator. Extra group walls
can be supplied with no effect on the evaluated score. -/
structure Comparisons {k : ℕ} (g : Grid) (below : Finset (Fin k) → ℕ → Bool)
    (u : Fin k → ℝ) : Prop where
  singleton : ∀ i b, b ∈ g.shortLimit :: g.primeKnots →
    (below {i} b = true ↔ g.denominator * u i < (b : ℝ))
  proper : ∀ s ∈ DS5Plan.properGroups, ∀ b ∈ g.groupKnots,
    (below s b = true ↔ g.denominator * (∑ i ∈ s, u i) < (b : ℝ))

noncomputable def Point.coordinates {k : ℕ} (g : Grid) (p : Point k) : Fin k → ℝ :=
  fun i => (p.num i : ℝ) / (g.denominator * p.den)

/-- Cross multiplication through positive denominators computes the strict
comparison even for points on a grid wall. -/
theorem Point.below_coordinates {k : ℕ} (g : Grid) (p : Point k)
    (hg : 0 < g.denominator) (hp : 0 < p.den) (s : Finset (Fin k)) (b : ℕ) :
    p.below s b = true ↔ g.denominator * (∑ i ∈ s, p.coordinates g i) < (b : ℝ) := by
  have hG : (0 : ℝ) < g.denominator := by exact_mod_cast hg
  have hP : (0 : ℝ) < p.den := by exact_mod_cast hp
  have he : (g.denominator : ℝ) * (∑ i ∈ s, p.coordinates g i) =
      (↑(∑ i ∈ s, p.num i) : ℝ) / p.den := by
    simp only [Point.coordinates, ← Finset.sum_div, Nat.cast_sum]
    field_simp
  rw [he, div_lt_iff₀ hP, Point.below, decide_eq_true_eq]
  exact_mod_cast Iff.rfl

theorem Point.comparisons {k : ℕ} (g : Grid) (p : Point k)
    (hg : 0 < g.denominator) (hp : 0 < p.den) : Comparisons g p.below (p.coordinates g) where
  singleton i b _ := by simpa using p.below_coordinates g hg hp {i} b
  proper s _ b _ := p.below_coordinates g hg hp s b

def binCode (below : ℕ → Bool) (walls : List ℕ) : ℕ :=
  (walls.filter fun b => !below b).length

private theorem bin_eq (g : Grid) (walls : List ℕ) (u : ℝ) :
    g.bin walls u = (walls.filter fun b : ℕ => decide ((b : ℝ) ≤ g.denominator * u)).length := by
  induction walls with
  | nil => rfl
  | cons wall rest ih =>
    change (List.filter _ ((wall : ℝ) :: (rest : List ℝ))).length = _
    by_cases h : (wall : ℝ) ≤ g.denominator * u <;> simpa [List.filter_cons, h, Grid.bin] using ih

private theorem binCode_eq (g : Grid) (below : ℕ → Bool) (walls : List ℕ) (u : ℝ)
    (h : ∀ b ∈ walls, below b = true ↔ g.denominator * u < (b : ℝ)) :
    binCode below walls = g.bin walls u := by
  rw [bin_eq, binCode]
  apply congrArg List.length
  apply List.filter_congr
  intro b hb
  apply Bool.eq_iff_iff.mpr
  have he := h b hb
  cases h : below b <;> simp_all

private theorem bin_monotone (g : Grid) (walls : List ℕ) : Monotone (g.bin walls) := by
  intro a b hab
  rw [bin_eq, bin_eq]
  induction walls with
  | nil => simp
  | cons v vs ih =>
    by_cases ha : (v : ℝ) ≤ g.denominator * a
    · have hb := ha.trans (mul_le_mul_of_nonneg_left hab (by positivity))
      simpa [List.filter_cons, ha, hb] using ih
    · by_cases hb : (v : ℝ) ≤ g.denominator * b
      · simp [ha, hb]
        exact ih.trans (Nat.le_succ _)
      · simpa [List.filter_cons, ha, hb] using ih

private theorem proper_of {k : ℕ} {s : Finset (Fin k)} (h : s.Nonempty)
    (hne : s ≠ univ) : s ∈ (DS5Plan.properGroups : Finset (Finset (Fin k))) := by
  simp [DS5Plan.properGroups, h, hne]

def sides {k : ℕ} (i : Fin k) : Finset (Finset (Fin k)) :=
  let rest := univ.erase i
  rest.powerset.filter fun s => s.Nonempty ∧ s ≠ rest

private theorem side_proper {k : ℕ} {i : Fin k} {s : Finset (Fin k)} (hs : s ∈ sides i) :
    s ∈ DS5Plan.properGroups ∧ univ.erase i \ s ∈ DS5Plan.properGroups := by
  have ⟨hsub, hn, hne⟩ : s ⊆ univ.erase i ∧ s.Nonempty ∧ s ≠ univ.erase i := by
    simpa [sides] using hs
  have hi : i ∉ s := fun h => (notMem_erase i univ) (hsub h)
  have hdiff : ((univ.erase i) \ s).Nonempty := by
    by_contra he
    apply hne
    apply Subset.antisymm hsub
    intro j hj
    by_contra hj'
    exact he ⟨j, mem_sdiff.mpr ⟨hj, hj'⟩⟩
  exact ⟨proper_of hn (fun eq => hi (eq ▸ mem_univ i)),
    proper_of hdiff (fun eq => notMem_erase i univ (mem_sdiff.mp (eq ▸ mem_univ i)).1)⟩

def cellList {k : ℕ} (s : Finset (Fin k)) (cell : Fin k → ℕ) : List ℕ :=
  (((List.finRange k).filter fun i => i ∈ s).map cell).insertionSort (· ≤ ·)

private theorem cellList_eq {k : ℕ} (s : Finset (Fin k)) (cell : Fin k → ℕ) :
    cellList s cell = (s.toList.map cell).insertionSort (· ≤ ·) := by
  classical
  have h : (((List.finRange k).filter fun i => i ∈ s) : List (Fin k)).Perm s.toList := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · exact (List.nodup_finRange k).filter _
    · exact nodup_toList s
    · ext i
      simp
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact List.pairwise_insertionSort _ _
  · exact List.pairwise_insertionSort _ _
  · exact (List.perm_insertionSort _ _).trans ((h.map _).trans (List.perm_insertionSort _ _).symm)

def sumLanes {α : Type} (s : Finset α) (f : α → Lanes) : Lanes :=
  ⟨∑ i ∈ s, (f i).pos, ∑ i ∈ s, (f i).neg⟩

@[simp] theorem sumLanes_value {α : Type} (s : Finset α) (f : α → Lanes) :
    (sumLanes s f).value = ∑ i ∈ s, (f i).value := by
  simp [sumLanes, Lanes.value, sum_sub_distrib]

def splitTerm {k : ℕ} (g : Grid) (D : NatTable) (below : Finset (Fin k) → ℕ → Bool)
    (cell : ℕ) (i : Fin k) (s : Finset (Fin k)) : Lanes :=
  let a := binCode (below s) g.sideKnots
  let b := binCode (below (univ.erase i \ s)) g.sideKnots
  (D.coeff (.split cell (min a b) none)).add (D.coeff (.split cell (min a b) (some (max a b))))

/-- Evaluate in both split orientations. Doubling the other columns puts all
four contributions over the common denominator `2 * scale`. -/
def eval {k : ℕ} (g : Grid) (D : NatTable) (below : Finset (Fin k) → ℕ → Bool) : Lanes :=
  let cell := fun i => binCode (below {i}) g.primeKnots - 1
  let marked := univ.filter fun i => below {i} g.shortLimit
  let old := sumLanes DS5Plan.properGroups fun s =>
    if below s g.typeILimit then
      let aggregate := if s.card = 1 ∨ g.aggregateKnots = [] then none
        else some (binCode (below s) g.aggregateKnots)
      D.coeff (.typeI (cellList s cell) aggregate)
    else ⟨0, 0⟩
  let full := sumLanes marked fun i => (D.coeff (.full (cell i))).scale (sides i).card
  let split := sumLanes marked fun i => sumLanes (sides i) (splitTerm g D below (cell i) i)
  (((D.coeff .constant).add old).add full |>.scale 2).add split

/-- Every table is reflected from the same finite comparison input. -/
theorem eval_score {k : ℕ} (g : Grid) (t : ℚ) (hg : g.Valid t) (D : NatTable)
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
    rw [hbin s hs _ hg.aggregate_walls]
    have hp := h.proper s hs _ hg.typeI_wall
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
    rw [hbin s (side_proper hs).1 _ hg.side_walls, hbin _ (side_proper hs).2 _ hg.side_walls]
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

theorem eval_prime (g : Grid) (D : NatTable) :
    (((D.coeff .constant).scale 2).value : ℝ) / (2 * D.scale) = D.table.score g .prime := by
  simp only [Lanes.value_scale, coeff_value, Int.cast_mul, Table.score, NatTable.table]
  ring

/-- Compare two signed numerators without converting either lane to integers. -/
def sameLanes (a b : Lanes) : Bool := decide (a.pos + b.neg = a.neg + b.pos)

theorem sameLanes_sound {a b : Lanes} (h : sameLanes a b = true) : a.value = b.value := by
  simp only [sameLanes, decide_eq_true_eq] at h
  have he : (a.pos : ℤ) + b.neg = a.neg + b.pos := by exact_mod_cast h
  unfold Lanes.value
  omega

structure ScoreRow (k : ℕ) where
  point : Point k
  scores : List Lanes

def ScoreRow.check {k : ℕ} (row : ScoreRow k) (g : Grid) (tables : List NatTable) : Bool :=
  decide (row.scores.length = tables.length) &&
    (tables.zip row.scores).all fun (D, score) => sameLanes (eval g D row.point.below) score


end Goldbach.DS6.Finite
