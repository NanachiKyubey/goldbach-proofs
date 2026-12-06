import Goldbach.DoubleSieve5Defs
import Goldbach.DoubleSieve5ScoreAuxCompute

/-! The four columns of the DS5 table, evaluated using natural-number lanes.
The integer represented by the two lanes is the numerator at scale `2 * 10^8`.
Using the doubled numerator retains both orientations of J in the evaluator. -/

namespace Goldbach.DS5Score

open DS5Plan Finset

namespace Lanes

def value (a : Lanes) : ℤ := (a.pos : ℤ) - a.neg

@[simp] theorem value_add (a b : Lanes) : (a.add b).value = a.value + b.value := by
  simp only [add, value, Int.natCast_add]
  ring

@[simp] theorem value_scale (n : ℕ) (a : Lanes) : (a.scale n).value = (n : ℤ) * a.value := by
  simp only [scale, value, Int.natCast_mul]
  ring

theorem value_ite (p : Prop) [Decidable p] (a b : Lanes) :
    (if p then a else b).value = (if p then a.value else b.value) := by
  split_ifs <;> rfl

@[simp] theorem value_sum (l : List Lanes) : (sum l).value = (l.map value).sum := by
  induction l with
  | nil => simp [sum, value]
  | cons a l ih =>
    change (a.add (sum l)).value = a.value + (l.map value).sum
    rw [value_add, ih]

end Lanes

def NatTable.coeff (τ : NatTable) : Key → Lanes
  | .I s => τ.old s
  | .D b => τ.direct b
  | .B b c => τ.band b c
  | .J b c d => τ.joint b c d

def NatTable.toTable (τ : NatTable) : Table :=
  ⟨τ.constant.value, fun key => (τ.coeff key).value⟩

@[reducible] def toGrid (g : Layout) : Grid :=
  ⟨g.H, g.L₀, g.primeStep, g.groupStep, g.oldStep, g.pairStep⟩

theorem sublist_of_mem_groups {k : ℕ} {s : List (Fin k)} (h : s ∈ groups k) :
    s.Sublist (List.finRange k) :=
  List.mem_sublists.mp (List.mem_filter.mp h).1

theorem groups_nodup (k : ℕ) : (groups k).Nodup :=
  ((List.nodup_finRange k).sublists).filter _

theorem group_nodup {k : ℕ} {s : List (Fin k)} (h : s ∈ groups k) : s.Nodup :=
  (List.nodup_finRange k).sublist (sublist_of_mem_groups h)

theorem group_toFinset_inj {k : ℕ} {s t : List (Fin k)} (hs : s ∈ groups k)
    (ht : t ∈ groups k) (h : s.toFinset = t.toFinset) : s = t := by
  have hs' := (List.sortedLT_finRange k).pairwise.sublist (sublist_of_mem_groups hs)
  have ht' := (List.sortedLT_finRange k).pairwise.sublist (sublist_of_mem_groups ht)
  exact hs'.eq_of_mem_iff ht' fun i => by simp only [← List.mem_toFinset, h]

theorem groups_toFinset (k : ℕ) :
    ((groups k).map List.toFinset).toFinset = (properGroups : Finset (Finset (Fin k))) := by
  classical
  ext t
  simp only [List.mem_toFinset, List.mem_map, properGroups, mem_filter, mem_powerset,
    subset_univ, true_and]
  have card_lt : t.card < k ↔ t ≠ univ := by
    constructor
    · intro h he
      simp [he] at h
    · intro h
      simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, h⟩)
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hs' : 0 < s.length ∧ s.length < k := by simpa using (List.mem_filter.mp hs).2
    rw [← card_pos, ← card_lt, List.toFinset_card_of_nodup (group_nodup hs)]
    exact hs'
  · rintro ⟨hn, hu⟩
    let s := t.sort (· ≤ ·)
    have he : s.toFinset = t := sort_toFinset _ _
    have hlen : s.length = t.card := by rw [← he, List.toFinset_card_of_nodup (sort_nodup _ _)]
    have hsub : s.Sublist (List.finRange k) := by
      apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
      · exact List.subperm_of_subset (sort_nodup _ _) fun _ _ => List.mem_finRange _
      · exact pairwise_sort _ _
      · exact (List.sortedLT_finRange k).sortedLE.pairwise
    exact ⟨s, List.mem_filter.mpr ⟨List.mem_sublists.mpr hsub, by
      simp [hlen, card_pos.mpr hn, card_lt.mpr hu]⟩, he⟩

private theorem sum_groups {k : ℕ} (F : Finset (Fin k) → ℤ) :
    ((groups k).map fun s => F s.toFinset).sum = ∑ s ∈ properGroups, F s := by
  have hn : ((groups k).map List.toFinset).Nodup :=
    (groups_nodup k).map_on fun _ hs _ ht h => group_toFinset_inj hs ht h
  simpa only [groups_toFinset, List.map_map, Function.comp_def] using (List.sum_toFinset F hn).symm

open scoped Classical in
private theorem marked_toFinset {k : ℕ} (g : Layout) (b : Fin k → ℕ) :
    (marked (toGrid g) b).toFinset = univ.filter (fun i => g.admit (b i)) := by
  ext i
  rw [List.mem_toFinset, Finset.mem_filter]
  simp only [marked, Layout.admit, List.mem_filter, List.mem_finRange,
    true_and, Finset.mem_univ]
  exact @decide_eq_true_iff _ _

open scoped Classical in
private theorem sum_marked {k : ℕ} (g : Layout) (b : Fin k → ℕ) (F : Fin k → ℤ) :
    ((marked (toGrid g) b).map F).sum = ∑ i ∈ univ.filter (fun i => g.admit (b i)), F i := by
  rw [← marked_toFinset]
  exact (List.sum_toFinset F ((List.nodup_finRange k).filter _)).symm

theorem rest_toFinset {k : ℕ} (i : Fin k) (s : List (Fin k)) :
    (rest i s).toFinset = univ \ insert i s.toFinset := by
  ext j
  simp [rest, not_or]

private theorem oldKey_eq {k : ℕ} (g : Layout) (b : Fin k → ℕ) {s : List (Fin k)}
    (hs : s.Nodup) :
    oldKey (toGrid g) b s =
      let t := s.toFinset
      let d := if t.card = 1 then 1 else if t.card = 2 then g.pairStep else g.oldStep
      (t.toList.map fun i => g.L₀ + (b i - g.L₀) / d * d).insertionSort (· ≤ ·) := by
  simp only [oldKey, List.toFinset_card_of_nodup hs]
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact List.pairwise_insertionSort _ _
  · exact List.pairwise_insertionSort _ _
  · let d := if s.length = 1 then 1 else if s.length = 2 then g.pairStep else g.oldStep
    let mapLabel := fun i : Fin k => g.L₀ + (b i - g.L₀) / d * d
    exact (List.perm_insertionSort _ _).trans
      (((List.toFinset_toList hs).symm.map mapLabel).trans (List.perm_insertionSort _ _).symm)

/-- Exact reflection of the semantic weight on any prime-cell list and its
subset floors. There is no restriction on the table entries or the degree. -/
theorem eval_score {k : ℕ} (g : Layout) (τ : NatTable) (y : Fin k → ℝ)
    (f : List (Fin k) → ℕ) (hf : ∀ s, f s = groupFloor g y s.toFinset) :
    ((eval (toGrid g) τ (fun i => g.floor (y i)) f).value : ℝ) / (2 * 10 ^ 8) =
      score g τ.toTable y := by
  classical
  let b := fun i => g.floor (y i)
  let F := groupFloor g y
  let old := fun s : Finset (Fin k) => if 2 * F s < g.H + g.L₀ then
    let d := if s.card = 1 then 1 else if s.card = 2 then g.pairStep else g.oldStep
    τ.toTable.coeff (.I ((s.toList.map fun i => g.L₀ + (b i - g.L₀) / d * d).insertionSort (· ≤ ·)))
    else 0
  let bands := fun (i : Fin k) (s : Finset (Fin k)) =>
    if i ∉ s ∧ g.H / 4 ≤ F s ∧ F s < g.H / 2 then
      τ.toTable.coeff (.B (g.primeBucket (b i)) (g.groupBucket (F s))) else 0
  let joint := fun (i : Fin k) (s : Finset (Fin k)) =>
    let z := univ \ insert i s
    let u := g.groupBucket (F s)
    let v := g.groupBucket (F z)
    if i ∉ s ∧ z.Nonempty ∧ g.H / 4 ≤ min (F s) (F z) ∧ max (F s) (F z) < 3 * g.H / 5 then
      τ.toTable.coeff (.J (g.primeBucket (b i)) (min u v) (max u v)) else 0
  have ho : ((groups k).map fun s => (oldTerm (toGrid g) τ b f s).value).sum =
      ∑ s ∈ properGroups, old s := by
    rw [← sum_groups old]
    congr 1
    apply List.map_congr_left
    intro s hs
    rw [oldTerm, hf, oldKey_eq g b (group_nodup hs)]
    dsimp [old, F, toGrid, NatTable.toTable, NatTable.coeff]
    rw [Lanes.value_ite]
    split_ifs <;> simp [Lanes.value]
  have hb (i : Fin k) : ((groups k).map fun s => (bandTerm (toGrid g) τ b f i s).value).sum =
      ∑ s ∈ properGroups, bands i s := by
    rw [← sum_groups (bands i)]
    congr 1
    apply List.map_congr_left
    intro s _
    simp only [bandTerm, hf, bands, F, List.mem_toFinset, NatTable.toTable, NatTable.coeff]
    dsimp [toGrid, Grid.primeBucket, Layout.primeBucket, Grid.groupBucket, Layout.groupBucket]
    rw [Lanes.value_ite]
    split_ifs <;> simp [Lanes.value]
  have hj (i : Fin k) : ((groups k).map fun s => (jointTerm (toGrid g) τ b f i s).value).sum =
      ∑ s ∈ properGroups, joint i s := by
    rw [← sum_groups (joint i)]
    congr 1
    apply List.map_congr_left
    intro s _
    have hn : (rest i s).Nodup := (List.nodup_finRange k).filter _
    have he : 0 < (rest i s).length ↔ (univ \ insert i s.toFinset).Nonempty := by
      rw [← rest_toFinset, ← card_pos, List.toFinset_card_of_nodup hn]
    simp only [jointTerm, hf, he, rest_toFinset, List.mem_toFinset, joint, F, NatTable.toTable,
      NatTable.coeff, Grid.primeBucket, Layout.primeBucket, Grid.groupBucket, Layout.groupBucket]
    split_ifs <;> simp [Lanes.value]
  change ((eval (toGrid g) τ b f).value : ℝ) / (2 * 10 ^ 8) = _
  simp only [eval, Lanes.value_add, Lanes.value_scale, Lanes.value_sum, List.map_map,
    Function.comp_def, ho, hb, hj, sum_marked, Nat.cast_pow, Nat.cast_ofNat]
  let ii := univ.filter (fun i => g.admit (b i))
  change _ =
    (((τ.constant.value + (∑ s ∈ properGroups, old s) +
      (∑ i ∈ ii, (2 : ℤ) ^ (k - 1) * (τ.coeff (.D (b i))).value) +
      (∑ i ∈ ii, ∑ s ∈ properGroups, bands i s) : ℤ) : ℝ) +
      ((∑ i ∈ ii, ∑ s ∈ properGroups, joint i s : ℤ) : ℝ) / 2) / 10 ^ 8
  simp only [NatTable.coeff, ii]
  push_cast
  ring

end Goldbach.DS5Score
