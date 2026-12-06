import Goldbach.DoubleSieve5Defs

/-! The fractional slice associated to a DS5 prime-cell list, and the
subset-floor bounds used by the chamber evaluator. -/

namespace Goldbach.DS5Chambers

open DS5Plan Finset
open scoped Classical
noncomputable section

def cell {k : ℕ} (g : Layout) (y : Fin k → ℝ) (i : Fin k) : ℕ := g.floor (y i)

def residue {k : ℕ} (g : Layout) (y : Fin k → ℝ) (i : Fin k) : ℝ :=
  (g.H : ℝ) * y i - cell g y i

def slack {k : ℕ} (g : Layout) (b : Fin k → ℕ) : ℕ := g.H - ∑ i, b i

theorem proper_iff {k : ℕ} {s : Finset (Fin k)} :
    s ∈ properGroups ↔ s.Nonempty ∧ s ≠ univ := by
  simp [properGroups]

theorem proper_compl {k : ℕ} {s : Finset (Fin k)} (hs : s ∈ properGroups) :
    univ \ s ∈ properGroups := by
  obtain ⟨hn, hne⟩ := proper_iff.mp hs
  rw [proper_iff, nonempty_iff_ne_empty]
  constructor
  · simpa using hne
  · obtain ⟨i, hi⟩ := hn
    exact fun h => by simpa [hi] using (show i ∈ univ \ s by rw [h]; simp)

private theorem scaled_group_eq {k : ℕ} (g : Layout) (y : Fin k → ℝ) (s : Finset (Fin k)) :
    (g.H : ℝ) * (∑ i ∈ s, y i) = (∑ i ∈ s, cell g y i : ℕ) + ∑ i ∈ s, residue g y i := by
  simp [residue, mul_sum, sum_sub_distrib, Nat.cast_sum]

/-- The individual fractional parts of an open type lie in the open cube
and their sum is the integer slack of the list. -/
theorem openType_residue {k : ℕ} (g : Layout) (hg : 0 < g.H) (hk : 2 ≤ k)
    {y : Fin k → ℝ} (hy : openType g y) :
    (∀ i, g.L₀ ≤ cell g y i) ∧
    (∀ i, residue g y i ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∑ i, residue g y i) = (slack g (cell g y) : ℝ) ∧
    0 < slack g (cell g y) ∧ slack g (cell g y) < k := by
  have hH : (0 : ℝ) < g.H := by exact_mod_cast hg
  have hlow (i : Fin k) : (g.L₀ : ℝ) ≤ (g.H : ℝ) * y i := by
    simpa [Layout.cutoff, div_le_iff₀ hH, mul_comm] using hy.2.1 i
  have hcell (i : Fin k) : g.L₀ ≤ cell g y i := Nat.le_floor (hlow i)
  have hu (i : Fin k) : residue g y i ∈ Set.Ioo (0 : ℝ) 1 := by
    have hs : ({i} : Finset (Fin k)) ∈ properGroups := by
      refine proper_iff.mpr ⟨singleton_nonempty _, fun h => ?_⟩
      have := congrArg Finset.card h
      simp at this
      omega
    have hne : (cell g y i : ℝ) ≠ (g.H : ℝ) * y i := by
      simpa [cell, groupFloor] using hy.2.2 {i} hs
    have hx := Nat.floor_le ((Nat.cast_nonneg g.L₀).trans (hlow i))
    refine ⟨sub_pos.mpr (lt_of_le_of_ne hx hne), sub_lt_iff_lt_add.mpr ?_⟩
    simpa [cell, Layout.floor, add_comm] using Nat.lt_floor_add_one ((g.H : ℝ) * y i)
  have hnonempty : (univ : Finset (Fin k)).Nonempty := card_pos.mp (by simp; omega)
  have hpos : 0 < ∑ i, residue g y i :=
    sum_pos (fun i _ => (hu i).1) hnonempty
  have hlt : (∑ i, residue g y i) < (k : ℝ) := by
    simpa using sum_lt_sum_of_nonempty hnonempty (fun i _ => (hu i).2)
  have hbase := scaled_group_eq g y univ
  rw [hy.1, mul_one] at hbase
  have hsumle : (∑ i, cell g y i) ≤ g.H := by
    exact_mod_cast (show ((∑ i, cell g y i : ℕ) : ℝ) ≤ g.H by linarith)
  have htotal : (∑ i, residue g y i) = (slack g (cell g y) : ℝ) := by
    rw [slack, Nat.cast_sub hsumle]
    linarith
  rw [htotal] at hpos hlt
  exact ⟨hcell, hu, htotal, by exact_mod_cast hpos, by exact_mod_cast hlt⟩

theorem groupFloor_eq_cell_add {k : ℕ} {g : Layout} {y : Fin k → ℝ}
    (hu : ∀ i, 0 ≤ residue g y i) (s : Finset (Fin k)) :
    groupFloor g y s = (∑ i ∈ s, cell g y i) + ⌊∑ i ∈ s, residue g y i⌋₊ := by
  unfold groupFloor Layout.floor
  rw [scaled_group_eq, add_comm, Nat.floor_add_natCast (sum_nonneg fun i _ => hu i), add_comm]

theorem residual_nonwall {k : ℕ} {g : Layout} {y : Fin k → ℝ}
    (hy : openType g y) (hu : ∀ i, 0 ≤ residue g y i) {s : Finset (Fin k)}
    (hs : s ∈ properGroups) :
    (⌊∑ i ∈ s, residue g y i⌋₊ : ℝ) ≠ ∑ i ∈ s, residue g y i := by
  intro he
  apply hy.2.2 s hs
  rw [groupFloor_eq_cell_add hu, Nat.cast_add, scaled_group_eq, he]

private theorem subset_sum_add_compl {k : ℕ} (u : Fin k → ℝ) (s : Finset (Fin k)) :
    (∑ i ∈ s, u i) + (∑ i ∈ univ \ s, u i) = ∑ i, u i := by
  rw [add_comm, sum_sdiff (subset_univ s)]

/-- The whole-slice interval for a group of a specified cardinality. The
right endpoint is exclusive. -/
theorem residual_floor_range {k r : ℕ} {u : Fin k → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) (hr : ∑ i, u i = (r : ℝ))
    {s : Finset (Fin k)} (hs : s ∈ properGroups) :
    r - (k - s.card) ≤ ⌊∑ i ∈ s, u i⌋₊ ∧ ⌊∑ i ∈ s, u i⌋₊ < min r s.card := by
  have hn := (proper_iff.mp hs).1
  have hnc := (proper_iff.mp (proper_compl hs)).1
  have hsc : (univ \ s).card = k - s.card := by rw [card_sdiff_of_subset (subset_univ s)]; simp
  have h1 : (∑ i ∈ s, u i) < (s.card : ℝ) := by
    simpa using sum_lt_sum_of_nonempty hn (fun i _ => (hu i).2)
  have h2 : (∑ i ∈ univ \ s, u i) < ((k - s.card : ℕ) : ℝ) := by
    rw [← hsc]
    simpa using sum_lt_sum_of_nonempty hnc (fun i _ => (hu i).2)
  have h3 : 0 < ∑ i ∈ univ \ s, u i := sum_pos (fun i _ => (hu i).1) hnc
  have ha := subset_sum_add_compl u s
  rw [hr] at ha
  have h4 : (∑ i ∈ s, u i) < (r : ℝ) := by linarith
  constructor
  · by_cases h : k - s.card ≤ r
    · apply Nat.le_floor
      rw [Nat.cast_sub h]
      linarith
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      exact Nat.zero_le _
  · have hnneg : 0 ≤ ∑ i ∈ s, u i := sum_nonneg fun i _ => (hu i).1.le
    exact lt_min ((Nat.floor_lt hnneg).2 h4) ((Nat.floor_lt hnneg).2 h1)

/-- On an open type the fractional subset floors for complementary groups
add to the slack minus one. -/
theorem residual_floor_compl {k r : ℕ} {u : Fin k → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hr : ∑ i, u i = (r : ℝ))
    (hn : ∀ s ∈ properGroups, (⌊∑ i ∈ s, u i⌋₊ : ℝ) ≠ ∑ i ∈ s, u i)
    {s : Finset (Fin k)} (hs : s ∈ properGroups) :
    ⌊∑ i ∈ s, u i⌋₊ + ⌊∑ i ∈ univ \ s, u i⌋₊ = r - 1 := by
  have ha := subset_sum_add_compl u s
  rw [hr] at ha
  have hlow (t : Finset (Fin k)) (ht : t ∈ properGroups) :
      (⌊∑ i ∈ t, u i⌋₊ : ℝ) < ∑ i ∈ t, u i :=
    lt_of_le_of_ne (Nat.floor_le (sum_nonneg fun i _ => hu i)) (hn t ht)
  have hlt : ((⌊∑ i ∈ s, u i⌋₊ + ⌊∑ i ∈ univ \ s, u i⌋₊ : ℕ) : ℝ) < r := by
    push_cast
    linarith [hlow s hs, hlow (univ \ s) (proper_compl hs)]
  have hgt : (r : ℝ) < ((⌊∑ i ∈ s, u i⌋₊ + ⌊∑ i ∈ univ \ s, u i⌋₊ + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.lt_floor_add_one (∑ i ∈ s, u i), Nat.lt_floor_add_one (∑ i ∈ univ \ s, u i)]
  have hlt' := Nat.cast_lt.mp hlt
  have hgt' := Nat.cast_lt.mp hgt
  omega

/-- The groups in J omit exactly one marked coordinate. Their fractional
floors add to either the slack minus two or the slack minus one. -/
theorem residual_floor_omit {k r : ℕ} {u : Fin k → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) (hr : ∑ i, u i = (r : ℝ))
    (i : Fin k) {s : Finset (Fin k)} (hi : i ∉ s) :
    let z := univ \ insert i s
    r - 2 ≤ ⌊∑ j ∈ s, u j⌋₊ + ⌊∑ j ∈ z, u j⌋₊ ∧
      ⌊∑ j ∈ s, u j⌋₊ + ⌊∑ j ∈ z, u j⌋₊ ≤ r - 1 := by
  let z := univ \ insert i s
  have ha := subset_sum_add_compl u (insert i s)
  rw [sum_insert hi, hr] at ha
  change u i + (∑ j ∈ s, u j) + (∑ j ∈ z, u j) = r at ha
  have hu' (t : Finset (Fin k)) : (⌊∑ j ∈ t, u j⌋₊ : ℝ) ≤ ∑ j ∈ t, u j :=
    Nat.floor_le (sum_nonneg fun j _ => (hu j).1.le)
  change r - 2 ≤ ⌊∑ j ∈ s, u j⌋₊ + ⌊∑ j ∈ z, u j⌋₊ ∧
    ⌊∑ j ∈ s, u j⌋₊ + ⌊∑ j ∈ z, u j⌋₊ ≤ r - 1
  have hlt : ((⌊∑ j ∈ s, u j⌋₊ + ⌊∑ j ∈ z, u j⌋₊ : ℕ) : ℝ) < r := by
    push_cast
    linarith [hu' s, hu' z, (hu i).1]
  have hgt : (r : ℝ) < ((⌊∑ j ∈ s, u j⌋₊ + ⌊∑ j ∈ z, u j⌋₊ + 3 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.lt_floor_add_one (∑ j ∈ s, u j), Nat.lt_floor_add_one (∑ j ∈ z, u j), (hu i).2]
  have hlt' := Nat.cast_lt.mp hlt
  have hgt' := Nat.cast_lt.mp hgt
  omega

/-- An integer endpoint enclosure on the vertex sums extends to every open
type in their convex hull. In particular the maximum vertex sum contributes
its predecessor as an inclusive floor bound. -/
theorem floor_between_of_weighted_sum {n lo hi : ℕ} {x : ℝ}
    (w v : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1)
    (hv : ∀ j, (lo : ℝ) ≤ v j ∧ v j ≤ (hi : ℝ))
    (hx : x = ∑ j, w j * v j) (hn : (⌊x⌋₊ : ℝ) ≠ x) :
    lo ≤ ⌊x⌋₊ ∧ ⌊x⌋₊ < hi := by
  have hl : (lo : ℝ) ≤ x := by
    calc
      (lo : ℝ) = ∑ j, w j * ↑lo := by rw [← sum_mul, hsum, one_mul]
      _ ≤ ∑ j, w j * v j := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j).1 (hw j)
      _ = x := hx.symm
  have hh : x ≤ (hi : ℝ) := by
    calc
      x = ∑ j, w j * v j := hx
      _ ≤ ∑ j, w j * ↑hi := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j).2 (hw j)
      _ = ↑hi := by rw [← sum_mul, hsum, one_mul]
  have hne : x ≠ (hi : ℝ) := by
    intro h
    apply hn
    rw [h, Nat.floor_natCast]
  exact ⟨Nat.le_floor hl, (Nat.floor_lt ((Nat.cast_nonneg lo).trans hl)).2 (lt_of_le_of_ne hh hne)⟩

/-- At degrees up to five, singleton and pair floors determine all proper
subset floors through the complement rule. -/
theorem residual_floor_eq_of_pairs {k r : ℕ} (hk : k ≤ 5) {u v : Fin k → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hsu : ∑ i, u i = (r : ℝ)) (hsv : ∑ i, v i = (r : ℝ))
    (hnu : ∀ s ∈ properGroups, (⌊∑ i ∈ s, u i⌋₊ : ℝ) ≠ ∑ i ∈ s, u i)
    (hnv : ∀ s ∈ properGroups, (⌊∑ i ∈ s, v i⌋₊ : ℝ) ≠ ∑ i ∈ s, v i)
    (hp : ∀ s ∈ properGroups, s.card ≤ 2 → ⌊∑ i ∈ s, u i⌋₊ = ⌊∑ i ∈ s, v i⌋₊)
    {s : Finset (Fin k)} (hs : s ∈ properGroups) :
    ⌊∑ i ∈ s, u i⌋₊ = ⌊∑ i ∈ s, v i⌋₊ := by
  by_cases h : s.card ≤ 2
  · exact hp s hs h
  · have hc : (univ \ s).card ≤ 2 := by
      rw [card_sdiff_of_subset (subset_univ s)]
      simp only [card_univ, Fintype.card_fin]
      omega
    have hn := hp (univ \ s) (proper_compl hs) hc
    have h1 := residual_floor_compl hu hsu hnu hs
    have h2 := residual_floor_compl hv hsv hnv hs
    omega

end

end Goldbach.DS5Chambers
