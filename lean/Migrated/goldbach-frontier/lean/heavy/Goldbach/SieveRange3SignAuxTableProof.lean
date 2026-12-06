import Goldbach.SieveRange3SignAuxTableData

namespace Goldbach.SieveRange3Sign

@[simp] theorem radix_nil : radix [] = 0 := rfl

@[simp] theorem radix_cons (v : ℕ) (e : List ℕ) : radix (v :: e) = v + 8 * radix e := rfl

theorem radix_append (pre rest : List ℕ) :
    radix (pre ++ rest) = radix pre + 8^pre.length * radix rest := by
  induction pre with
  | nil => simp
  | cons a pre ih =>
    simp only [List.cons_append, radix_cons, ih, List.length_cons, pow_succ]
    ring

theorem radix_lt {e : List ℕ} (he : ∀ v ∈ e, v < 8) : radix e < 8^e.length := by
  induction e with
  | nil => simp
  | cons v e ih =>
    have hv := he v (by simp)
    have ht := ih (fun w hw => he w (by simp [hw]))
    simp only [radix_cons, List.length_cons, pow_succ]
    omega

@[simp] theorem residues_length (d i : ℕ) : (residues d i).length = d := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp [residues, ih]

theorem residues_radix {e : List ℕ} (he : ∀ v ∈ e, v < 8) :
    residues e.length (radix e) = e := by
  induction e with
  | nil => rfl
  | cons v e ih =>
    have hv := he v (by simp)
    simp only [List.length_cons, radix_cons, residues]
    rw [show (v + 8 * radix e) % 8 = v by omega,
      show (v + 8 * radix e) / 8 = radix e by omega]
    rw [ih (fun w hw => he w (by simp [hw]))]

theorem cells_length {c e : List ℕ} (h : c.length = e.length) :
    (cells c e).length = c.length := by
  simp [cells, List.length_zipWith, h]

theorem cells_decompose {b : List ℕ} (hb : ∀ v ∈ b, 138 ≤ v) :
    cells (b.map coarseCell) (b.map residueCell) = b := by
  induction b with
  | nil => rfl
  | cons v b ih =>
    have hv := hb v (by simp)
    have he : 138 + 8 * coarseCell v + residueCell v = v := by
      unfold coarseCell residueCell
      omega
    simp [cells, he, show List.zipWith (fun a w => 138 + 8 * a + w)
        (b.map coarseCell) (b.map residueCell) = b from ih (fun w hw => hb w (by simp [hw]))]

theorem map_coarse_cells {c e : List ℕ} (hlen : c.length = e.length)
    (he : ∀ v ∈ e, v < 8) : (cells c e).map coarseCell = c := by
  induction c generalizing e with
  | nil => simp [cells]
  | cons a c ih =>
    cases e with
    | nil => simp at hlen
    | cons v e =>
      have hv := he v (by simp)
      have hd : coarseCell (138 + 8 * a + v) = a := by unfold coarseCell; omega
      have ht := ih (by simpa using hlen) (fun w hw => he w (by simp [hw]))
      simpa [cells, hd] using congrArg (List.cons a) ht

theorem lane_eq_radix (b : List ℕ) : sr3Lane b = radix (b.map residueCell) := by
  induction b with
  | nil => simp only [sr3Lane, List.foldr_nil, List.map_nil, radix_nil]
  | cons v b ih =>
    simp only [sr3Lane] at ih
    simp only [sr3Lane, List.foldr_cons, ih, List.map_cons, radix_cons, residueCell]

theorem lane_lt (b : List ℕ) : sr3Lane b < 8^b.length := by
  rw [lane_eq_radix, ← List.length_map (f := residueCell)]
  apply radix_lt
  intro v hv
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
  exact Nat.mod_lt _ (by decide)

@[simp] theorem sort_length (b : List ℕ) : (sr3Sort b).length = b.length := by
  rcases b with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> rfl

private theorem sort_map {f : ℕ → ℕ} (hf : Monotone f) (b : List ℕ) :
    (sr3Sort b).map f = sr3Sort (b.map f) := by
  rcases b with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;>
    simp [sr3Sort, hf.map_min, hf.map_max]

private theorem sort_of_pairwise {b : List ℕ} (hb : b.Pairwise (· ≤ ·)) :
    sr3Sort b = b := by
  rcases b with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · rfl
  · rfl
  · have hab : a ≤ b := (List.pairwise_cons.mp hb).1 b (by simp)
    simp [sr3Sort, min_eq_left hab, max_eq_right hab]
  · have hab : a ≤ b := (List.pairwise_cons.mp hb).1 b (by simp)
    have hac : a ≤ c := (List.pairwise_cons.mp hb).1 c (by simp)
    have hbc : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hb).2).1 c (by simp)
    simp [sr3Sort, min_eq_left hab, max_eq_right hab, min_eq_left hac,
      min_eq_left hbc, max_eq_right hbc]
  · rfl

private theorem coarse_sort {c e : List ℕ} (hc : c.Pairwise (· ≤ ·))
    (hlen : c.length = e.length) (he : ∀ v ∈ e, v < 8) :
    (sr3Sort (cells c e)).map coarseCell = c := by
  have hm : Monotone coarseCell := fun _ _ h =>
    Nat.div_le_div_right (Nat.sub_le_sub_right h 138)
  rw [sort_map hm, map_coarse_cells hlen he, sort_of_pairwise hc]

private theorem coarseOfKey_key {c : List ℕ} (hl : 1 ≤ c.length)
    (hu : c.length ≤ 3) (hc : ∀ v ∈ c, v ≤ 51) : coarseOfKey (sr3Key c) = c := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · simp at hl
  · have ha := hc a (by simp)
    have hk : sr3Key [a] = 262144 + 4096 * a := by simp [sr3Key]; omega
    rw [hk, coarseOfKey, show (262144 + 4096 * a) / 64^3 = 1 by omega]
    simp only [List.cons.injEq, and_true]
    omega
  · have ha := hc a (by simp)
    have hb := hc b (by simp)
    have hk : sr3Key [a,b] = 524288 + 4096 * a + 64 * b := by simp [sr3Key]; omega
    rw [hk, coarseOfKey, show (524288 + 4096 * a + 64 * b) / 64^3 = 2 by omega]
    simp only [List.cons.injEq, and_true]
    omega
  · have ha := hc a (by simp)
    have hb := hc b (by simp)
    have hc' := hc c (by simp)
    have hk : sr3Key [a,b,c] = 786432 + 4096 * a + 64 * b + c := by simp [sr3Key]; omega
    rw [hk, coarseOfKey, show (786432 + 4096 * a + 64 * b + c) / 64^3 = 3 by omega]
    simp only [List.cons.injEq, and_true]
    omega
  · simp only [List.length_cons] at hu
    omega

private theorem get_mem_rows {t : SR3TileTree} {k : ℕ} (h : t.get k ≠ 0) :
    (k, t.get k) ∈ treeRows t := by
  induction t with
  | empty => exact False.elim (h rfl)
  | branch l i w r ihl ihr =>
    simp only [SR3TileTree.get, treeRows] at h ⊢
    by_cases hki : k < i
    · rw [if_pos hki] at h ⊢
      exact List.mem_append_left _ (ihl h)
    rw [if_neg hki] at h ⊢
    by_cases hik : i < k
    · rw [if_pos hik] at h ⊢
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (ihr h))
    rw [if_neg hik] at h ⊢
    have : k = i := by omega
    subst k
    simp

private def sameSupport : SR3TileTree → SR3TileTree → Bool
  | .empty, .empty => true
  | .branch l k w r, .branch l' k' w' r' =>
    k == k' && (w == 0) == (w' == 0) && sameSupport l l' && sameSupport r r'
  | _, _ => false

private theorem get_zero_iff {t u : SR3TileTree} (h : sameSupport t u = true) (k : ℕ) :
    t.get k = 0 ↔ u.get k = 0 := by
  induction t generalizing u with
  | empty => cases u <;> simp [sameSupport, SR3TileTree.get] at h ⊢
  | branch l a v r ihl ihr =>
    cases u with
    | empty => simp [sameSupport] at h
    | branch l' a' v' r' =>
      simp only [sameSupport, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨rfl, hv⟩, hl⟩, hr⟩
      simp only [SR3TileTree.get]
      split
      · exact ihl hl
      · split
        · exact ihr hr
        · rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq] at hv
          exact hv

set_option maxRecDepth 10000 in
private theorem same_table_support : sameSupport sr3Table capTree = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem neutral_digits :
    ([1, 2, 3] : List ℕ).all (fun d =>
      (List.range (8^d)).all (fun i => digit (40000 * sr3Ones d) i == 40000)) = true := by
  decide +kernel

private theorem neutral_digit {d i : ℕ} (hl : 1 ≤ d) (hu : d ≤ 3) (hi : i < 8^d) :
    digit (40000 * sr3Ones d) i = 40000 := by
  have hd : d ∈ ([1, 2, 3] : List ℕ) := by simp; omega
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp neutral_digits d hd) i
    (List.mem_range.mpr hi))

theorem tile_layout (checked : tableRows.all rowOK = true) {c : List ℕ} {i : ℕ}
    (hl : 1 ≤ c.length) (hu : c.length ≤ 3) (hi : i < 8^c.length) :
    let v := digit (sr3Tile c) i
    let b := sr3Sort (cells c (residues c.length i))
    v ≤ 80000 ∧ v ≤ tileCap c ∧
      v = if sr3Eligible b then digit (sr3Tile c) (sr3Lane b) else 40000 := by
  dsimp only
  have hlen : (sr3Sort (cells c (residues c.length i))).length = c.length := by
    rw [sort_length, cells_length (by simp)]
  have hfallback (hw : sr3Tile c = 40000 * sr3Ones c.length) (hp : tileCap c = 40000) :
      digit (sr3Tile c) i ≤ 80000 ∧ digit (sr3Tile c) i ≤ tileCap c ∧
        digit (sr3Tile c) i = (if sr3Eligible (sr3Sort (cells c (residues c.length i)))
          then digit (sr3Tile c) (sr3Lane (sr3Sort (cells c (residues c.length i))))
          else 40000) := by
    have hLane := lane_lt (sr3Sort (cells c (residues c.length i)))
    rw [hlen] at hLane
    simp only [hw, hp, neutral_digit hl hu hi, neutral_digit hl hu hLane, ite_self]
    decide
  by_cases hc : c.all (· ≤ 51) = true
  · by_cases hw : sr3Table.get (sr3Key c) = 0
    · have hp := (get_zero_iff same_table_support (sr3Key c)).mp hw
      exact hfallback (by simp [sr3Tile, hc, hw]) (by simp [tileCap, hc, hp])
    · have hword : sr3Tile c = sr3Table.get (sr3Key c) := by simp [sr3Tile, hc, hw]
      have hrow := get_mem_rows hw
      have hk := coarseOfKey_key hl hu (fun a ha => of_decide_eq_true (List.all_eq_true.mp hc a ha))
      have hcheck := List.all_eq_true.mp checked _ hrow
      simp only [rowOK, hk] at hcheck
      have h := List.all_eq_true.mp hcheck i (List.mem_range.mpr hi)
      rw [hword]
      simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] using h
  · have hf : c.all (· ≤ 51) = false := Bool.eq_false_iff.mpr hc
    exact hfallback (by simp [sr3Tile, hf]) (by simp [tileCap, hf])

theorem table_bounds (checked : tableRows.all rowOK = true) : sr3_table_bounds := by
  constructor
  · intro b
    change |if sr3Eligible (sr3Sort b) then
      (digit (sr3Tile ((sr3Sort b).map coarseCell)) (sr3Lane (sr3Sort b)) : ℤ) - 40000
      else 0| ≤ 40000
    split
    next h =>
      have hshape : 1 ≤ (sr3Sort b).length ∧ (sr3Sort b).length ≤ 3 := by
        simp only [sr3Eligible, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1.1
      have hd := (tile_layout checked (c := (sr3Sort b).map coarseCell)
        (by simpa using hshape.1) (by simpa using hshape.2)
        (by simpa using lane_lt (sr3Sort b))).1
      exact abs_le.mpr ⟨by omega, by omega⟩
    next => simp
  · intro c e hc hl hu hlen he
    change (digit (sr3Tile c) (radix e) : ℤ) - 40000 = sr3Num (cells c e)
    have hi : radix e < 8^c.length := hlen ▸ radix_lt he
    have h := (tile_layout checked hl hu hi).2.2
    rw [hlen, residues_radix he] at h
    change _ = if sr3Eligible (sr3Sort (cells c e)) then
      (digit (sr3Tile ((sr3Sort (cells c e)).map coarseCell))
        (sr3Lane (sr3Sort (cells c e))) : ℤ) - 40000 else 0
    rw [coarse_sort hc hlen he, h]
    split <;> simp

theorem layout_join (start a b : ℕ) (ha : layoutRange start a = true)
    (hb : layoutRange (start + a) b = true) : layoutRange start (a + b) = true := by
  unfold layoutRange at *
  rw [List.take_add, List.drop_drop, List.all_append, ha, hb]
  rfl

set_option maxRecDepth 10000 in
theorem tableRows_length : tableRows.length = 562 := by decide +kernel

end Goldbach.SieveRange3Sign
