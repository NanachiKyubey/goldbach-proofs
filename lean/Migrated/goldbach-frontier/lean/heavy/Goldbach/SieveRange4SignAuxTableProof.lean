import Goldbach.SieveRange4SignAuxTableData
import Goldbach.SieveRange3SignAuxTableProof

/-!
# Stage 4 sign certificate: the layout check implies the table identities

Stage 3 `SieveRange3SignAuxTableProof` with the stage-4 constants (143, 53, 80000, 160000).
Given the layout check `tableRows4.all rowOK4`, every tile digit is at most `160000`, at most its
verified cap and equals the sorted, eligibility-guarded value; this gives `sr4_table_bounds`.
-/

namespace Goldbach.SieveRange4Sign

open Goldbach.SieveRange3Sign

theorem cells4_length {c e : List ℕ} (h : c.length = e.length) :
    (cells4 c e).length = c.length := by
  simp [cells4, List.length_zipWith, h]

theorem cells4_decompose {b : List ℕ} (hb : ∀ v ∈ b, 143 ≤ v) :
    cells4 (b.map coarseCell4) (b.map residueCell4) = b := by
  induction b with
  | nil => rfl
  | cons v b ih =>
    have hv := hb v (by simp)
    have he : 143 + 8 * coarseCell4 v + residueCell4 v = v := by
      unfold coarseCell4 residueCell4
      omega
    simp [cells4, he, show List.zipWith (fun a w => 143 + 8 * a + w)
        (b.map coarseCell4) (b.map residueCell4) = b from ih (fun w hw => hb w (by simp [hw]))]

theorem map_coarse_cells4 {c e : List ℕ} (hlen : c.length = e.length)
    (he : ∀ v ∈ e, v < 8) : (cells4 c e).map coarseCell4 = c := by
  induction c generalizing e with
  | nil => simp [cells4]
  | cons a c ih =>
    cases e with
    | nil => simp at hlen
    | cons v e =>
      have hv := he v (by simp)
      have hd : coarseCell4 (143 + 8 * a + v) = a := by unfold coarseCell4; omega
      have ht := ih (by simpa using hlen) (fun w hw => he w (by simp [hw]))
      simpa [cells4, hd] using congrArg (List.cons a) ht

theorem lane_eq_radix4 (b : List ℕ) : sr4Lane b = radix (b.map residueCell4) := by
  induction b with
  | nil => simp only [sr4Lane, List.foldr_nil, List.map_nil, radix_nil]
  | cons v b ih =>
    simp only [sr4Lane] at ih
    simp only [sr4Lane, List.foldr_cons, ih, List.map_cons, radix_cons, residueCell4]

theorem lane_lt4 (b : List ℕ) : sr4Lane b < 8^b.length := by
  rw [lane_eq_radix4, ← List.length_map (f := residueCell4)]
  apply radix_lt
  intro v hv
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
  exact Nat.mod_lt _ (by decide)

private theorem sort_map4 {f : ℕ → ℕ} (hf : Monotone f) (b : List ℕ) :
    (sr3Sort b).map f = sr3Sort (b.map f) := by
  rcases b with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;>
    simp [sr3Sort, hf.map_min, hf.map_max]

private theorem sort_of_pairwise4 {b : List ℕ} (hb : b.Pairwise (· ≤ ·)) :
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

theorem coarse_sort4 {c e : List ℕ} (hc : c.Pairwise (· ≤ ·))
    (hlen : c.length = e.length) (he : ∀ v ∈ e, v < 8) :
    (sr3Sort (cells4 c e)).map coarseCell4 = c := by
  have hm : Monotone coarseCell4 := fun _ _ h =>
    Nat.div_le_div_right (Nat.sub_le_sub_right h 143)
  rw [sort_map4 hm, map_coarse_cells4 hlen he, sort_of_pairwise4 hc]

private theorem coarseOfKey_key4 {c : List ℕ} (hl : 1 ≤ c.length)
    (hu : c.length ≤ 3) (hc : ∀ v ∈ c, v ≤ 53) : coarseOfKey (sr3Key c) = c := by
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

private theorem get_mem_rows4 {t : SR3TileTree} {k : ℕ} (h : t.get k ≠ 0) :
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

private def sameSupport4 : SR3TileTree → SR3TileTree → Bool
  | .empty, .empty => true
  | .branch l k w r, .branch l' k' w' r' =>
    k == k' && (w == 0) == (w' == 0) && sameSupport4 l l' && sameSupport4 r r'
  | _, _ => false

private theorem get_zero_iff4 {t u : SR3TileTree} (h : sameSupport4 t u = true) (k : ℕ) :
    t.get k = 0 ↔ u.get k = 0 := by
  induction t generalizing u with
  | empty => cases u <;> simp [sameSupport4, SR3TileTree.get] at h ⊢
  | branch l a v r ihl ihr =>
    cases u with
    | empty => simp [sameSupport4] at h
    | branch l' a' v' r' =>
      simp only [sameSupport4, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨rfl, hv⟩, hl⟩, hr⟩
      simp only [SR3TileTree.get]
      split
      · exact ihl hl
      · split
        · exact ihr hr
        · rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq] at hv
          exact hv

set_option maxRecDepth 10000 in
private theorem same_table_support4 : sameSupport4 sr4Table capTree4 = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem neutral_digits4 :
    ([1, 2, 3] : List ℕ).all (fun d =>
      (List.range (8^d)).all (fun i => digit (80000 * sr3Ones d) i == 80000)) = true := by
  decide +kernel

private theorem neutral_digit4 {d i : ℕ} (hl : 1 ≤ d) (hu : d ≤ 3) (hi : i < 8^d) :
    digit (80000 * sr3Ones d) i = 80000 := by
  have hd : d ∈ ([1, 2, 3] : List ℕ) := by simp; omega
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp neutral_digits4 d hd) i
    (List.mem_range.mpr hi))

theorem tile_layout4 (checked : tableRows4.all rowOK4 = true) {c : List ℕ} {i : ℕ}
    (hl : 1 ≤ c.length) (hu : c.length ≤ 3) (hi : i < 8^c.length) :
    let v := digit (sr4Tile c) i
    let b := sr3Sort (cells4 c (residues c.length i))
    v ≤ 160000 ∧ v ≤ tileCap4 c ∧
      v = if sr4Eligible b then digit (sr4Tile c) (sr4Lane b) else 80000 := by
  dsimp only
  have hlen : (sr3Sort (cells4 c (residues c.length i))).length = c.length := by
    rw [sort_length, cells4_length (by simp)]
  have hfallback (hw : sr4Tile c = 80000 * sr3Ones c.length) (hp : tileCap4 c = 80000) :
      digit (sr4Tile c) i ≤ 160000 ∧ digit (sr4Tile c) i ≤ tileCap4 c ∧
        digit (sr4Tile c) i = (if sr4Eligible (sr3Sort (cells4 c (residues c.length i)))
          then digit (sr4Tile c) (sr4Lane (sr3Sort (cells4 c (residues c.length i))))
          else 80000) := by
    have hLane := lane_lt4 (sr3Sort (cells4 c (residues c.length i)))
    rw [hlen] at hLane
    simp only [hw, hp, neutral_digit4 hl hu hi, neutral_digit4 hl hu hLane, ite_self]
    decide
  by_cases hc : c.all (· ≤ 53) = true
  · by_cases hw : sr4Table.get (sr3Key c) = 0
    · have hp := (get_zero_iff4 same_table_support4 (sr3Key c)).mp hw
      exact hfallback (by simp [sr4Tile, hc, hw]) (by simp [tileCap4, hc, hp])
    · have hword : sr4Tile c = sr4Table.get (sr3Key c) := by simp [sr4Tile, hc, hw]
      have hrow := get_mem_rows4 hw
      have hk := coarseOfKey_key4 hl hu
        (fun a ha => of_decide_eq_true (List.all_eq_true.mp hc a ha))
      have hcheck := List.all_eq_true.mp checked _ hrow
      simp only [rowOK4, hk] at hcheck
      have h := List.all_eq_true.mp hcheck i (List.mem_range.mpr hi)
      rw [hword]
      simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] using h
  · have hf : c.all (· ≤ 53) = false := Bool.eq_false_iff.mpr hc
    exact hfallback (by simp [sr4Tile, hf]) (by simp [tileCap4, hf])

theorem table_bounds4 (checked : tableRows4.all rowOK4 = true) : sr4_table_bounds := by
  constructor
  · intro b
    change |if sr4Eligible (sr3Sort b) then
      (digit (sr4Tile ((sr3Sort b).map coarseCell4)) (sr4Lane (sr3Sort b)) : ℤ) - 80000
      else 0| ≤ 80000
    split
    next h =>
      have hshape : 1 ≤ (sr3Sort b).length ∧ (sr3Sort b).length ≤ 3 := by
        simp only [sr4Eligible, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1.1
      have hd := (tile_layout4 checked (c := (sr3Sort b).map coarseCell4)
        (by simpa using hshape.1) (by simpa using hshape.2)
        (by simpa using lane_lt4 (sr3Sort b))).1
      exact abs_le.mpr ⟨by omega, by omega⟩
    next => simp
  · intro c e hc hl hu hlen he
    change (digit (sr4Tile c) (radix e) : ℤ) - 80000 = sr4Num (cells4 c e)
    have hi : radix e < 8^c.length := hlen ▸ radix_lt he
    have h := (tile_layout4 checked hl hu hi).2.2
    rw [hlen, residues_radix he] at h
    change _ = if sr4Eligible (sr3Sort (cells4 c e)) then
      (digit (sr4Tile ((sr3Sort (cells4 c e)).map coarseCell4))
        (sr4Lane (sr3Sort (cells4 c e))) : ℤ) - 80000 else 0
    rw [coarse_sort4 hc hlen he, h]
    split <;> simp

end Goldbach.SieveRange4Sign
