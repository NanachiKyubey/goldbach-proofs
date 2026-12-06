import Goldbach.DoubleSieve6PiecesColumns
import Goldbach.DoubleSieve5PiecesIntervals

/-! The Type I key gives a single interval on a cofactor at each fixed
marked divisor. Each ordered pair of side bins gives one interval on a
stopped factor, with the original side reconstructed before testing. -/

namespace Goldbach.DS6.Pieces

open Finset
open scoped Classical

noncomputable section

def knotExponent (g : Grid) (b : ℕ) : ℝ := (b : ℝ) / g.denominator

theorem knot_le_iff (g : Grid) (hH : 0 < g.denominator) {b d : ℕ} {n : ℝ}
    (hn : 1 < n) (hd : 0 < d) :
    (b : ℝ) ≤ g.denominator * relative n d ↔ n ^ knotExponent g b ≤ (d : ℝ) := by
  have hHr : 0 < (g.denominator : ℝ) := Nat.cast_pos.mpr hH
  rw [Real.rpow_le_iff_le_log (zero_lt_one.trans hn) (Nat.cast_pos.mpr hd)]
  unfold knotExponent relative
  rw [mul_comm (g.denominator : ℝ), ← div_le_iff₀ hHr, le_div_iff₀ (Real.log_pos hn)]

theorem below_iff (g : Grid) (hH : 0 < g.denominator) {b d : ℕ} {n : ℝ}
    (hn : 1 < n) (hd : 0 < d) :
    below g b n d ↔ (d : ℝ) < n ^ knotExponent g b := by
  unfold below
  simpa only [not_le] using not_congr (knot_le_iff g hH (b := b) hn hd)

private theorem relative_fixed {b c : ℝ} (hb : 1 < b) (hbc : b ≤ c) (d : ℕ) :
    relative c d ≤ relative b d :=
  div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) (Real.log_pos hb)
    (Real.log_le_log (zero_lt_one.trans hb) hbc)

private theorem relative_divisor (n : ℝ) (hn : 1 < n) :
    Monotone (relative n) := by
  intro d e hde
  unfold relative
  apply div_le_div_of_nonneg_right _ (Real.log_pos hn).le
  by_cases hd : d = 0
  · simp [hd, Real.log_natCast_nonneg]
  exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)) (Nat.cast_le.mpr hde)

private theorem relative_moving {a b k u : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hk : 1 < a * k)
    (hu : 0 < u) (huk : u ≤ k) :
    relative (a * k : ℕ) (a * u) ≤ relative (b * k : ℕ) (b * u) := by
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := ha0.trans_le hab
  have hk0 : 0 < k := hu.trans_le huk
  have hak : (1 : ℝ) < (a * k : ℕ) := by exact_mod_cast hk
  have hbk : (1 : ℝ) < (b * k : ℕ) := hak.trans_le
    (Nat.cast_le.mpr (Nat.mul_le_mul_right k hab))
  have he (s : ℕ) (hs : 0 < s) (hsK : 1 < (s * k : ℕ)) :
      relative (s * k : ℕ) (s * u) =
        1 - (Real.log k - Real.log u) / Real.log (s * k : ℕ) := by
    have hL : 0 < Real.log (s * k : ℕ) := Real.log_pos (by exact_mod_cast hsK)
    unfold relative
    field_simp [hL.ne']
    have hnz (d : ℕ) (hd : 0 < d) : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
    push_cast
    rw [Real.log_mul (hnz s hs) (hnz u hu), Real.log_mul (hnz s hs) (hnz k hk0)]
    ring
  rw [he a ha0 hk, he b hb0 (by exact_mod_cast hbk)]
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left
    (sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hu) (Nat.cast_le.mpr huk)))
    (Real.log_pos hak) (Real.log_le_log (zero_lt_one.trans hak)
      (Nat.cast_le.mpr (Nat.mul_le_mul_right k hab)))

private theorem primeCell_mono (g : Grid) : Monotone g.primeCell :=
  fun _ _ h => Nat.sub_le_sub_right (bin_mono g _ h) _

private theorem markCells_eq_map (g : Grid) {n : ℝ} (hn : 1 < n) (d : ℕ) :
    markCells g n d = d.primeFactorsList.map (fun q => g.primeCell (relative n q)) := by
  unfold markCells
  apply (List.perm_insertionSort _ _).eq_of_pairwise' (List.pairwise_insertionSort _ _)
  rw [List.pairwise_map]
  exact (List.sortedLE_iff_pairwise.mp (Nat.primeFactorsList_sorted d)).imp
    (fun h => primeCell_mono g (relative_divisor n hn h))

private theorem map_eq_between {α β : Type*} [PartialOrder β] (l : List α) {f g h : α → β}
    (hl : ∀ i, f i ≤ g i) (hr : ∀ i, g i ≤ h i) (he : l.map f = l.map h) :
    l.map g = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.cons.injEq] at he ⊢
    exact ⟨(hl a).antisymm (he.1 ▸ hr a) |>.symm, ih he.2⟩

/-- The two single-cofactor cases. The constant is the divisor-one term. -/
def singleTest (g : Grid) (key : Key) (n : ℝ) (d : ℕ) : Prop :=
  match key with
  | .constant => d = 1
  | .typeI cells aggregate =>
    1 < d ∧ (d : ℝ) < n ∧ below g g.typeILimit n d ∧
      markCells g n d = cells ∧ aggregateCell g n d = aggregate
  | _ => False

private theorem single_between (g : Grid) (key : Key) (d : ℕ) {a b c : ℝ}
    (ha : 1 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    singleTest g key a d → singleTest g key c d → singleTest g key b d := by
  cases key with
  | constant => exact fun h _ => h
  | full _ | split _ _ _ => exact fun h _ => h
  | typeI cells aggregate =>
    intro h₁ h₂
    obtain ⟨hd, hda, hcut, hcells, haggregate⟩ := h₁
    obtain ⟨_, _, _, hcells', haggregate'⟩ := h₂
    have hb := ha.trans_le hab
    have hc := hb.trans_le hbc
    have hcut' : below g g.typeILimit b d := by
      unfold below at *
      exact (mul_le_mul_of_nonneg_left (relative_fixed ha hab d) (Nat.cast_nonneg _)).trans_lt hcut
    refine ⟨hd, hda.trans_le hab, hcut', ?_, ?_⟩
    · rw [markCells_eq_map g ha] at hcells
      rw [markCells_eq_map g hc] at hcells'
      rw [markCells_eq_map g hb]
      exact (map_eq_between _ (fun i => primeCell_mono g (relative_fixed hb hbc i))
        (fun i => primeCell_mono g (relative_fixed ha hab i)) (hcells'.trans hcells.symm)).trans hcells'
    · by_cases hg : d.primeFactorsList.length = 1 ∨ g.aggregateKnots = []
      · simpa only [aggregateCell, hg, if_true] using haggregate
      · simp only [aggregateCell, hg, if_false] at haggregate haggregate' ⊢
        have he := Option.some.inj (haggregate'.trans haggregate.symm)
        have hl := bin_mono g g.aggregateKnots (relative_fixed hb hbc d)
        have hr := bin_mono g g.aggregateKnots (relative_fixed ha hab d)
        exact (congrArg some (hr.antisymm (he ▸ hl))).trans haggregate

def outputTest (I : ℝ × ℝ) (n : ℝ) : Prop := 1 < n ∧ I.1 < n ∧ n ≤ I.2

theorem single_interval (g : Grid) (key : Key) (I : ℝ × ℝ) {Y k : ℕ}
    (d : ℕ) :
    ∃ lo hi : ℕ, lo ≤ Y ∧ hi ≤ Y ∧ ∀ j ∈ Icc 1 Y,
      (outputTest I (j * k : ℕ) ∧ singleTest g key (j * k : ℕ) d) ↔ lo < j ∧ j ≤ hi := by
  apply DS5Pieces.integer_interval_of_convex
  intro a b c _ _ hab hbc h₁ h₂
  have h₁₂ : (a * k : ℕ) ≤ b * k := Nat.mul_le_mul_right _ hab
  have h₂₃ : (b * k : ℕ) ≤ c * k := Nat.mul_le_mul_right _ hbc
  have hleft : (a * k : ℕ) ≤ ((b * k : ℕ) : ℝ) := Nat.cast_le.mpr h₁₂
  have hright : (b * k : ℕ) ≤ ((c * k : ℕ) : ℝ) := Nat.cast_le.mpr h₂₃
  exact ⟨⟨h₁.1.1.trans_le hleft, h₁.1.2.1.trans_le hleft, hright.trans h₂.1.2.2⟩,
    single_between g key d h₁.1.1 hleft hright h₁.2 h₂.2⟩

def primeTest (g : Grid) (cell : ℕ) (n : ℝ) (p : ℕ) : Prop :=
  below g g.shortLimit n p ∧ g.primeCell (relative n p) = cell

def sideTest (g : Grid) (cell : ℕ) (n : ℝ) (u : ℕ) : Prop :=
  1 < u ∧ g.bin g.sideKnots (relative n u) = cell

theorem fixed_prime_interval (g : Grid) (cell z : ℕ) {n : ℝ} (hn : 1 < n) (Y : ℕ) :
    ∃ lo hi : ℕ, lo ≤ Y ∧ hi ≤ Y ∧ ∀ p ∈ Icc 1 Y,
      (z ≤ p ∧ primeTest g cell n p) ↔ lo < p ∧ p ≤ hi := by
  apply DS5Pieces.integer_interval_of_convex
  intro a b c _ _ hab hbc h₁ h₂
  have hm := relative_divisor n hn
  have hcut : below g g.shortLimit n b :=
    (mul_le_mul_of_nonneg_left (hm hbc) (Nat.cast_nonneg _)).trans_lt h₂.2.1
  exact ⟨h₁.1.trans hab, hcut, le_antisymm
    ((primeCell_mono g (hm hbc)).trans_eq h₂.2.2)
    (h₁.2.2 ▸ primeCell_mono g (hm hab))⟩

theorem fixed_side_interval (g : Grid) (cell : ℕ) {n : ℝ} (hn : 1 < n) (Y : ℕ) :
    ∃ lo hi : ℕ, lo ≤ Y ∧ hi ≤ Y ∧ ∀ u ∈ Icc 1 Y,
      sideTest g cell n u ↔ lo < u ∧ u ≤ hi := by
  apply DS5Pieces.integer_interval_of_convex
  intro a b c _ _ hab hbc h₁ h₂
  have hm := relative_divisor n hn
  exact ⟨h₁.1.trans_le hab, le_antisymm
    ((bin_mono g _ (hm hbc)).trans_eq h₂.2)
    (h₁.2 ▸ bin_mono g _ (hm hab))⟩

/-- Either stopped orientation uses this interval, with the stopped side
in the moving position and the other original side held fixed. -/
theorem stopped_pair_interval (g : Grid) (I : ℝ × ℝ) (cp cm cf : ℕ) {Y k u : ℕ}
    (hu : 0 < u) (huk : u ≤ k) (p v : ℕ) :
    ∃ lo hi : ℕ, lo ≤ Y ∧ hi ≤ Y ∧ ∀ s ∈ Icc 1 Y,
      (outputTest I (s * k : ℕ) ∧ primeTest g cp (s * k : ℕ) p ∧
        sideTest g cm (s * k : ℕ) (s * u) ∧ sideTest g cf (s * k : ℕ) v) ↔
        lo < s ∧ s ≤ hi := by
  apply DS5Pieces.integer_interval_of_convex
  intro a b c ha _ hab hbc h₁ h₂
  have hab' : (a * k : ℕ) ≤ b * k := Nat.mul_le_mul_right _ hab
  have hbc' : (b * k : ℕ) ≤ c * k := Nat.mul_le_mul_right _ hbc
  have hl : (a * k : ℕ) ≤ ((b * k : ℕ) : ℝ) := Nat.cast_le.mpr hab'
  have hr : (b * k : ℕ) ≤ ((c * k : ℕ) : ℝ) := Nat.cast_le.mpr hbc'
  have h₁' := h₁.1.1
  have h₂' := h₁'.trans_le hl
  have hmono₁ (d : ℕ) := relative_fixed h₁' hl d
  have hmono₂ (d : ℕ) := relative_fixed h₂' hr d
  refine ⟨⟨h₂', h₁.1.2.1.trans_le hl, hr.trans h₂.1.2.2⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_left (hmono₁ p) (Nat.cast_nonneg _)).trans_lt h₁.2.1.1
  · exact le_antisymm
      ((primeCell_mono g (hmono₁ p)).trans_eq h₁.2.1.2)
      (h₂.2.1.2 ▸ primeCell_mono g (hmono₂ p))
  · exact h₁.2.2.1.1.trans_le (Nat.mul_le_mul_right _ hab)
  · exact le_antisymm
      ((bin_mono g _ (relative_moving (ha.trans hab) hbc (by exact_mod_cast h₂') hu huk)).trans_eq h₂.2.2.1.2)
      (h₁.2.2.1.2 ▸ bin_mono g _ (relative_moving ha hab (by exact_mod_cast h₁') hu huk))
  · exact h₁.2.2.2.1
  · exact le_antisymm
      ((bin_mono g _ (hmono₁ v)).trans_eq h₁.2.2.2.2)
      (h₂.2.2.2.2 ▸ bin_mono g _ (hmono₂ v))

end

end Goldbach.DS6.Pieces
