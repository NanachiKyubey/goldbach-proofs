import Goldbach.SieveRange4MeanAuxHarmonic

/-! The frozen box list is exactly the list of eligible sorted cell lists, without repetition.
The tile numerator is bounded and depends only on the sorted list. -/

namespace Goldbach.SieveRange4Mean

open Finset
open scoped Classical

lemma boxTop_eq (l : List ℕ) : boxTop l = l.sum + l.length := by
  induction l with
  | nil => simp [boxTop]
  | cons a l ih =>
    rw [boxTop_cons, ih, List.sum_cons, List.length_cons]
    ring

lemma sum_ge (b : ℕ) : ∀ l : List ℕ, (∀ v ∈ l, b ≤ v) → l.length * b ≤ l.sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.length_cons, List.sum_cons]
    have ih := sum_ge b l fun v hv => h v (List.mem_cons_of_mem _ hv)
    have ha := h a List.mem_cons_self
    nlinarith

lemma boxes_complete : ∀ (k lo budget : ℕ) (l : List ℕ), l.length = k → l.Pairwise (· ≤ ·) →
    (∀ v ∈ l, lo ≤ v) → l.sum ≤ budget → l ∈ sr4Boxes k lo budget
  | 0, lo, budget, l, hlen, _, _, _ => by
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    simp [sr4Boxes]
  | k + 1, _, _, [], hlen, _, _, _ => by simp at hlen
  | k + 1, lo, budget, b :: l', hlen, hpw, hge, hsum => by
    simp only [sr4Boxes, List.mem_flatMap, List.mem_map, List.mem_range'_1]
    have hpw' := List.pairwise_cons.mp hpw
    have hlen' : l'.length = k := by simpa using hlen
    have hall : ∀ v ∈ l', b ≤ v := hpw'.1
    have hk : (k + 1) * b ≤ budget := by
      have := sum_ge b l' hall
      rw [List.sum_cons] at hsum
      rw [hlen'] at this
      nlinarith
    have hdiv : b ≤ budget / (k + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      linarith
    rw [List.sum_cons] at hsum
    refine ⟨b, ⟨hge b List.mem_cons_self, by omega⟩, l', ?_, rfl⟩
    exact boxes_complete k b (budget - b) l' hlen' hpw'.2 hpw'.1 (by omega)

lemma boxes_nodup : ∀ (k lo budget : ℕ), (sr4Boxes k lo budget).Nodup
  | 0, lo, budget => by simp [sr4Boxes]
  | k + 1, lo, budget => by
    simp only [sr4Boxes]
    rw [List.nodup_flatMap]
    refine ⟨fun b _ => (boxes_nodup k b _).map List.cons_injective, ?_⟩
    apply List.Nodup.pairwise_of_forall_ne List.nodup_range'
    intro a _ b _ hab l hl₁ hl₂
    obtain ⟨l₁, -, rfl⟩ := List.mem_map.mp hl₁
    obtain ⟨l₂, -, he⟩ := List.mem_map.mp hl₂
    exact hab (List.cons_eq_cons.mp he).1.symm

lemma markBoxes_nodup : sr4MarkBoxes.Nodup := by
  unfold sr4MarkBoxes
  rw [List.nodup_flatMap]
  refine ⟨fun k _ => boxes_nodup k 143 571, ?_⟩
  apply List.Nodup.pairwise_of_forall_ne (by decide)
  intro a _ b _ hab l hl₁ hl₂
  exact hab ((boxes_props a 143 571 l hl₁).1.symm.trans (boxes_props b 143 571 l hl₂).1)

lemma mem_markBoxes_of {l : List ℕ} (hpw : l.Pairwise (· ≤ ·)) (h1 : 1 ≤ l.length)
    (h3 : l.length ≤ 3) (hge : ∀ v ∈ l, 143 ≤ v) (hsum : l.sum ≤ 571) : l ∈ sr4MarkBoxes := by
  unfold sr4MarkBoxes
  rw [List.mem_flatMap]
  refine ⟨l.length, by simp; omega, ?_⟩
  exact boxes_complete _ 143 571 l rfl hpw hge hsum

lemma sr3Sort_of_sorted : ∀ (l : List ℕ), l.Pairwise (· ≤ ·) → sr3Sort l = l
  | [], _ => rfl
  | [_], _ => rfl
  | [a, b], h => by
    have hab : a ≤ b := by simpa using h
    simp [sr3Sort, min_eq_left hab, max_eq_right hab]
  | [a, b, c], h => by
    have hab : a ≤ b := List.rel_of_pairwise_cons h List.mem_cons_self
    have hac : a ≤ c := List.rel_of_pairwise_cons h (by simp)
    have hbc : b ≤ c := List.rel_of_pairwise_cons (List.Pairwise.of_cons h) List.mem_cons_self
    simp [sr3Sort, min_eq_left hab, max_eq_right hab, min_eq_left hac, min_eq_left hbc,
      max_eq_right hbc]
  | _ :: _ :: _ :: _ :: _, _ => rfl

lemma eligible_iff (l : List ℕ) :
    sr4Eligible l = true ↔
      1 ≤ l.length ∧ l.length ≤ 3 ∧ (∀ v ∈ l, 143 ≤ v) ∧ l.sum ≤ 571 := by
  simp [sr4Eligible, and_assoc]

lemma sr4Num_bounds (l : List ℕ) : -80000 ≤ sr4Num l ∧ sr4Num l < 2 ^ 24 := by
  unfold sr4Num
  dsimp only
  split_ifs
  · have h := Nat.mod_lt ((sr4Tile ((sr3Sort l).map fun i => (i - 143) / 8)) >>>
      (24 * sr4Lane (sr3Sort l))) (show 0 < 2 ^ 24 by norm_num)
    have h' : (((sr4Tile ((sr3Sort l).map fun i => (i - 143) / 8) >>>
        (24 * sr4Lane (sr3Sort l))) % 2 ^ 24 : ℕ) : ℤ) < 2 ^ 24 := by exact_mod_cast h
    constructor <;> omega
  · norm_num

lemma sr4Num_abs_le (l : List ℕ) : |(sr4Num l : ℝ)| ≤ 2 ^ 24 := by
  obtain ⟨h1, h2⟩ := sr4Num_bounds l
  have : |sr4Num l| ≤ 2 ^ 24 := abs_le.mpr ⟨by omega, by omega⟩
  exact_mod_cast this

lemma sr4Num_ne_zero_eligible {l : List ℕ} (h : sr4Num l ≠ 0) : sr4Eligible (sr3Sort l) = true := by
  by_contra hne
  apply h
  unfold sr4Num
  simp [hne]

lemma mem_markBoxes_of_sr3Num {l : List ℕ} (hpw : l.Pairwise (· ≤ ·)) (h : sr4Num l ≠ 0) :
    l ∈ sr4MarkBoxes := by
  have he := sr4Num_ne_zero_eligible h
  rw [sr3Sort_of_sorted l hpw, eligible_iff] at he
  obtain ⟨h1, h3, hge, hsum⟩ := he
  exact mem_markBoxes_of hpw h1 h3 hge hsum

lemma eligible_entry_le {l : List ℕ} (hpw : l.Pairwise (· ≤ ·)) (h : sr4Num l ≠ 0) :
    ∀ v ∈ l, 143 ≤ v ∧ v ≤ 571 := (markBoxes_props (mem_markBoxes_of_sr3Num hpw h)).2.2.1

end Goldbach.SieveRange4Mean
