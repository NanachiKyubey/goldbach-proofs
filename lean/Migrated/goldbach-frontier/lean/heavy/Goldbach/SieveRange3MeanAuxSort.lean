import Goldbach.SieveRange3MeanAuxHarmonic

/-! The frozen box list is exactly the list of eligible sorted cell lists, without repetition.
The tile numerator is bounded and depends only on the sorted list. -/

namespace Goldbach.SieveRange3Mean

open Finset
open scoped Classical

lemma boxTop_eq (l : List ℕ) : boxTop l = l.sum + l.length := by
  induction l with
  | nil => simp [boxTop]
  | cons a l ih =>
    rw [boxTop_cons, ih, List.sum_cons, List.length_cons]
    ring

lemma boxTop_ge (b : ℕ) : ∀ l : List ℕ, (∀ v ∈ l, b ≤ v) → l.length * (b + 1) ≤ boxTop l
  | [], _ => by simp [boxTop]
  | a :: l, h => by
    rw [boxTop_cons, List.length_cons]
    have ih := boxTop_ge b l fun v hv => h v (List.mem_cons_of_mem _ hv)
    have ha := h a List.mem_cons_self
    nlinarith

lemma boxes_complete : ∀ (k lo budget : ℕ) (l : List ℕ), l.length = k → l.Pairwise (· ≤ ·) →
    (∀ v ∈ l, lo ≤ v) → boxTop l ≤ budget → l ∈ sr3Boxes k lo budget
  | 0, lo, budget, l, hlen, _, _, _ => by
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    simp [sr3Boxes]
  | k + 1, _, _, [], hlen, _, _, _ => by simp at hlen
  | k + 1, lo, budget, b :: l', hlen, hpw, hge, htop => by
    simp only [sr3Boxes, List.mem_flatMap, List.mem_map, List.mem_range'_1]
    have hpw' := List.pairwise_cons.mp hpw
    have hlen' : l'.length = k := by simpa using hlen
    have hall : ∀ v ∈ b :: l', b ≤ v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact le_rfl
      · exact hpw'.1 v hv
    have hk : (k + 1) * (b + 1) ≤ budget := by
      have := boxTop_ge b (b :: l') hall
      rw [List.length_cons, hlen'] at this
      omega
    have hdiv : b + 1 ≤ budget / (k + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      linarith
    rw [boxTop_cons] at htop
    refine ⟨b, ⟨hge b List.mem_cons_self, by omega⟩, l', ?_, rfl⟩
    exact boxes_complete k b (budget - (b + 1)) l' hlen' hpw'.2 hpw'.1 (by omega)

lemma boxes_nodup : ∀ (k lo budget : ℕ), (sr3Boxes k lo budget).Nodup
  | 0, lo, budget => by simp [sr3Boxes]
  | k + 1, lo, budget => by
    simp only [sr3Boxes]
    rw [List.nodup_flatMap]
    refine ⟨fun b _ => (boxes_nodup k b _).map List.cons_injective, ?_⟩
    apply List.Nodup.pairwise_of_forall_ne List.nodup_range'
    intro a _ b _ hab l hl₁ hl₂
    obtain ⟨l₁, -, rfl⟩ := List.mem_map.mp hl₁
    obtain ⟨l₂, -, he⟩ := List.mem_map.mp hl₂
    exact hab (List.cons_eq_cons.mp he).1.symm

lemma markBoxes_nodup : sr3MarkBoxes.Nodup := by
  unfold sr3MarkBoxes
  rw [List.nodup_flatMap]
  refine ⟨fun k _ => boxes_nodup k 138 549, ?_⟩
  apply List.Nodup.pairwise_of_forall_ne (by decide)
  intro a _ b _ hab l hl₁ hl₂
  exact hab ((boxes_props a 138 549 l hl₁).1.symm.trans (boxes_props b 138 549 l hl₂).1)

lemma mem_markBoxes_of {l : List ℕ} (hpw : l.Pairwise (· ≤ ·)) (h1 : 1 ≤ l.length)
    (h3 : l.length ≤ 3) (hge : ∀ v ∈ l, 138 ≤ v) (htop : boxTop l ≤ 549) : l ∈ sr3MarkBoxes := by
  unfold sr3MarkBoxes
  rw [List.mem_flatMap]
  refine ⟨l.length, by simp; omega, ?_⟩
  exact boxes_complete _ 138 549 l rfl hpw hge htop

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
    sr3Eligible l = true ↔
      1 ≤ l.length ∧ l.length ≤ 3 ∧ (∀ v ∈ l, 138 ≤ v) ∧ l.sum + l.length ≤ 549 := by
  simp [sr3Eligible, and_assoc]

lemma sr3Num_bounds (l : List ℕ) : -40000 ≤ sr3Num l ∧ sr3Num l < 2 ^ 24 := by
  unfold sr3Num
  dsimp only
  split_ifs
  · have h := Nat.mod_lt ((sr3Tile ((sr3Sort l).map fun i => (i - 138) / 8)) >>>
      (24 * sr3Lane (sr3Sort l))) (show 0 < 2 ^ 24 by norm_num)
    have h' : (((sr3Tile ((sr3Sort l).map fun i => (i - 138) / 8) >>>
        (24 * sr3Lane (sr3Sort l))) % 2 ^ 24 : ℕ) : ℤ) < 2 ^ 24 := by exact_mod_cast h
    constructor <;> omega
  · norm_num

lemma sr3Num_abs_le (l : List ℕ) : |(sr3Num l : ℝ)| ≤ 2 ^ 24 := by
  obtain ⟨h1, h2⟩ := sr3Num_bounds l
  have : |sr3Num l| ≤ 2 ^ 24 := abs_le.mpr ⟨by omega, by omega⟩
  exact_mod_cast this

lemma sr3Num_ne_zero_eligible {l : List ℕ} (h : sr3Num l ≠ 0) : sr3Eligible (sr3Sort l) = true := by
  by_contra hne
  apply h
  unfold sr3Num
  simp [hne]

lemma mem_markBoxes_of_sr3Num {l : List ℕ} (hpw : l.Pairwise (· ≤ ·)) (h : sr3Num l ≠ 0) :
    l ∈ sr3MarkBoxes := by
  have he := sr3Num_ne_zero_eligible h
  rw [sr3Sort_of_sorted l hpw, eligible_iff] at he
  obtain ⟨h1, h3, hge, hsum⟩ := he
  exact mem_markBoxes_of hpw h1 h3 hge (by rw [boxTop_eq]; exact hsum)

lemma eligible_entry_le {l : List ℕ} (hpw : l.Pairwise (· ≤ ·)) (h : sr3Num l ≠ 0) :
    ∀ v ∈ l, 138 ≤ v ∧ v ≤ 548 := (markBoxes_props (mem_markBoxes_of_sr3Num hpw h)).2.2.1

end Goldbach.SieveRange3Mean
