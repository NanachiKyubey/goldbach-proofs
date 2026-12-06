import Goldbach.DoubleSieve3MeanAuxHarmonic

/-! # Double sieve 3, module M2m: the mark boxes are the eligible sorted cell lists

Parameterized copy of `DoubleSieveMeanAuxSort` (one to four cells, `insertionSort` for `sr3Sort`):
`ds3MarkBoxes` is exactly the list of eligible sorted cell lists (`ds3Eligible`), without repetition;
the table numerator `ds3Num τ` vanishes off it and is bounded by `5·10^8` when `ds3TableOK τ`. -/

namespace Goldbach.Ds3M2m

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

lemma boxes_complete : ∀ (k lo smin smax : ℕ) (l : List ℕ), l.length = k → l.Pairwise (· ≤ ·) →
    (∀ v ∈ l, lo ≤ v) → smin ≤ l.sum → l.sum ≤ smax → l ∈ dsBoxesBetween k lo smin smax
  | 0, lo, smin, smax, l, hlen, _, _, hmin, _ => by
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    have hs : smin = 0 := by simpa using hmin
    simp [dsBoxesBetween, hs]
  | k + 1, _, _, _, [], hlen, _, _, _, _ => by simp at hlen
  | k + 1, lo, smin, smax, b :: l', hlen, hpw, hge, hmin, hsum => by
    simp only [dsBoxesBetween, List.mem_flatMap, List.mem_map, List.mem_range'_1]
    have hpw' := List.pairwise_cons.mp hpw
    have hlen' : l'.length = k := by simpa using hlen
    have hall : ∀ v ∈ l', b ≤ v := hpw'.1
    have hk : (k + 1) * b ≤ smax := by
      have := sum_ge b l' hall
      rw [List.sum_cons] at hsum
      rw [hlen'] at this
      nlinarith
    have hdiv : b ≤ smax / (k + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      linarith
    rw [List.sum_cons] at hsum hmin
    have hb0 := hge b List.mem_cons_self
    refine ⟨b, ⟨hb0, by omega⟩, l', ?_, rfl⟩
    exact boxes_complete k b (smin - b) (smax - b) l' hlen' hpw'.2 hpw'.1 (by omega) (by omega)

lemma boxes_nodup : ∀ (k lo smin smax : ℕ), (dsBoxesBetween k lo smin smax).Nodup
  | 0, lo, smin, smax => by
    simp only [dsBoxesBetween]
    split_ifs <;> simp
  | k + 1, lo, smin, smax => by
    simp only [dsBoxesBetween]
    rw [List.nodup_flatMap]
    refine ⟨fun b _ => (boxes_nodup k b _ _).map List.cons_injective, ?_⟩
    apply List.Nodup.pairwise_of_forall_ne List.nodup_range'
    intro a _ b _ hab l hl₁ hl₂
    obtain ⟨l₁, -, rfl⟩ := List.mem_map.mp hl₁
    obtain ⟨l₂, -, he⟩ := List.mem_map.mp hl₂
    exact hab (List.cons_eq_cons.mp he).1.symm

lemma markBoxes_nodup : ds3MarkBoxes.Nodup := by
  unfold ds3MarkBoxes
  rw [List.nodup_flatMap]
  refine ⟨fun k _ => boxes_nodup k _ _ _, ?_⟩
  apply List.Nodup.pairwise_of_forall_ne (by decide)
  intro a _ b _ hab l hl₁ hl₂
  exact hab ((boxes_props a _ _ _ l hl₁).1.symm.trans (boxes_props b _ _ _ l hl₂).1)

lemma mem_markBoxes_of {l : List ℕ} (hpw : l.Pairwise (· ≤ ·)) (h1 : 1 ≤ l.length)
    (h3 : l.length ≤ 4) (hge : ∀ v ∈ l, 68 ≤ v) (hsum : l.sum ≤ 295) : l ∈ ds3MarkBoxes := by
  unfold ds3MarkBoxes
  rw [List.mem_flatMap]
  refine ⟨l.length, by simp; omega, ?_⟩
  exact boxes_complete _ ds3L0 0 (ds3U - 1) l rfl hpw (fun v hv => by rw [ds3L0_eq]; exact hge v hv)
    (Nat.zero_le _) (by rw [ds3U_eq]; exact hsum)

lemma sort_of_sorted (l : List ℕ) (h : l.Pairwise (· ≤ ·)) : l.insertionSort (· ≤ ·) = l :=
  List.Pairwise.insertionSort_eq h

lemma eligible_iff (l : List ℕ) :
    ds3Eligible l = true ↔
      1 ≤ l.length ∧ l.length ≤ 4 ∧ (∀ v ∈ l, 68 ≤ v) ∧ l.sum ≤ 295 := by
  simp only [ds3Eligible, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
  rw [ds3L0_eq, ds3U_eq]
  constructor
  · rintro ⟨h1, h3, hge, hs⟩
    exact ⟨h1, h3, hge, by omega⟩
  · rintro ⟨h1, h3, hge, hs⟩
    exact ⟨h1, h3, hge, by omega⟩

/-- A nonzero numerator forces the sorted list to be eligible. -/
lemma ds3Num_ne_zero_eligible {τ : DSTable} {l : List ℕ} (h : ds3Num τ l ≠ 0) :
    ds3Eligible (l.insertionSort (· ≤ ·)) = true := by
  by_contra hne
  apply h
  unfold ds3Num
  simp [hne]

lemma mem_markBoxes_of_ds3Num {τ : DSTable} {l : List ℕ} (hpw : l.Pairwise (· ≤ ·))
    (h : ds3Num τ l ≠ 0) : l ∈ ds3MarkBoxes := by
  have he := ds3Num_ne_zero_eligible h
  rw [sort_of_sorted l hpw, eligible_iff] at he
  obtain ⟨h1, h3, hge, hsum⟩ := he
  exact mem_markBoxes_of hpw h1 h3 hge hsum

lemma eligible_entry_le {τ : DSTable} {l : List ℕ} (hpw : l.Pairwise (· ≤ ·))
    (h : ds3Num τ l ≠ 0) : ∀ v ∈ l, 68 ≤ v ∧ v ≤ 295 :=
  (markBoxes_props (mem_markBoxes_of_ds3Num hpw h)).2.2.1

lemma ds3Num_abs_le_real {τ : DSTable} (hτ : ds3TableOK τ) (l : List ℕ) :
    |(ds3Num τ l : ℝ)| ≤ 500000000 := by
  have := ds3Num_abs_le hτ l
  have h : |(ds3Num τ l : ℝ)| = ((|ds3Num τ l| : ℤ) : ℝ) := (Int.cast_abs).symm
  rw [h]
  exact_mod_cast this

end Goldbach.Ds3M2m
