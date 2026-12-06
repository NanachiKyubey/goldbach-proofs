import Goldbach.DoubleSieveMeanAuxHarmonic
import Goldbach.DoubleSieveSignsCells

/-! # Double sieve, module M2: the mark boxes are the eligible sorted cell lists

Parameterized copy of `SieveRange4MeanAuxSort`: `dsMarkBoxes` is exactly the list of eligible sorted
cell lists (`dsEligible`), without repetition; the table numerator `dsNum τ` vanishes off it and is
bounded by `40000` when `dsTableOK τ`. -/

namespace Goldbach.DsM2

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

lemma markBoxes_nodup : dsMarkBoxes.Nodup := by
  unfold dsMarkBoxes
  rw [List.nodup_flatMap]
  refine ⟨fun k _ => boxes_nodup k _ _ _, ?_⟩
  apply List.Nodup.pairwise_of_forall_ne (by decide)
  intro a _ b _ hab l hl₁ hl₂
  exact hab ((boxes_props a _ _ _ l hl₁).1.symm.trans (boxes_props b _ _ _ l hl₂).1)

lemma mem_markBoxes_of {l : List ℕ} (hpw : l.Pairwise (· ≤ ·)) (h1 : 1 ≤ l.length)
    (h3 : l.length ≤ 3) (hge : ∀ v ∈ l, 40 ≤ v) (hsum : l.sum ≤ 169) : l ∈ dsMarkBoxes := by
  unfold dsMarkBoxes
  rw [List.mem_flatMap]
  refine ⟨l.length, by simp; omega, ?_⟩
  exact boxes_complete _ dsL0 0 (dsU - 1) l rfl hpw (fun v hv => by rw [dsL0_eq]; exact hge v hv)
    (Nat.zero_le _) (by rw [dsU_eq]; exact hsum)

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
    dsEligible l = true ↔
      1 ≤ l.length ∧ l.length ≤ 3 ∧ (∀ v ∈ l, 40 ≤ v) ∧ l.sum ≤ 169 := by
  simp only [dsEligible, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
  rw [dsL0_eq, dsU_eq]
  constructor
  · rintro ⟨h1, h3, hge, hs⟩
    exact ⟨h1, h3, hge, by omega⟩
  · rintro ⟨h1, h3, hge, hs⟩
    exact ⟨h1, h3, hge, by omega⟩

/-- A nonzero numerator forces the sorted list to be eligible. -/
lemma dsNum_ne_zero_eligible {τ : DSTable} {l : List ℕ} (h : dsNum τ l ≠ 0) :
    dsEligible (sr3Sort l) = true := by
  by_contra hne
  apply h
  unfold dsNum
  simp [hne]

lemma mem_markBoxes_of_dsNum {τ : DSTable} {l : List ℕ} (hpw : l.Pairwise (· ≤ ·))
    (h : dsNum τ l ≠ 0) : l ∈ dsMarkBoxes := by
  have he := dsNum_ne_zero_eligible h
  rw [sr3Sort_of_sorted l hpw, eligible_iff] at he
  obtain ⟨h1, h3, hge, hsum⟩ := he
  exact mem_markBoxes_of hpw h1 h3 hge hsum

lemma eligible_entry_le {τ : DSTable} {l : List ℕ} (hpw : l.Pairwise (· ≤ ·))
    (h : dsNum τ l ≠ 0) : ∀ v ∈ l, 40 ≤ v ∧ v ≤ 169 :=
  (markBoxes_props (mem_markBoxes_of_dsNum hpw h)).2.2.1

lemma dsNum_abs_le_real {τ : DSTable} (hτ : dsTableOK τ) (l : List ℕ) :
    |(dsNum τ l : ℝ)| ≤ 40000 := by
  have := DsM1.dsNum_abs_le hτ l
  have h : |(dsNum τ l : ℝ)| = ((|dsNum τ l| : ℤ) : ℝ) := (Int.cast_abs).symm
  rw [h]
  exact_mod_cast this

end Goldbach.DsM2
