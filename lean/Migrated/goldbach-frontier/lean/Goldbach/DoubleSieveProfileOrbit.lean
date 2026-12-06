import Goldbach.DoubleSieveProfileIH

/-! # Double sieve · A1: ordered cell tuples against sorted boxes

A sorted list `b` of length five has at most `120 / dsSym b` rearrangements (orbit-stabilizer for
`Perm (Fin 5)` acting on tuples; the stabilizer has `∏ (count v)! = dsSym b` elements). Hence for a
symmetric nonnegative weight supported on the five-prime boxes, the sum over ordered tuples of
cells `≥ 40` is at most `Σ_{b ∈ dsFiveBoxes} (120 / dsSym b) · weight b` (`orbit_sum_le`). -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace DsA1

/-- Ordered cell tuples with entries in `[40, 300]`. -/
def S5 : Finset (Fin 5 → ℕ) := Fintype.piFinset fun _ => Icc 40 300

lemma mem_S5 {c : Fin 5 → ℕ} : c ∈ S5 ↔ ∀ i, c i ∈ Icc 40 300 := by
  unfold S5; exact Fintype.mem_piFinset

attribute [irreducible] S5

/-- Weight of a cell list: overshoot numerator times Irwin–Hall value over the cell product. -/
def gL (τ : DSTable) (b : List ℕ) : ℝ :=
  (dsRNum τ b : ℝ) / 10000 * dsIH5 (300 - b.sum) / (b.prod : ℝ)

lemma dsIH5_nonneg (σ : ℕ) : 0 ≤ dsIH5 σ := by unfold dsIH5; split_ifs <;> norm_num

lemma gL_nonneg (τ : DSTable) (b : List ℕ) : 0 ≤ gL τ b := by
  unfold gL
  have := DsM1.dsRNum_nonneg τ b
  have : (0 : ℝ) ≤ dsRNum τ b := by exact_mod_cast this
  have := dsIH5_nonneg (300 - b.sum)
  positivity

lemma gL_perm (τ : DSTable) {b b' : List ℕ} (h : b.Perm b') : gL τ b = gL τ b' := by
  unfold gL
  rw [DsM1.dsRNum_perm τ h, h.sum_eq, h.prod_eq]

/-- Completeness of `dsBoxesBetween`. -/
lemma mem_boxes : ∀ (k lo smin smax : ℕ) (b : List ℕ), b.length = k → b.Pairwise (· ≤ ·) →
    (∀ v ∈ b, lo ≤ v) → smin ≤ b.sum → b.sum ≤ smax → b ∈ dsBoxesBetween k lo smin smax
  | 0, lo, smin, smax, b, hl, _, _, h1, _ => by
    have : b = [] := List.eq_nil_of_length_eq_zero hl
    subst this
    simp only [List.sum_nil, nonpos_iff_eq_zero] at h1
    simp [dsBoxesBetween, h1]
  | k + 1, lo, smin, smax, b, hl, hs, hlo, h1, h2 => by
    obtain ⟨h, t, rfl⟩ : ∃ h t, b = h :: t := by
      cases b with
      | nil => simp at hl
      | cons h t => exact ⟨h, t, rfl⟩
    simp only [List.length_cons, add_left_inj] at hl
    rw [List.pairwise_cons] at hs
    have hht : ∀ v ∈ t, h ≤ v := hs.1
    have hsum : (h :: t).sum = h + t.sum := List.sum_cons
    have hkh : (k + 1) * h ≤ h + t.sum := by
      have : k * h ≤ t.sum := by
        have := List.card_nsmul_le_sum t h hht
        simpa [hl, smul_eq_mul] using this
      linarith
    have hh : h ≤ smax / (k + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega)]; rw [hsum] at h2; linarith
    simp only [dsBoxesBetween, List.mem_flatMap, List.mem_map, List.mem_range']
    refine ⟨h, ⟨h - lo, ?_, by have := hlo h (by simp); omega⟩, t, ?_, rfl⟩
    · have := hlo h (by simp); omega
    · rw [hsum] at h1 h2
      exact mem_boxes k h (smin - h) (smax - h) t hl hs.2 hht (by omega) (by omega)

lemma mem_fiveBoxes {b : List ℕ} (hl : b.length = 5) (hs : b.SortedLE) (hlo : ∀ v ∈ b, 40 ≤ v)
    (h1 : 296 ≤ b.sum) (h2 : b.sum ≤ 299) : b ∈ dsFiveBoxes :=
  mem_boxes 5 40 296 299 b hl (List.sortedLE_iff_pairwise.mp hs) hlo h1 h2

/-- The list as a vector. -/
def vb (b : List ℕ) (hb : b.length = 5) : List.Vector ℕ 5 := ⟨b, hb⟩

/-- Rearrangements of a sorted list are images of permutations. -/
lemma fiber_sub {b : List ℕ} (hb : b.length = 5) (hs : b.SortedLE) {c : Fin 5 → ℕ}
    (hc : (List.ofFn c).insertionSort (· ≤ ·) = b) :
    c ∈ (univ : Finset (Equiv.Perm (Fin 5))).image fun σ : Equiv.Perm (Fin 5) => List.Vector.get (vb b hb) ∘ ⇑σ := by
  set v := List.Vector.get (vb b hb)
  have hp : (List.ofFn c).Perm b := hc ▸ (List.perm_insertionSort _ _).symm
  set σ := Tuple.sort c
  have h1 : (List.ofFn (c ∘ σ)).Perm b := (Equiv.Perm.ofFn_comp_perm σ c).trans hp
  have h2 : (List.ofFn (c ∘ σ)).SortedLE := List.sortedLE_ofFn_iff.mpr (Tuple.monotone_sort c)
  have h3 : List.ofFn (c ∘ σ) = b := h1.eq_of_sortedLE h2 hs
  have hvb : List.ofFn v = b := by
    have := List.Vector.toList_ofFn v
    rw [List.Vector.ofFn_get] at this
    exact this.symm
  have h4 : c ∘ σ = v := List.ofFn_injective (h3.trans hvb.symm)
  refine mem_image.mpr ⟨σ⁻¹, mem_univ _, ?_⟩
  funext i
  rw [← h4]
  simp

/-- At most `120 / dsSym b` rearrangements. -/
lemma fiber_card {b : List ℕ} (hb : b.length = 5) (hs : b.SortedLE) (T : Finset (Fin 5 → ℕ)) :
    ((T.filter fun c => (List.ofFn c).insertionSort (· ≤ ·) = b).card : ℝ) * dsSym b ≤ 120 := by
  set v := List.Vector.get (vb b hb)
  set I := (univ : Finset (Equiv.Perm (Fin 5))).image fun σ : Equiv.Perm (Fin 5) => v ∘ ⇑σ
  have hsub : (T.filter fun c => (List.ofFn c).insertionSort (· ≤ ·) = b) ⊆ I := fun c hc =>
    fiber_sub hb hs (mem_filter.mp hc).2
  -- orbit times stabilizer
  have hstab : ∀ w ∈ I, ((univ : Finset (Equiv.Perm (Fin 5))).filter
      fun σ : Equiv.Perm (Fin 5) => v ∘ ⇑σ = w).card =
      Fintype.card {g : Equiv.Perm (Fin 5) // v ∘ g = v} := by
    intro w hw
    obtain ⟨τ, -, rfl⟩ := mem_image.mp hw
    rw [Fintype.card_subtype]
    refine card_bij (fun σ _ => σ * τ⁻¹) (fun σ hσ => ?_) (fun a _ b _ h => by simpa using h)
      (fun g hg => ⟨g * τ, ?_, by simp⟩)
    · simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      funext i
      have := congrFun hσ (τ⁻¹ i)
      simpa using this
    · simp only [mem_filter, mem_univ, true_and] at hg ⊢
      funext i
      have := congrFun hg (τ i)
      simpa using this
  have horbit : (I.card : ℝ) * Fintype.card {g : Equiv.Perm (Fin 5) // v ∘ g = v} = 120 := by
    have h := card_eq_sum_card_image (fun σ : Equiv.Perm (Fin 5) => v ∘ ⇑σ)
      (univ : Finset (Equiv.Perm (Fin 5)))
    rw [sum_congr rfl hstab, sum_const, smul_eq_mul, card_univ, Fintype.card_perm,
      Fintype.card_fin] at h
    have : (I.card * Fintype.card {g : Equiv.Perm (Fin 5) // v ∘ g = v} : ℕ) = 120 := by
      rw [← h]; rfl
    exact_mod_cast this
  have hsym : Fintype.card {g : Equiv.Perm (Fin 5) // v ∘ g = v} = dsSym b := by
    rw [DomMulAct.stabilizer_card']
    have himg : (univ : Finset (Fin 5)).image v = b.toFinset := by
      ext i
      simp only [mem_image, mem_univ, true_and, List.mem_toFinset]
      constructor
      · rintro ⟨a, rfl⟩
        exact List.Vector.get_mem a (vb b hb)
      · intro hi
        obtain ⟨n, hn⟩ := List.mem_iff_get.mp hi
        refine ⟨Fin.cast hb n, ?_⟩
        simpa [v, vb, List.Vector.get] using hn
    have hcount : ∀ i, Fintype.card {a : Fin 5 // v a = i} = b.count i := fun i => by
      rw [Fintype.card_subtype]
      exact Fin.card_filter_univ_eq_vector_get_eq_count i (vb b hb)
    rw [himg]
    simp only [hcount]
    unfold dsSym
    rw [← List.prod_toFinset _ (List.nodup_dedup b)]
    congr 1
    ext i
    simp
  have hcard := card_le_card hsub
  rw [hsym] at horbit
  have hsym0 : (0 : ℝ) ≤ dsSym b := Nat.cast_nonneg _
  calc _ ≤ (I.card : ℝ) * dsSym b := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hsym0
    _ = 120 := horbit

lemma toFinset_sum_le {L : List (List ℕ)} {g : List ℕ → ℝ} (hg : ∀ b, 0 ≤ g b) :
    ∑ b ∈ L.toFinset, g b ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ L.toFinset
    · rw [insert_eq_of_mem ha]; linarith [hg a]
    · rw [sum_insert ha]; linarith

/-- Ordered tuples against sorted boxes. -/
lemma orbit_sum_le (τ : DSTable) :
    ∑ c ∈ S5, gL τ (List.ofFn c) ≤ (dsFiveBoxes.map fun b => 120 / (dsSym b : ℝ) * gL τ b).sum := by
  let srt : (Fin 5 → ℕ) → List ℕ := fun c => (List.ofFn c).insertionSort (· ≤ ·)
  let S' := S5.filter fun c => gL τ (List.ofFn c) ≠ 0
  have h1 : ∑ c ∈ S5, gL τ (List.ofFn c) = ∑ c ∈ S', gL τ (srt c) := by
    rw [← sum_filter_ne_zero]
    exact sum_congr rfl fun c _ => gL_perm τ (List.perm_insertionSort _ _).symm
  have hmem : ∀ c ∈ S', srt c ∈ dsFiveBoxes := by
    intro c hc
    obtain ⟨hc5, hne⟩ := mem_filter.mp hc
    have hp : (srt c).Perm (List.ofFn c) := List.perm_insertionSort _ _
    have hl : (srt c).length = 5 := by rw [hp.length_eq, List.length_ofFn]
    have hlo : ∀ v ∈ srt c, 40 ≤ v := fun v hv => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (hp.subset hv)
      exact (mem_Icc.mp (mem_S5.mp hc5 i)).1
    have hR : dsRNum τ (srt c) ≠ 0 := by
      intro h0
      apply hne
      rw [gL_perm τ hp.symm]
      unfold gL; rw [h0]; simp
    have hsorted : (srt c).insertionSort (· ≤ ·) = srt c :=
      (List.perm_insertionSort _ _).eq_of_sortedLE List.sortedLE_insertionSort
        List.sortedLE_insertionSort
    unfold dsRNum at hR
    simp only [hsorted] at hR
    split_ifs at hR with hcond
    · have hH : dsH = 300 := rfl
      rw [hH] at hcond
      exact mem_fiveBoxes hl List.sortedLE_insertionSort hlo (by omega) (by omega)
    · exact absurd rfl hR
  have h2 : ∑ c ∈ S', gL τ (srt c) = ∑ b ∈ S'.image srt,
      ((S'.filter fun c => srt c = b).card : ℝ) * gL τ b := by
    rw [sum_comp]
    simp [nsmul_eq_mul]
  rw [h1, h2]
  calc ∑ b ∈ S'.image srt, ((S'.filter fun c => srt c = b).card : ℝ) * gL τ b
      ≤ ∑ b ∈ S'.image srt, 120 / (dsSym b : ℝ) * gL τ b := by
        refine sum_le_sum fun b hb => ?_
        obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
        have hp : (srt c).Perm (List.ofFn c) := List.perm_insertionSort _ _
        have hl : (srt c).length = 5 := by rw [hp.length_eq, List.length_ofFn]
        have hfc := fiber_card hl List.sortedLE_insertionSort S'
        have hsym : (0 : ℝ) < dsSym (srt c) := by
          unfold dsSym
          exact_mod_cast List.prod_pos fun a ha => by
            obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
            exact Nat.factorial_pos _
        refine mul_le_mul_of_nonneg_right ?_ (gL_nonneg τ _)
        rw [le_div_iff₀ hsym]
        exact hfc
    _ ≤ ∑ b ∈ dsFiveBoxes.toFinset, 120 / (dsSym b : ℝ) * gL τ b := by
        refine sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) (fun b _ _ => ?_)
        · obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
          exact List.mem_toFinset.mpr (hmem c hc)
        · exact mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _)) (gL_nonneg τ b)
    _ ≤ _ := toFinset_sum_le fun b =>
        mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _)) (gL_nonneg τ b)

lemma rmass_eq (τ : DSTable) :
    (dsFiveBoxes.map fun b => 300 / 120 * (120 / (dsSym b : ℝ) * gL τ b)).sum = dsRMass τ := by
  unfold dsRMass gL
  congr 1
  refine List.map_congr_left fun b _ => ?_
  ring

end DsA1

end

end Goldbach
