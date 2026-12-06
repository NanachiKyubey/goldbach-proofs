import Goldbach.DoubleSieve3ProfileMassInt5
import Goldbach.DoubleSieveProfileOrbit

/-! # Double sieve 3 · A2m: ordered cell tuples against sorted boxes (any length)

A sorted list `b` of length `k` has at most `k! / dsSym b` rearrangements; hence for a symmetric
weight, nonnegative on lists of `k` cells `≥ 68` and supported on sums in `[525 - k, 523]`, the sum
over ordered tuples is at most `Σ_{b ∈ ds3OverBoxes k} (k! / dsSym b) · weight b` (`orbit_sum_le`). -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace Ds3Am

/-- Soundness of `dsBoxesBetween`. -/
lemma boxes_sound : ∀ (k lo smin smax : ℕ) (b : List ℕ), b ∈ dsBoxesBetween k lo smin smax →
    b.length = k ∧ ∀ v ∈ b, lo ≤ v
  | 0, lo, smin, smax, b, hb => by
    unfold dsBoxesBetween at hb
    split_ifs at hb
    · rw [List.mem_singleton] at hb
      subst hb
      exact ⟨rfl, fun v hv => by simp at hv⟩
    · simp at hb
  | k + 1, lo, smin, smax, b, hb => by
    simp only [dsBoxesBetween, List.mem_flatMap, List.mem_map, List.mem_range'] at hb
    obtain ⟨h, ⟨i, -, rfl⟩, t, ht, rfl⟩ := hb
    obtain ⟨hl, hlo⟩ := boxes_sound k _ _ _ t ht
    refine ⟨by simp [hl], fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · omega
    · have := hlo v hv; omega

/-- The list as a vector. -/
def vbk {k : ℕ} (b : List ℕ) (hb : b.length = k) : List.Vector ℕ k := ⟨b, hb⟩

lemma fiber_sub {k : ℕ} {b : List ℕ} (hb : b.length = k) (hs : b.SortedLE) {c : Fin k → ℕ}
    (hc : (List.ofFn c).insertionSort (· ≤ ·) = b) :
    c ∈ (univ : Finset (Equiv.Perm (Fin k))).image
      fun σ : Equiv.Perm (Fin k) => List.Vector.get (vbk b hb) ∘ ⇑σ := by
  set v := List.Vector.get (vbk b hb)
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

/-- At most `k! / dsSym b` rearrangements. -/
lemma fiber_card {k : ℕ} {b : List ℕ} (hb : b.length = k) (hs : b.SortedLE)
    (T : Finset (Fin k → ℕ)) :
    ((T.filter fun c => (List.ofFn c).insertionSort (· ≤ ·) = b).card : ℝ) * dsSym b ≤
      (k.factorial : ℝ) := by
  set v := List.Vector.get (vbk b hb)
  set I := (univ : Finset (Equiv.Perm (Fin k))).image fun σ : Equiv.Perm (Fin k) => v ∘ ⇑σ
  have hsub : (T.filter fun c => (List.ofFn c).insertionSort (· ≤ ·) = b) ⊆ I := fun c hc =>
    fiber_sub hb hs (mem_filter.mp hc).2
  have hstab : ∀ w ∈ I, ((univ : Finset (Equiv.Perm (Fin k))).filter
      fun σ : Equiv.Perm (Fin k) => v ∘ ⇑σ = w).card =
      Fintype.card {g : Equiv.Perm (Fin k) // v ∘ g = v} := by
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
  have horbit : (I.card : ℝ) * Fintype.card {g : Equiv.Perm (Fin k) // v ∘ g = v} =
      (k.factorial : ℝ) := by
    have h := card_eq_sum_card_image (fun σ : Equiv.Perm (Fin k) => v ∘ ⇑σ)
      (univ : Finset (Equiv.Perm (Fin k)))
    rw [sum_congr rfl hstab, sum_const, smul_eq_mul, card_univ, Fintype.card_perm,
      Fintype.card_fin] at h
    have : (I.card * Fintype.card {g : Equiv.Perm (Fin k) // v ∘ g = v} : ℕ) = k.factorial := by
      rw [← h]
    exact_mod_cast this
  have hsym : Fintype.card {g : Equiv.Perm (Fin k) // v ∘ g = v} = dsSym b := by
    rw [DomMulAct.stabilizer_card']
    have himg : (univ : Finset (Fin k)).image v = b.toFinset := by
      ext i
      simp only [mem_image, mem_univ, true_and, List.mem_toFinset]
      constructor
      · rintro ⟨a, rfl⟩
        exact List.Vector.get_mem a (vbk b hb)
      · intro hi
        obtain ⟨n, hn⟩ := List.mem_iff_get.mp hi
        refine ⟨Fin.cast hb n, ?_⟩
        simpa [v, vbk, List.Vector.get] using hn
    have hcount : ∀ i, Fintype.card {a : Fin k // v a = i} = b.count i := fun i => by
      rw [Fintype.card_subtype]
      exact Fin.card_filter_univ_eq_vector_get_eq_count i (vbk b hb)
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
    _ = _ := horbit

lemma toFinset_sum_le' {L : List (List ℕ)} {g : List ℕ → ℝ} (hg : ∀ b ∈ L, 0 ≤ g b) :
    ∑ b ∈ L.toFinset, g b ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih fun b hb => hg b (List.mem_cons_of_mem _ hb)
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ L.toFinset
    · rw [insert_eq_of_mem ha]; linarith [hg a (List.mem_cons_self ..)]
    · rw [sum_insert ha]; linarith

lemma dsSym_pos (b : List ℕ) : (0 : ℝ) < dsSym b := by
  unfold dsSym
  exact_mod_cast List.prod_pos fun a ha => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    exact Nat.factorial_pos _

/-- Ordered tuples against sorted boxes. -/
theorem orbit_sum_le (k : ℕ) (g : List ℕ → ℝ)
    (hperm : ∀ b b' : List ℕ, b.Perm b' → g b = g b')
    (h0 : ∀ b : List ℕ, b.length = k → (∀ v ∈ b, 68 ≤ v) → 0 ≤ g b)
    (hsupp : ∀ b : List ℕ, g b ≠ 0 → 524 + 1 - k ≤ b.sum ∧ b.sum ≤ 523) :
    ∑ c ∈ Sq k, g (List.ofFn c) ≤
      ((ds3OverBoxes k).map fun b => (k.factorial : ℝ) / (dsSym b : ℝ) * g b).sum := by
  let srt : (Fin k → ℕ) → List ℕ := fun c => (List.ofFn c).insertionSort (· ≤ ·)
  let S' := (Sq k).filter fun c => g (List.ofFn c) ≠ 0
  have h1 : ∑ c ∈ Sq k, g (List.ofFn c) = ∑ c ∈ S', g (srt c) := by
    rw [← sum_filter_ne_zero]
    exact sum_congr rfl fun c _ => hperm _ _ (List.perm_insertionSort _ _).symm
  have hsrt : ∀ c ∈ S', (srt c).length = k ∧ (∀ v ∈ srt c, 68 ≤ v) ∧ g (srt c) ≠ 0 := by
    intro c hc
    obtain ⟨hcS, hne⟩ := mem_filter.mp hc
    have hp : (srt c).Perm (List.ofFn c) := List.perm_insertionSort _ _
    refine ⟨by rw [hp.length_eq, List.length_ofFn], fun v hv => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (hp.subset hv)
      exact (mem_Icc.mp (mem_Sq.mp hcS i)).1
    · rwa [hperm _ _ hp]
  have hmem : ∀ c ∈ S', srt c ∈ ds3OverBoxes k := by
    intro c hc
    obtain ⟨hl, hlo, hne⟩ := hsrt c hc
    obtain ⟨s1, s2⟩ := hsupp _ hne
    exact DsA1.mem_boxes k 68 (524 + 1 - k) (524 - 1) (srt c) hl
      (List.sortedLE_iff_pairwise.mp List.sortedLE_insertionSort) hlo s1 (by omega)
  have hbox0 : ∀ b ∈ ds3OverBoxes k, 0 ≤ (k.factorial : ℝ) / (dsSym b : ℝ) * g b := by
    intro b hb
    obtain ⟨hl, hlo⟩ := boxes_sound k _ _ _ b hb
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (h0 b hl hlo)
  have h2 : ∑ c ∈ S', g (srt c) = ∑ b ∈ S'.image srt,
      ((S'.filter fun c => srt c = b).card : ℝ) * g b := by
    rw [sum_comp]
    simp [nsmul_eq_mul]
  rw [h1, h2]
  calc ∑ b ∈ S'.image srt, ((S'.filter fun c => srt c = b).card : ℝ) * g b
      ≤ ∑ b ∈ S'.image srt, (k.factorial : ℝ) / (dsSym b : ℝ) * g b := by
        refine sum_le_sum fun b hb => ?_
        obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
        obtain ⟨hl, hlo, -⟩ := hsrt c hc
        have hfc := fiber_card hl List.sortedLE_insertionSort S'
        refine mul_le_mul_of_nonneg_right ?_ (h0 _ hl hlo)
        rw [le_div_iff₀ (dsSym_pos _)]
        exact hfc
    _ ≤ ∑ b ∈ (ds3OverBoxes k).toFinset, (k.factorial : ℝ) / (dsSym b : ℝ) * g b := by
        refine sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) (fun b hb _ => ?_)
        · obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
          exact List.mem_toFinset.mpr (hmem c hc)
        · exact hbox0 b (List.mem_toFinset.mp hb)
    _ ≤ _ := toFinset_sum_le' hbox0

end Ds3Am

end

end Goldbach
