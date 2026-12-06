import Goldbach.DoubleSieve5ProfilesAuxCells

/-! Permuting ordered prime labels preserves the score, including its sorted old key. -/

namespace Goldbach.DS5Profile

open Finset DS5Plan
open scoped Classical

noncomputable section

theorem map_mem_properGroups {k l : ℕ} (e : Fin k ≃ Fin l) (S : Finset (Fin k)) :
    S.map e.toEmbedding ∈ properGroups ↔ S ∈ properGroups := by
  have he : S.map e.toEmbedding = univ ↔ S = univ := by
    calc _ ↔ S.map e.toEmbedding = univ.map e.toEmbedding := by rw [map_univ_equiv]
      _ ↔ _ := (map_injective _).eq_iff
  simp [properGroups, he]

private theorem map_properGroups {k : ℕ} (e : Equiv.Perm (Fin k)) :
    (properGroups : Finset (Finset (Fin k))).map e.finsetCongr.toEmbedding = properGroups := by
  ext T
  obtain ⟨S, rfl⟩ := e.finsetCongr.surjective T
  rw [Equiv.finsetCongr_apply, map_mem_properGroups, mem_map]
  constructor
  · rintro ⟨T, hT, hEq⟩
    have hTS := (map_injective e.toEmbedding) hEq
    exact hTS ▸ hT
  · exact fun hS => ⟨S, hS, rfl⟩

private theorem sum_reindex_groups {k : ℕ} (e : Equiv.Perm (Fin k)) {R : Type*} [AddCommMonoid R]
    (f : Finset (Fin k) → R) :
    (∑ S ∈ (properGroups : Finset (Finset (Fin k))), f (S.map e.toEmbedding)) = ∑ S ∈ properGroups, f S := by
  calc _ = ∑ S ∈ properGroups.map e.finsetCongr.toEmbedding, f S := (sum_map ..).symm
    _ = _ := by rw [map_properGroups]

private theorem sum_reindex_marked {k : ℕ} (e : Equiv.Perm (Fin k)) (p : Fin k → Prop)
    {R : Type*} [AddCommMonoid R] (f : Fin k → R) :
    (∑ i ∈ (univ.filter fun i => p (e i)), f (e i)) = ∑ i ∈ univ.filter p, f i := by
  have he : ((univ : Finset (Fin k)).filter fun i => p (e i)).map e.toEmbedding = univ.filter p := by
    ext i
    obtain ⟨j, rfl⟩ := e.surjective i
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding, e.injective.eq_iff, exists_eq_right]
  calc _ = ∑ i ∈ ((univ : Finset (Fin k)).filter fun i => p (e i)).map e.toEmbedding, f i := (sum_map ..).symm
    _ = _ := by rw [he]

private theorem sorted_key_reindex {k : ℕ} (e : Equiv.Perm (Fin k)) (S : Finset (Fin k)) (f : Fin k → ℕ) :
    (S.toList.map (f ∘ e)).insertionSort (· ≤ ·) =
      ((S.map e.toEmbedding).toList.map f).insertionSort (· ≤ ·) := by
  rw [← List.map_map]
  have hp : (S.toList.map e).Perm (S.map e.toEmbedding).toList := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · exact (nodup_toList S).map e.injective
    · exact nodup_toList _
    · ext i
      simp only [List.mem_toFinset, List.mem_map, mem_toList, mem_map, Equiv.coe_toEmbedding]
  exact List.Perm.eq_of_sortedLE List.sortedLE_insertionSort List.sortedLE_insertionSort
    (((List.perm_insertionSort (· ≤ ·) _).trans (hp.map f)).trans
      (List.perm_insertionSort (· ≤ ·) _).symm)

/-- The frozen score is symmetric, even when labels or proper-subset floors agree. -/
theorem score_permute {k : ℕ} (e : Equiv.Perm (Fin k)) (g : Layout) (τ : Table) (y : Fin k → ℝ) :
    score g τ (y ∘ e) = score g τ y := by
  let b := fun i => g.floor (y i)
  let f := groupFloor g y
  let l (S : Finset (Fin k)) (i : Fin k) := g.L₀ + (b i - g.L₀) /
    (if S.card = 1 then 1 else if S.card = 2 then g.pairStep else g.oldStep) *
    (if S.card = 1 then 1 else if S.card = 2 then g.pairStep else g.oldStep)
  let I (S : Finset (Fin k)) : ℤ :=
    if 2 * f S < g.H + g.L₀ then τ.coeff (.I ((S.toList.map (l S)).insertionSort (· ≤ ·))) else 0
  let D (i : Fin k) : ℤ := (2 : ℤ) ^ (k - 1) * τ.coeff (.D (b i))
  let B (i : Fin k) (S : Finset (Fin k)) : ℤ :=
    if i ∉ S ∧ g.H / 4 ≤ f S ∧ f S < g.H / 2 then
      τ.coeff (.B (g.primeBucket (b i)) (g.groupBucket (f S))) else 0
  let J (i : Fin k) (S : Finset (Fin k)) : ℤ :=
    let T := (univ : Finset (Fin k)) \ insert i S
    let u := g.groupBucket (f S)
    let v := g.groupBucket (f T)
    if i ∉ S ∧ T.Nonempty ∧ g.H / 4 ≤ min (f S) (f T) ∧ max (f S) (f T) < 3 * g.H / 5 then
      τ.coeff (.J (g.primeBucket (b i)) (min u v) (max u v)) else 0
  let T := (univ : Finset (Fin k)).filter fun i => g.admit (b (e i))
  let T' := (univ : Finset (Fin k)).filter fun i => g.admit (b i)
  have hf (S : Finset (Fin k)) : groupFloor g (y ∘ e) S = f (S.map e.toEmbedding) := by
    simp [f, groupFloor, sum_map]
  have hgroups (i : Fin k) (S : Finset (Fin k)) :
      (univ \ insert i S : Finset (Fin k)).map e.toEmbedding =
        univ \ insert (e i) (S.map e.toEmbedding) := by
    rw [Finset.map_sdiff, map_univ_equiv, map_insert]
    rfl
  have hmem (i : Fin k) (S : Finset (Fin k)) : e i ∈ S.map e.toEmbedding ↔ i ∈ S := by
    simp only [mem_map, Equiv.coe_toEmbedding, e.injective.eq_iff, exists_eq_right]
  have hI : (∑ S ∈ (properGroups : Finset (Finset (Fin k))),
      if 2 * groupFloor g (y ∘ e) S < g.H + g.L₀ then
        τ.coeff (.I ((S.toList.map (l S ∘ e)).insertionSort (· ≤ ·))) else 0) = ∑ S ∈ properGroups, I S := by
    refine (sum_congr rfl fun S _ => ?_).trans (sum_reindex_groups e I)
    simp only [I, hf]
    have he : l S = l (S.map e.toEmbedding) := by funext i; simp [l, card_map]
    rw [he, sorted_key_reindex]
  have hD : (∑ i ∈ T, D (e i)) = ∑ i ∈ T', D i := sum_reindex_marked e (fun i => g.admit (b i)) D
  have hB : (∑ i ∈ T, ∑ S ∈ (properGroups : Finset (Finset (Fin k))),
      if i ∉ S ∧ g.H / 4 ≤ groupFloor g (y ∘ e) S ∧ groupFloor g (y ∘ e) S < g.H / 2 then
        τ.coeff (.B (g.primeBucket (b (e i))) (g.groupBucket (groupFloor g (y ∘ e) S))) else 0) =
      ∑ i ∈ T', ∑ S ∈ properGroups, B i S := by
    refine (sum_congr rfl fun i _ => ?_).trans (sum_reindex_marked e (fun i => g.admit (b i)) _)
    refine (sum_congr rfl fun S _ => ?_).trans (sum_reindex_groups e (B (e i)))
    simp only [B, hf, hmem]
  have hJ : (∑ i ∈ T, ∑ S ∈ (properGroups : Finset (Finset (Fin k))),
      let U := (univ : Finset (Fin k)) \ insert i S
      let fv := groupFloor g (y ∘ e)
      let u := g.groupBucket (fv S)
      let v := g.groupBucket (fv U)
      if i ∉ S ∧ U.Nonempty ∧ g.H / 4 ≤ min (fv S) (fv U) ∧ max (fv S) (fv U) < 3 * g.H / 5 then
        τ.coeff (.J (g.primeBucket (b (e i))) (min u v) (max u v)) else 0) =
        ∑ i ∈ T', ∑ S ∈ properGroups, J i S := by
    refine (sum_congr rfl fun i _ => ?_).trans (sum_reindex_marked e (fun i => g.admit (b i)) _)
    refine (sum_congr rfl fun S _ => ?_).trans (sum_reindex_groups e (J (e i)))
    simp only [J, hf, hmem, ← hgroups, map_nonempty]
  unfold score
  dsimp only
  erw [hI, hD, hB, hJ]

theorem score_reindex {k l : ℕ} (e : Fin k ≃ Fin l) (g : Layout) (τ : Table) (y : Fin l → ℝ) :
    score g τ (y ∘ e) = score g τ y := by
  have h : k = l := by simpa using Fintype.card_congr e
  subst l
  exact score_permute e g τ y

end

end Goldbach.DS5Profile
