import Mathlib
import Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b
import Conjectures.Cuts.Taskf45436bd558b4113eea18aa8

-- Uses verified pair-collision and equal-pair-sum bounds from commits
-- 3327891e2958805a1d8787c18328d807f74fc61d (PR 4392) and
-- 350241d86612838d58c29bf4a6341c774a6bbd9b (PR 4895).

namespace SquaredDiffQuadrupleCollision

noncomputable section

open Finset

private abbrev Quad := Fin 4 → ℕ
private abbrev QuadPair := Quad × Quad
private abbrev Half := (ℕ × ℕ) × (ℕ × ℕ)

private def evalSum (P : Polynomial ℤ) (u : Quad) : ℤ :=
  ∑ i : Fin 4, P.eval (u i : ℤ)

private def equalPairsOn {α β : Type*} [DecidableEq β] (U : Finset α) (f g : α → β) :
    Finset (α × α) :=
  (U ×ˢ U).filter fun z => f z.1 = g z.2

private lemma count_equalPairsOn {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (f g : α → β) (W : Finset β) (hf : ∀ a ∈ U, f a ∈ W) :
    (equalPairsOn U f g).card =
      ∑ w ∈ W, (U.filter fun a => f a = w).card * (U.filter fun b => g b = w).card := by
  classical
  rw [equalPairsOn, card_eq_sum_card_fiberwise (f := fun z : α × α => f z.1) (t := W)
    (fun z hz => hf z.1 (mem_product.mp (mem_filter.mp hz).1).1)]
  refine sum_congr rfl fun w _ => ?_
  rw [← card_product]
  congr 1
  ext z
  simp only [mem_filter, mem_product]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, hfg⟩, hfw⟩
    exact ⟨⟨h1, hfw⟩, ⟨h2, hfg.symm.trans hfw⟩⟩
  · rintro ⟨⟨h1, hfw⟩, ⟨h2, hgw⟩⟩
    exact ⟨⟨⟨h1, h2⟩, hfw.trans hgw.symm⟩, hfw⟩

private lemma compose_inj_card_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (f : α → β) (ν : β → β) (hν : Function.Injective ν) :
    (equalPairsOn U f (ν ∘ f)).card ≤ (equalPairsOn U f f).card := by
  classical
  let g := ν ∘ f
  let W := U.image f ∪ U.image g
  have hf (a : α) (ha : a ∈ U) : f a ∈ W :=
    mem_union_left _ (mem_image_of_mem f ha)
  have hg (a : α) (ha : a ∈ U) : g a ∈ W :=
    mem_union_right _ (mem_image_of_mem g ha)
  have hgg : equalPairsOn U g g = equalPairsOn U f f := by
    ext z
    simp only [equalPairsOn, mem_filter, g, Function.comp_apply, hν.eq_iff]
  have hsum : 2 * (equalPairsOn U f g).card ≤
      (equalPairsOn U f f).card + (equalPairsOn U g g).card := by
    rw [count_equalPairsOn U f g W hf, count_equalPairsOn U f f W hf,
      count_equalPairsOn U g g W hg, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    generalize (U.filter fun a => f a = w).card = a
    generalize (U.filter fun b => g b = w).card = b
    zify
    nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  rw [hgg] at hsum
  change (equalPairsOn U f g).card ≤ _
  omega

private def halfSupport (A : Finset ℕ) : Finset Half :=
  ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun h => h.1.1 ≠ h.1.2

private def phi (P : Polynomial ℤ) (h : Half) : ℤ × ℤ :=
  (P.eval (h.1.1 : ℤ) - P.eval (h.1.2 : ℤ) + P.eval (h.2.1 : ℤ) - P.eval (h.2.2 : ℤ),
   (h.1.1 : ℤ) - (h.1.2 : ℤ))

private def flipSign (p : ℤ × ℤ) : ℤ × ℤ := (p.1, -p.2)

private lemma flipSign_injective : Function.Injective flipSign := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [flipSign, Prod.mk.injEq, neg_inj] at h
  exact Prod.ext h.1 h.2

private def toHalves (z : QuadPair) : Half × Half :=
  (((z.1 0, z.2 0), (z.1 2, z.2 2)), ((z.2 1, z.1 1), (z.2 3, z.1 3)))

private def fromHalves (w : Half × Half) : QuadPair :=
  (![w.1.1.1, w.2.1.2, w.1.2.1, w.2.2.2], ![w.1.1.2, w.2.1.1, w.1.2.2, w.2.2.1])

private lemma fromHalves_toHalves (z : QuadPair) : fromHalves (toHalves z) = z := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

private lemma toHalves_fromHalves (w : Half × Half) : toHalves (fromHalves w) = w := rfl

private def diffFixed (P : Polynomial ℤ) (A : Finset ℕ) : Finset QuadPair :=
  let T := Fintype.piFinset fun _ : Fin 4 => A
  (T.product T).filter fun z =>
    evalSum P z.1 = evalSum P z.2 ∧
    z.1 0 ≠ z.2 0 ∧ z.1 1 ≠ z.2 1 ∧
    (z.1 0 : ℤ) - (z.1 1 : ℤ) = (z.2 0 : ℤ) - (z.2 1 : ℤ)

private def sumFixed (P : Polynomial ℤ) (A : Finset ℕ) : Finset QuadPair :=
  let T := Fintype.piFinset fun _ : Fin 4 => A
  (T.product T).filter fun z =>
    evalSum P z.1 = evalSum P z.2 ∧
    z.1 0 ≠ z.2 0 ∧ z.1 1 ≠ z.2 1 ∧
    z.1 0 + z.1 1 = z.2 0 + z.2 1

private lemma diffFixed_le_sumFixed (P : Polynomial ℤ) (A : Finset ℕ) :
    (diffFixed P A).card ≤ (sumFixed P A).card := by
  classical
  have h1 : (diffFixed P A).card ≤
      (equalPairsOn (halfSupport A) (phi P) (flipSign ∘ phi P)).card := by
    refine card_le_card_of_injOn toHalves ?_ ?_
    · intro z hz
      obtain ⟨hT, hsum, h00, h11, hdiff⟩ := mem_filter.mp hz
      obtain ⟨hu, hv⟩ := mem_product.mp hT
      have huA := Fintype.mem_piFinset.mp hu
      have hvA := Fintype.mem_piFinset.mp hv
      refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_product.mpr ⟨huA 0, hvA 0⟩, mem_product.mpr ⟨huA 2, hvA 2⟩⟩, h00⟩
      · exact mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_product.mpr ⟨hvA 1, huA 1⟩, mem_product.mpr ⟨hvA 3, huA 3⟩⟩, h11.symm⟩
      · simp only [evalSum, Fin.sum_univ_four] at hsum
        simp only [toHalves, phi, flipSign, Function.comp_apply, Prod.mk.injEq]
        exact ⟨by linarith, by omega⟩
    · intro x _ y _ hxy
      have := congrArg fromHalves hxy
      rwa [fromHalves_toHalves, fromHalves_toHalves] at this
  have h2 : (equalPairsOn (halfSupport A) (phi P) (phi P)).card ≤ (sumFixed P A).card := by
    refine card_le_card_of_injOn fromHalves ?_ ?_
    · intro w hw
      obtain ⟨hwU, heq⟩ := mem_filter.mp hw
      obtain ⟨hw1, hw2⟩ := mem_product.mp hwU
      obtain ⟨hw1A, hne1⟩ := mem_filter.mp hw1
      obtain ⟨hw2A, hne2⟩ := mem_filter.mp hw2
      obtain ⟨hw1l, hw1r⟩ := mem_product.mp hw1A
      obtain ⟨ha0, hb0⟩ := mem_product.mp hw1l
      obtain ⟨ha2, hb2⟩ := mem_product.mp hw1r
      obtain ⟨hw2l, hw2r⟩ := mem_product.mp hw2A
      obtain ⟨hb1, ha1⟩ := mem_product.mp hw2l
      obtain ⟨hb3, ha3⟩ := mem_product.mp hw2r
      simp only [phi, Prod.mk.injEq] at heq
      refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_, hne1, hne2.symm, ?_⟩
      · refine Fintype.mem_piFinset.mpr fun i => ?_
        fin_cases i <;> simp [fromHalves, ha0, ha1, ha2, ha3]
      · refine Fintype.mem_piFinset.mpr fun i => ?_
        fin_cases i <;> simp [fromHalves, hb0, hb1, hb2, hb3]
      · rw [evalSum, evalSum, Fin.sum_univ_four, Fin.sum_univ_four]
        change P.eval (w.1.1.1 : ℤ) + P.eval (w.2.1.2 : ℤ) + P.eval (w.1.2.1 : ℤ) + P.eval (w.2.2.2 : ℤ) =
          P.eval (w.1.1.2 : ℤ) + P.eval (w.2.1.1 : ℤ) + P.eval (w.1.2.2 : ℤ) + P.eval (w.2.2.1 : ℤ)
        linarith [heq.1]
      · change w.1.1.1 + w.2.1.2 = w.1.1.2 + w.2.1.1
        omega
    · intro x _ y _ hxy
      have := congrArg toHalves hxy
      rwa [toHalves_fromHalves, toHalves_fromHalves] at this
  exact h1.trans ((compose_inj_card_le (halfSupport A) (phi P) flipSign flipSign_injective).trans h2)

private lemma orient01 (z : QuadPair)
    (_h00 : z.1 0 ≠ z.2 0) (h11 : z.1 1 ≠ z.2 1) (h01 : z.1 0 ≠ z.2 1)
    (hs : z.1 0 + z.1 1 = z.2 0 + z.2 1) :
    ∃ k : PolyEqualSum.Key, PolyEqualSum.oriented k z := by
  have h10 : z.1 1 ≠ z.2 0 := by omega
  let idp : Equiv.Perm (Fin 4) := 1
  let swp : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  by_cases hle : z.1 0 ≤ z.1 1
  · by_cases hlt : z.1 0 < z.2 0 ∧ z.1 0 < z.2 1
    · refine ⟨(false, idp, idp), ?_⟩
      simp only [PolyEqualSum.oriented, PolyEqualSum.left, PolyEqualSum.right,
        Bool.false_eq_true, ↓reduceIte, idp, Equiv.Perm.one_apply]
      exact ⟨hlt.1, hlt.2, hs⟩
    · by_cases hr : z.2 0 ≤ z.2 1
      · refine ⟨(true, idp, idp), ?_⟩
        simp only [PolyEqualSum.oriented, PolyEqualSum.left, PolyEqualSum.right,
          ↓reduceIte, idp, Equiv.Perm.one_apply]
        omega
      · refine ⟨(true, swp, idp), ?_⟩
        simp only [PolyEqualSum.oriented, PolyEqualSum.left, PolyEqualSum.right,
          ↓reduceIte, swp, idp, Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        omega
  · by_cases hlt : z.1 1 < z.2 0 ∧ z.1 1 < z.2 1
    · refine ⟨(false, swp, idp), ?_⟩
      simp only [PolyEqualSum.oriented, PolyEqualSum.left, PolyEqualSum.right,
        Bool.false_eq_true, ↓reduceIte, swp, idp, Equiv.Perm.one_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      omega
    · by_cases hr : z.2 0 ≤ z.2 1
      · refine ⟨(true, idp, idp), ?_⟩
        simp only [PolyEqualSum.oriented, PolyEqualSum.left, PolyEqualSum.right,
          ↓reduceIte, idp, Equiv.Perm.one_apply]
        omega
      · refine ⟨(true, swp, idp), ?_⟩
        simp only [PolyEqualSum.oriented, PolyEqualSum.left, PolyEqualSum.right,
          ↓reduceIte, swp, idp, Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        omega

private lemma sumFixed_swap_bound (P : Polynomial ℤ) (hP : 2 ≤ P.natDegree) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      (((sumFixed P A).filter fun z => z.1 0 = z.2 1).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
  classical
  obtain ⟨C, hC, hPair⟩ := Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b P hP ε hε
  refine ⟨C, hC, fun M hM A hA => ?_⟩
  let S := (sumFixed P A).filter fun z => z.1 0 = z.2 1
  let w2 (u : Fin 2 → ↥A) : ℤ := ∑ i : Fin 2, P.eval ((u i : ℕ) : ℤ)
  let E2 : Finset ((Fin 2 → ↥A) × (Fin 2 → ↥A)) := univ.filter fun q => w2 q.1 = w2 q.2
  have hmem (z : ↥S) : (∀ i, z.val.1 i ∈ A) ∧ (∀ i, z.val.2 i ∈ A) := by
    have hT := (mem_filter.mp (mem_filter.mp z.property).1).1
    obtain ⟨hu, hv⟩ := mem_product.mp hT
    exact ⟨Fintype.mem_piFinset.mp hu, Fintype.mem_piFinset.mp hv⟩
  let enc (z : ↥S) : (↥A × ↥A) × ((Fin 2 → ↥A) × (Fin 2 → ↥A)) :=
    ((⟨z.val.1 0, (hmem z).1 0⟩, ⟨z.val.1 1, (hmem z).1 1⟩),
     (![⟨z.val.1 2, (hmem z).1 2⟩, ⟨z.val.1 3, (hmem z).1 3⟩],
      ![⟨z.val.2 2, (hmem z).2 2⟩, ⟨z.val.2 3, (hmem z).2 3⟩]))
  have hcard : S.card ≤ ((univ : Finset (↥A × ↥A)) ×ˢ E2).card := by
    rw [← card_attach (s := S)]
    refine card_le_card_of_injOn enc ?_ ?_
    · intro z _
      obtain ⟨hz0, h01⟩ := mem_filter.mp z.property
      obtain ⟨_, hsum, _, _, hadd⟩ := mem_filter.mp hz0
      have h10 : z.val.1 1 = z.val.2 0 := by omega
      refine mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      simp only [evalSum, Fin.sum_univ_four] at hsum
      dsimp only [enc, w2]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [h01, h10] at hsum
      linarith
    · intro x _ y _ hxy
      obtain ⟨hx0, hx01⟩ := mem_filter.mp x.property
      obtain ⟨hy0, hy01⟩ := mem_filter.mp y.property
      have hxadd := (mem_filter.mp hx0).2.2.2.2
      have hyadd := (mem_filter.mp hy0).2.2.2.2
      have hx10 : x.val.1 1 = x.val.2 0 := by omega
      have hy10 : y.val.1 1 = y.val.2 0 := by omega
      have e0 : x.val.1 0 = y.val.1 0 := congrArg (fun p => (p.1.1 : ℕ)) hxy
      have e1 : x.val.1 1 = y.val.1 1 := congrArg (fun p => (p.1.2 : ℕ)) hxy
      have e2 : x.val.1 2 = y.val.1 2 := congrArg (fun p => (p.2.1 0 : ℕ)) hxy
      have e3 : x.val.1 3 = y.val.1 3 := congrArg (fun p => (p.2.1 1 : ℕ)) hxy
      have f2 : x.val.2 2 = y.val.2 2 := congrArg (fun p => (p.2.2 0 : ℕ)) hxy
      have f3 : x.val.2 3 = y.val.2 3 := congrArg (fun p => (p.2.2 1 : ℕ)) hxy
      apply Subtype.ext
      apply Prod.ext <;> funext i <;> fin_cases i
      · exact e0
      · exact e1
      · exact e2
      · exact e3
      · change x.val.2 0 = y.val.2 0
        omega
      · change x.val.2 1 = y.val.2 1
        omega
      · exact f2
      · exact f3
  have hcard' : (S.card : ℝ) ≤ (A.card : ℝ) ^ 2 * (E2.card : ℝ) := by
    have hn : ((univ : Finset (↥A × ↥A)) ×ˢ E2).card = A.card ^ 2 * E2.card := by
      simp [card_product, sq]
    exact_mod_cast hcard.trans_eq hn
  have hE2 : (E2.card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := hPair M hM A hA
  calc
    (S.card : ℝ) ≤ (A.card : ℝ) ^ 2 * (E2.card : ℝ) := hcard'
    _ ≤ (A.card : ℝ) ^ 2 * (C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hE2 (by positivity)
    _ = C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by ring

private lemma sumFixed_bound (P : Polynomial ℤ) (hP : 4 ≤ P.natDegree) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      ((sumFixed P A).card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
  classical
  obtain ⟨C₁, hC₁, hSwap⟩ := sumFixed_swap_bound P (by omega) ε hε
  obtain ⟨C₂, hC₂, hDisj⟩ := PolyEqualSum.count P (by omega) ε hε
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun M hM A hA => ?_⟩
  let S₁ := (sumFixed P A).filter fun z => z.1 0 = z.2 1
  let S₂ := (sumFixed P A).filter fun z => z.1 0 ≠ z.2 1
  have hsplit : (sumFixed P A).card = S₁.card + S₂.card :=
    (card_filter_add_card_filter_not _).symm
  have hb₁ : (S₁.card : ℝ) ≤ C₁ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := hSwap M hM A hA
  have hb₂ : (S₂.card : ℝ) ≤ C₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
    refine hDisj M A S₂ hM hA fun z hz => ?_
    obtain ⟨hz0, h01⟩ := mem_filter.mp hz
    obtain ⟨hT, hsum, h00, h11, hadd⟩ := mem_filter.mp hz0
    obtain ⟨hu, hv⟩ := mem_product.mp hT
    exact ⟨Fintype.mem_piFinset.mp hu, Fintype.mem_piFinset.mp hv, hsum,
      orient01 z h00 h11 h01 hadd⟩
  calc
    ((sumFixed P A).card : ℝ) = (S₁.card : ℝ) + (S₂.card : ℝ) := by exact_mod_cast hsplit
    _ ≤ C₁ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 + C₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 :=
      (add_le_add hb₁ hb₂)
    _ = (C₁ + C₂) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by ring

private lemma place (i j : Fin 4) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
  let t : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  have ht : t 0 = i := Equiv.swap_apply_left _ _
  have hk : t.symm j ≠ 0 := by
    intro hk
    exact hij ((ht.symm.trans (congrArg t hk).symm).trans (t.apply_symm_apply j))
  refine ⟨(Equiv.swap 1 (t.symm j)).trans t, ?_, ?_⟩
  · change t (Equiv.swap 1 (t.symm j) 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hk), ht]
  · simp [t]

private abbrev PermPair := Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4)

private lemma target_le_576_diffFixed (P : Polynomial ℤ) (A : Finset ℕ) :
    let x10 : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ : Fin 4 => A
    {x11 ∈ x10.product x10 |
      ∑ x12 : Fin 4, P.eval (x11.1 x12 : ℤ) = ∑ x12 : Fin 4, P.eval (x11.2 x12 : ℤ) ∧
      (∀ x12 x13 : Fin 4, x11.1 x12 ≠ x11.2 x13) ∧
      ∃ (x12 x13 : Fin 4 × Fin 4), x12.1 ≠ x12.2 ∧ x13.1 ≠ x13.2 ∧
        ((x11.1 x12.1 : ℤ) - (x11.1 x12.2 : ℤ)) ^ 2 =
          ((x11.2 x13.1 : ℤ) - (x11.2 x13.2 : ℤ)) ^ 2}.card ≤
      576 * (diffFixed P A).card := by
  classical
  intro x10
  let G := {x11 ∈ x10.product x10 |
    ∑ x12 : Fin 4, P.eval (x11.1 x12 : ℤ) = ∑ x12 : Fin 4, P.eval (x11.2 x12 : ℤ) ∧
    (∀ x12 x13 : Fin 4, x11.1 x12 ≠ x11.2 x13) ∧
    ∃ (x12 x13 : Fin 4 × Fin 4), x12.1 ≠ x12.2 ∧ x13.1 ≠ x13.2 ∧
      ((x11.1 x12.1 : ℤ) - (x11.1 x12.2 : ℤ)) ^ 2 =
        ((x11.2 x13.1 : ℤ) - (x11.2 x13.2 : ℤ)) ^ 2}
  let block (στ : PermPair) : Finset QuadPair :=
    (x10.product x10).filter fun z =>
      evalSum P z.1 = evalSum P z.2 ∧
      z.1 (στ.1 0) ≠ z.2 (στ.2 0) ∧ z.1 (στ.1 1) ≠ z.2 (στ.2 1) ∧
      (z.1 (στ.1 0) : ℤ) - (z.1 (στ.1 1) : ℤ) =
        (z.2 (στ.2 0) : ℤ) - (z.2 (στ.2 1) : ℤ)
  have hcover : G ⊆ (univ : Finset PermPair).biUnion block := by
    intro z hz
    obtain ⟨hzT, hsum, hdis, p₁, p₂, hp₁, hp₂, hsq⟩ := mem_filter.mp hz
    obtain ⟨σ, hσ0, hσ1⟩ := place p₁.1 p₁.2 hp₁
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · obtain ⟨τ, hτ0, hτ1⟩ := place p₂.1 p₂.2 hp₂
      refine mem_biUnion.mpr ⟨(σ, τ), mem_univ _, mem_filter.mpr ⟨hzT, hsum, ?_, ?_, ?_⟩⟩
      · exact hdis _ _
      · exact hdis _ _
      · simpa only [hσ0, hσ1, hτ0, hτ1] using hpos
    · obtain ⟨τ, hτ0, hτ1⟩ := place p₂.2 p₂.1 hp₂.symm
      refine mem_biUnion.mpr ⟨(σ, τ), mem_univ _, mem_filter.mpr ⟨hzT, hsum, ?_, ?_, ?_⟩⟩
      · exact hdis _ _
      · exact hdis _ _
      · rw [hσ0, hσ1, hτ0, hτ1]
        linarith
  have hblock (στ : PermPair) : (block στ).card ≤ (diffFixed P A).card := by
    refine card_le_card_of_injOn (fun z : QuadPair => (z.1 ∘ στ.1, z.2 ∘ στ.2)) ?_ ?_
    · intro z hz
      obtain ⟨hzT, hsum, h00, h11, hdiff⟩ := mem_filter.mp hz
      obtain ⟨hu, hv⟩ := mem_product.mp hzT
      refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_, h00, h11, hdiff⟩
      · exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hu (στ.1 i)
      · exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hv (στ.2 i)
      · simp only [evalSum, Function.comp_apply]
        rw [Equiv.sum_comp στ.1 (fun i => P.eval (z.1 i : ℤ)),
            Equiv.sum_comp στ.2 (fun i => P.eval (z.2 i : ℤ))]
        exact hsum
    · intro x _ y _ hxy
      apply Prod.ext
      · funext i
        obtain ⟨j, rfl⟩ := στ.1.surjective i
        exact congrFun (congrArg Prod.fst hxy) j
      · funext i
        obtain ⟨j, rfl⟩ := στ.2.surjective i
        exact congrFun (congrArg Prod.snd hxy) j
  have hperm : (univ : Finset PermPair).card = 576 := by
    norm_num [PermPair, Fintype.card_perm]
  exact (card_le_card hcover).trans
    ((card_biUnion_le_card_mul _ _ _ fun στ _ => hblock στ).trans_eq
      (congrArg (· * (diffFixed P A).card) hperm))

end

end SquaredDiffQuadrupleCollision

theorem Conjectures.Cuts.Taskf54cf804d91af8d7ce654eb6 : (∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   (↑{x11 ∈ x10.product x10 | ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12) : ℤ) x1 = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12) : ℤ) x1 ∧ (∀ (x12 x13 : Fin (4 : ℕ)), x11.1 x12 ≠ x11.2 x13) ∧ ∃ (x12 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 ≠ x12.2 ∧ x13.1 ≠ x13.2 ∧ ((↑(x11.1 x12.1) : ℤ) - (↑(x11.1 x12.2) : ℤ)) ^ (2 : ℕ) = ((↑(x11.2 x13.1) : ℤ) - (↑(x11.2 x13.2) : ℤ)) ^ (2 : ℕ)}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ)) := by
  classical
  intro P hP ε hε
  obtain ⟨C, hC, hSum⟩ := SquaredDiffQuadrupleCollision.sumFixed_bound P hP ε hε
  refine ⟨576 * C, by positivity, fun M hM A hA => ?_⟩
  have h1 := SquaredDiffQuadrupleCollision.target_le_576_diffFixed P A
  have h2 := SquaredDiffQuadrupleCollision.diffFixed_le_sumFixed P A
  have h12 : (↑{x11 ∈ (Fintype.piFinset fun _ : Fin 4 => A).product
        (Fintype.piFinset fun _ : Fin 4 => A) |
      ∑ x12 : Fin 4, P.eval (x11.1 x12 : ℤ) = ∑ x12 : Fin 4, P.eval (x11.2 x12 : ℤ) ∧
      (∀ x12 x13 : Fin 4, x11.1 x12 ≠ x11.2 x13) ∧
      ∃ (x12 x13 : Fin 4 × Fin 4), x12.1 ≠ x12.2 ∧ x13.1 ≠ x13.2 ∧
        ((x11.1 x12.1 : ℤ) - (x11.1 x12.2 : ℤ)) ^ 2 =
          ((x11.2 x13.1 : ℤ) - (x11.2 x13.2 : ℤ)) ^ 2}.card : ℝ) ≤
      576 * ((SquaredDiffQuadrupleCollision.sumFixed P A).card : ℝ) := by
    exact_mod_cast h1.trans (Nat.mul_le_mul_left 576 h2)
  calc
    _ ≤ 576 * ((SquaredDiffQuadrupleCollision.sumFixed P A).card : ℝ) := h12
    _ ≤ 576 * (C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left (hSum M hM A hA) (by norm_num)
    _ = (576 * C) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by ring
