import Mathlib
import Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b

open Finset
open scoped BigOperators

-- The two-term energy bound is Taskf7c18a375028fb1ff2783f5b at
-- 7e68a280551cc6669f7ccbab6e234e9980b51164 (Apache-2.0).

private def levelSet {α : Type*} [Fintype α] (f : α → ℤ) (s : ℤ) : Finset α :=
  univ.filter fun a => f a = s

private def matchSet {α : Type*} [Fintype α] (f g : α → ℤ) : Finset (α × α) :=
  univ.filter fun z => f z.1 = g z.2

private theorem matchSet_card {α : Type*} [Fintype α] (f g : α → ℤ)
    (values : Finset ℤ) (hF : ∀ a, f a ∈ values) :
    (matchSet f g).card =
      ∑ s ∈ values, (levelSet f s).card * (levelSet g s).card := by
  have hMap : Set.MapsTo (fun z : α × α => f z.1) ↑(matchSet f g) ↑values :=
    fun z _ => hF z.1
  rw [card_eq_sum_card_fiberwise hMap]
  apply sum_congr rfl
  intro s _
  have hFiber : ((matchSet f g).filter fun z => f z.1 = s) =
      levelSet f s ×ˢ levelSet g s := by
    ext z
    simp only [matchSet, levelSet, mem_filter, mem_univ, true_and, mem_product]
    exact ⟨fun ⟨heq, hf⟩ => ⟨hf, heq.symm.trans hf⟩,
      fun ⟨hf, hg⟩ => ⟨hf.trans hg.symm, hf⟩⟩
  rw [hFiber, card_product]

private theorem twice_product_le_squares (a b : ℕ) :
    2 * (a * b) ≤ a * a + b * b := by
  have h : 2 * ((a : ℤ) * (b : ℤ)) ≤ (a : ℤ) * (a : ℤ) + (b : ℤ) * (b : ℤ) := by
    nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  exact_mod_cast h

private theorem shifted_matches_le {α : Type*} [Fintype α] (f : α → ℤ) (d : ℤ) :
    (matchSet f (fun a => f a + d)).card ≤ (matchSet f f).card := by
  let g (a : α) := f a + d
  let values := (univ.image f) ∪ (univ.image g)
  have hF (a : α) : f a ∈ values :=
    mem_union.mpr (Or.inl (mem_image_of_mem f (mem_univ a)))
  have hG (a : α) : g a ∈ values :=
    mem_union.mpr (Or.inr (mem_image_of_mem g (mem_univ a)))
  have hTranslated : matchSet g g = matchSet f f := by
    ext z
    simp [matchSet, g]
  have hSquares :
      2 * (∑ s ∈ values, (levelSet f s).card * (levelSet g s).card) ≤
        (∑ s ∈ values, (levelSet f s).card * (levelSet f s).card) +
        (∑ s ∈ values, (levelSet g s).card * (levelSet g s).card) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun s _ => twice_product_le_squares _ _
  rw [← matchSet_card f g values hF, ← matchSet_card f f values hF,
    ← matchSet_card g g values hG, hTranslated] at hSquares
  change (matchSet f g).card ≤ _
  omega

private def tupleSum (P : Polynomial ℤ) {A : Finset ℕ} {k : ℕ} (a : Fin k → ↥A) : ℤ :=
  ∑ i, P.eval ((a i : ℕ) : ℤ)

private theorem eq_of_head_tail {α : Type*} {a b : Fin 3 → α}
    (hHead : a 0 = b 0) (hTail : Fin.tail a = Fin.tail b) : a = b := by
  calc
    a = Fin.cons (a 0) (Fin.tail a) := (Fin.cons_self_tail a).symm
    _ = Fin.cons (b 0) (Fin.tail b) := by rw [hHead, hTail]
    _ = b := Fin.cons_self_tail b

private theorem triple_card_le (P : Polynomial ℤ) (A : Finset ℕ) :
    (matchSet (tupleSum (A := A) (k := 3) P) (tupleSum (A := A) (k := 3) P)).card ≤
      A.card ^ 2 * (matchSet (tupleSum (A := A) (k := 2) P) (tupleSum (A := A) (k := 2) P)).card := by
  classical
  let sumThree : (Fin 3 → ↥A) → ℤ := tupleSum P
  let sumTwo : (Fin 2 → ↥A) → ℤ := tupleSum P
  let triples := matchSet sumThree sumThree
  let heads (z : (Fin 3 → ↥A) × (Fin 3 → ↥A)) := (z.1 0, z.2 0)
  let tails (z : (Fin 3 → ↥A) × (Fin 3 → ↥A)) := (Fin.tail z.1, Fin.tail z.2)
  have splitSum (a : Fin 3 → ↥A) :
      sumThree a = P.eval ((a 0 : ℕ) : ℤ) + sumTwo (Fin.tail a) :=
    Fin.sum_univ_succ _
  have hHeads : Set.MapsTo heads ↑triples ↑(univ : Finset (↥A × ↥A)) :=
    fun z _ => mem_univ (heads z)
  have hFiber (h : ↥A × ↥A) :
      (triples.filter fun z => heads z = h).card ≤ (matchSet sumTwo sumTwo).card := by
    let δ := P.eval ((h.2 : ℕ) : ℤ) - P.eval ((h.1 : ℕ) : ℤ)
    refine (card_le_card_of_injOn (t := matchSet sumTwo (fun a => sumTwo a + δ)) tails ?_ ?_).trans
      (shifted_matches_le sumTwo δ)
    · intro z hz
      obtain ⟨hzTriple, hzHead⟩ := mem_filter.mp hz
      have hScore : sumThree z.1 = sumThree z.2 := (mem_filter.mp hzTriple).2
      have hLeft : z.1 0 = h.1 := congrArg Prod.fst hzHead
      have hRight : z.2 0 = h.2 := congrArg Prod.snd hzHead
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change sumTwo (Fin.tail z.1) = sumTwo (Fin.tail z.2) + δ
      rw [splitSum z.1, splitSum z.2, hLeft, hRight] at hScore
      dsimp only [δ]
      linarith
    · intro z hz v hv hTail
      have hHead := (mem_filter.mp hz).2.trans (mem_filter.mp hv).2.symm
      exact Prod.ext (eq_of_head_tail (congrArg Prod.fst hHead) (congrArg Prod.fst hTail))
        (eq_of_head_tail (congrArg Prod.snd hHead) (congrArg Prod.snd hTail))
  change triples.card ≤ A.card ^ 2 * (matchSet sumTwo sumTwo).card
  calc
    _ = ∑ h ∈ (univ : Finset (↥A × ↥A)), (triples.filter fun z => heads z = h).card :=
      card_eq_sum_card_fiberwise hHeads
    _ ≤ ∑ _h ∈ (univ : Finset (↥A × ↥A)), (matchSet sumTwo sumTwo).card :=
      sum_le_sum fun h _ => hFiber h
    _ = _ := by
      simp [Fintype.card_prod, Fintype.card_coe, pow_two]

theorem Conjectures.Cuts.Task1b95aac6957bc7db02954e31 : (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         (1 : ℝ) < x3 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7,                     have x11 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (3 : ℕ)) => x9;                     have x12 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (3 : ℕ) → ℕ) => ∑ x13 : Fin (3 : ℕ), Polynomial.eval (↑(x12 x13)) x1;                     ↑{x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (3 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14}.card ≤ x6 * ↑x7 ^ x3 * ↑x9.card ^ if x1.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ)) := by
  intro P hP ε _ hε
  obtain ⟨C, hC, boundTwo⟩ := Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b P
    (by omega) (ε - 1) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro M hM A hA
  dsimp only
  let grid : Finset (Fin 3 → ℕ) := Fintype.piFinset (fun _ : Fin 3 => A)
  let selected := (grid.product grid).filter fun z =>
    (∑ i : Fin 3, P.eval (z.1 i : ℤ)) = (∑ i : Fin 3, P.eval (z.2 i : ℤ)) ∧
      ∀ σ : Equiv.Perm (Fin 3), z.2 ≠ z.1 ∘ σ
  change (selected.card : ℝ) ≤ _
  classical
  let sumThree : (Fin 3 → ↥A) → ℤ := tupleSum P
  let sumTwo : (Fin 2 → ↥A) → ℤ := tupleSum P
  have hCoords (z : ↥selected) : (∀ i, z.val.1 i ∈ A) ∧ (∀ i, z.val.2 i ∈ A) := by
    have hz := mem_product.mp (mem_filter.mp z.property).1
    exact ⟨Fintype.mem_piFinset.mp hz.1, Fintype.mem_piFinset.mp hz.2⟩
  let lift (z : ↥selected) : (Fin 3 → ↥A) × (Fin 3 → ↥A) :=
    (fun i => ⟨z.val.1 i, (hCoords z).1 i⟩, fun i => ⟨z.val.2 i, (hCoords z).2 i⟩)
  have hFull : selected.card ≤ (matchSet sumThree sumThree).card := by
    rw [← card_attach]
    apply card_le_card_of_injOn lift
    · intro z _
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp z.property).2.1⟩
    · intro z _ v _ he
      apply Subtype.ext
      apply Prod.ext
      · funext i
        exact congrArg (fun p : (Fin 3 → ↥A) × (Fin 3 → ↥A) => (p.1 i : ℕ)) he
      · funext i
        exact congrArg (fun p : (Fin 3 → ↥A) × (Fin 3 → ↥A) => (p.2 i : ℕ)) he
  have hTwo : ((matchSet sumTwo sumTwo).card : ℝ) ≤ C * (M : ℝ) ^ (ε - 1) * (A.card : ℝ) ^ 2 :=
    boundTwo M hM A hA
  have hCount : (selected.card : ℝ) ≤ (A.card : ℝ) ^ 2 * ((matchSet sumTwo sumTwo).card : ℝ) := by
    exact_mod_cast hFull.trans (triple_card_le P A)
  have hSize : (A.card : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (show A.card ≤ M from (card_le_card hA).trans_eq (by simp))
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hExponent : (M : ℝ) ^ (ε - 1) * (M : ℝ) = (M : ℝ) ^ ε := by
    rw [← Real.rpow_add_one hMpos.ne', sub_add_cancel]
  have hPower : (A.card : ℝ) ^ (3 : ℕ) ≤
      (A.card : ℝ) ^ (if P.natDegree = 3 then (4 : ℕ) else 3) := by
    split_ifs
    · by_cases h : A.card = 0
      · simp [h]
      · exact pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h) (by decide)
    · exact le_rfl
  calc
    _ ≤ (A.card : ℝ) ^ 2 * ((matchSet sumTwo sumTwo).card : ℝ) := hCount
    _ ≤ (A.card : ℝ) ^ 2 * (C * (M : ℝ) ^ (ε - 1) * (A.card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hTwo (sq_nonneg _)
    _ = C * (M : ℝ) ^ (ε - 1) * ((A.card : ℝ) ^ 3 * (A.card : ℝ)) := by ring
    _ ≤ C * (M : ℝ) ^ (ε - 1) * ((A.card : ℝ) ^ 3 * (M : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSize (by positivity)) (by positivity)
    _ = C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
      calc
        _ = C * ((M : ℝ) ^ (ε - 1) * (M : ℝ)) * (A.card : ℝ) ^ 3 := by ring
        _ = _ := by rw [hExponent]
    _ ≤ _ := mul_le_mul_of_nonneg_left hPower (by positivity)
