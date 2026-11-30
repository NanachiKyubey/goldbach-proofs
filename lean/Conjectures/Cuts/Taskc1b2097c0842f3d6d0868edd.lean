import Mathlib
import Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b

noncomputable section
open Finset

private def equalPairs {α : Type*} [Fintype α] (f g : α → ℤ) : Finset (α × α) :=
  univ.filter fun z => f z.1 = g z.2

private lemma count_equalPairs {α : Type*} [Fintype α] (f g : α → ℤ) (T : Finset ℤ)
    (hf : ∀ a, f a ∈ T) :
    (equalPairs f g).card = ∑ k ∈ T, (univ.filter fun a => f a = k).card *
      (univ.filter fun b => g b = k).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun z : α × α => f z.1)
    (t := T) (s := equalPairs f g) (fun a _ => hf a.1)]
  refine sum_congr rfl (fun k _ => ?_)
  rw [← card_product]
  congr 1
  ext z
  simp [equalPairs]
  omega

private lemma shifted_le {α : Type*} [Fintype α] (f : α → ℤ) (h : ℤ) :
    (equalPairs f (fun a => f a + h)).card ≤ (equalPairs f f).card := by
  classical
  let g := fun a => f a + h
  let T := univ.image f ∪ univ.image g
  have hf (a : α) : f a ∈ T := mem_union_left _ (mem_image_of_mem _ (mem_univ a))
  have hg (a : α) : g a ∈ T := mem_union_right _ (mem_image_of_mem _ (mem_univ a))
  have hgg : equalPairs g g = equalPairs f f := by ext z; simp [equalPairs, g]
  have hsum : 2 * (equalPairs f g).card ≤ (equalPairs f f).card + (equalPairs g g).card := by
    rw [count_equalPairs f g T hf, count_equalPairs f f T hf, count_equalPairs g g T hg,
      mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro k _
    generalize (univ.filter fun a => f a = k).card = a
    generalize (univ.filter fun a => g a = k).card = b
    zify
    nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  rw [hgg] at hsum
  change (equalPairs f g).card ≤ _
  omega

private abbrev PairA (A : Finset ℕ) := Fin 2 → ↥A
private abbrev Base2 (A : Finset ℕ) := ↥A × ↥A

private def pairVal (P : Polynomial ℤ) {A : Finset ℕ} (p : PairA A) : ℤ :=
  ∑ i : Fin 2, P.eval ((p i : ℕ) : ℤ)

private def tripleSlices (P : Polynomial ℤ) (A : Finset ℕ) :=
  (univ : Finset (Base2 A)).sigma fun b =>
    equalPairs (pairVal (A := A) P) (fun q : PairA A =>
      pairVal P q + (P.eval ((b.2 : ℕ) : ℤ) - P.eval ((b.1 : ℕ) : ℤ)))

private lemma tripleSlices_card_le (P : Polynomial ℤ) (A : Finset ℕ) :
    (tripleSlices P A).card ≤ A.card ^ 2 * (equalPairs (pairVal (A := A) P) (pairVal P)).card := by
  classical
  let E := equalPairs (pairVal (A := A) P) (pairVal P)
  rw [tripleSlices, card_sigma]
  calc
    _ ≤ ∑ _b ∈ (univ : Finset (Base2 A)), E.card := sum_le_sum fun b _ => shifted_le _ _
    _ = (univ : Finset (Base2 A)).card * E.card := by simp
    _ = A.card ^ 2 * E.card := by
      have hc : (univ : Finset (Base2 A)).card = A.card ^ 2 := by
        simp [Base2]
        ring
      rw [hc]

end

theorem Conjectures.Cuts.Taskc1b2097c0842f3d6d0868edd :
    (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 (2 : ℕ) + (1 : ℕ) ≤ x6 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x6,                     have x11 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (3 : ℕ)) => x9;                     have x12 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (3 : ℕ) → ℕ) => ∑ x13 : Fin (3 : ℕ), Polynomial.eval (↑(x12 x13)) x1;                     ↑{x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (3 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14}.card ≤ x5 * ↑x6 ^ x3 * ↑x9.card ^ (4 : ℕ)) := by
  change (∀ (x1 : Polynomial ℤ), x1.natDegree = (3 : ℕ) → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 → (2 : ℕ) + (1 : ℕ) ≤ x6 → ∀ x9 ⊆ Finset.Icc (1 : ℕ) x6, have x11 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (_ : Fin (3 : ℕ)) => x9; have x12 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (u : Fin (3 : ℕ) → ℕ) => ∑ x13 : Fin (3 : ℕ), Polynomial.eval (↑(u x13)) x1; (↑{x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (3 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14}.card : ℝ) ≤ x5 * ↑x6 ^ x3 * ↑x9.card ^ (4 : ℕ))
  classical
  intro P hP ε hε
  obtain ⟨C, hC, hbound⟩ := Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b P (by omega) ε hε
  refine ⟨C, hC, fun M hM _hM3 A hA => ?_⟩
  let x11 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (_ : Fin (3 : ℕ)) => A
  let x12 : (Fin (3 : ℕ) → ℕ) → ℤ := fun u => ∑ i : Fin (3 : ℕ), Polynomial.eval (↑(u i)) P
  let G : Finset ((Fin (3 : ℕ) → ℕ) × (Fin (3 : ℕ) → ℕ)) :=
    {z ∈ x11.product x11 | x12 z.1 = x12 z.2 ∧ ∀ (σ : Equiv.Perm (Fin (3 : ℕ))), z.2 ≠ z.1 ∘ ⇑σ}
  have hmemA (z : ↥G) : (∀ i : Fin 3, z.val.1 i ∈ A) ∧ (∀ j : Fin 3, z.val.2 j ∈ A) ∧ x12 z.val.1 = x12 z.val.2 := by
    obtain ⟨hp, heq, _⟩ := Finset.mem_filter.mp z.property
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp
    exact ⟨Fintype.mem_piFinset.mp hl, Fintype.mem_piFinset.mp hr, heq⟩
  let F (z : ↥G) : (_ : Base2 A) × (PairA A × PairA A) :=
    ⟨(⟨z.val.1 0, (hmemA z).1 0⟩, ⟨z.val.2 0, (hmemA z).2.1 0⟩),
     (![⟨z.val.1 1, (hmemA z).1 1⟩, ⟨z.val.1 2, (hmemA z).1 2⟩],
      ![⟨z.val.2 1, (hmemA z).2.1 1⟩, ⟨z.val.2 2, (hmemA z).2.1 2⟩])⟩
  have hmaps (z : ↥G) : F z ∈ tripleSlices P A := by
    simp only [F, tripleSlices, equalPairs, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
    simp only [pairVal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have heq := (hmemA z).2.2
    dsimp only [x12] at heq
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at heq
    linarith
  have hinj : Function.Injective F := by
    intro a b hab
    have hfst := congrArg Sigma.fst hab
    have hsnd : (F a).2 = (F b).2 := congrArg Sigma.snd hab
    have hu0 : a.val.1 0 = b.val.1 0 := congrArg (fun t => (t.1 : ℕ)) hfst
    have hv0 : a.val.2 0 = b.val.2 0 := congrArg (fun t => (t.2 : ℕ)) hfst
    have hu1 : a.val.1 1 = b.val.1 1 := congrArg (fun t => (t.1 0 : ℕ)) hsnd
    have hu2 : a.val.1 2 = b.val.1 2 := congrArg (fun t => (t.1 1 : ℕ)) hsnd
    have hv1 : a.val.2 1 = b.val.2 1 := congrArg (fun t => (t.2 0 : ℕ)) hsnd
    have hv2 : a.val.2 2 = b.val.2 2 := congrArg (fun t => (t.2 1 : ℕ)) hsnd
    apply Subtype.ext
    apply Prod.ext
    · funext i
      fin_cases i
      · exact hu0
      · exact hu1
      · exact hu2
    · funext j
      fin_cases j
      · exact hv0
      · exact hv1
      · exact hv2
  have hcard_G : G.card ≤ (tripleSlices P A).card := by
    simpa only [Finset.card_univ, Fintype.card_coe] using
      (Finset.card_le_card_of_injOn (s := (Finset.univ : Finset ↥G)) F (fun z _ => hmaps z) hinj.injOn)
  have hcard_tot : G.card ≤ A.card ^ 2 * (equalPairs (pairVal (A := A) P) (pairVal P)).card :=
    le_trans hcard_G (tripleSlices_card_le P A)
  have hE : ((equalPairs (pairVal (A := A) P) (pairVal P)).card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 :=
    hbound M hM A hA
  change (G.card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4
  calc
    (G.card : ℝ) ≤ ((A.card ^ 2 * (equalPairs (pairVal (A := A) P) (pairVal P)).card : ℕ) : ℝ) := by exact_mod_cast hcard_tot
    _ = (A.card : ℝ) ^ 2 * ((equalPairs (pairVal (A := A) P) (pairVal P)).card : ℝ) := by push_cast; ring
    _ ≤ (A.card : ℝ) ^ 2 * (C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by ring
