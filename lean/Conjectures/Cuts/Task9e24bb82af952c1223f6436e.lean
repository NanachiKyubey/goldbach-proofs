import Mathlib

/-!
Cut lemma for the no-three-in-line problem, route: prove-a-uniform-net-gain.

Statement: for a finite set `T` of lattice points, let `G` be the set of third
(largest, in the strict lexicographic order) points of the strictly lexicographically
increasing collinear triples of `T`.  Then `|G| <= #(triples)` and no three distinct
points of `T \ G` are collinear.

Method: purely finite.  `|G| <= #(triples)` is `Finset.card_image_le`.  For the second
part, three distinct collinear points of `T \ G` can be sorted lexicographically (the
order is total on distinct points), and any permutation of a collinear triple is
collinear (the signed area determinant is alternating), so the sorted triple lies in
the counted set of triples; its third point is then in `G`, contradicting membership
in `T \ G`.  No estimate is used.

Axioms: propext, Classical.choice, Quot.sound.  Only Mathlib is used.
-/

namespace Conjectures.Cuts.Task9e24bb82af952c1223f6436e_aux

/-- Strict lexicographic order on lattice points. -/
def lexlt (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2

/-- Collinearity of three lattice points, read in the integers. -/
def coll (p q r : ℕ × ℕ) : Prop :=
  ((q.1 : ℤ) - (p.1 : ℤ)) * ((r.2 : ℤ) - (p.2 : ℤ)) =
  ((q.2 : ℤ) - (p.2 : ℤ)) * ((r.1 : ℤ) - (p.1 : ℤ))

instance decLexlt (p q : ℕ × ℕ) : Decidable (lexlt p q) := by
  unfold lexlt; infer_instance

instance decColl (p q r : ℕ × ℕ) : Decidable (coll p q r) := by
  unfold coll; infer_instance

/-- The strictly lexicographically ordered collinear triples of `T`. -/
def triples (T : Finset (ℕ × ℕ)) : Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) :=
  {x4 ∈ (T ×ˢ T) ×ˢ T | lexlt x4.1.1 x4.1.2 ∧ lexlt x4.1.2 x4.2 ∧ coll x4.1.1 x4.1.2 x4.2}

lemma mem_triples {T : Finset (ℕ × ℕ)} {t : ((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ} :
    t ∈ triples T ↔
      t.1.1 ∈ T ∧ t.1.2 ∈ T ∧ t.2 ∈ T ∧
        lexlt t.1.1 t.1.2 ∧ lexlt t.1.2 t.2 ∧ coll t.1.1 t.1.2 t.2 := by
  simp [triples, Finset.mem_filter, Finset.mem_product]
  tauto

/-- The signed area determinant of three lattice points. -/
def det (p q r : ℕ × ℕ) : ℤ :=
  ((q.1 : ℤ) - (p.1 : ℤ)) * ((r.2 : ℤ) - (p.2 : ℤ)) -
  ((q.2 : ℤ) - (p.2 : ℤ)) * ((r.1 : ℤ) - (p.1 : ℤ))

lemma coll_iff_det (p q r : ℕ × ℕ) : coll p q r ↔ det p q r = 0 := by
  unfold coll det
  constructor <;> intro h <;> linarith

lemma det_perm (a b c : ℕ × ℕ) :
    det b a c = -det a b c ∧ det a c b = -det a b c ∧ det b c a = det a b c ∧
      det c a b = det a b c ∧ det c b a = -det a b c := by
  unfold det
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Collinearity is invariant under every permutation of the three points. -/
lemma coll_perm {a b c : ℕ × ℕ} (h : coll a b c) :
    coll b a c ∧ coll a c b ∧ coll b c a ∧ coll c a b ∧ coll c b a := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := det_perm a b c
  have hd : det a b c = 0 := (coll_iff_det a b c).mp h
  have h0 : ∀ {p q r : ℕ × ℕ}, det p q r = 0 → coll p q r :=
    fun {_ _ _} hh => (coll_iff_det _ _ _).mpr hh
  refine ⟨h0 ?_, h0 ?_, h0 ?_, h0 ?_, h0 ?_⟩
  · rw [e1, hd]; ring
  · rw [e2, hd]; ring
  · rw [e3, hd]
  · rw [e4, hd]
  · rw [e5, hd]; ring

lemma lexlt_total {a b : ℕ × ℕ} (h : a ≠ b) : lexlt a b ∨ lexlt b a := by
  unfold lexlt
  rcases lt_or_ge a.1 b.1 with h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_or_ge b.1 a.1 with h2 | h2
    · exact Or.inr (Or.inl h2)
    · have heq : a.1 = b.1 := le_antisymm h2 h1
      have hne : a.2 ≠ b.2 := fun h3 => h (Prod.ext heq h3)
      rcases lt_or_gt_of_ne hne with h3 | h3
      · exact Or.inl (Or.inr ⟨heq, h3⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, h3⟩)

/-- Any three distinct points can be sorted strictly lexicographically. -/
lemma lex3 {a b c : ℕ × ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (lexlt a b ∧ lexlt b c) ∨ (lexlt a c ∧ lexlt c b) ∨ (lexlt b a ∧ lexlt a c) ∨
      (lexlt b c ∧ lexlt c a) ∨ (lexlt c a ∧ lexlt a b) ∨ (lexlt c b ∧ lexlt b a) := by
  rcases lexlt_total hab with h1 | h1
  · rcases lexlt_total hac with h2 | h2
    · rcases lexlt_total hbc with h3 | h3
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr (Or.inl ⟨h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))
  · rcases lexlt_total hbc with h2 | h2
    · rcases lexlt_total hac with h3 | h3
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h3⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h3⟩)))
    · rcases lexlt_total hac with h3 | h3
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h3⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))

lemma main : ∀ (T : Finset (ℕ × ℕ)),
    (Finset.image (fun t : ((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ => t.2) (triples T)).card ≤
        (triples T).card ∧
      ∀ a ∈ T \ Finset.image (fun t : ((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ => t.2) (triples T),
        ∀ b ∈ T \ Finset.image (fun t : ((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ => t.2) (triples T),
          ∀ c ∈ T \ Finset.image (fun t : ((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ => t.2) (triples T),
            a ≠ b → a ≠ c → b ≠ c → ¬ coll a b c := by
  intro T
  refine ⟨Finset.card_image_le, ?_⟩
  intro a ha b hb c hc hab hac hbc hcoll
  have haT : a ∈ T := (Finset.mem_sdiff.mp ha).1
  have hbT : b ∈ T := (Finset.mem_sdiff.mp hb).1
  have hcT : c ∈ T := (Finset.mem_sdiff.mp hc).1
  have haG : a ∉ Finset.image (fun t : ((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ => t.2) (triples T) :=
    (Finset.mem_sdiff.mp ha).2
  have hbG : b ∉ Finset.image (fun t : ((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ => t.2) (triples T) :=
    (Finset.mem_sdiff.mp hb).2
  have hcG : c ∉ Finset.image (fun t : ((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ => t.2) (triples T) :=
    (Finset.mem_sdiff.mp hc).2
  obtain ⟨h1, h2, h3, h4, h5⟩ := coll_perm hcoll
  have key : ∀ (p q r : ℕ × ℕ), p ∈ T → q ∈ T → r ∈ T → lexlt p q → lexlt q r →
      coll p q r → r ∈ Finset.image
        (fun t : ((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ => t.2) (triples T) := by
    intro p q r hp hq hr hpq hqr hcol
    refine Finset.mem_image.mpr ⟨((p, q), r), ?_, rfl⟩
    rw [mem_triples]
    exact ⟨hp, hq, hr, hpq, hqr, hcol⟩
  rcases lex3 hab hac hbc with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact hcG (key a b c haT hbT hcT h h' hcoll)
  · exact hbG (key a c b haT hcT hbT h h' h2)
  · exact hcG (key b a c hbT haT hcT h h' h1)
  · exact haG (key b c a hbT hcT haT h h' h3)
  · exact hbG (key c a b hcT haT hbT h h' h4)
  · exact haG (key c b a hcT hbT haT h h' h5)

end Conjectures.Cuts.Task9e24bb82af952c1223f6436e_aux

theorem Conjectures.Cuts.Task9e24bb82af952c1223f6436e :
  let x1 : ℕ × ℕ → ℕ × ℕ → Prop := fun (x1 x2 : ℕ × ℕ) => x1.1 < x2.1 ∨ x1.1 = x2.1 ∧ x1.2 < x2.2; let x2 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → Prop := fun (x2 x3 x4 : ℕ × ℕ) => ((↑x3.1 : ℤ) - (↑x2.1 : ℤ)) * ((↑x4.2 : ℤ) - (↑x2.2 : ℤ)) = ((↑x3.2 : ℤ) - (↑x2.2 : ℤ)) * ((↑x4.1 : ℤ) - (↑x2.1 : ℤ)); have x3 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x3 : Finset (ℕ × ℕ)) => {x4 ∈ (x3 ×ˢ x3) ×ˢ x3 | x1 x4.1.1 x4.1.2 ∧ x1 x4.1.2 x4.2 ∧ x2 x4.1.1 x4.1.2 x4.2}; ∀ (x4 : Finset (ℕ × ℕ)),   have x5 : Finset (ℕ × ℕ) := Finset.image (fun (x5 : ((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) => x5.2) (x3 x4);   x5.card ≤ (x3 x4).card ∧ ∀ x6 ∈ x4 \ x5, ∀ x8 ∈ x4 \ x5, ∀ x10 ∈ x4 \ x5, x6 ≠ x8 → x6 ≠ x10 → x8 ≠ x10 → ¬x2 x6 x8 x10 :=
  Conjectures.Cuts.Task9e24bb82af952c1223f6436e_aux.main
