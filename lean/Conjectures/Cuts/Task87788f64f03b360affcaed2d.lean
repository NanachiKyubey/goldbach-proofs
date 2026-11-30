import Mathlib

/-!
Cut lemma for the no-three-in-line problem (route: prove-a-uniform-net-gain).

Some horizontal cyclic translate of a point set inside the `n × n` grid keeps the
cardinality and has at most the mean number of lexicographically ordered collinear
triples, where the mean is taken by summing, over the lexicographically ordered triples
of the original set, the number of shifts that make that triple collinear.

Method.  For a shift `k` the lift `lift n k p = ((p.1 + k) % n, p.2)` is injective on
points with first coordinate below `n`, so it is a bijection from the point set `S` onto
its image.  Under this bijection the unordered triples of `S` correspond to the unordered
triples of the image, and vanishing of the signed area is invariant under permutation of
the three points; hence the number of ordered collinear triples of the image equals the
number of lexicographically ordered triples of `S` whose lift is collinear.  Summing over
all shifts and exchanging the two sums turns the right-hand side into the sum of that
counting function over the shifts, and a minimal shift is the one required.
-/

namespace Conjectures.Cuts.Task87788f64f03b360affcaed2d_aux

abbrev Pt := ℕ × ℕ

abbrev P3 := (Pt × Pt) × Pt

def det (a b c : Pt) : ℤ :=
  ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) - ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))

def lift (n k : ℕ) (p : Pt) : Pt := ((p.1 + k) % n, p.2)

def cnt (n : ℕ) (p q r : Pt) : ℕ :=
  {k ∈ Finset.range n | det (lift n k p) (lift n k q) (lift n k r) = (0 : ℤ)}.card

def lexLt (a b : Pt) : Prop := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

instance instDecLexLt (a b : Pt) : Decidable (lexLt a b) :=
  inferInstanceAs (Decidable (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)))

def triples (A : Finset Pt) : Finset P3 :=
  {x ∈ (A ×ˢ A) ×ˢ A | lexLt x.1.1 x.1.2 ∧ lexLt x.1.2 x.2}

def collCard (A : Finset Pt) : ℕ :=
  {x ∈ triples A | det x.1.1 x.1.2 x.2 = (0 : ℤ)}.card

def und (x : P3) : Finset Pt := insert x.1.1 (insert x.1.2 {x.2})

abbrev ord (x : P3) : Prop := lexLt x.1.1 x.1.2 ∧ lexLt x.1.2 x.2

instance instDecOrd (x : P3) : Decidable (ord x) :=
  inferInstanceAs (Decidable (lexLt x.1.1 x.1.2 ∧ lexLt x.1.2 x.2))

def disj (x : P3) : Prop := x.1.1 ≠ x.1.2 ∧ x.1.2 ≠ x.2 ∧ x.1.1 ≠ x.2

def ph (φ : Pt → Pt) (x : P3) : P3 := ((φ x.1.1, φ x.1.2), φ x.2)

/-! ### The lexicographic order -/

theorem lexLt_irrefl : ∀ (a : Pt), ¬ lexLt a a := by
  intro a; simp [lexLt]

theorem lexLt_trans : ∀ (a b c : Pt), lexLt a b → lexLt b c → lexLt a c := by
  intro a b c h1 h2
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (lt_of_lt_of_le h1 (le_of_eq h2))
  · exact Or.inl (lt_of_le_of_lt (le_of_eq h1) h2)
  · exact Or.inr ⟨h1.trans h2, lt_trans h1' h2'⟩

theorem lexLt_trich : ∀ (a b : Pt), a ≠ b → lexLt a b ∨ lexLt b a := by
  intro a b h
  rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : a.2 < b.2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · have h3 : b.2 < a.2 := by
        have hne : a.2 ≠ b.2 := by
          intro he
          apply h
          exact Prod.ext h1 he
        omega
      exact Or.inr (Or.inr ⟨h1.symm, h3⟩)
  · exact Or.inr (Or.inl h1)

theorem ord_disj {x : P3} (h : ord x) : disj x := by
  have h1 : lexLt x.1.1 x.1.2 := h.1
  have h2 : lexLt x.1.2 x.2 := h.2
  refine ⟨?_, ?_, ?_⟩
  · intro he; rw [he] at h1; exact lexLt_irrefl _ h1
  · intro he; rw [he] at h2; exact lexLt_irrefl _ h2
  · intro he
    have h3 := lexLt_trans _ _ _ h1 h2
    rw [he] at h3
    exact lexLt_irrefl _ h3

/-! ### Symmetries of the signed area -/

theorem det_swap12 (a b c : Pt) : det b a c = -det a b c := by
  simp only [det]; ring

theorem det_swap23 (a b c : Pt) : det a c b = -det a b c := by
  simp only [det]; ring

theorem det_swap13 (a b c : Pt) : det c b a = -det a b c := by
  simp only [det]; ring

theorem det_cyc1 (a b c : Pt) : det b c a = det a b c := by
  simp only [det]; ring

theorem det_cyc2 (a b c : Pt) : det c a b = det a b c := by
  simp only [det]; ring

/-! ### Sorting three points -/

noncomputable def sort3 {α : Type*} (r : α → α → Prop) [DecidableRel r] (a b c : α) :
    (α × α) × α :=
  if r a b then (if r b c then ((a, b), c) else if r a c then ((a, c), b) else ((c, a), b))
  else (if r a c then ((b, a), c) else if r b c then ((b, c), a) else ((c, b), a))

theorem sort3_und (r : Pt → Pt → Prop) [DecidableRel r] (a b c : Pt) :
    und (sort3 r a b c) = und ((a, b), c) := by
  unfold sort3
  split_ifs <;> ext x <;> simp only [und, Finset.mem_insert, Finset.mem_singleton] <;> tauto

theorem sort3_sortedT {α : Type*} (r : α → α → Prop) [DecidableRel r] (T : α → Prop)
    (htri : ∀ x y : α, T x → T y → x ≠ y → r x y ∨ r y x)
    {a b c : α} (ha : T a) (hb : T b) (hc : T c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    r (sort3 r a b c).1.1 (sort3 r a b c).1.2 ∧ r (sort3 r a b c).1.2 (sort3 r a b c).2 := by
  by_cases h1 : r a b
  · by_cases h2 : r b c
    · simp only [sort3, if_pos h1, if_pos h2]; exact ⟨h1, h2⟩
    · by_cases h3 : r a c
      · simp only [sort3, if_pos h1, if_neg h2, if_pos h3]
        exact ⟨h3, (htri c b hc hb hbc.symm).resolve_right h2⟩
      · simp only [sort3, if_pos h1, if_neg h2, if_neg h3]
        exact ⟨(htri c a hc ha hac.symm).resolve_right h3, h1⟩
  · by_cases h3 : r a c
    · simp only [sort3, if_neg h1, if_pos h3]
      exact ⟨(htri b a hb ha hab.symm).resolve_right h1, h3⟩
    · by_cases h2 : r b c
      · simp only [sort3, if_neg h1, if_neg h3, if_pos h2]
        exact ⟨h2, (htri c a hc ha hac.symm).resolve_right h3⟩
      · simp only [sort3, if_neg h1, if_neg h3, if_neg h2]
        exact ⟨(htri c b hc hb hbc.symm).resolve_right h2,
          (htri b a hb ha hab.symm).resolve_right h1⟩

theorem sort3_sorted {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (htri : ∀ x y : α, x ≠ y → r x y ∨ r y x)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    r (sort3 r a b c).1.1 (sort3 r a b c).1.2 ∧ r (sort3 r a b c).1.2 (sort3 r a b c).2 :=
  sort3_sortedT r (fun _ => True) (fun x y _ _ h => htri x y h) trivial trivial trivial hab hac hbc

theorem disj_of_sorted {α : Type*} {r : α → α → Prop} (hirr : ∀ x : α, ¬ r x x)
    (htrans : ∀ x y z : α, r x y → r y z → r x z) {p q s : α} (h1 : r p q) (h2 : r q s) :
    p ≠ q ∧ q ≠ s ∧ p ≠ s := by
  refine ⟨fun he => hirr _ (he ▸ h1), fun he => hirr _ (he ▸ h2), fun he => ?_⟩
  have h3 := htrans _ _ _ h1 h2
  rw [he] at h3
  exact hirr _ h3

theorem sort3_disj {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (hirr : ∀ x : α, ¬ r x x) (htrans : ∀ x y z : α, r x y → r y z → r x z)
    (htri : ∀ x y : α, x ≠ y → r x y ∨ r y x)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (sort3 r a b c).1.1 ≠ (sort3 r a b c).1.2 ∧ (sort3 r a b c).1.2 ≠ (sort3 r a b c).2 ∧
      (sort3 r a b c).1.1 ≠ (sort3 r a b c).2 :=
  disj_of_sorted hirr htrans (sort3_sorted r htri hab hac hbc).1
    (sort3_sorted r htri hab hac hbc).2

theorem sorted3_unique {α : Type*} [DecidableEq α] {r : α → α → Prop}
    (hirr : ∀ x : α, ¬ r x x) (htrans : ∀ x y z : α, r x y → r y z → r x z)
    {p q s p' q' s' : α} (h1 : r p q) (h2 : r q s) (h3 : r p' q') (h4 : r q' s')
    (h : insert p (insert q ({s} : Finset α)) = insert p' (insert q' ({s'} : Finset α))) : ((p, q), s) = ((p', q'), s') := by
  have memL : ∀ x : α, x ∈ insert p (insert q ({s} : Finset α)) ↔ x = p ∨ x = q ∨ x = s := by
    intro x; simp only [Finset.mem_insert, Finset.mem_singleton]
  have memR : ∀ x : α, x ∈ insert p' (insert q' ({s'} : Finset α)) ↔ x = p' ∨ x = q' ∨ x = s' := by
    intro x; simp only [Finset.mem_insert, Finset.mem_singleton]
  have hpR : p = p' ∨ p = q' ∨ p = s' :=
    (memR p).mp (by rw [← h]; exact Finset.mem_insert_self p _)
  have hpL : p' = p ∨ p' = q ∨ p' = s :=
    (memL p').mp (by rw [h]; exact Finset.mem_insert_self p' _)
  have hp : p = p' := by
    rcases hpR with e | e | e
    · exact e
    · exfalso
      rcases hpL with e2 | e2 | e2
      · rw [e2, ← e] at h3; exact hirr p h3
      · rw [e2, ← e] at h3; exact hirr q (htrans q p q h3 h1)
      · rw [e2, ← e] at h3; exact hirr s (htrans s p s h3 (htrans p q s h1 h2))
    · exfalso
      have hqL : q' = p ∨ q' = q ∨ q' = s :=
        (memL q').mp (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self q' _))
      rcases hqL with e2 | e2 | e2
      · rw [e2, ← e] at h4; exact hirr p h4
      · rw [e2, ← e] at h4; exact hirr q (htrans q p q h4 h1)
      · rw [e2, ← e] at h4; exact hirr s (htrans s p s h4 (htrans p q s h1 h2))
  have hqR : q = q' ∨ q = s' := by
    have hq : q = p' ∨ q = q' ∨ q = s' :=
      (memR q).mp (by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self q _))
    rcases hq with e | e | e
    · exfalso
      rw [e, ← hp] at h1
      exact hirr p h1
    · exact Or.inl e
    · exact Or.inr e
  have hqL : q' = p ∨ q' = q ∨ q' = s :=
    (memL q').mp (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self q' _))
  have hq : q = q' := by
    rcases hqR with e | e
    · exact e
    · exfalso
      rcases hqL with e2 | e2 | e2
      · rw [e2, hp] at h3; exact hirr p' h3
      · rw [e2, ← e] at h4; exact hirr q h4
      · rw [e2, ← e] at h4; exact hirr s (htrans s q s h4 h2)
  have hmemS : s ∈ insert p' (insert q' ({s'} : Finset α)) := by
    rw [← h]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl))
  have hsR : s = p' ∨ s = q' ∨ s = s' := (memR s).mp hmemS
  have hs : s = s' := by
    rcases hsR with e | e | e
    · exfalso
      have hps : r p s := htrans p q s h1 h2
      rw [e, ← hp] at hps
      exact hirr p hps
    · exfalso
      rw [e, ← hq] at h2
      exact hirr q h2
    · exact e
  exact Prod.ext (Prod.ext hp hq) hs

/-! ### The signed area only depends on the underlying set of a distinct triple -/

theorem det_sort3_zero (r : Pt → Pt → Prop) [DecidableRel r] (a b c : Pt) :
    det (sort3 r a b c).1.1 (sort3 r a b c).1.2 (sort3 r a b c).2 = 0 ↔ det a b c = 0 := by
  unfold sort3
  split_ifs <;> dsimp only
  · rfl
  · rw [det_swap23, neg_eq_zero]
  · rw [det_cyc2]
  · rw [det_swap12, neg_eq_zero]
  · rw [det_cyc1]
  · rw [det_swap13, neg_eq_zero]

theorem sort3_und_eq {x y : P3} (hx : disj x) (hy : disj y) (h : und x = und y) :
    sort3 lexLt x.1.1 x.1.2 x.2 = sort3 lexLt y.1.1 y.1.2 y.2 :=
  sorted3_unique lexLt_irrefl lexLt_trans
    (sort3_sorted lexLt lexLt_trich hx.1 hx.2.2 hx.2.1).1
    (sort3_sorted lexLt lexLt_trich hx.1 hx.2.2 hx.2.1).2
    (sort3_sorted lexLt lexLt_trich hy.1 hy.2.2 hy.2.1).1
    (sort3_sorted lexLt lexLt_trich hy.1 hy.2.2 hy.2.1).2
    ((sort3_und lexLt x.1.1 x.1.2 x.2).trans (h.trans (sort3_und lexLt y.1.1 y.1.2 y.2).symm))

theorem det_und_zero {x y : P3} (hx : disj x) (hy : disj y) (h : und x = und y) :
    det x.1.1 x.1.2 x.2 = 0 ↔ det y.1.1 y.1.2 y.2 = 0 := by
  have hs := sort3_und_eq hx hy h
  have h1 := det_sort3_zero lexLt x.1.1 x.1.2 x.2
  have h2 := det_sort3_zero lexLt y.1.1 y.1.2 y.2
  rw [← h1, ← h2, hs]

/-! ### Membership helpers -/

theorem mem_S3 {S : Finset Pt} {x : P3} (h : x ∈ (S ×ˢ S) ×ˢ S) :
    x.1.1 ∈ S ∧ x.1.2 ∈ S ∧ x.2 ∈ S :=
  ⟨(Finset.mem_product.mp (Finset.mem_product.mp h).1).1,
   (Finset.mem_product.mp (Finset.mem_product.mp h).1).2,
   (Finset.mem_product.mp h).2⟩

theorem mem_und1 (x : P3) : x.1.1 ∈ und x := Finset.mem_insert_self _ _

theorem mem_und2 (x : P3) : x.1.2 ∈ und x :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem mem_und3 (x : P3) : x.2 ∈ und x :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl))

theorem und_subset_S {S : Finset Pt} {x : P3} (hx : x ∈ (S ×ˢ S) ×ˢ S) : und x ⊆ S := by
  obtain ⟨h1, h2, h3⟩ := mem_S3 hx
  intro z hz
  simp only [und, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3

theorem mem_S3_of_und {S : Finset Pt} {x y : P3} (hx : x ∈ (S ×ˢ S) ×ˢ S) (h : und y = und x) :
    y ∈ (S ×ˢ S) ×ˢ S := by
  have hsub : und y ⊆ S := by rw [h]; exact und_subset_S hx
  exact Finset.mem_product.mpr
    ⟨Finset.mem_product.mpr ⟨hsub (mem_und1 y), hsub (mem_und2 y)⟩, hsub (mem_und3 y)⟩

theorem und_ph (φ : Pt → Pt) (x : P3) : und (ph φ x) = (und x).image φ := by
  simp only [und, ph, Finset.image_insert, Finset.image_singleton]

theorem disj_ph {S : Finset Pt} {φ : Pt → Pt} (hinj : Set.InjOn φ S) {x : P3}
    (hx : x ∈ (S ×ˢ S) ×ˢ S) (hdx : disj x) : disj (ph φ x) := by
  obtain ⟨h1, h2, h3⟩ := mem_S3 hx
  refine ⟨?_, ?_, ?_⟩
  · intro he; exact hdx.1 (hinj h1 h2 he)
  · intro he; exact hdx.2.1 (hinj h2 h3 he)
  · intro he; exact hdx.2.2 (hinj h1 h3 he)

theorem disj_of_disj_ph {S : Finset Pt} {φ : Pt → Pt} {x : P3}
    (hx : x ∈ (S ×ˢ S) ×ˢ S) (h : disj (ph φ x)) : disj x := by
  refine ⟨?_, ?_, ?_⟩
  · intro he; exact h.1 (by simp only [ph, he])
  · intro he; exact h.2.1 (by simp only [ph, he])
  · intro he; exact h.2.2 (by simp only [ph, he])

theorem det_ph_congr {S : Finset Pt} {φ : Pt → Pt} (hinj : Set.InjOn φ S) {x y : P3}
    (hx : x ∈ (S ×ˢ S) ×ˢ S) (hy : y ∈ (S ×ˢ S) ×ˢ S) (hdx : disj x) (hdy : disj y)
    (h : und y = und x) :
    det (φ y.1.1) (φ y.1.2) (φ y.2) = 0 ↔ det (φ x.1.1) (φ x.1.2) (φ x.2) = 0 := by
  refine det_und_zero (disj_ph hinj hy hdy) (disj_ph hinj hx hdx) ?_
  rw [und_ph, und_ph, h]

/-! ### Sorting inside a point set -/

theorem sort3_lex_props {S : Finset Pt} {x : P3} (hx : x ∈ (S ×ˢ S) ×ˢ S) (hdx : disj x) :
    sort3 lexLt x.1.1 x.1.2 x.2 ∈ (S ×ˢ S) ×ˢ S ∧
      disj (sort3 lexLt x.1.1 x.1.2 x.2) ∧
      ord (sort3 lexLt x.1.1 x.1.2 x.2) ∧
      und (sort3 lexLt x.1.1 x.1.2 x.2) = und x :=
  ⟨mem_S3_of_und hx (sort3_und lexLt x.1.1 x.1.2 x.2),
   sort3_disj lexLt lexLt_irrefl lexLt_trans lexLt_trich hdx.1 hdx.2.2 hdx.2.1,
   sort3_sorted lexLt lexLt_trich hdx.1 hdx.2.2 hdx.2.1,
   sort3_und lexLt x.1.1 x.1.2 x.2⟩

theorem sort3_ph_props {S : Finset Pt} {φ : Pt → Pt} (hinj : Set.InjOn φ S) {x : P3}
    (hx : x ∈ (S ×ˢ S) ×ˢ S) (hdx : disj x) :
    sort3 (fun a b => lexLt (φ a) (φ b)) x.1.1 x.1.2 x.2 ∈ (S ×ˢ S) ×ˢ S ∧
      disj (sort3 (fun a b => lexLt (φ a) (φ b)) x.1.1 x.1.2 x.2) ∧
      ord (ph φ (sort3 (fun a b => lexLt (φ a) (φ b)) x.1.1 x.1.2 x.2)) ∧
      und (sort3 (fun a b => lexLt (φ a) (φ b)) x.1.1 x.1.2 x.2) = und x := by
  have htri : ∀ a b : Pt, a ∈ S → b ∈ S → a ≠ b → lexLt (φ a) (φ b) ∨ lexLt (φ b) (φ a) := by
    intro a b ha hb hne
    exact lexLt_trich (φ a) (φ b) (fun he => hne (hinj ha hb he))
  obtain ⟨h1, h2, h3⟩ := mem_S3 hx
  have hzord := sort3_sortedT (fun a b => lexLt (φ a) (φ b)) (fun a => a ∈ S) htri
    h1 h2 h3 hdx.1 hdx.2.2 hdx.2.1
  refine ⟨mem_S3_of_und hx (sort3_und _ x.1.1 x.1.2 x.2), ?_, hzord,
    sort3_und _ x.1.1 x.1.2 x.2⟩
  exact disj_of_sorted (r := fun a b => lexLt (φ a) (φ b)) (fun a => lexLt_irrefl (φ a))
    (fun a b c => lexLt_trans (φ a) (φ b) (φ c)) hzord.1 hzord.2

theorem card_sorted_shift (S : Finset Pt) (φ : Pt → Pt) (hinj : Set.InjOn φ S) :
    (((S ×ˢ S) ×ˢ S).filter (fun x => ord (ph φ x) ∧ det (φ x.1.1) (φ x.1.2) (φ x.2) = 0)).card
      = (((S ×ˢ S) ×ˢ S).filter
          (fun x => ord x ∧ det (φ x.1.1) (φ x.1.2) (φ x.2) = 0)).card := by
  classical
  refine Finset.card_nbij' (fun x => sort3 lexLt x.1.1 x.1.2 x.2)
    (fun y => sort3 (fun a b => lexLt (φ a) (φ b)) y.1.1 y.1.2 y.2) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxS, hord, hdet⟩ := Finset.mem_filter.mp hx
    have hdx : disj x := disj_of_disj_ph hxS (ord_disj hord)
    obtain ⟨hzS, hdz, hzord, hzund⟩ := sort3_lex_props hxS hdx
    exact Finset.mem_filter.mpr ⟨hzS, hzord, (det_ph_congr hinj hxS hzS hdx hdz hzund).mpr hdet⟩
  · intro y hy
    obtain ⟨hyS, hyord, hydet⟩ := Finset.mem_filter.mp hy
    have hdy : disj y := ord_disj hyord
    obtain ⟨hzS, hdz, hzord, hzund⟩ := sort3_ph_props hinj hyS hdy
    exact Finset.mem_filter.mpr ⟨hzS, hzord, (det_ph_congr hinj hyS hzS hdy hdz hzund).mpr hydet⟩
  · intro x hx
    obtain ⟨hxS, hord, hdet⟩ := Finset.mem_filter.mp hx
    have hdx : disj x := disj_of_disj_ph hxS (ord_disj hord)
    obtain ⟨hzS, hdz, hzord, hzund⟩ := sort3_lex_props hxS hdx
    obtain ⟨hwS, hdw, hword, hwund⟩ := sort3_ph_props hinj hzS hdz
    exact sorted3_unique (r := fun a b => lexLt (φ a) (φ b)) (fun a => lexLt_irrefl (φ a))
      (fun a b c => lexLt_trans (φ a) (φ b) (φ c)) hword.1 hword.2 hord.1 hord.2
      (hwund.trans hzund)
  · intro y hy
    obtain ⟨hyS, hyord, hydet⟩ := Finset.mem_filter.mp hy
    have hdy : disj y := ord_disj hyord
    obtain ⟨hzS, hdz, hzord, hzund⟩ := sort3_ph_props hinj hyS hdy
    obtain ⟨hwS, hdw, hword, hwund⟩ := sort3_lex_props hzS hdz
    exact sorted3_unique (r := lexLt) lexLt_irrefl lexLt_trans hword.1 hword.2 hyord.1 hyord.2
      (hwund.trans hzund)

/-! ### The lift is injective on the grid -/

private theorem mod_add_ge {n d k : ℕ} (hd : d < n) (hk : k < n) (h : n ≤ d + k) :
    (d + k) % n = d + k - n := by
  have hdn : d + k - n < n := by omega
  have h1 : (d + k) % n = (d + k - n + n) % n := by rw [Nat.sub_add_cancel h]
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hdn]

theorem lift_injOn (n t : ℕ) (ht : t < n) (S : Finset Pt)
    (hS : ∀ p ∈ S, p.1 < n) : Set.InjOn (lift n t) S := by
  intro a ha b hb hab
  have h1 : (a.1 + t) % n = (b.1 + t) % n := by
    have h := congrArg (fun z : Pt => z.1) hab
    simpa [lift] using h
  have h2 : a.2 = b.2 := by
    have h := congrArg (fun z : Pt => z.2) hab
    simpa [lift] using h
  have key : ∀ u v : ℕ, u < n → v < n → (u + t) % n = (v + t) % n → u = v := by
    intro u v hu hv h
    by_cases h3 : u + t < n
    · rw [Nat.mod_eq_of_lt h3] at h
      by_cases h4 : v + t < n
      · rw [Nat.mod_eq_of_lt h4] at h; omega
      · rw [mod_add_ge hv ht (by omega)] at h; omega
    · by_cases h4 : v + t < n
      · rw [Nat.mod_eq_of_lt h4, mod_add_ge hu ht (by omega)] at h; omega
      · rw [mod_add_ge hu ht (by omega), mod_add_ge hv ht (by omega)] at h; omega
  exact Prod.ext (key a.1 b.1 (hS a ha) (hS b hb) h1) h2

/-! ### Counting collinear triples of a translate -/

theorem per_t (n t : ℕ) (ht : t < n) (S : Finset Pt) (hS : ∀ p ∈ S, p.1 < n) :
    collCard (S.image (lift n t))
      = ∑ x ∈ triples S,
          (if det (lift n t x.1.1) (lift n t x.1.2) (lift n t x.2) = 0 then 1 else 0) := by
  set φ := lift n t
  have hinj : Set.InjOn φ S := lift_injOn n t ht S hS
  have hR : ∑ x ∈ triples S, (if det (φ x.1.1) (φ x.1.2) (φ x.2) = 0 then 1 else 0)
      = (((S ×ˢ S) ×ˢ S).filter
          (fun x => ord x ∧ det (φ x.1.1) (φ x.1.2) (φ x.2) = 0)).card := by
    rw [← Finset.card_filter, triples, Finset.filter_filter]
  have hL : (((S ×ˢ S) ×ˢ S).filter
        (fun x => ord (ph φ x) ∧ det (φ x.1.1) (φ x.1.2) (φ x.2) = 0)).card
      = (((S.image φ ×ˢ S.image φ) ×ˢ S.image φ).filter
          (fun y => ord y ∧ det y.1.1 y.1.2 y.2 = 0)).card := by
    refine Finset.card_nbij (fun x => ph φ x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxS, hord, hdet⟩ := Finset.mem_filter.mp hx
      obtain ⟨h1, h2, h3⟩ := mem_S3 hxS
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩, hord, hdet⟩
      · exact Finset.mem_image.mpr ⟨x.1.1, h1, rfl⟩
      · exact Finset.mem_image.mpr ⟨x.1.2, h2, rfl⟩
      · exact Finset.mem_image.mpr ⟨x.2, h3, rfl⟩
    · intro x hx y hy hxy
      obtain ⟨hxS, _, _⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyS, _, _⟩ := Finset.mem_filter.mp hy
      obtain ⟨h1, h2, h3⟩ := mem_S3 hxS
      obtain ⟨g1, g2, g3⟩ := mem_S3 hyS
      have e1 : φ x.1.1 = φ y.1.1 := congrArg (fun z : P3 => z.1.1) hxy
      have e2 : φ x.1.2 = φ y.1.2 := congrArg (fun z : P3 => z.1.2) hxy
      have e3 : φ x.2 = φ y.2 := congrArg (fun z : P3 => z.2) hxy
      exact Prod.ext (Prod.ext (hinj h1 g1 e1) (hinj h2 g2 e2)) (hinj h3 g3 e3)
    · intro y hy
      obtain ⟨hyS, hord, hdet⟩ := Finset.mem_filter.mp hy
      obtain ⟨p, hp, ep⟩ := Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_product.mp hyS).1).1
      obtain ⟨q, hq, eq⟩ := Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_product.mp hyS).1).2
      obtain ⟨r, hr, er⟩ := Finset.mem_image.mp (Finset.mem_product.mp hyS).2
      refine ⟨((p, q), r), Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hr⟩
      · simp only [ph, ep, eq, er]; exact hord
      · simp only [ph, ep, eq, er]; exact hdet
      · simp only [ph, ep, eq, er]
  rw [collCard, triples, Finset.filter_filter, ← hL, card_sorted_shift S φ hinj, hR]

/-! ### The averaging argument -/

theorem main (n : ℕ) (hn : 0 < n) (S : Finset Pt) (hS : ∀ p ∈ S, p.1 < n ∧ p.2 < n) :
    ∃ t ∈ Finset.range n,
      (∀ p ∈ S.image (lift n t), p.1 < n ∧ p.2 < n) ∧
      (S.image (lift n t)).card = S.card ∧
      n * collCard (S.image (lift n t)) ≤ ∑ x ∈ triples S, cnt n x.1.1 x.1.2 x.2 := by
  have hsum : ∑ t ∈ Finset.range n, collCard (S.image (lift n t))
      = ∑ x ∈ triples S, cnt n x.1.1 x.1.2 x.2 := by
    calc ∑ t ∈ Finset.range n, collCard (S.image (lift n t))
        = ∑ t ∈ Finset.range n, ∑ x ∈ triples S,
            (if det (lift n t x.1.1) (lift n t x.1.2) (lift n t x.2) = 0 then 1 else 0) :=
          Finset.sum_congr rfl (fun t ht => per_t n t (Finset.mem_range.mp ht) S
            (fun p hp => (hS p hp).1))
      _ = ∑ x ∈ triples S, ∑ t ∈ Finset.range n,
            (if det (lift n t x.1.1) (lift n t x.1.2) (lift n t x.2) = 0 then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ x ∈ triples S, cnt n x.1.1 x.1.2 x.2 := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [cnt, Finset.card_filter]
  let F : Finset ℕ := (Finset.range n).image (fun t => collCard (S.image (lift n t)))
  have h0mem : collCard (S.image (lift n 0)) ∈ F :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, rfl⟩
  have hne : F.Nonempty := ⟨_, h0mem⟩
  have hm : F.min' hne ∈ F := Finset.min'_mem F hne
  obtain ⟨t, ht, htm⟩ := Finset.mem_image.mp hm
  have hmin : ∀ s ∈ Finset.range n, F.min' hne ≤ collCard (S.image (lift n s)) := by
    intro s hs
    have hmem : collCard (S.image (lift n s)) ∈ F :=
      Finset.mem_image.mpr ⟨s, hs, rfl⟩
    exact Finset.min'_le F (collCard (S.image (lift n s))) hmem
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨Nat.mod_lt _ hn, (hS a ha).2⟩
  · exact Finset.card_image_of_injOn
      (lift_injOn n t (Finset.mem_range.mp ht) S (fun p hp => (hS p hp).1))
  · calc n * collCard (S.image (lift n t))
        ≤ ∑ s ∈ Finset.range n, collCard (S.image (lift n s)) := by
          have h := Finset.card_nsmul_le_sum (Finset.range n)
            (fun s => collCard (S.image (lift n s))) (collCard (S.image (lift n t)))
            (fun s hs => by rw [htm]; exact hmin s hs)
          simpa [Finset.card_range] using h
      _ = ∑ x ∈ triples S, cnt n x.1.1 x.1.2 x.2 := hsum

end Conjectures.Cuts.Task87788f64f03b360affcaed2d_aux

theorem Conjectures.Cuts.Task87788f64f03b360affcaed2d :
have x1 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℤ := fun (x1 x2 x3 : ℕ × ℕ) => (↑x2.1 - ↑x1.1) * (↑x3.2 - ↑x1.2) - (↑x2.2 - ↑x1.2) * (↑x3.1 - ↑x1.1); have x2 : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ := fun (x2 x3 : ℕ) (x4 : ℕ × ℕ) => ((x4.1 + x3).mod x2, x4.2); have x3 : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ := fun (x3 : ℕ) (x4 x5 x6 : ℕ × ℕ) => {x7 ∈ Finset.range x3 | x1 (x2 x3 x7 x4) (x2 x3 x7 x5) (x2 x3 x7 x6) = (0 : ℤ)}.card; let x4 : ℕ × ℕ → ℕ × ℕ → Prop := fun (x4 x5 : ℕ × ℕ) => x4.1 < x5.1 ∨ x4.1 = x5.1 ∧ x4.2 < x5.2; have x5 : Finset (ℕ × ℕ) → Finset (((ℕ × ℕ) × ℕ × ℕ) × ℕ × ℕ) := fun (x5 : Finset (ℕ × ℕ)) => {x6 ∈ (x5 ×ˢ x5) ×ˢ x5 | x4 x6.1.1 x6.1.2 ∧ x4 x6.1.2 x6.2}; have x6 : Finset (ℕ × ℕ) → ℕ := fun (x6 : Finset (ℕ × ℕ)) => {x7 ∈ x5 x6 | x1 x7.1.1 x7.1.2 x7.2 = (0 : ℤ)}.card; ∀ (x7 : ℕ),   (0 : ℕ) < x7 →     ∀ (x9 : Finset (ℕ × ℕ)),       (∀ x10 ∈ x9, x10.1 < x7 ∧ x10.2 < x7) →         ∃ x11 ∈ Finset.range x7,           have x12 : Finset (ℕ × ℕ) := Finset.image (x2 x7 x11) x9;           (∀ x13 ∈ x12, x13.1 < x7 ∧ x13.2 < x7) ∧ x12.card = x9.card ∧ x7 * x6 x12 ≤ ∑ x13 ∈ x5 x9, x3 x7 x13.1.1 x13.1.2 x13.2 := by
  intro f1 f2 f3 f4 f5 f6 n hn S hS
  exact Conjectures.Cuts.Task87788f64f03b360affcaed2d_aux.main n hn S hS
