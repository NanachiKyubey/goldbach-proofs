import Mathlib

theorem Conjectures.Cuts.Task5970cb6a3daf75e5dafe6da4 :
    ∀ A : Finset ℕ,
      let Q := ((A.product A).product (A.product A)).filter
        (fun t => t.1.1 < t.1.2 ∧ t.1.2 < t.2.1 ∧ t.2.1 < t.2.2 ∧
          t.1.1 + t.2.2 = t.1.2 + t.2.1)
      A.addEnergy A ≤ 4*A.card^2 + 8*Q.card := by
  classical
  intro A Q
  let pairs := A.product A
  let solutions := (pairs.product pairs).filter
    (fun t => t.1.1 + t.1.2 = t.2.1 + t.2.2)
  -- A repeated entry fixes both pairs once two entries and one case are known.
  let repeated (i : Fin 4) (t : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
    if i = 0 then (t, t)
    else if i = 1 then (t, t.swap)
    else if i = 2 then ((t.1, t.1), (t.2, t.1+t.1-t.2))
    else ((t.2, t.1+t.1-t.2), (t.1, t.1))
  let D := ((Finset.univ : Finset (Fin 4)).product pairs).image
    (fun t => repeated t.1 t.2)
  let orient {α : Type} (reverse : Bool) (t : α × α) := if reverse then t.swap else t
  -- Exchange the two sides, and independently exchange the entries on each side.
  let arrange (flag : Bool × Bool × Bool) (t : (ℕ × ℕ) × (ℕ × ℕ)) :=
    orient flag.1 (orient flag.2.1 (t.1.1,t.2.2), orient flag.2.2 (t.1.2,t.2.1))
  let O := ((Finset.univ : Finset (Bool × Bool × Bool)).product Q).image
    (fun t => arrange t.1 t.2)
  have fromPair (i : Fin 4) (p q : ℕ) (hp : p ∈ A) (hq : q ∈ A) :
      repeated i (p,q) ∈ D :=
    Finset.mem_image.mpr ⟨(i,(p,q)), Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨hp,hq⟩⟩, rfl⟩
  have fromQ (f : Bool × Bool × Bool) (t) (ht : t ∈ Q) : arrange f t ∈ O :=
    Finset.mem_image.mpr ⟨(f,t), Finset.mem_product.mpr ⟨Finset.mem_univ _,ht⟩, rfl⟩
  have increasing {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
      (hab : a < b) (hbc : b < c) (hcd : c < d) (hs : a+d=b+c) : ((a,b),(c,d)) ∈ Q :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨ha,hb⟩, Finset.mem_product.mpr ⟨hc,hd⟩⟩,hab,hbc,hcd,hs⟩
  have sorted (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) :
      ∃ (u v : ℕ) (rev : Bool), u ∈ A ∧ v ∈ A ∧ u < v ∧ u+v=a+b ∧
        (u=a ∨ u=b) ∧ orient rev (u,v) = (a,b) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a,b,false,ha,hb,h,rfl,Or.inl rfl,rfl⟩
    · exact ⟨b,a,true,hb,ha,h,Nat.add_comm _ _,Or.inr rfl,rfl⟩
  have cover : solutions ⊆ D ∪ O := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ht
    obtain ⟨hp,hs⟩ := Finset.mem_filter.mp ht
    change a+b=c+d at hs
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hl
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp hr
    by_cases hac : a=c
    · subst c
      have hbd : b=d := by omega
      subst d
      exact Finset.mem_union_left _ (fromPair 0 a b ha hb)
    by_cases had : a=d
    · subst d
      have hbc : b=c := by omega
      subst c
      exact Finset.mem_union_left _ (fromPair 1 a b ha hb)
    by_cases hab : a=b
    · subst b
      have member := fromPair 2 a c ha hc
      change ((a,a),(c,a+a-c)) ∈ D at member
      rw [show a+a-c=d by omega] at member
      exact Finset.mem_union_left _ member
    by_cases hcd : c=d
    · subst d
      have member := fromPair 3 c a hc ha
      change ((a,c+c-a),(c,c)) ∈ D at member
      rw [show c+c-a=b by omega] at member
      exact Finset.mem_union_left _ member
    obtain ⟨l,L,f,hl,hL,hlL,hls,hlval,hlpair⟩ := sorted a b ha hb hab
    obtain ⟨r,R,g,hr,hR,hrR,hrs,hrval,hrpair⟩ := sorted c d hc hd hcd
    have hne : l ≠ r := by
      rcases hlval with h | h <;> rcases hrval with h' | h' <;> omega
    apply Finset.mem_union_right
    rcases lt_or_gt_of_ne hne with h | h
    · have hq := increasing hl hr hR hL h hrR (by omega) (by omega)
      have member := fromQ (false,f,g) _ hq
      change (orient f (l,L), orient g (r,R)) ∈ O at member
      rwa [hlpair,hrpair] at member
    · have hq := increasing hr hl hL hR h hlL (by omega) (by omega)
      have member := fromQ (true,g,f) _ hq
      change (orient f (l,L), orient g (r,R)) ∈ O at member
      rwa [hlpair,hrpair] at member
  have hdCount : D.card ≤ 4*A.card^2 := calc
    _ ≤ ((Finset.univ : Finset (Fin 4)).product pairs).card := Finset.card_image_le
    _ = _ := by simp [pairs, pow_two]
  have hoCount : O.card ≤ 8*Q.card := calc
    _ ≤ ((Finset.univ : Finset (Bool × Bool × Bool)).product Q).card := Finset.card_image_le
    _ = _ := by simp
  calc
    A.addEnergy A = solutions.card := Finset.addEnergy_eq_card_filter A A
    _ ≤ (D ∪ O).card := Finset.card_le_card cover
    _ ≤ D.card + O.card := Finset.card_union_le _ _
    _ ≤ 4*A.card^2 + 8*Q.card := Nat.add_le_add hdCount hoCount
