import Mathlib
import Conjectures.Cuts.Task847cdd5730c0408d2fb6a5df

open Finset Task847cddAux

namespace GoldbachPairMatch

-- Cauchy-Schwarz bounds a mixed count by the common self-correlation.
private theorem mixed_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f g : α → β) (same : ∀ u v, g u = g v ↔ f u = f v) :
    ((S ×ˢ S).filter (fun p => f p.1 = g p.2)).card ≤
    ((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card := by
  classical
  let V := S.image f ∪ S.image g
  let count (h : α → β) (v : β) := (S.filter (fun a => h a = v)).card
  have hf (a) (ha : a ∈ S) : f a ∈ V := mem_union_left _ (mem_image_of_mem _ ha)
  have hg (a) (ha : a ∈ S) : g a ∈ V := mem_union_right _ (mem_image_of_mem _ ha)
  have mixed : ((S ×ˢ S).filter (fun p => f p.1 = g p.2)).card =
      ∑ v ∈ V, count f v * count g v := by
    rw [card_eq_sum_card_fiberwise (f := fun p : α × α => f p.1) (t := V)]
    · apply sum_congr rfl
      intro v _
      dsimp [count]
      rw [← card_product]
      congr 1
      ext p
      simp only [mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨h1,h2⟩,eq⟩,ev⟩
        exact ⟨⟨h1,ev⟩, h2, eq ▸ ev⟩
      · rintro ⟨⟨h1,ev⟩,h2,ew⟩
        exact ⟨⟨⟨h1,h2⟩,ev.trans ew.symm⟩,ev⟩
    · intro p hp
      exact hf p.1 (mem_product.mp (mem_filter.mp hp).1).1
  have selfF := pair_card S f V hf
  have selfG := pair_card S g V hg
  simp only [same] at selfG
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq V (count f) (count g)
  change (∑ v ∈ V, count f v * count g v)^2 ≤
    (∑ v ∈ V, count f v ^ 2) * ∑ v ∈ V, count g v ^ 2 at hcs
  dsimp only [count] at hcs mixed
  rw [← mixed, ← selfF, ← selfG] at hcs
  nlinarith

private def opposite (P : Polynomial ℤ) (B : Finset ℤ) :=
  ((quads B) ×ˢ quads B).filter (fun z =>
    wt P z.1 = wt P z.2 ∧ gp z.1 = -gp z.2)

private theorem opposite_le (P : Polynomial ℤ) (B : Finset ℤ) :
    (opposite P B).card ≤ (energy P B).card := by
  have h := mixed_le (quads B) (fun q => (wt P q, gp q)) (fun q => (wt P q, -gp q))
    (by intro u v; simp)
  simpa [opposite, energy] using h

private abbrev pairSum (P : Polynomial ℤ) (q : ℤ × ℤ) := P.eval q.1 + P.eval q.2

private def pairsAt (P : Polynomial ℤ) (B : Finset ℤ) (d : ℤ) :=
  ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun z => pairSum P z.1 = pairSum P z.2 + d)

private theorem pairsAt_le (P : Polynomial ℤ) (B : Finset ℤ) (d : ℤ) :
    (pairsAt P B d).card ≤ (four P B).card := by
  have h := mixed_le (B ×ˢ B) (pairSum P) (fun q => pairSum P q + d) (by simp)
  apply h.trans
  apply card_le_card_of_injOn (fun p : (ℤ × ℤ) × (ℤ × ℤ) => (p.1.1,p.1.2,p.2.1,p.2.2))
  · rintro ⟨⟨a,b⟩,⟨c,e⟩⟩ hp
    simpa [four, quads, and_assoc, and_left_comm, and_comm, pairSum] using hp
  · rintro ⟨⟨a,b⟩,⟨c,e⟩⟩ _ ⟨⟨a',b'⟩,⟨c',e'⟩⟩ _ hEq
    simpa [and_assoc] using hEq

-- Positive factors of a fixed product are determined by a signed divisor.
private def productPairs (B : Finset ℤ) :=
  (quads B).filter (fun q => q.1*q.2.1 = q.2.2.1*q.2.2.2)

private theorem productPairs_le (B : Finset ℤ) (T : ℕ)
    (pos : ∀ a ∈ B, 0 < a) (divs : ∀ a ∈ B, ∀ b ∈ B, (sdiv (a*b)).card ≤ T) :
    (productPairs B).card ≤ T * B.card ^ 2 := by
  classical
  calc
    _ ≤ T * (B ×ˢ B).card := by
      apply card_le_mul_card_image_of_maps_to (f := fun q : Q4 => (q.1,q.2.1))
      · intro q hq
        have h := (mem_quads B).mp (mem_filter.mp hq).1
        exact mem_product.mpr ⟨h.1,h.2.1⟩
      · rintro ⟨a,b⟩ hab
        obtain ⟨ha,hb⟩ := mem_product.mp hab
        apply le_trans _ (divs a ha b hb)
        apply card_le_card_of_injOn (fun q : Q4 => q.2.2.1)
        · rintro ⟨u,v,c,d⟩ h
          obtain ⟨h0,hab'⟩ := mem_filter.mp h
          obtain ⟨_,hmul⟩ := mem_filter.mp h0
          change (u,v) = (a,b) at hab'
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj hab'
          apply mem_sdiv (mul_ne_zero (pos _ ha).ne' (pos _ hb).ne')
          exact ⟨d,hmul⟩
        · rintro ⟨u,v,c,d⟩ h ⟨u',v',c',d'⟩ h' he
          obtain ⟨h0,h1⟩ := mem_filter.mp h
          obtain ⟨h0',h1'⟩ := mem_filter.mp h'
          change (u,v) = (a,b) at h1
          change (u',v') = (a,b) at h1'
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj h1
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj h1'
          change c = c' at he
          subst c'
          obtain ⟨hm,hv⟩ := mem_filter.mp h0
          obtain ⟨_,hv'⟩ := mem_filter.mp h0'
          have hc := ((mem_quads B).mp hm).2.2.1
          have hd : d = d' := mul_left_cancel₀ (pos _ hc).ne' (hv.symm.trans hv')
          subst d'
          rfl
    _ = _ := by rw [card_product, sq]

private def productConfigs (P : Polynomial ℤ) (B : Finset ℤ) :=
  ((productPairs B) ×ˢ ((B ×ˢ B) ×ˢ (B ×ˢ B))).filter fun z =>
    pairSum P z.2.1 = pairSum P z.2.2 +
      (P.eval z.1.2.2.1 + P.eval z.1.2.2.2 - P.eval z.1.1 - P.eval z.1.2.1)

private theorem productConfigs_le (P : Polynomial ℤ) (B : Finset ℤ) :
    (productConfigs P B).card ≤ (four P B).card * (productPairs B).card := by
  apply card_le_mul_card_image_of_maps_to (f := Prod.fst)
  · intro z hz
    exact (mem_product.mp (mem_filter.mp hz).1).1
  · intro q _
    apply le_trans _ (pairsAt_le P B (P.eval q.2.2.1 + P.eval q.2.2.2 - P.eval q.1 - P.eval q.2.1))
    apply card_le_card_of_injOn Prod.snd
    · rintro ⟨a,z⟩ hz
      obtain ⟨h,rfl⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
    · rintro ⟨a,z⟩ h ⟨b,v⟩ h' he
      obtain ⟨_,rfl⟩ := mem_filter.mp h
      exact Prod.ext (mem_filter.mp h').2.symm he

private abbrev Row := Fin 4 → ℕ
private abbrev Config := Row × Row
private abbrev Orderings := Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4)
private def rows (A : Finset ℕ) : Finset Row := Fintype.piFinset fun _ => A
private def value (P : Polynomial ℤ) (x : Row) : ℤ := ∑ i, P.eval (x i : ℤ)
private def diff (x : Row) : ℤ := (x 0 : ℤ) - x 1
private def prod (x : Row) : ℕ := x 0 * x 1

private def ordered (P : Polynomial ℤ) (A : Finset ℕ) (r : Config → Prop)
    [DecidablePred r] :=
  (rows A ×ˢ rows A).filter (fun z => value P z.1 = value P z.2 ∧ r z)

private def gapPack (z : Config) : Q4 × Q4 :=
  ((z.1 0, z.2 0, z.1 2, z.1 3), (z.2 1, z.1 1, z.2 2, z.2 3))

private def prodPack (z : Config) : Q4 × ((ℤ × ℤ) × (ℤ × ℤ)) :=
  ((z.1 0,z.1 1,z.2 0,z.2 1), ((z.1 2,z.1 3),(z.2 2,z.2 3)))

private theorem gapPack_inj : Function.Injective gapPack := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [gapPack, Prod.mk.injEq, Nat.cast_inj] at h
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp_all

private theorem prodPack_inj : Function.Injective prodPack := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [prodPack, Prod.mk.injEq, Nat.cast_inj] at h
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp_all

private abbrev liftSet (A : Finset ℕ) : Finset ℤ := A.image (fun n : ℕ => (n : ℤ))

-- Exchange two entries between rows. The oriented gaps then have opposite signs.
private theorem ordered_gap (P : Polynomial ℤ) (A : Finset ℕ) :
    (ordered P A (fun z => diff z.1 = diff z.2)).card ≤ (opposite P (liftSet A)).card := by
  apply card_le_card_of_injOn gapPack _ gapPack_inj.injOn
  rintro ⟨a,b⟩ h
  obtain ⟨hm,hev,hd⟩ := mem_filter.mp h
  obtain ⟨ha,hb⟩ := mem_product.mp hm
  have ma (i) : (a i : ℤ) ∈ liftSet A := mem_image_of_mem _ ((Fintype.mem_piFinset.mp ha) i)
  have mb (i) : (b i : ℤ) ∈ liftSet A := mem_image_of_mem _ ((Fintype.mem_piFinset.mp hb) i)
  refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_quads _).mpr
    ⟨ma 0, mb 0, ma 2, ma 3⟩, (mem_quads _).mpr
    ⟨mb 1, ma 1, mb 2, mb 3⟩⟩, ?_, ?_⟩
  · change value P a = value P b at hev
    simp only [value, Fin.sum_univ_four] at hev
    simp only [gapPack, wt]
    linarith
  · change (a 0 : ℤ) - a 1 = (b 0 : ℤ) - b 1 at hd
    simp only [gapPack, gp]
    linarith

private theorem ordered_product (P : Polynomial ℤ) (A : Finset ℕ) :
    (ordered P A (fun z => prod z.1 = prod z.2)).card ≤ (productConfigs P (liftSet A)).card := by
  apply card_le_card_of_injOn prodPack _ prodPack_inj.injOn
  rintro ⟨a,b⟩ h
  obtain ⟨hm,hev,hd⟩ := mem_filter.mp h
  obtain ⟨ha,hb⟩ := mem_product.mp hm
  have ma (i) : (a i : ℤ) ∈ liftSet A := mem_image_of_mem _ ((Fintype.mem_piFinset.mp ha) i)
  have mb (i) : (b i : ℤ) ∈ liftSet A := mem_image_of_mem _ ((Fintype.mem_piFinset.mp hb) i)
  apply mem_coe.mpr
  simp only [productConfigs, productPairs, prodPack, mem_filter, mem_product, mem_quads, pairSum]
  refine ⟨⟨⟨⟨ma 0, ma 1, mb 0, mb 1⟩, ?_⟩, ⟨ma 2, ma 3⟩, mb 2, mb 3⟩, ?_⟩
  · change a 0 * a 1 = b 0 * b 1 at hd
    exact_mod_cast hd
  · change value P a = value P b at hev
    simp only [value, Fin.sum_univ_four] at hev
    linarith

private lemma arrange (i j : Fin 4) (hij : i ≠ j) :
    ∃ s : Equiv.Perm (Fin 4), s 0 = i ∧ s 1 = j := by
  let e := Equiv.swap 0 i
  have he : e 0 = i := Equiv.swap_apply_left _ _
  have hj : e.symm j ≠ 0 := by
    intro h
    have := congrArg e h
    simp only [Equiv.apply_symm_apply, he] at this
    exact hij this.symm
  refine ⟨(Equiv.swap 1 (e.symm j)).trans e, ?_, ?_⟩
  · simp [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) hj.symm, he]
  · simp

private def reorder (r : Orderings) (z : Config) : Config :=
  (z.1 ∘ r.1.symm, z.2 ∘ r.2.symm)

private def solutions (P : Polynomial ℤ) (A : Finset ℕ) :=
  (rows A ×ˢ rows A).filter (fun z =>
    value P z.1 = value P z.2 ∧ (∀ i j, z.1 i ≠ z.2 j) ∧
    ∃ ij kl : Fin 4 × Fin 4, ij.1 ≠ ij.2 ∧ kl.1 ≠ kl.2 ∧
      (((z.1 ij.1 : ℤ) - z.1 ij.2)^2 = ((z.2 kl.1 : ℤ) - z.2 kl.2)^2 ∨
        z.1 ij.1 * z.1 ij.2 = z.2 kl.1 * z.2 kl.2))

-- Bring each chosen pair to positions zero and one, reversing its order if needed.
private lemma cover (P : Polynomial ℤ) (A : Finset ℕ) :
    (solutions P A).card ≤ Fintype.card Orderings *
      ((ordered P A (fun z => diff z.1 = diff z.2)).card +
       (ordered P A (fun z => prod z.1 = prod z.2)).card) := by
  classical
  let S := ordered P A (fun z => diff z.1 = diff z.2) ∪ ordered P A (fun z => prod z.1 = prod z.2)
  have sub : solutions P A ⊆ (univ : Finset Orderings).biUnion (fun r => S.image (reorder r)) := by
    rintro ⟨a,b⟩ h
    obtain ⟨hm,hev,_,⟨i,j⟩,⟨k,l⟩,hij,hkl,hrel⟩ := mem_filter.mp h
    change value P a = value P b at hev
    obtain ⟨s,hs0,hs1⟩ := arrange i j hij
    have aux (u v : Fin 4) (huv : u ≠ v)
        (rel : (a i : ℤ) - a j = (b u : ℤ) - b v ∨ a i*a j = b u*b v) :
        (a,b) ∈ (univ : Finset Orderings).biUnion (fun r => S.image (reorder r)) := by
      obtain ⟨t,ht0,ht1⟩ := arrange u v huv
      refine mem_biUnion.mpr ⟨(s,t),mem_univ _,mem_image.mpr ⟨(a ∘ s,b ∘ t),?_,?_⟩⟩
      · have hmem : (a ∘ s,b ∘ t) ∈ rows A ×ˢ rows A :=
          mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mp (mem_product.mp hm).1 (s i)),
           Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mp (mem_product.mp hm).2 (t i))⟩
        have e : value P (a ∘ s) = value P (b ∘ t) := by
          unfold value at hev ⊢
          exact (Equiv.sum_comp s (fun i => P.eval (a i : ℤ))).trans
            (hev.trans (Equiv.sum_comp t (fun i => P.eval (b i : ℤ))).symm)
        rcases rel with h | h
        · exact mem_union_left _ (mem_filter.mpr ⟨hmem,e,by simpa [diff,hs0,hs1,ht0,ht1] using h⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hmem,e,by simpa [prod,hs0,hs1,ht0,ht1] using h⟩)
      · apply Prod.ext <;> funext i <;> simp [reorder]
    rcases hrel with hsq | hprod
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
      · exact aux k l hkl (Or.inl he)
      · apply aux l k hkl.symm
        left
        change (a i : ℤ) - a j = -((b k : ℤ) - b l) at he
        omega
    · exact aux k l hkl (Or.inr hprod)
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _r ∈ (univ : Finset Orderings), S.card :=
      sum_le_sum (fun _ _ => card_image_le)
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact Nat.mul_le_mul_left _ (card_union_le _ _)

private def factor (d : ℕ) := (2+d)*(d^2+d) + d + (d^2+d)

-- Both counting arguments cost at most two divisor bounds.
private theorem bounded (P : Polynomial ℤ) (hP : 4 ≤ P.natDegree) (A : Finset ℕ)
    (T : ℕ) (ht : 1 ≤ T) (hp : ∀ a ∈ liftSet A, 0 < a)
    (hpdiv : ∀ a ∈ liftSet A, ∀ b ∈ liftSet A, (sdiv (a*b)).card ≤ T)
    (hd : ∀ a ∈ liftSet A, ∀ b ∈ liftSet A, ∀ c ∈ liftSet A, ∀ d ∈ liftSet A,
      P.eval c + P.eval d - P.eval a - P.eval b ≠ 0 →
      (sdiv (P.eval c + P.eval d - P.eval a - P.eval b)).card ≤ T) :
    (solutions P A).card ≤ (Fintype.card Orderings * factor P.natDegree) * T^2 * A.card^4 := by
  let B := liftSet A
  let D := P.natDegree
  have hc : B.card = A.card := card_image_of_injective _ Nat.cast_injective
  have hf0 := four_le P B T hP (by
    intro b hb d hd' hne
    have eqn : P.eval d + P.eval b - P.eval b - P.eval b = P.eval d - P.eval b := by ring
    simpa only [eqn] using hd b hb b hb d hd' b hb (eqn ▸ hne))
  have hf : (four P B).card ≤ (D^2+D)*T*B.card^2 := hf0.trans (by
    apply Nat.mul_le_mul_right
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht) _)
  have ht2 : T ≤ T^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ ht
  have hg := (ordered_gap P A).trans ((opposite_le P B).trans (energy_le P B T hP hd))
  have hpr := (ordered_product P A).trans ((productConfigs_le P B).trans
    (Nat.mul_le_mul hf (productPairs_le B T hp hpdiv)))
  have both :
      (ordered P A (fun z => diff z.1 = diff z.2)).card +
      (ordered P A (fun z => prod z.1 = prod z.2)).card ≤ factor D*T^2*B.card^4 := by
    calc
      _ ≤ ((2+D)*((four P B).card*B.card^2) + D*T^2*B.card^4) +
          ((D^2+D)*T*B.card^2)*(T*B.card^2) := Nat.add_le_add hg hpr
      _ ≤ ((2+D)*(((D^2+D)*T*B.card^2)*B.card^2) + D*T^2*B.card^4) +
          ((D^2+D)*T*B.card^2)*(T*B.card^2) := by gcongr
      _ = ((2+D)*(D^2+D))*T*B.card^4 + (D+(D^2+D))*T^2*B.card^4 := by ring
      _ ≤ ((2+D)*(D^2+D))*T^2*B.card^4 + (D+(D^2+D))*T^2*B.card^4 := by gcongr
      _ = _ := by unfold factor; ring
  simpa only [hc, Nat.mul_assoc] using
    (cover P A).trans (Nat.mul_le_mul_left (Fintype.card Orderings) both)

theorem bound (P : Polynomial ℤ) (hp : 4 ≤ P.natDegree) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Icc 1 M,
      ((solutions P A).card : ℝ) ≤ C*(M : ℝ)^ε*(A.card : ℝ)^4 := by
  let K := 4*(lsum P).natAbs+1
  obtain ⟨C,hC,hU⟩ := uniform K P.natDegree (ε/2) (by positivity)
  let L := Fintype.card Orderings * factor P.natDegree
  refine ⟨((L : ℝ)+1)*C^2, by positivity, ?_⟩
  intro M hM A hA
  have hm : 1 ≤ M := by omega
  have hmR : (1 : ℝ) ≤ M := by exact_mod_cast hm
  let R := C * (M : ℝ)^(ε/2)
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hmR (by positivity))
  have ht : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hR)
  have hB (a) (ha : a ∈ liftSet A) : 1 ≤ a ∧ a ≤ (M : ℤ) := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
    obtain ⟨h1,h2⟩ := mem_Icc.mp (hA hn)
    exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  have hnat (v : ℤ) (hv : v.natAbs ≤ K*M^P.natDegree) : (sdiv v).card ≤ ⌊R⌋₊ :=
    Nat.le_floor (hU M hm v hv)
  have hl : 0 ≤ lsum P := sum_nonneg (fun _ _ => abs_nonneg _)
  have key := bounded P hp A ⌊R⌋₊ ht (fun a ha => (hB a ha).1) (by
    intro a ha b hb
    apply hnat
    have hprod : (a*b).natAbs ≤ M^2 := by
      have az := hB a ha
      have bz := hB b hb
      zify
      rw [abs_of_nonneg (mul_nonneg (by omega) (by omega))]
      rw [sq]
      exact mul_le_mul az.2 bz.2 (by omega) (by positivity)
    apply hprod.trans
    calc
      M^2 ≤ M^P.natDegree := Nat.pow_le_pow_right hm (by omega)
      _ ≤ K*M^P.natDegree := Nat.le_mul_of_pos_left _ (by dsimp [K]; omega)) (by
    intro a ha b hb c hc d hd _
    apply hnat
    have e1 := abs_eval_le P M hm a (hB a ha)
    have e2 := abs_eval_le P M hm b (hB b hb)
    have e3 := abs_eval_le P M hm c (hB c hc)
    have e4 := abs_eval_le P M hm d (hB d hd)
    have e : |P.eval c + P.eval d - P.eval a - P.eval b| ≤ 4*(lsum P * (M : ℤ)^P.natDegree) := by
      rw [abs_le] at *
      constructor <;> linarith [e1.1,e1.2,e2.1,e2.2,e3.1,e3.2,e4.1,e4.2]
    dsimp only [K]
    zify
    rw [abs_of_nonneg hl]
    nlinarith [show (0 : ℤ) ≤ (M : ℤ)^P.natDegree by positivity])
  change (solutions P A).card ≤ L*⌊R⌋₊^2*A.card^4 at key
  have hfl : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hsq : R^2 = C^2*(M : ℝ)^ε := by
    rw [show R = C*(M : ℝ)^(ε/2) from rfl, mul_pow, ← Real.rpow_mul_natCast (by positivity)]
    congr 2
    push_cast
    ring
  calc
    _ ≤ (L : ℝ)*(⌊R⌋₊ : ℝ)^2*(A.card : ℝ)^4 := by exact_mod_cast key
    _ ≤ ((L : ℝ)+1)*R^2*(A.card : ℝ)^4 := by
      gcongr
      linarith
    _ = _ := by rw [hsq]; ring

end GoldbachPairMatch

theorem Conjectures.Cuts.Taskae0d40c1e429ccfed978ce32 : (∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   (↑{x11 ∈ x10.product x10 | ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12) : ℤ) x1 = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12) : ℤ) x1 ∧ (∀ (x12 x13 : Fin (4 : ℕ)), x11.1 x12 ≠ x11.2 x13) ∧ ∃ (x12 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 ≠ x12.2 ∧ x13.1 ≠ x13.2 ∧ (((↑(x11.1 x12.1) : ℤ) - (↑(x11.1 x12.2) : ℤ)) ^ (2 : ℕ) = ((↑(x11.2 x13.1) : ℤ) - (↑(x11.2 x13.2) : ℤ)) ^ (2 : ℕ) ∨ x11.1 x12.1 * x11.1 x12.2 = x11.2 x13.1 * x11.2 x13.2)}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ)) := by
  intro P hp ε he
  exact GoldbachPairMatch.bound P hp ε he
