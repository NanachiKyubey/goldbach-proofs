import Mathlib

namespace Conjectures.Cuts.Task8acfdb70718b7ef29d874d80_aux

private lemma card_strict_triples (S : Finset ℕ) :
    ((S ×ˢ S) ×ˢ S |>.filter (fun t => t.1.1 < t.1.2 ∧ t.1.2 < t.2)).card = S.card.choose 3 := by
  rw [← Finset.card_powersetCard 3 S]
  refine Finset.card_bij (fun t _ => ({t.1.1, t.1.2, t.2} : Finset ℕ)) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product] at ht
    rcases ht with ⟨⟨⟨ha, hb⟩, hc⟩, hab, hbc⟩
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · have h1 : t.1.1 ∉ ({t.1.2, t.2} : Finset ℕ) := by simp; omega
      have h2 : t.1.2 ∉ ({t.2} : Finset ℕ) := by simp; omega
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
  · intro t1 ht1 t2 ht2 heq
    simp only [Finset.mem_filter, Finset.mem_product] at ht1 ht2
    rcases ht1 with ⟨_, h1ab, h1bc⟩
    rcases ht2 with ⟨_, h2ab, h2bc⟩
    have mem1 : ∀ z, z ∈ ({t1.1.1, t1.1.2, t1.2} : Finset ℕ) ↔ z ∈ ({t2.1.1, t2.1.2, t2.2} : Finset ℕ) := by
      intro z; rw [heq]
    have ha1 : t1.1.1 ∈ ({t2.1.1, t2.1.2, t2.2} : Finset ℕ) := (mem1 _).mp (by simp)
    have ha2 : t2.1.1 ∈ ({t1.1.1, t1.1.2, t1.2} : Finset ℕ) := (mem1 _).mpr (by simp)
    have hc1 : t1.2 ∈ ({t2.1.1, t2.1.2, t2.2} : Finset ℕ) := (mem1 _).mp (by simp)
    have hc2 : t2.2 ∈ ({t1.1.1, t1.1.2, t1.2} : Finset ℕ) := (mem1 _).mpr (by simp)
    have hb1 : t1.1.2 ∈ ({t2.1.1, t2.1.2, t2.2} : Finset ℕ) := (mem1 _).mp (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2 hc1 hc2 hb1
    rcases t1 with ⟨⟨a1, b1⟩, c1⟩
    rcases t2 with ⟨⟨a2, b2⟩, c2⟩
    dsimp only at h1ab h1bc h2ab h2bc ha1 ha2 hc1 hc2 hb1
    have ha : a1 = a2 := by omega
    have hc : c1 = c2 := by omega
    have hb : b1 = b2 := by omega
    simp [ha, hb, hc]
  · intro u hu
    rw [Finset.mem_powersetCard] at hu
    rcases hu with ⟨huS, hucard⟩
    have hne : u.Nonempty := Finset.card_pos.mp (by omega)
    let a := u.min' hne
    let c := u.max' hne
    have ha_mem : a ∈ u := Finset.min'_mem u hne
    have hc_mem : c ∈ u := Finset.max'_mem u hne
    have hac : a < c := by
      have hle : a ≤ c := Finset.min'_le u c hc_mem
      by_contra hnot
      have heq : a = c := by omega
      have hsub : u ⊆ {a} := by
        intro z hz
        rw [Finset.mem_singleton]
        have h1 : a ≤ z := Finset.min'_le u z hz
        have h2 : z ≤ c := Finset.le_max' u z hz
        omega
      have hcard_le := Finset.card_le_card hsub
      simp at hcard_le
      omega
    let u1 := (u.erase a).erase c
    have hc_mem1 : c ∈ u.erase a := Finset.mem_erase.mpr ⟨by omega, hc_mem⟩
    have hu1_card : u1.card = 1 := by
      dsimp only [u1]
      rw [Finset.card_erase_of_mem hc_mem1, Finset.card_erase_of_mem ha_mem, hucard]
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hu1_card
    have hb_mem1 : b ∈ u1 := by rw [hb_eq]; simp
    have hb_ne_c : b ≠ c := (Finset.mem_erase.mp hb_mem1).1
    have hb_erase_a : b ∈ u.erase a := (Finset.mem_erase.mp hb_mem1).2
    have hb_ne_a : b ≠ a := (Finset.mem_erase.mp hb_erase_a).1
    have hb_mem : b ∈ u := (Finset.mem_erase.mp hb_erase_a).2
    have hab : a < b := by
      have := Finset.min'_le u b hb_mem
      omega
    have hbc : b < c := by
      have := Finset.le_max' u b hb_mem
      omega
    refine ⟨((a, b), c), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨huS ha_mem, huS hb_mem⟩, huS hc_mem⟩, hab, hbc⟩
    · ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl) <;> assumption
      · intro hz
        by_cases hza : z = a
        · exact Or.inl hza
        · by_cases hzc : z = c
          · exact Or.inr (Or.inr hzc)
          · have hzu1 : z ∈ u1 := Finset.mem_erase.mpr ⟨hzc, Finset.mem_erase.mpr ⟨hza, hz⟩⟩
            rw [hb_eq, Finset.mem_singleton] at hzu1
            exact Or.inr (Or.inl hzu1)

private lemma card_col_triples (x2 : Finset (ℕ × ℕ)) (c : ℕ) :
    (((x2 ×ˢ x2) ×ˢ x2).filter
      (fun t => t.1.1.1 = c ∧ t.1.2.1 = c ∧ t.2.1 = c ∧ t.1.1.2 < t.1.2.2 ∧ t.1.2.2 < t.2.2)).card =
      (x2.filter (fun p => p.1 = c)).card.choose 3 := by
  let S := (x2.filter (fun p => p.1 = c)).image Prod.snd
  have hScard : S.card = (x2.filter (fun p => p.1 = c)).card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq hpq
    simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) hpq
  rw [← hScard, ← card_strict_triples S]
  refine Finset.card_bij (fun t _ => ((t.1.1.2, t.1.2.2), t.2.2)) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product] at ht ⊢
    rcases ht with ⟨⟨⟨h1, h2⟩, h3⟩, hc1, hc2, hc3, hlt1, hlt2⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hlt1, hlt2⟩
    · exact Finset.mem_image.mpr ⟨t.1.1, Finset.mem_filter.mpr ⟨h1, hc1⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨t.1.2, Finset.mem_filter.mpr ⟨h2, hc2⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨t.2, Finset.mem_filter.mpr ⟨h3, hc3⟩, rfl⟩
  · intro t1 ht1 t2 ht2 heq
    simp only [Finset.mem_filter] at ht1 ht2
    rcases t1 with ⟨⟨⟨x11, y11⟩, ⟨x12, y12⟩⟩, ⟨x13, y13⟩⟩
    rcases t2 with ⟨⟨⟨x21, y21⟩, ⟨x22, y22⟩⟩, ⟨x23, y23⟩⟩
    simp only [Prod.mk.injEq] at heq
    rcases ht1 with ⟨_, h11, h12, h13, _, _⟩
    rcases ht2 with ⟨_, h21, h22, h23, _, _⟩
    dsimp only at h11 h12 h13 h21 h22 h23
    simp [h11, h12, h13, h21, h22, h23, heq.1.1, heq.1.2, heq.2]
  · intro u hu
    rcases u with ⟨⟨u1, u2⟩, u3⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hu
    rcases hu with ⟨⟨⟨hy1, hy2⟩, hy3⟩, hlt1, hlt2⟩
    obtain ⟨p1, hp1, hp1eq⟩ := Finset.mem_image.mp hy1
    obtain ⟨p2, hp2, hp2eq⟩ := Finset.mem_image.mp hy2
    obtain ⟨p3, hp3, hp3eq⟩ := Finset.mem_image.mp hy3
    rw [Finset.mem_filter] at hp1 hp2 hp3
    refine ⟨((p1, p2), p3), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hp1.2, hp2.2, hp3.2, by omega, by omega⟩
    · simp [hp1eq, hp2eq, hp3eq]

private lemma card_row_triples (x2 : Finset (ℕ × ℕ)) (r : ℕ) :
    (((x2 ×ˢ x2) ×ˢ x2).filter
      (fun t => t.1.1.2 = r ∧ t.1.2.2 = r ∧ t.2.2 = r ∧ t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1)).card =
      (x2.filter (fun p => p.2 = r)).card.choose 3 := by
  let S := (x2.filter (fun p => p.2 = r)).image Prod.fst
  have hScard : S.card = (x2.filter (fun p => p.2 = r)).card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq hpq
    simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
    exact Prod.ext hpq (hp.2.trans hq.2.symm)
  rw [← hScard, ← card_strict_triples S]
  refine Finset.card_bij (fun t _ => ((t.1.1.1, t.1.2.1), t.2.1)) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product] at ht ⊢
    rcases ht with ⟨⟨⟨h1, h2⟩, h3⟩, hr1, hr2, hr3, hlt1, hlt2⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hlt1, hlt2⟩
    · exact Finset.mem_image.mpr ⟨t.1.1, Finset.mem_filter.mpr ⟨h1, hr1⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨t.1.2, Finset.mem_filter.mpr ⟨h2, hr2⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨t.2, Finset.mem_filter.mpr ⟨h3, hr3⟩, rfl⟩
  · intro t1 ht1 t2 ht2 heq
    simp only [Finset.mem_filter] at ht1 ht2
    rcases t1 with ⟨⟨⟨x11, y11⟩, ⟨x12, y12⟩⟩, ⟨x13, y13⟩⟩
    rcases t2 with ⟨⟨⟨x21, y21⟩, ⟨x22, y22⟩⟩, ⟨x23, y23⟩⟩
    simp only [Prod.mk.injEq] at heq
    rcases ht1 with ⟨_, h11, h12, h13, _, _⟩
    rcases ht2 with ⟨_, h21, h22, h23, _, _⟩
    dsimp only at h11 h12 h13 h21 h22 h23
    simp [h11, h12, h13, h21, h22, h23, heq.1.1, heq.1.2, heq.2]
  · intro u hu
    rcases u with ⟨⟨u1, u2⟩, u3⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hu
    rcases hu with ⟨⟨⟨hx1, hx2⟩, hx3⟩, hlt1, hlt2⟩
    obtain ⟨p1, hp1, hp1eq⟩ := Finset.mem_image.mp hx1
    obtain ⟨p2, hp2, hp2eq⟩ := Finset.mem_image.mp hx2
    obtain ⟨p3, hp3, hp3eq⟩ := Finset.mem_image.mp hx3
    rw [Finset.mem_filter] at hp1 hp2 hp3
    refine ⟨((p1, p2), p3), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hp1.2, hp2.2, hp3.2, by omega, by omega⟩
    · simp [hp1eq, hp2eq, hp3eq]

end Conjectures.Cuts.Task8acfdb70718b7ef29d874d80_aux

theorem Conjectures.Cuts.Task8acfdb70718b7ef29d874d80 : (∀ (x1 : ℕ) (x2 : Finset (ℕ × ℕ)), (∀ x3 ∈ x2, x3.1 < x1 ∧ x3.2 < x1) → {x4 ∈ (x2 ×ˢ x2) ×ˢ x2 | (x4.1.1.1 < x4.1.2.1 ∨ x4.1.1.1 = x4.1.2.1 ∧ x4.1.1.2 < x4.1.2.2) ∧ (x4.1.2.1 < x4.2.1 ∨ x4.1.2.1 = x4.2.1 ∧ x4.1.2.2 < x4.2.2) ∧ ((↑x4.1.2.1 : ℤ) - (↑x4.1.1.1 : ℤ)) * ((↑x4.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) = ((↑x4.1.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) * ((↑x4.2.1 : ℤ) - (↑x4.1.1.1 : ℤ))}.card = ∑ x4 ∈ Finset.range x1, {x5 ∈ x2 | x5.1 = x4}.card.choose (3 : ℕ) + ∑ x4 ∈ Finset.range x1, {x5 ∈ x2 | x5.2 = x4}.card.choose (3 : ℕ) + {x4 ∈ (x2 ×ˢ x2) ×ˢ x2 | x4.1.1.1 < x4.1.2.1 ∧ x4.1.2.1 < x4.2.1 ∧ x4.1.1.2 ≠ x4.1.2.2 ∧ ((↑x4.1.2.1 : ℤ) - (↑x4.1.1.1 : ℤ)) * ((↑x4.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) = ((↑x4.1.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) * ((↑x4.2.1 : ℤ) - (↑x4.1.1.1 : ℤ))}.card) := by
  intro x1 x2 hbound
  let P := (x2 ×ˢ x2) ×ˢ x2
  let All := P.filter (fun x4 =>
    (x4.1.1.1 < x4.1.2.1 ∨ x4.1.1.1 = x4.1.2.1 ∧ x4.1.1.2 < x4.1.2.2) ∧
    (x4.1.2.1 < x4.2.1 ∨ x4.1.2.1 = x4.2.1 ∧ x4.1.2.2 < x4.2.2) ∧
    ((↑x4.1.2.1 : ℤ) - (↑x4.1.1.1 : ℤ)) * ((↑x4.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) =
      ((↑x4.1.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) * ((↑x4.2.1 : ℤ) - (↑x4.1.1.1 : ℤ)))
  let Vert := P.filter (fun x4 =>
    x4.1.1.1 = x4.1.2.1 ∧ x4.1.2.1 = x4.2.1 ∧ x4.1.1.2 < x4.1.2.2 ∧ x4.1.2.2 < x4.2.2)
  let Horiz := P.filter (fun x4 =>
    x4.1.1.1 < x4.1.2.1 ∧ x4.1.2.1 < x4.2.1 ∧ x4.1.1.2 = x4.1.2.2 ∧ x4.1.2.2 = x4.2.2)
  let Obl := P.filter (fun x4 =>
    x4.1.1.1 < x4.1.2.1 ∧ x4.1.2.1 < x4.2.1 ∧ x4.1.1.2 ≠ x4.1.2.2 ∧
    ((↑x4.1.2.1 : ℤ) - (↑x4.1.1.1 : ℤ)) * ((↑x4.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) =
      ((↑x4.1.2.2 : ℤ) - (↑x4.1.1.2 : ℤ)) * ((↑x4.2.1 : ℤ) - (↑x4.1.1.1 : ℤ)))
  change All.card =
    ∑ x4 ∈ Finset.range x1, {x5 ∈ x2 | x5.1 = x4}.card.choose 3 +
    ∑ x4 ∈ Finset.range x1, {x5 ∈ x2 | x5.2 = x4}.card.choose 3 + Obl.card
  have hpart : All = (Vert ∪ Horiz) ∪ Obl := by
    ext t
    simp only [All, Vert, Horiz, Obl, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨htP, h12, h23, hcol⟩
      rcases h12 with hx12 | ⟨hx12eq, hy12⟩
      · rcases h23 with hx23 | ⟨hx23eq, hy23⟩
        · by_cases hy : t.1.1.2 = t.1.2.2
          · have hy23eq : t.1.2.2 = t.2.2 := by
              have hd : ((↑t.1.2.1 : ℤ) - (↑t.1.1.1 : ℤ)) ≠ 0 := by omega
              have h0 : ((↑t.1.2.1 : ℤ) - (↑t.1.1.1 : ℤ)) * ((↑t.2.2 : ℤ) - (↑t.1.1.2 : ℤ)) = 0 := by
                rw [hcol, hy]; ring
              have hsub : (↑t.2.2 : ℤ) - (↑t.1.1.2 : ℤ) = 0 := (mul_eq_zero.mp h0).resolve_left hd
              omega
            exact Or.inl (Or.inr ⟨htP, hx12, hx23, hy, hy23eq⟩)
          · exact Or.inr ⟨htP, hx12, hx23, hy, hcol⟩
        · exfalso
          have hd : ((↑t.1.2.1 : ℤ) - (↑t.1.1.1 : ℤ)) ≠ 0 := by omega
          have h0 : ((↑t.1.2.1 : ℤ) - (↑t.1.1.1 : ℤ)) * ((↑t.2.2 : ℤ) - (↑t.1.2.2 : ℤ)) = 0 := by
            have h1 : (↑t.2.1 : ℤ) = (↑t.1.2.1 : ℤ) := by exact_mod_cast hx23eq.symm
            rw [h1] at hcol
            linarith
          have hsub : (↑t.2.2 : ℤ) - (↑t.1.2.2 : ℤ) = 0 := (mul_eq_zero.mp h0).resolve_left hd
          omega
      · have hx23eq : t.1.2.1 = t.2.1 := by
          have hd : ((↑t.1.2.2 : ℤ) - (↑t.1.1.2 : ℤ)) ≠ 0 := by omega
          have h0 : ((↑t.1.2.2 : ℤ) - (↑t.1.1.2 : ℤ)) * ((↑t.2.1 : ℤ) - (↑t.1.1.1 : ℤ)) = 0 := by
            rw [← hcol, hx12eq]; ring
          have hsub : (↑t.2.1 : ℤ) - (↑t.1.1.1 : ℤ) = 0 := (mul_eq_zero.mp h0).resolve_left hd
          omega
        have hy23 : t.1.2.2 < t.2.2 := by
          rcases h23 with hlt | ⟨_, hlt⟩
          · omega
          · exact hlt
        exact Or.inl (Or.inl ⟨htP, hx12eq, hx23eq, hy12, hy23⟩)
    · rintro ((⟨htP, hx12, hx23, hy12, hy23⟩ | ⟨htP, hx12, hx23, hy12, hy23⟩) | ⟨htP, hx12, hx23, _, hcol⟩)
      · refine ⟨htP, Or.inr ⟨hx12, hy12⟩, Or.inr ⟨hx23, hy23⟩, ?_⟩
        rw [hx12, hx23]; ring
      · refine ⟨htP, Or.inl hx12, Or.inl hx23, ?_⟩
        rw [hy12, hy23]; ring
      · exact ⟨htP, Or.inl hx12, Or.inl hx23, hcol⟩
  have hdisj1 : Disjoint Vert Horiz := by
    rw [Finset.disjoint_left]
    intro t htV htH
    simp only [Vert, Horiz, Finset.mem_filter] at htV htH
    omega
  have hdisj2 : Disjoint (Vert ∪ Horiz) Obl := by
    rw [Finset.disjoint_left]
    intro t htVH htO
    simp only [Vert, Horiz, Obl, Finset.mem_union, Finset.mem_filter] at htVH htO
    rcases htVH with htV | htH <;> omega
  have hVert : Vert.card = ∑ c ∈ Finset.range x1, {x5 ∈ x2 | x5.1 = c}.card.choose 3 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t => t.1.1.1) (t := Finset.range x1)]
    · apply Finset.sum_congr rfl
      intro c _
      rw [← Conjectures.Cuts.Task8acfdb70718b7ef29d874d80_aux.card_col_triples x2 c]
      congr 1
      ext t
      simp only [Vert, P, Finset.mem_filter]
      constructor
      · rintro ⟨⟨htP, h12, h23, hy12, hy23⟩, hc⟩
        exact ⟨htP, hc, h12.symm.trans hc, h23.symm.trans (h12.symm.trans hc), hy12, hy23⟩
      · rintro ⟨htP, hc1, hc2, hc3, hy12, hy23⟩
        exact ⟨⟨htP, hc1.trans hc2.symm, hc2.trans hc3.symm, hy12, hy23⟩, hc1⟩
    · intro t ht
      simp only [Finset.mem_coe, Vert, P, Finset.mem_filter, Finset.mem_product] at ht
      exact Finset.mem_range.mpr (hbound t.1.1 ht.1.1.1).1
  have hHoriz : Horiz.card = ∑ r ∈ Finset.range x1, {x5 ∈ x2 | x5.2 = r}.card.choose 3 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t => t.1.1.2) (t := Finset.range x1)]
    · apply Finset.sum_congr rfl
      intro r _
      rw [← Conjectures.Cuts.Task8acfdb70718b7ef29d874d80_aux.card_row_triples x2 r]
      congr 1
      ext t
      simp only [Horiz, P, Finset.mem_filter]
      constructor
      · rintro ⟨⟨htP, hx12, hx23, h12, h23⟩, hr⟩
        exact ⟨htP, hr, h12.symm.trans hr, h23.symm.trans (h12.symm.trans hr), hx12, hx23⟩
      · rintro ⟨htP, hr1, hr2, hr3, hx12, hx23⟩
        exact ⟨⟨htP, hx12, hx23, hr1.trans hr2.symm, hr2.trans hr3.symm⟩, hr1⟩
    · intro t ht
      simp only [Finset.mem_coe, Horiz, P, Finset.mem_filter, Finset.mem_product] at ht
      exact Finset.mem_range.mpr (hbound t.1.1 ht.1.1.1).2
  rw [hpart, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    hVert, hHoriz]
