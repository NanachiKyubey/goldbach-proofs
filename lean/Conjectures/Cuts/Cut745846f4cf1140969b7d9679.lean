import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

-- child 1 zh: 每组三个互异共线点按先横后纵的字典序只计一次。删除这些三元组的末点，删除点数不超过三元组数，剩余集合在任何方向均无三点共线。
-- child 1 en: Delete the greatest point of every lexicographically increasing collinear triple. The number deleted is at most the triple count, and all distinct surviving triples are noncollinear.
-- child 2 zh: 对每个至少为四的参数，在边长为其平方的网格中寻找超采样集合，严格的点数盈余支付所有方向的规范共线三元组。
-- child 2 en: For every k at least four, find a set in the grid of side k squared with a strict surplus paying for every increasing collinear triple in all directions.

theorem Conjectures.Cuts.Cut745846f4cf1140969b7d9679
    (deleteMax :
      let before (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)
      let aligned (p q r : ℕ × ℕ) : Prop :=
        ((q.1 : ℤ) - (p.1 : ℤ)) * ((r.2 : ℤ) - (p.2 : ℤ)) =
          ((q.2 : ℤ) - (p.2 : ℤ)) * ((r.1 : ℤ) - (p.1 : ℤ))
      let triples (S : Finset (ℕ × ℕ)) := ((S ×ˢ S) ×ˢ S).filter (fun z =>
        before z.1.1 z.1.2 ∧ before z.1.2 z.2 ∧ aligned z.1.1 z.1.2 z.2)
      ∀ S : Finset (ℕ × ℕ),
        let D := (triples S).image (fun z => z.2)
        D.card ≤ (triples S).card ∧
          ∀ p ∈ S \ D, ∀ q ∈ S \ D, ∀ r ∈ S \ D,
            p ≠ q → p ≠ r → q ≠ r → ¬ aligned p q r)
    (oversample :
      let before (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)
      let aligned (p q r : ℕ × ℕ) : Prop :=
        ((q.1 : ℤ) - (p.1 : ℤ)) * ((r.2 : ℤ) - (p.2 : ℤ)) =
          ((q.2 : ℤ) - (p.2 : ℤ)) * ((r.1 : ℤ) - (p.1 : ℤ))
      let triples (S : Finset (ℕ × ℕ)) := ((S ×ˢ S) ×ˢ S).filter (fun z =>
        before z.1.1 z.1.2 ∧ before z.1.2 z.2 ∧ aligned z.1.1 z.1.2 z.2)
      ∀ k : ℕ, 4 ≤ k → ∃ S : Finset (ℕ × ℕ),
        (∀ p ∈ S, p.1 < k * k ∧ p.2 < k * k) ∧
        24 * (k * k) + 15 * k + 16 * (triples S).card < 16 * S.card) :
    (∀ (x1 : ℕ),   (4 : ℕ) ≤ x1 →     have x3 : ℕ := x1 * x1;     ∃ (x4 : Finset (ℕ × ℕ)), (∀ x5 ∈ x4, x5.1 < x3 ∧ x5.2 < x3) ∧ (∀ x5 ∈ x4, ∀ x7 ∈ x4, ∀ x9 ∈ x4, x5 ≠ x7 → x5 ≠ x9 → x7 ≠ x9 → ((↑x7.1 : ℤ) - (↑x5.1 : ℤ)) * ((↑x9.2 : ℤ) - (↑x5.2 : ℤ)) ≠ ((↑x7.2 : ℤ) - (↑x5.2 : ℤ)) * ((↑x9.1 : ℤ) - (↑x5.1 : ℤ))) ∧ (24 : ℕ) * x3 + (15 : ℕ) * x1 < (16 : ℕ) * x4.card) := by
  intro k hk
  obtain ⟨S, hgrid, hbudget⟩ := oversample k hk
  let before (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)
  let aligned (p q r : ℕ × ℕ) : Prop :=
    ((q.1 : ℤ) - (p.1 : ℤ)) * ((r.2 : ℤ) - (p.2 : ℤ)) =
      ((q.2 : ℤ) - (p.2 : ℤ)) * ((r.1 : ℤ) - (p.1 : ℤ))
  let triples (S : Finset (ℕ × ℕ)) := ((S ×ˢ S) ×ˢ S).filter (fun z =>
    before z.1.1 z.1.2 ∧ before z.1.2 z.2 ∧ aligned z.1.1 z.1.2 z.2)
  let D := (triples S).image (fun z => z.2)
  obtain ⟨hcount, hsafe⟩ := deleteMax S
  have hcost : D.card ≤ (triples S).card := hcount
  have hgross : 24 * (k * k) + 15 * k + 16 * (triples S).card < 16 * S.card := hbudget
  have hcover : S.card ≤ (S \ D).card + D.card := by
    apply Finset.card_le_card_sdiff_add_card
  refine ⟨S \ D, ?_, hsafe, ?_⟩
  · intro p hp
    exact hgrid p (Finset.mem_sdiff.mp hp).1
  · change 24 * (k * k) + 15 * k < 16 * (S \ D).card
    omega
