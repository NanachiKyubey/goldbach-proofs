import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card

-- child 1 zh: 偶边长网格的左右半格不交。中心反射保持共线性，将两右一左化为两左一右。若左侧割线避开反射像，则并集无三点共线且点数加倍。
-- child 1 en: Central reflection interchanges the disjoint halves and preserves collinearity. Avoiding reflected points on every left secant makes the doubled set an arc of twice the size.
-- child 2 zh: 对每个至少为四的偶数参数，在边长为其平方的网格左半部，构造有严格点数余量且割线不经过反射点的无三点共线集。
-- child 2 en: For each even k at least four, find a left-half arc in the grid of side k squared with strict size surplus and with every left secant avoiding its reflected image.

theorem Conjectures.Cuts.Cutf0438d1961aedcc0af14bbfc
    (reflectArc :
      let turn (N : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (N - 1 - p.1, N - 1 - p.2)
      let off (p q r : ℕ × ℕ) : Prop :=
        ((q.1 : ℤ) - (p.1 : ℤ)) * ((r.2 : ℤ) - (p.2 : ℤ)) ≠
          ((q.2 : ℤ) - (p.2 : ℤ)) * ((r.1 : ℤ) - (p.1 : ℤ))
      let arc (V : Finset (ℕ × ℕ)) : Prop := ∀ p ∈ V, ∀ q ∈ V, ∀ r ∈ V,
        p ≠ q → p ≠ r → q ≠ r → off p q r
      ∀ (N : ℕ) (B : Finset (ℕ × ℕ)), 0 < N → Even N →
        (∀ p ∈ B, p.1 < N / 2 ∧ p.2 < N) → arc B →
        (∀ p ∈ B, ∀ q ∈ B, p ≠ q → ∀ r ∈ B, off p q (turn N r)) →
        let U := B ∪ B.image (turn N)
        (∀ p ∈ U, p.1 < N ∧ p.2 < N) ∧ arc U ∧ U.card = 2 * B.card)
    (halfGrid :
      let turn (N : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (N - 1 - p.1, N - 1 - p.2)
      let off (p q r : ℕ × ℕ) : Prop :=
        ((q.1 : ℤ) - (p.1 : ℤ)) * ((r.2 : ℤ) - (p.2 : ℤ)) ≠
          ((q.2 : ℤ) - (p.2 : ℤ)) * ((r.1 : ℤ) - (p.1 : ℤ))
      let arc (V : Finset (ℕ × ℕ)) : Prop := ∀ p ∈ V, ∀ q ∈ V, ∀ r ∈ V,
        p ≠ q → p ≠ r → q ≠ r → off p q r
      ∀ k : ℕ, 4 ≤ k → Even k →
        let N := k * k
        ∃ B : Finset (ℕ × ℕ), (∀ p ∈ B, p.1 < N / 2 ∧ p.2 < N) ∧ arc B ∧
          (∀ p ∈ B, ∀ q ∈ B, p ≠ q → ∀ r ∈ B, off p q (turn N r)) ∧
          24 * N + 15 * k < 32 * B.card) :
    (∀ (x1 : ℕ),   (4 : ℕ) ≤ x1 →     Even x1 →       have x4 : ℕ := x1 * x1;       ∃ (x5 : Finset (ℕ × ℕ)), (∀ x6 ∈ x5, x6.1 < x4 ∧ x6.2 < x4) ∧ (∀ x6 ∈ x5, ∀ x8 ∈ x5, ∀ x10 ∈ x5, x6 ≠ x8 → x6 ≠ x10 → x8 ≠ x10 → ((↑x8.1 : ℤ) - (↑x6.1 : ℤ)) * ((↑x10.2 : ℤ) - (↑x6.2 : ℤ)) ≠ ((↑x8.2 : ℤ) - (↑x6.2 : ℤ)) * ((↑x10.1 : ℤ) - (↑x6.1 : ℤ))) ∧ (24 : ℕ) * x4 + (15 : ℕ) * x1 < (16 : ℕ) * x5.card) := by
  intro k hk evenK
  obtain ⟨B, hleft, harc, hsecant, hsize⟩ := halfGrid k hk evenK
  have hkpos : 0 < k := (by decide : 0 < (4 : ℕ)).trans_le hk
  obtain ⟨hgrid, hsafe, hdouble⟩ :=
    reflectArc (k * k) B (Nat.mul_pos hkpos hkpos) (evenK.mul_right k) hleft harc hsecant
  refine ⟨_, hgrid, hsafe, ?_⟩
  calc
    24 * (k * k) + 15 * k < 32 * B.card := hsize
    _ = _ := by rw [hdouble, ← Nat.mul_assoc 16 2 B.card]
