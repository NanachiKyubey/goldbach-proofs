import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace SumsetShiftBound

private abbrev Pair := ℕ × ℕ
private def total (u : Pair) : ℕ := u.1 + u.2

private def support (A B : Finset ℕ) : Finset ℕ := (A.product B).image total

private def fiber (A B : Finset ℕ) (s : ℕ) : Finset Pair :=
  (A.product B).filter (fun u => total u = s)

private def collisions (A B : Finset ℕ) : Finset (Pair × Pair) :=
  ((A.product B).product (A.product B)).filter (fun z => total z.1 = total z.2)

private theorem mem_collisions {A B : Finset ℕ} {z : Pair × Pair} :
    z ∈ collisions A B ↔ z.1 ∈ A.product B ∧ z.2 ∈ A.product B ∧ total z.1 = total z.2 := by
  rw [collisions, Finset.mem_filter]
  exact ⟨fun ⟨h, e⟩ => ⟨(Finset.mem_product.mp h).1, (Finset.mem_product.mp h).2, e⟩,
    fun ⟨h₁, h₂, e⟩ => ⟨Finset.mem_product.mpr ⟨h₁, h₂⟩, e⟩⟩

private def shift (A : Finset ℕ) (b c : ℕ) : Finset ℕ :=
  A.filter (fun a => a + (b - c) ∈ A)

private theorem secondMoment (A B : Finset ℕ) :
    (∑ s ∈ support A B, (fiber A B s).card ^ 2) = (collisions A B).card := by
  rw [Finset.card_eq_sum_card_fiberwise (s := collisions A B) (t := support A B)
    (f := fun z => total z.1) (fun z hz =>
      Finset.mem_image_of_mem total (mem_collisions.mp hz).1)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs :
      (collisions A B).filter (fun z => total z.1 = s) = (fiber A B s).product (fiber A B s) := by
    ext z
    constructor
    · intro hz
      obtain ⟨h, h₁⟩ := Finset.mem_filter.mp hz
      obtain ⟨ha, hb, he⟩ := mem_collisions.mp h
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨ha, h₁⟩, Finset.mem_filter.mpr ⟨hb, he.symm.trans h₁⟩⟩
    · intro hz
      obtain ⟨h, k⟩ := Finset.mem_product.mp hz
      obtain ⟨ha, h₁⟩ := Finset.mem_filter.mp h
      obtain ⟨hb, h₂⟩ := Finset.mem_filter.mp k
      exact Finset.mem_filter.mpr ⟨mem_collisions.mpr ⟨ha, hb, h₁.trans h₂.symm⟩, h₁⟩
  rw [hs, pow_two]
  exact (Finset.card_product _ _).symm

-- Orient a collision by the order of its two coordinates from B.
private theorem boundCollisions (A B : Finset ℕ) :
    (collisions A B).card ≤ A.card * B.card +
        2 * ∑ b ∈ B, ∑ c ∈ B with c < b, (shift A b c).card := by
  let diag := (collisions A B).filter (fun z => z.1.2 = z.2.2)
  let hi := (collisions A B).filter (fun z => z.2.2 < z.1.2)
  let lo := (collisions A B).filter (fun z => z.1.2 < z.2.2)
  have hcover : collisions A B ⊆ (diag ∪ hi) ∪ lo := by
    intro z hz
    simp only [Finset.mem_union]
    rcases lt_trichotomy z.1.2 z.2.2 with h | h | h
    · exact Or.inr (Finset.mem_filter.mpr ⟨hz, h⟩)
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hz, h⟩))
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hz, h⟩))
  have hd : diag.card ≤ (A.product B).card := by
    apply Finset.card_le_card_of_injOn (f := Prod.fst)
    · intro z hz
      exact (mem_collisions.mp (Finset.mem_filter.mp hz).1).1
    · intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have h₁ := (mem_collisions.mp (Finset.mem_filter.mp hx).1).2.2
      have h₂ := (mem_collisions.mp (Finset.mem_filter.mp hy).1).2.2
      change x.1 = y.1 at hxy
      rw [hxy] at hx' h₁
      unfold total at h₁ h₂
      exact Prod.ext hxy (Prod.ext (by omega) (hx'.symm.trans hy'))
  have hlo : lo.card ≤ hi.card := by
    apply Finset.card_le_card_of_injOn (f := Prod.swap)
    · intro z hz
      obtain ⟨h, hlt⟩ := Finset.mem_filter.mp hz
      obtain ⟨h₁, h₂, he⟩ := mem_collisions.mp h
      exact Finset.mem_filter.mpr ⟨mem_collisions.mpr ⟨h₂, h₁, he.symm⟩, hlt⟩
    · intro x _ y _ he
      exact congrArg Prod.swap he
  let T := B.sigma (fun b => (B.filter (fun c => c < b)).sigma (fun c => shift A b c))
  let key (z : Pair × Pair) : Σ _b : ℕ, Σ _c : ℕ, ℕ := ⟨z.1.2, z.2.2, z.1.1⟩
  have hhi : hi.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (f := key)
    · intro z hz
      obtain ⟨h, hlt⟩ := Finset.mem_filter.mp hz
      obtain ⟨hu, hv, he⟩ := mem_collisions.mp h
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hu
      obtain ⟨ha', hb'⟩ := Finset.mem_product.mp hv
      unfold total at he
      have hshift : z.1.1 + (z.1.2 - z.2.2) = z.2.1 := by omega
      exact Finset.mem_sigma.mpr ⟨hb, Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨hb', hlt⟩,
          Finset.mem_filter.mpr ⟨ha, hshift.symm ▸ ha'⟩⟩⟩
    · intro x hx y hy he
      have h₁ := congrArg (fun t : Σ _b : ℕ, Σ _c : ℕ, ℕ => t.1) he
      have h₂ := congrArg (fun t : Σ _b : ℕ, Σ _c : ℕ, ℕ => t.2.1) he
      have h₃ := congrArg (fun t : Σ _b : ℕ, Σ _c : ℕ, ℕ => t.2.2) he
      have hx' := (mem_collisions.mp (Finset.mem_filter.mp hx).1).2.2
      have hy' := (mem_collisions.mp (Finset.mem_filter.mp hy).1).2.2
      dsimp only [key] at h₁ h₂ h₃
      unfold total at hx' hy'
      exact Prod.ext (Prod.ext h₃ h₁) (Prod.ext (by omega) h₂)
  have hT : T.card = ∑ b ∈ B, ∑ c ∈ B with c < b, (shift A b c).card := by
    simp only [T, Finset.card_sigma]
  have h1 := Finset.card_le_card hcover
  have h2 := Finset.card_union_le (diag ∪ hi) lo
  have h3 := Finset.card_union_le diag hi
  have hprod : (A.product B).card = A.card * B.card := Finset.card_product A B
  rw [hprod] at hd
  omega

private theorem main (A B : Finset ℕ) :
    A.card ^ 2 * B.card ^ 2 ≤ (support A B).card *
      (A.card * B.card + 2 * ∑ b ∈ B, ∑ c ∈ B with c < b, (shift A b c).card) := by
  have hcount : (A.product B).card = ∑ s ∈ support A B, (fiber A B s).card :=
    Finset.card_eq_sum_card_image total (A.product B)
  calc
    A.card ^ 2 * B.card ^ 2 = (∑ s ∈ support A B, (fiber A B s).card) ^ 2 := by
      have hprod : (A.product B).card = A.card * B.card := Finset.card_product A B
      rw [← hcount, hprod]
      ring
    _ ≤ (support A B).card * ∑ s ∈ support A B, (fiber A B s).card ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ = (support A B).card * (collisions A B).card := by rw [secondMoment]
    _ ≤ _ := Nat.mul_le_mul_left _ (boundCollisions A B)

end SumsetShiftBound

theorem Conjectures.Cuts.Taske927b61485adf245c9ccc25b : (∀ (x1 x2 : Finset ℕ), x1.card ^ (2 : ℕ) * x2.card ^ (2 : ℕ) ≤ (Finset.image (fun (x3 : ℕ × ℕ) => x3.1 + x3.2) (x1.product x2)).card * (fun (x3 x4 : Finset ℕ) => x3.card * x4.card + (2 : ℕ) * ∑ x5 ∈ x4, ∑ x6 ∈ x4 with x6 < x5, {x7 ∈ x3 | x7 + (x5 - x6) ∈ x3}.card) x1 x2) := by
  exact SumsetShiftBound.main
