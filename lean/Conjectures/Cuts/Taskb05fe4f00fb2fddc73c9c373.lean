import Mathlib

/-!
Cut lemma for the no-three-in-line problem (route: prove-a-uniform-net-gain).

Statement: for every finite set `T` of lattice points, the number of triples
`(P, Q, R) ∈ T × T × T` with `P.1 < Q.1 < R.1`, `P.2 ≠ Q.2` and collinear
(`(Q.1 - P.1) * (R.2 - P.2) = (Q.2 - P.2) * (R.1 - P.1)` in `ℤ`) is the sum of
the numbers of such triples with `P.2 < Q.2 < R.2` and with `R.2 < Q.2 < P.2`.

Method.  With `a = P.1 < b = Q.1 < c = R.1` and `u, v, w` the second coordinates,
the collinearity identity rewrites (by `linear_combination`) as
`(b - a) * (w - v) = (v - u) * (c - b)`.  Both `b - a` and `c - b` are positive in
`ℤ`, so `w - v` has the sign of `v - u`; since `u ≠ v`, either `u < v < w` or
`w < v < u`.  Hence the left-hand finset is the disjoint union of the two
right-hand finsets, and `Finset.card_union_of_disjoint` gives the identity.
No estimate is used: this is a finite counting fact.
-/

namespace Conjectures.Cuts.Taskb05fe4f00fb2fddc73c9c373_aux

/-- Monotonicity of the second coordinate along a collinear triple whose first
coordinates are strictly increasing. -/
lemma mono {a b c u v w : ℕ} (h1 : a < b) (h2 : b < c)
    (hcol : ((b : ℤ) - (a : ℤ)) * ((w : ℤ) - (u : ℤ)) =
      ((v : ℤ) - (u : ℤ)) * ((c : ℤ) - (a : ℤ))) (hne : u ≠ v) :
    (u < v ∧ v < w) ∨ (w < v ∧ v < u) := by
  have key : ((b : ℤ) - (a : ℤ)) * ((w : ℤ) - (v : ℤ)) =
      ((v : ℤ) - (u : ℤ)) * ((c : ℤ) - (b : ℤ)) := by linear_combination hcol
  have hba : (0 : ℤ) < (b : ℤ) - (a : ℤ) := by omega
  have hcb : (0 : ℤ) < (c : ℤ) - (b : ℤ) := by omega
  rcases lt_or_gt_of_ne hne with hvu | huv
  · left
    have hs : (0 : ℤ) < (v : ℤ) - (u : ℤ) := by omega
    have hprod : (0 : ℤ) < ((b : ℤ) - (a : ℤ)) * ((w : ℤ) - (v : ℤ)) := by
      rw [key]; exact mul_pos hs hcb
    have hw : (0 : ℤ) < (w : ℤ) - (v : ℤ) := by
      by_contra hle
      have hnon : ((b : ℤ) - (a : ℤ)) * ((w : ℤ) - (v : ℤ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hba) (not_lt.mp hle)
      linarith
    exact ⟨hvu, Int.ofNat_lt.mp (by linarith)⟩
  · right
    have hs : (v : ℤ) - (u : ℤ) < 0 := by omega
    have hprod : ((b : ℤ) - (a : ℤ)) * ((w : ℤ) - (v : ℤ)) < 0 := by
      rw [key]; exact mul_neg_of_neg_of_pos hs hcb
    have hw : (w : ℤ) - (v : ℤ) < 0 := by
      by_contra hge
      have hnon : (0 : ℤ) ≤ ((b : ℤ) - (a : ℤ)) * ((w : ℤ) - (v : ℤ)) :=
        mul_nonneg (le_of_lt hba) (not_lt.mp hge)
      linarith
    exact ⟨Int.ofNat_lt.mp (by linarith), huv⟩

end Conjectures.Cuts.Taskb05fe4f00fb2fddc73c9c373_aux

open Conjectures.Cuts.Taskb05fe4f00fb2fddc73c9c373_aux

theorem Conjectures.Cuts.Taskb05fe4f00fb2fddc73c9c373 :
  ∀ (x1 : Finset (ℕ × ℕ)), {x2 ∈ (x1 ×ˢ x1) ×ˢ x1 | x2.1.1.1 < x2.1.2.1 ∧ x2.1.2.1 < x2.2.1 ∧ x2.1.1.2 ≠ x2.1.2.2 ∧ ((↑x2.1.2.1 : ℤ) - (↑x2.1.1.1 : ℤ)) * ((↑x2.2.2 : ℤ) - (↑x2.1.1.2 : ℤ)) = ((↑x2.1.2.2 : ℤ) - (↑x2.1.1.2 : ℤ)) * ((↑x2.2.1 : ℤ) - (↑x2.1.1.1 : ℤ))}.card = {x2 ∈ (x1 ×ˢ x1) ×ˢ x1 | x2.1.1.1 < x2.1.2.1 ∧ x2.1.2.1 < x2.2.1 ∧ x2.1.1.2 < x2.1.2.2 ∧ x2.1.2.2 < x2.2.2 ∧ ((↑x2.1.2.1 : ℤ) - (↑x2.1.1.1 : ℤ)) * ((↑x2.2.2 : ℤ) - (↑x2.1.1.2 : ℤ)) = ((↑x2.1.2.2 : ℤ) - (↑x2.1.1.2 : ℤ)) * ((↑x2.2.1 : ℤ) - (↑x2.1.1.1 : ℤ))}.card + {x2 ∈ (x1 ×ˢ x1) ×ˢ x1 | x2.1.1.1 < x2.1.2.1 ∧ x2.1.2.1 < x2.2.1 ∧ x2.2.2 < x2.1.2.2 ∧ x2.1.2.2 < x2.1.1.2 ∧ ((↑x2.1.2.1 : ℤ) - (↑x2.1.1.1 : ℤ)) * ((↑x2.2.2 : ℤ) - (↑x2.1.1.2 : ℤ)) = ((↑x2.1.2.2 : ℤ) - (↑x2.1.1.2 : ℤ)) * ((↑x2.2.1 : ℤ) - (↑x2.1.1.1 : ℤ))}.card := by
  intro x1
  have hsplit : {x2 ∈ (x1 ×ˢ x1) ×ˢ x1 | x2.1.1.1 < x2.1.2.1 ∧ x2.1.2.1 < x2.2.1 ∧ x2.1.1.2 ≠ x2.1.2.2 ∧ ((↑x2.1.2.1 : ℤ) - (↑x2.1.1.1 : ℤ)) * ((↑x2.2.2 : ℤ) - (↑x2.1.1.2 : ℤ)) = ((↑x2.1.2.2 : ℤ) - (↑x2.1.1.2 : ℤ)) * ((↑x2.2.1 : ℤ) - (↑x2.1.1.1 : ℤ))} =
      {x2 ∈ (x1 ×ˢ x1) ×ˢ x1 | x2.1.1.1 < x2.1.2.1 ∧ x2.1.2.1 < x2.2.1 ∧ x2.1.1.2 < x2.1.2.2 ∧ x2.1.2.2 < x2.2.2 ∧ ((↑x2.1.2.1 : ℤ) - (↑x2.1.1.1 : ℤ)) * ((↑x2.2.2 : ℤ) - (↑x2.1.1.2 : ℤ)) = ((↑x2.1.2.2 : ℤ) - (↑x2.1.1.2 : ℤ)) * ((↑x2.2.1 : ℤ) - (↑x2.1.1.1 : ℤ))} ∪
      {x2 ∈ (x1 ×ˢ x1) ×ˢ x1 | x2.1.1.1 < x2.1.2.1 ∧ x2.1.2.1 < x2.2.1 ∧ x2.2.2 < x2.1.2.2 ∧ x2.1.2.2 < x2.1.1.2 ∧ ((↑x2.1.2.1 : ℤ) - (↑x2.1.1.1 : ℤ)) * ((↑x2.2.2 : ℤ) - (↑x2.1.1.2 : ℤ)) = ((↑x2.1.2.2 : ℤ) - (↑x2.1.1.2 : ℤ)) * ((↑x2.2.1 : ℤ) - (↑x2.1.1.1 : ℤ))} := by
    ext x2
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hmem, h1, h2, hne, hcol⟩
      rcases mono h1 h2 hcol hne with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨hmem, h1, h2, ha, hb, hcol⟩
      · exact Or.inr ⟨hmem, h1, h2, ha, hb, hcol⟩
    · rintro (⟨hmem, h1, h2, ha, hb, hcol⟩ | ⟨hmem, h1, h2, ha, hb, hcol⟩)
      · exact ⟨hmem, h1, h2, by omega, hcol⟩
      · exact ⟨hmem, h1, h2, by omega, hcol⟩
  have hdisj : Disjoint
      {x2 ∈ (x1 ×ˢ x1) ×ˢ x1 | x2.1.1.1 < x2.1.2.1 ∧ x2.1.2.1 < x2.2.1 ∧ x2.1.1.2 < x2.1.2.2 ∧ x2.1.2.2 < x2.2.2 ∧ ((↑x2.1.2.1 : ℤ) - (↑x2.1.1.1 : ℤ)) * ((↑x2.2.2 : ℤ) - (↑x2.1.1.2 : ℤ)) = ((↑x2.1.2.2 : ℤ) - (↑x2.1.1.2 : ℤ)) * ((↑x2.2.1 : ℤ) - (↑x2.1.1.1 : ℤ))}
      {x2 ∈ (x1 ×ˢ x1) ×ˢ x1 | x2.1.1.1 < x2.1.2.1 ∧ x2.1.2.1 < x2.2.1 ∧ x2.2.2 < x2.1.2.2 ∧ x2.1.2.2 < x2.1.1.2 ∧ ((↑x2.1.2.1 : ℤ) - (↑x2.1.1.1 : ℤ)) * ((↑x2.2.2 : ℤ) - (↑x2.1.1.2 : ℤ)) = ((↑x2.1.2.2 : ℤ) - (↑x2.1.1.2 : ℤ)) * ((↑x2.2.1 : ℤ) - (↑x2.1.1.1 : ℤ))} := by
    rw [Finset.disjoint_left]
    intro x2 hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    obtain ⟨h1a, h1b, ha1, ha2, h1c⟩ := hx1.2
    obtain ⟨h2a, h2b, hb1, hb2, h2c⟩ := hx2.2
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
