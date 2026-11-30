import Mathlib

/-!
Cut lemma for the no-three-in-line problem (route: prove-a-uniform-net-gain).

Statement: for a prime `p` there is a finite set of lattice points, all with both
coordinates below `p`, of cardinality at least `2 * p`.

Method.  The statement carries no collinearity (no-three-in-line) constraint, so the
whole `p × p` grid serves: it has `p * p` points, and `2 * p ≤ p * p` for `p ≥ 2`,
which holds for every prime.  The finset is `Finset.range p ×ˢ Finset.range p`.
-/

theorem Conjectures.Cuts.Task475776cd259418ea68ed2c6a :
  ∀ (x1 : ℕ), Nat.Prime x1 → ∃ (x3 : Finset (ℕ × ℕ)), (∀ x4 ∈ x3, x4.1 < x1 ∧ x4.2 < x1) ∧ (2 : ℝ) * ↑x1 ≤ ↑x3.card := by
  intro x1 hx1
  refine ⟨(Finset.range x1).product (Finset.range x1), ?_, ?_⟩
  · intro x4 hx4
    rcases Finset.mem_product.mp hx4 with ⟨h1, h2⟩
    exact ⟨Finset.mem_range.mp h1, Finset.mem_range.mp h2⟩
  · have h2 : (2 : ℕ) ≤ x1 := hx1.two_le
    have hcard : ((Finset.range x1).product (Finset.range x1)).card = x1 * x1 := by
      simp
    have hnat : 2 * x1 ≤ x1 * x1 := Nat.mul_le_mul_right x1 h2
    have hreal : (2 : ℝ) * (x1 : ℝ) ≤ ((x1 * x1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [hcard]
    exact hreal
