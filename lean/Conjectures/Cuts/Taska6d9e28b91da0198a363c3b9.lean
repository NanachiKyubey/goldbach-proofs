import Mathlib

theorem Conjectures.Cuts.Taska6d9e28b91da0198a363c3b9 : (∀ (x1 : ℕ), Nat.Prime x1 → x1 % (4 : ℕ) = (3 : ℕ) → {x4 ∈ Finset.range x1 | x1 ∣ x4 ^ (2 : ℕ) + (1 : ℕ)} = ∅) := by
  intro p hp hmod
  have : Fact (Nat.Prime p) := ⟨hp⟩
  apply Finset.filter_eq_empty_iff.mpr
  intro r _ hr
  have hz : ((r ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (r ^ 2 + 1) p).mpr hr
  push_cast at hz
  have hsq : IsSquare (-1 : ZMod p) := ⟨(r : ZMod p), by linear_combination -hz⟩
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hmod
