import Mathlib

/-!
# Cut `L-goldbach-cut-5d5d6bb0f5e12a37f6fe952b`

Premise 1/2 of the cut `L-goldbach-cut-de939e786df445d4e8d0faf9`.

Method (adapted from the sibling cut `Conjectures.Cuts.Taskd4d29d1b9a33389f31b5c95b`,
which proves the bounded base segment of the same Farey inverse sieve).

The counted set is
`{u ∈ x3 n | Nat.Prime (n - u) ∧ u.minFac ≤ 100}`, and every `u ∈ x3 n` satisfies
`x2 n < u.minFac` with `x2 n = ⌊n^(1/3)⌋₊`.  For `n ≥ 100^3 = 10^6` the cube-root floor
is at least `100`, so the two conditions `100 ≤ x2 n < u.minFac` and `u.minFac ≤ 100` are
incompatible: the counted set is empty and the left-hand side is `0`.  The sieve volume
`x4 n` is nonnegative (all its factors `1 - 2/p` with `p ≥ 2` are nonnegative, the other
factors are nonnegative casts divided by a nonnegative cast), so `0 ≤ (1/25) * x4 n`.
No primality input, no estimate and no parity assumption is needed.
-/

namespace Conjectures.Cuts.Task5d5d6bb0f5e12a37f6fe952b_aux

private theorem factor_nonneg {p : ℕ} (h : 2 ≤ p) : (0 : ℝ) ≤ 1 - (2 : ℝ) / (p : ℝ) := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) h
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
  rw [sub_nonneg, div_le_one hp]
  linarith

private theorem volume_nonneg (I : ℕ → Finset ℕ) (n : ℕ) :
    0 ≤ (↑(I n).card : ℝ) * (↑n.totient : ℝ) / (↑n : ℝ) *
      ∏ p ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) n.sqrt) with ¬p ∣ n,
        ((1 : ℝ) - (2 : ℝ) / (p : ℝ)) := by
  have hprod : 0 ≤ ∏ p ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) n.sqrt) with ¬p ∣ n,
        ((1 : ℝ) - (2 : ℝ) / (p : ℝ)) := by
    refine Finset.prod_nonneg (fun p hp => ?_)
    have hp' := Finset.mem_filter.mp hp
    exact factor_nonneg (Finset.mem_Icc.mp (Finset.mem_filter.mp hp'.1).1).1
  exact mul_nonneg
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hprod

private theorem cube_floor_ge_hundred {n : ℕ} (h : 1000000 ≤ n) :
    100 ≤ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ := by
  apply Nat.le_floor
  have hcube : (1000000 : ℝ) ^ (1 / 3 : ℝ) = 100 := by
    rw [show (1000000 : ℝ) = (100 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hn : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
  have hmono : (1000000 : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) hn (by norm_num)
  linarith

end Conjectures.Cuts.Task5d5d6bb0f5e12a37f6fe952b_aux

theorem Conjectures.Cuts.Task5d5d6bb0f5e12a37f6fe952b :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → (↑{x9 ∈ x3 x6 | Nat.Prime (x6 - x9) ∧ x9.minFac ≤ (100 : ℕ)}.card : ℝ) ≤ (1 / 25 : ℝ) * x4 x6 := by
  intro x1 x2 x3 x4
  refine ⟨1000000, ?_⟩
  intro x6 hlo _hEven
  have hge : 100 ≤ x2 x6 :=
    Conjectures.Cuts.Task5d5d6bb0f5e12a37f6fe952b_aux.cube_floor_ge_hundred hlo
  have hvol : 0 ≤ x4 x6 :=
    Conjectures.Cuts.Task5d5d6bb0f5e12a37f6fe952b_aux.volume_nonneg x1 x6
  have hcard : (↑{x9 ∈ x3 x6 | Nat.Prime (x6 - x9) ∧ x9.minFac ≤ (100 : ℕ)}.card : ℝ) = 0 := by
    have hempty : {x9 ∈ x3 x6 | Nat.Prime (x6 - x9) ∧ x9.minFac ≤ (100 : ℕ)} = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr (fun m hm => ?_)
      rw [Finset.mem_filter] at hm
      obtain ⟨hm3, _, hle⟩ := hm
      rw [Finset.mem_filter] at hm3
      obtain ⟨_, hlt, _, _⟩ := hm3
      omega
    rw [hempty]
    simp
  rw [hcard]
  have : (0 : ℝ) ≤ (1 / 25 : ℝ) * x4 x6 := mul_nonneg (by norm_num) hvol
  exact this
