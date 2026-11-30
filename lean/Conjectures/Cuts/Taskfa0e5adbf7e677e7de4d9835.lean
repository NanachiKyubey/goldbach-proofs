import Mathlib

/-!
# Elementary transfer from `p ≤ x` to `p < ⌈x⌉` with Axler's error term

For `log x ≥ 4500` we prove
`∑_{p ≤ x} 1/p + 1/(20 log³ x) + 3/(16 log⁴ x) ≤ ∑_{p < ⌈x⌉} 1/p + 2964e-9 / log x`.

The sum on the left runs over `Finset.range (⌊x⌋₊ + 1)`, i.e. over the primes `p ≤ ⌊x⌋₊`,
while the sum on the right runs over `Finset.range ⌈x⌉₊`, i.e. over `p < ⌈x⌉₊`.  Since
`⌊x⌋₊ ≤ ⌈x⌉₊` and all terms are non-negative, the right sum dominates the sum over
`p < ⌊x⌋₊`; the only term that can be missing is the endpoint `p = ⌊x⌋₊`, worth
`1/⌊x⌋₊ ≤ 2/x`.  Using `exp L ≥ L^4/4!` with `L = log x` we get `2/x ≤ 48/L^4`, and for
`L ≥ 4500` the rational estimate `48/L^4 + 1/(20 L^3) + 3/(16 L^4) ≤ 2964e-9 / L` follows
from a check at `L = 4500`.

For `x ≤ 0` (which the formal statement does not exclude) both ranges are empty, and the
error term alone is bounded by `2964e-9 / log x`.

Self-contained: Mathlib only.
-/

namespace Conjectures.Cuts.Taskfa0e5adbf7e677e7de4d9835_aux

private lemma numeric_base :
    (1 : ℝ) / (20 * (4500 : ℝ) ^ 2) + (48 + 3 / 16) / (4500 : ℝ) ^ 3 ≤ 2964e-9 := by
  norm_num

/-- The elementary numeric estimate at the heart of the transfer. -/
private lemma key_bound {L : ℝ} (hL : (4500 : ℝ) ≤ L) :
    (48 : ℝ) / L ^ 4 + 1 / (20 * L ^ 3) + 3 / (16 * L ^ 4) ≤ 2964e-9 / L := by
  have hLpos : (0 : ℝ) < L := by linarith
  have hL2 : (4500 : ℝ) ^ 2 ≤ L ^ 2 := by nlinarith
  have hL3 : (4500 : ℝ) ^ 3 ≤ L ^ 3 := by nlinarith
  have h1 : (1 : ℝ) / (20 * L ^ 2) ≤ 1 / (20 * (4500 : ℝ) ^ 2) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    nlinarith
  have h2 : (48 + 3 / 16 : ℝ) / L ^ 3 ≤ (48 + 3 / 16) / (4500 : ℝ) ^ 3 := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    nlinarith
  have hkey : (1 : ℝ) / (20 * L ^ 2) + (48 + 3 / 16) / L ^ 3 ≤ 2964e-9 := by
    linarith [numeric_base]
  have hid : (48 : ℝ) / L ^ 4 + 1 / (20 * L ^ 3) + 3 / (16 * L ^ 4) =
      ((1 : ℝ) / (20 * L ^ 2) + (48 + 3 / 16) / L ^ 3) / L := by
    field_simp
    ring
  rw [hid]
  exact div_le_div_of_nonneg_right hkey hLpos.le

/-- `exp L ≥ L^4 / 4!` for `L ≥ 0`. -/
private lemma exp_ge_pow4 {L : ℝ} (hL : (0 : ℝ) ≤ L) : L ^ 4 / 24 ≤ Real.exp L := by
  have hexp := Real.sum_le_exp_of_nonneg hL 5
  have hsplit : (∑ m ∈ Finset.range 5, L ^ m / (m.factorial : ℝ)) =
      (∑ m ∈ Finset.range 4, L ^ m / (m.factorial : ℝ)) + L ^ 4 / (Nat.factorial 4 : ℝ) := by
    rw [Finset.sum_range_succ]
  have hnn : (0 : ℝ) ≤ ∑ m ∈ Finset.range 4, L ^ m / (m.factorial : ℝ) :=
    Finset.sum_nonneg (fun m _ => div_nonneg (pow_nonneg hL m) (by positivity))
  norm_num at hsplit
  linarith

/-- Splitting off the last term of a filtered range sum. -/
private lemma sum_range_succ_filter (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ (Finset.range (n + 1)).filter P, f i) =
      (∑ i ∈ (Finset.range n).filter P, f i) + (if P n then f n else 0) := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ]

end Conjectures.Cuts.Taskfa0e5adbf7e677e7de4d9835_aux

theorem Conjectures.Cuts.Taskfa0e5adbf7e677e7de4d9835 :
    ∀ (x1 : ℝ), (4500 : ℝ) ≤ Real.log x1 → ∑ x3 ∈ Finset.range (⌊x1⌋₊ + (1 : ℕ)) with Nat.Prime x3, (1 : ℝ) / ↑x3 + ((1 : ℝ) / ((20 : ℝ) * Real.log x1 ^ (3 : ℕ)) + (3 : ℝ) / ((16 : ℝ) * Real.log x1 ^ (4 : ℕ))) ≤ ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / ↑x3 + 2964e-9 / Real.log x1 := by
  intro x1 hlog
  set L := Real.log x1
  have hLpos : (0 : ℝ) < L := by linarith
  have hkey := Conjectures.Cuts.Taskfa0e5adbf7e677e7de4d9835_aux.key_bound hlog
  by_cases hxpos : (0 : ℝ) < x1
  · -- `0 < x1`: only the endpoint term can be lost
    have hxexp : Real.exp L = x1 := Real.exp_log hxpos
    have hL4 : L ^ 4 / 24 ≤ x1 := by
      rw [← hxexp]
      exact Conjectures.Cuts.Taskfa0e5adbf7e677e7de4d9835_aux.exp_ge_pow4 hLpos.le
    have hL4pos : (0 : ℝ) < L ^ 4 := by positivity
    have hx2 : (2 : ℝ) ≤ x1 := by
      have h4 : (4500 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hlog 4
      linarith
    have hfloor_lt : x1 < (⌊x1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x1
    have hfloor_pos : (0 : ℝ) < (⌊x1⌋₊ : ℝ) := by
      have : (1 : ℝ) ≤ (⌊x1⌋₊ : ℝ) := by linarith
      linarith
    have hend : (1 : ℝ) / (⌊x1⌋₊ : ℝ) ≤ 2 / x1 := by
      rw [div_le_div_iff₀ hfloor_pos hxpos]
      linarith
    have hend4 : (1 : ℝ) / (⌊x1⌋₊ : ℝ) ≤ 48 / L ^ 4 := by
      refine hend.trans ?_
      rw [div_le_div_iff₀ hxpos hL4pos]
      linarith
    have hsub : (Finset.range ⌊x1⌋₊).filter Nat.Prime ⊆ (Finset.range ⌈x1⌉₊).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.range_mono (Nat.floor_le_ceil x1))
    have hmono : (∑ x3 ∈ (Finset.range ⌊x1⌋₊).filter Nat.Prime, (1 : ℝ) / ↑x3) ≤
        ∑ x3 ∈ (Finset.range ⌈x1⌉₊).filter Nat.Prime, (1 : ℝ) / ↑x3 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    have hsplit := Conjectures.Cuts.Taskfa0e5adbf7e677e7de4d9835_aux.sum_range_succ_filter
      Nat.Prime (fun i : ℕ => (1 : ℝ) / ↑i) ⌊x1⌋₊
    have hif : (if Nat.Prime ⌊x1⌋₊ then (1 : ℝ) / (⌊x1⌋₊ : ℝ) else 0) ≤ 1 / (⌊x1⌋₊ : ℝ) := by
      split_ifs
      · exact le_rfl
      · exact div_nonneg zero_le_one hfloor_pos.le
    linarith
  · -- `x1 ≤ 0`: both ranges are empty
    have hx0 : x1 ≤ 0 := by linarith
    have hfloor : ⌊x1⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    have hceil : ⌈x1⌉₊ = 0 := Nat.ceil_eq_zero.mpr hx0
    have hlhs : (∑ x3 ∈ Finset.range (⌊x1⌋₊ + (1 : ℕ)) with Nat.Prime x3, (1 : ℝ) / ↑x3) = 0 := by
      rw [hfloor, Finset.sum_filter, Finset.range_one, Finset.sum_singleton]
      simp [(by decide : ¬ Nat.Prime 0)]
    have hrhs : (∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / ↑x3) = 0 := by
      rw [hceil]
      simp
    have hnn : (0 : ℝ) ≤ 48 / L ^ 4 := by positivity
    linarith
