import Mathlib
import Conjectures.Goldbach.FareyInitialSieveLower

/-!
# Cut `L-goldbach-cut-42af59721c45a39c8d489810`

Polynomial floor for the terminal sieve volume on the route `farey-inverse-sieve`,
program `correlation`: for all large even targets `x4` the terminal sieve volume `x2 x4`
is at least `2000 * x4 ^ (2/3)`.

Method.  The verified module `Conjectures.Goldbach.FareyInitialSieveLower` provides
`FareyBrun.terminal_floor_power`: a constant `c > 0` with `c * n ^ (7/8) ≤ mainTerm n n.sqrt`
for every even `n ≥ 64`, where `mainTerm n (sqrt n)` is exactly the terminal sieve volume
`x2 n` (window card times `φ(n)/n` times the product over primes `p ≤ √n`, `p ∤ n`, of
`1 - 2/p`).  Since `7/8 - 2/3 = 5/24 > 0`, the factor `n ^ (5/24)` tends to infinity, so
`2000 ≤ c * n ^ (5/24)` for `n` large enough, and multiplying by `n ^ (2/3)` gives the
statement.
-/

open scoped BigOperators

theorem Conjectures.Cuts.Task42af59721c45a39c8d489810 :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ↑(x1 x2).card * ↑x2.totient / ↑x2 * ∏ x3 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x3 ∣ x2, ((1 : ℝ) - (2 : ℝ) / ↑x3); ∃ (x3 : ℕ), ∀ x4 ≥ x3, Even x4 → (2000 : ℝ) * ↑x4 ^ (2 / 3 : ℝ) ≤ x2 x4 := by
  intro x1 x2
  obtain ⟨c, hc, hterm⟩ := FareyBrun.terminal_floor_power
  have hpow : (0 : ℝ) < 5 / 24 := by norm_num
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (((tendsto_rpow_atTop hpow).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
      (2000 / c))
  refine ⟨max N 64, ?_⟩
  intro x4 hx4 hEven
  have hN4 : N ≤ x4 := le_trans (le_max_left _ _) hx4
  have h64 : 64 ≤ x4 := le_trans (le_max_right _ _) hx4
  have hxp : (0 : ℝ) < (x4 : ℝ) := by exact_mod_cast (by omega : 0 < x4)
  have hfloor : c * (x4 : ℝ) ^ (7 / 8 : ℝ) ≤ x2 x4 := by
    have h := hterm x4 h64 hEven
    change c * (x4 : ℝ) ^ (7 / 8 : ℝ) ≤ FareyBrun.mainTerm x4 x4.sqrt at h
    have hmain : FareyBrun.mainTerm x4 x4.sqrt = x2 x4 := by
      unfold FareyBrun.mainTerm FareyBrun.scale FareyBrun.good FareyBrun.primes
        FareyBrun.window
      rfl
    linarith
  have hN' : 2000 / c ≤ (x4 : ℝ) ^ (5 / 24 : ℝ) := hN x4 hN4
  have hmul : 2000 ≤ (x4 : ℝ) ^ (5 / 24 : ℝ) * c := (div_le_iff₀ hc).mp hN'
  have hnonneg : (0 : ℝ) ≤ (x4 : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hxp.le _
  have hsplit : (x4 : ℝ) ^ (5 / 24 : ℝ) * (x4 : ℝ) ^ (2 / 3 : ℝ) = (x4 : ℝ) ^ (7 / 8 : ℝ) := by
    rw [← Real.rpow_add hxp]
    norm_num
  have hkey : 2000 * (x4 : ℝ) ^ (2 / 3 : ℝ) ≤ c * (x4 : ℝ) ^ (7 / 8 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hmul hnonneg
    have h2 : (x4 : ℝ) ^ (5 / 24 : ℝ) * c * (x4 : ℝ) ^ (2 / 3 : ℝ)
        = c * (x4 : ℝ) ^ (7 / 8 : ℝ) := by
      calc _ = c * ((x4 : ℝ) ^ (5 / 24 : ℝ) * (x4 : ℝ) ^ (2 / 3 : ℝ)) := by ring
        _ = _ := by rw [hsplit]
    linarith
  linarith
