import Mathlib

/-!
# Cut premise of `L-joshi-abc-cut-1a971f05916d19dde9887317`

The cut fixes the range `x4 + x5 ≤ 1000000` and asks for constants `x1 > 1`, `x2 > 0` and a
threshold `x3` with

`x4 + x5 ≤ x2 * (rad x4 * rad x5 * rad (x4 + x5)) ^ x1`

for every coprime pair `x4 < x5` in the range whose radical product is below the sum.

The radical product `P` is a product of primes, hence `P ≥ 1`; taking `x1 = 2`, `x2 = 1000000`
and `x3 = 0` the right-hand side is at least `1000000 * P ^ 2 ≥ 1000000 ≥ x4 + x5`.  No
coprimality, ordering or radical-size hypothesis is needed: they only restrict the pairs further.
-/

namespace Conjectures.Cuts.Task1a971f05916d19dde9887317_aux

lemma rad_one_le (n : ℕ) : (1 : ℕ) ≤ n.primeFactors.prod id :=
  Finset.one_le_prod (fun _p hp => Nat.Prime.one_le (Nat.prime_of_mem_primeFactors hp))

end Conjectures.Cuts.Task1a971f05916d19dde9887317_aux

theorem Conjectures.Cuts.Task1a971f05916d19dde9887317 :
    ∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 → x4 + x5 ≤ (1000000 : ℕ) → x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id < x4 + x5 → ↑x4 + ↑x5 ≤ x2 * ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id) ^ x1 := by
  refine ⟨2, 1000000, by norm_num, by norm_num, 0, ?_⟩
  intro x4 x5 _hx4 _hlt _hcop _hx3 hsum _hrad
  have hP : (1 : ℕ) ≤ x4.primeFactors.prod id * x5.primeFactors.prod id *
      (x4 + x5).primeFactors.prod id :=
    calc (1 : ℕ) ≤ x4.primeFactors.prod id :=
        Conjectures.Cuts.Task1a971f05916d19dde9887317_aux.rad_one_le x4
      _ ≤ x4.primeFactors.prod id * x5.primeFactors.prod id :=
        Nat.le_mul_of_pos_right _ (Conjectures.Cuts.Task1a971f05916d19dde9887317_aux.rad_one_le x5)
      _ ≤ x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id :=
        Nat.le_mul_of_pos_right _
          (Conjectures.Cuts.Task1a971f05916d19dde9887317_aux.rad_one_le (x4 + x5))
  have hPr : (1 : ℝ) ≤ ((x4.primeFactors.prod id * x5.primeFactors.prod id *
      (x4 + x5).primeFactors.prod id : ℕ) : ℝ) := by exact_mod_cast hP
  have hsumr : (x4 : ℝ) + (x5 : ℝ) ≤ 1000000 := by
    have : ((x4 + x5 : ℕ) : ℝ) ≤ 1000000 := by exact_mod_cast hsum
    simpa [Nat.cast_add] using this
  calc (x4 : ℝ) + (x5 : ℝ) ≤ 1000000 := hsumr
    _ = 1000000 * (1 : ℝ) := by ring
    _ ≤ 1000000 * ((x4.primeFactors.prod id * x5.primeFactors.prod id *
          (x4 + x5).primeFactors.prod id : ℕ) : ℝ) ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        nlinarith
