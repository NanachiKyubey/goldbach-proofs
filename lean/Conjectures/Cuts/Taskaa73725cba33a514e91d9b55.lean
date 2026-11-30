import Mathlib
import Conjectures.Goldbach.PacketTotientHarmonicBudget

open scoped BigOperators

/-!
# L-goldbach-cut-aa73725cba33a514e91d9b55

The explicit weight sums to at most `C X / log^e X` over the whole smooth band.

Write `X = x5` and `L = log X`.  The summand attached to a modulus `q` in the band
`[X^{1/2} + 1, X^{3/5}]` is either `0` (when `q` has a prime factor above `X^{3/10}`) or
`X / (φ q · L^{e+2})`.  In both cases it is at most `X / (φ q · L^{e+2})`, so the smoothness
restriction is never used: what is needed is the harmonic budget of `1/φ`.

The accepted `Conjectures.Goldbach.PacketTotientHarmonicBudget` gives
`∑_{q ≤ Y} q / φ(q)^2 ≤ exp(π²) (1 + log Y)`, and since `φ q ≤ q` we have
`1/φ q ≤ q / φ(q)^2`, hence `∑_{q ≤ Y} 1/φ q ≤ exp(π²) (1 + log Y)`.  With
`Y = ⌊X^{3/5}⌋₊ ≤ X^{3/5}` this is `≤ 2 exp(π²) L` once `L ≥ 1`, and
`X · 2 exp(π²) L / L^{e+2} ≤ 2 exp(π²) X / L^e`.  So `C = 2 exp(π²)` and `X₀ = 3` work.
-/

namespace Conjectures.Cuts.Taskaa73725cba33a514e91d9b55_aux

private lemma one_div_totient_le (q : ℕ) (hq : 1 ≤ q) :
    (1 : ℝ) / (q.totient : ℝ) ≤ (q : ℝ) / (q.totient : ℝ) ^ 2 := by
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφq : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  rw [div_le_div_iff₀ hφ (by positivity)]
  nlinarith [mul_nonneg hφ.le (sub_nonneg.mpr hφq)]

private lemma sum_inv_totient_le (Y : ℕ) :
    (∑ q ∈ Finset.Icc 1 Y, (1 : ℝ) / (q.totient : ℝ)) ≤
      Real.exp (Real.pi ^ 2) * (1 + Real.log (Y : ℝ)) := by
  calc (∑ q ∈ Finset.Icc 1 Y, (1 : ℝ) / (q.totient : ℝ))
      ≤ ∑ q ∈ Finset.Icc 1 Y, (q : ℝ) / (q.totient : ℝ) ^ 2 :=
        Finset.sum_le_sum fun q hq => one_div_totient_le q (Finset.mem_Icc.mp hq).1
    _ ≤ Real.exp (Real.pi ^ 2) * (1 + Real.log (Y : ℝ)) :=
        Conjectures.Goldbach.PacketTotientHarmonicBudget Y

end Conjectures.Cuts.Taskaa73725cba33a514e91d9b55_aux

theorem Conjectures.Cuts.Taskaa73725cba33a514e91d9b55 :
∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → x3 * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ x1 ≥ ∑ x7 ∈ Finset.Icc (⌊(↑x5 : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊, if ¬Decidable.decide ((0 : ℕ) < {x8 ∈ x7.primeFactors | x5 ^ (3 : ℕ) < x8 ^ (10 : ℕ)}.card) = Bool.true then (↑x5 : ℝ) / ((↑x7.totient : ℝ) * Real.log (↑x5 : ℝ) ^ (x1 + (2 : ℝ))) else (0 : ℝ) := by
  intro x1 hx1
  refine ⟨2 * Real.exp (Real.pi ^ 2), by positivity, 3, fun X hX => ?_⟩
  have hXr : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXrpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hL1 : 1 ≤ Real.log (X : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hLpos : 0 < Real.log (X : ℝ) := by linarith
  have hLx : 0 < Real.log (X : ℝ) ^ x1 := Real.rpow_pos_of_pos hLpos x1
  have hE : 0 < Real.exp (Real.pi ^ 2) := Real.exp_pos _
  -- the upper end of the band
  have hb : ((⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (X : ℝ) ^ (3 / 5 : ℝ) :=
    Nat.floor_le (by positivity)
  have hb1 : 1 ≤ ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ := by
    apply Nat.le_floor
    exact Real.one_le_rpow (by linarith) (by norm_num)
  have hlogb : Real.log ((⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (3 / 5 : ℝ) * Real.log (X : ℝ) := by
    calc Real.log ((⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ : ℕ) : ℝ)
        ≤ Real.log ((X : ℝ) ^ (3 / 5 : ℝ)) :=
          Real.log_le_log (by exact_mod_cast hb1) hb
      _ = (3 / 5 : ℝ) * Real.log (X : ℝ) := Real.log_rpow hXrpos _
  -- each summand is at most the unconditional weight
  have hterm : ∀ q ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊,
      (if ¬Decidable.decide ((0 : ℕ) < {x8 ∈ q.primeFactors | X ^ (3 : ℕ) < x8 ^ (10 : ℕ)}.card) = Bool.true then
        (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ) ^ (x1 + (2 : ℝ))) else (0 : ℝ))
      ≤ (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ) ^ (x1 + (2 : ℝ))) := by
    intro q hq
    have hq1 : 1 ≤ q := by
      have := (Finset.mem_Icc.mp hq).1
      omega
    have hφ : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hA : 0 ≤ (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ) ^ (x1 + (2 : ℝ))) :=
      le_of_lt (div_pos hXrpos (mul_pos hφ (Real.rpow_pos_of_pos hLpos _)))
    by_cases hc : Decidable.decide
        ((0 : ℕ) < {x8 ∈ q.primeFactors | X ^ (3 : ℕ) < x8 ^ (10 : ℕ)}.card) = Bool.true
    · rw [ite_eq_right (not_not.mpr hc)]
      exact hA
    · rw [ite_eq_left hc]
  -- the band sits inside `Icc 1 ⌊X^{3/5}⌋₊`
  have hsub : Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ ⊆
      Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ := by
    intro q hq
    have hq' := Finset.mem_Icc.mp hq
    exact Finset.mem_Icc.mpr ⟨by omega, hq'.2⟩
  have hsum : (∑ q ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊,
      (1 : ℝ) / (q.totient : ℝ)) ≤
      Real.exp (Real.pi ^ 2) * (1 + Real.log ((⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ : ℕ) : ℝ)) := by
    calc (∑ q ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊,
          (1 : ℝ) / (q.totient : ℝ))
        ≤ ∑ q ∈ Finset.Icc 1 ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊, (1 : ℝ) / (q.totient : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun q _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
      _ ≤ Real.exp (Real.pi ^ 2) * (1 + Real.log ((⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ : ℕ) : ℝ)) :=
          Conjectures.Cuts.Taskaa73725cba33a514e91d9b55_aux.sum_inv_totient_le _
  have hLsq : Real.log (X : ℝ) ≤ Real.log (X : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  have h1 : 1 + Real.log ((⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    linarith
  have key : Real.exp (Real.pi ^ 2) * (1 + Real.log ((⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ : ℕ) : ℝ)) ≤
      2 * Real.exp (Real.pi ^ 2) * Real.log (X : ℝ) ^ (2 : ℝ) := by
    calc Real.exp (Real.pi ^ 2) * (1 + Real.log ((⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ : ℕ) : ℝ))
        ≤ Real.exp (Real.pi ^ 2) * (2 * Real.log (X : ℝ) ^ (2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (h1.trans (by linarith)) hE.le
      _ = 2 * Real.exp (Real.pi ^ 2) * Real.log (X : ℝ) ^ (2 : ℝ) := by ring
  calc (∑ x7 ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊,
        if ¬Decidable.decide ((0 : ℕ) < {x8 ∈ x7.primeFactors | X ^ (3 : ℕ) < x8 ^ (10 : ℕ)}.card) = Bool.true then (X : ℝ) / ((x7.totient : ℝ) * Real.log (X : ℝ) ^ (x1 + (2 : ℝ))) else (0 : ℝ))
      ≤ ∑ x7 ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊,
        (X : ℝ) / ((x7.totient : ℝ) * Real.log (X : ℝ) ^ (x1 + (2 : ℝ))) := Finset.sum_le_sum hterm
    _ = (X : ℝ) / Real.log (X : ℝ) ^ (x1 + (2 : ℝ)) *
        ∑ x7 ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊,
          (1 : ℝ) / (x7.totient : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, one_div]
        ring
    _ ≤ (X : ℝ) / Real.log (X : ℝ) ^ (x1 + (2 : ℝ)) *
        (Real.exp (Real.pi ^ 2) * (1 + Real.log ((⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ : ℕ) : ℝ))) := by
        apply mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 2 * Real.exp (Real.pi ^ 2) * (X : ℝ) / Real.log (X : ℝ) ^ x1 := by
        have hL2 : Real.log (X : ℝ) ^ (x1 + (2 : ℝ)) =
            Real.log (X : ℝ) ^ x1 * Real.log (X : ℝ) ^ (2 : ℝ) := Real.rpow_add hLpos x1 2
        rw [hL2, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hLx]
        calc (X : ℝ) * (Real.exp (Real.pi ^ 2) *
              (1 + Real.log ((⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ : ℕ) : ℝ))) * Real.log (X : ℝ) ^ x1
            ≤ (X : ℝ) * (2 * Real.exp (Real.pi ^ 2) * Real.log (X : ℝ) ^ (2 : ℝ)) *
                Real.log (X : ℝ) ^ x1 := by
              apply mul_le_mul_of_nonneg_right _ hLx.le
              exact mul_le_mul_of_nonneg_left key (by positivity)
          _ = 2 * Real.exp (Real.pi ^ 2) * (X : ℝ) *
                (Real.log (X : ℝ) ^ x1 * Real.log (X : ℝ) ^ (2 : ℝ)) := by ring
