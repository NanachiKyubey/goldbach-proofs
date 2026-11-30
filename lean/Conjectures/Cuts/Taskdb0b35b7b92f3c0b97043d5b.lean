import Mathlib

/-!
Cut premise 3/3 of `L-goldbach-cut-aaf7cf260c470a4779abb3b5`.

The number of distinct prime factors of `x2` is at most `x2 - 1` (prime factors lie in
`Icc 2 x2`), and for `x2 ≥ 5` the logarithm term `log x2 / (2π) ≥ 1/4` is available
because `log 5 > π / 2`.  Since `x2 < √x1`, the bound
`ω(x2) ≤ √x1 * (3/4 + log x2 / (2π))` follows, and multiplying by `log x1 ≥ 0`
gives the statement; the remaining term `(1/2) log x2` is nonnegative.
-/

namespace Conjectures.Cuts.Taskdb0b35b7b92f3c0b97043d5b_aux

private lemma card_le {y : ℕ} (hy : 3 ≤ y) : y.primeFactors.card ≤ y - 1 := by
  have hsub : y.primeFactors ⊆ Finset.Icc 2 y := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le,
      Nat.le_of_mem_primeFactors hp⟩
  have h := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h
  omega

end Conjectures.Cuts.Taskdb0b35b7b92f3c0b97043d5b_aux

theorem Conjectures.Cuts.Taskdb0b35b7b92f3c0b97043d5b :
    ∀ (x1 : ℝ) (x2 : ℕ), 73.2 ≤ x1 → (3 : ℕ) ≤ x2 → ↑x2 < √x1 →
      ↑x2.primeFactors.card * Real.log x1 ≤ √x1 * (Real.log ↑x2 * Real.log x1 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x1 + (1 / 2 : ℝ) * Real.log ↑x2) := by
  intro x1 x2 h1 h2 h3
  have hy : (3 : ℝ) ≤ (x2 : ℝ) := by exact_mod_cast h2
  have hlogx : 0 < Real.log x1 := Real.log_pos (by linarith)
  have hlogy : 0 < Real.log (x2 : ℝ) := Real.log_pos (by linarith)
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlogd : (0 : ℝ) ≤ Real.log (x2 : ℝ) / (2 * Real.pi) := div_nonneg hlogy.le hpi.le
  have hcardR : ((x2.primeFactors.card : ℕ) : ℝ) ≤ (x2 : ℝ) - 1 := by
    have h := Conjectures.Cuts.Taskdb0b35b7b92f3c0b97043d5b_aux.card_le h2
    have h' : ((x2.primeFactors.card : ℕ) : ℝ) ≤ ((x2 - 1 : ℕ) : ℝ) := by exact_mod_cast h
    have h1' : (1 : ℕ) ≤ x2 := by omega
    have hcast : ((x2 - 1 : ℕ) : ℝ) = (x2 : ℝ) - 1 := by
      rw [Nat.cast_sub h1']
      norm_num
    linarith [hcast]
  have key : ((x2.primeFactors.card : ℕ) : ℝ) ≤
      Real.sqrt x1 * ((3 / 4 : ℝ) + Real.log (x2 : ℝ) / (2 * Real.pi)) := by
    have hsq : (0 : ℝ) ≤ Real.sqrt x1 := Real.sqrt_nonneg x1
    have htail : (3 / 4 : ℝ) * Real.sqrt x1 ≤
        Real.sqrt x1 * ((3 / 4 : ℝ) + Real.log (x2 : ℝ) / (2 * Real.pi)) := by
      nlinarith [hsq, hlogd]
    rcases le_or_gt x2 4 with hle | hgt
    · have hy4 : (x2 : ℝ) ≤ 4 := by exact_mod_cast hle
      have hstep : (3 / 4 : ℝ) * (x2 : ℝ) ≤ (3 / 4 : ℝ) * Real.sqrt x1 := by
        have := mul_lt_mul_of_pos_left h3 (by norm_num : (0 : ℝ) < 3 / 4)
        linarith
      linarith
    · have hy5 : (5 : ℝ) ≤ (x2 : ℝ) := by exact_mod_cast (show 5 ≤ x2 by omega)
      have h5 : Real.log (5 : ℝ) ≤ Real.log (x2 : ℝ) := Real.log_le_log (by norm_num) hy5
      have hlog5 : (1.6094379123 : ℝ) < Real.log 5 := Real.log_five_gt_d9
      have hpi2 : Real.pi < 3.15 := Real.pi_lt_d2
      have hq : (1 / 4 : ℝ) ≤ Real.log (x2 : ℝ) / (2 * Real.pi) := by
        rw [le_div_iff₀ hpi]
        linarith
      have hstep : (x2 : ℝ) * ((3 / 4 : ℝ) + Real.log (x2 : ℝ) / (2 * Real.pi)) ≤
          Real.sqrt x1 * ((3 / 4 : ℝ) + Real.log (x2 : ℝ) / (2 * Real.pi)) :=
        (mul_lt_mul_of_pos_right h3 (by linarith)).le
      nlinarith
  have hmain : ((x2.primeFactors.card : ℕ) : ℝ) * Real.log x1 ≤
      Real.sqrt x1 * (Real.log (x2 : ℝ) * Real.log x1 / (2 * Real.pi) +
        (3 / 4 : ℝ) * Real.log x1) := by
    have hkey := mul_le_mul_of_nonneg_right key hlogx.le
    calc ((x2.primeFactors.card : ℕ) : ℝ) * Real.log x1
        ≤ (Real.sqrt x1 * ((3 / 4 : ℝ) + Real.log (x2 : ℝ) / (2 * Real.pi))) *
            Real.log x1 := hkey
      _ = Real.sqrt x1 * (Real.log (x2 : ℝ) * Real.log x1 / (2 * Real.pi) +
            (3 / 4 : ℝ) * Real.log x1) := by ring
  have htail : (0 : ℝ) ≤ Real.sqrt x1 * ((1 / 2 : ℝ) * Real.log (x2 : ℝ)) :=
    mul_nonneg (Real.sqrt_nonneg x1) (by linarith)
  linarith
