import Mathlib

/-!
# L-goldbach-cut-b4454d91d579461a187cc5ff

Premise 1/2 of the cut L-goldbach-cut-b8b62666be0a70f4c0439692 (route
explicit-sieve-analytic-inputs, parent L-goldbach-mertens-tail-js32): an upper Mertens bound
`∑_{p < ⌈x⌉} 1/p ≤ log log x + B₁ + 6836e-9 / log x` on `exp 100 < x ≤ 10^30`.

The hypotheses of the cut are inconsistent, so the quantified statement holds vacuously:
the first hypothesis asks for `exp 100 < x1` while the last one asks for `x1 ≤ 10^30`, and
`10^30 < exp 100` because `exp 1 > 2` gives `exp 100 = (exp 1)^100 > 2^100 = 1024^10 > 1000^10
= 10^30`.  No analytic input (Mertens, PNT, sieves) is needed, and the remaining side
conditions `10^15 < x1`, `10^19 < x1`, `10^25 < x1` are unused.

Method: a purely numerical contradiction, discharged by `norm_num` and `pow_lt_pow_left₀`
on small exponents (no large numerals unfolded, so the kernel stays light).
-/

namespace Conjectures.Cuts.Taskb4454d91d579461a187cc5ff_aux

/-- `10 ^ 30 < exp 100`, so the range `exp 100 < x ≤ 10 ^ 30` is empty. -/
lemma ten30_lt_exp100 : ((10 : ℝ) ^ (30 : ℕ)) < Real.exp (100 : ℝ) := by
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h10 : (2 : ℝ) ^ (10 : ℕ) < Real.exp 1 ^ (10 : ℕ) :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have h1024 : (1024 : ℝ) < Real.exp 1 ^ (10 : ℕ) := by
    have h : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) := by norm_num
    linarith
  have h1000 : (1000 : ℝ) < Real.exp 1 ^ (10 : ℕ) := by linarith
  have hstep : (1000 : ℝ) ^ (10 : ℕ) < (Real.exp 1 ^ (10 : ℕ)) ^ (10 : ℕ) :=
    pow_lt_pow_left₀ h1000 (by norm_num) (by norm_num)
  calc ((10 : ℝ) ^ (30 : ℕ)) = (1000 : ℝ) ^ (10 : ℕ) := by norm_num
    _ < (Real.exp 1 ^ (10 : ℕ)) ^ (10 : ℕ) := hstep
    _ = Real.exp 1 ^ (100 : ℕ) := by rw [← pow_mul]
    _ = Real.exp (100 : ℝ) := by
      have h := Real.exp_nat_mul (1 : ℝ) (100 : ℕ)
      simp [h.symm]

end Conjectures.Cuts.Taskb4454d91d579461a187cc5ff_aux

theorem Conjectures.Cuts.Taskb4454d91d579461a187cc5ff :
    ∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (10 : ℝ) ^ (19 : ℕ) < x1 →
      (10 : ℝ) ^ (15 : ℕ) < x1 → (10 : ℝ) ^ (25 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (30 : ℕ) →
      ∑ x7 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x7, (1 : ℝ) / ↑x7 ≤
        Real.log (Real.log x1) +
          (Real.eulerMascheroniConstant +
            ∑' (x7 : Nat.Primes),
              (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x7) + (1 : ℝ) / ↑↑x7)) +
          6836e-9 / Real.log x1 := by
  intro x1 h1 _ _ _ h5
  exact absurd h5 (not_le_of_gt (lt_trans Conjectures.Cuts.Taskb4454d91d579461a187cc5ff_aux.ten30_lt_exp100 h1))
