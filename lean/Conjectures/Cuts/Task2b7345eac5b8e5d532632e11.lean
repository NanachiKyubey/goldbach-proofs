import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Filter
open scoped BigOperators

-- For cutoffs at most p cubed, the triangle bound leaves only a logarithm
-- beyond the three quarters power of p to the fourth.

theorem Conjectures.Cuts.Task2b7345eac5b8e5d532632e11 : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, ↑(ArithmeticFunction.vonMangoldt x3) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x3 * x2) * Complex.I); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∃ (x4 : ℕ),       ∀ (x5 : ℕ),         Nat.Prime x5 →           have x7 : ℕ := x5 ^ (2 : ℕ);           x4 ≤ x7 ^ (2 : ℕ) → ∀ (x9 : ℤ), x9.natAbs.Coprime x7 → ∀ (x11 : ℕ), x7 < x11 → x11 ≤ x7 * x5 → ‖x1 x11 (↑x9 / ↑x7)‖ ≤ ↑(x7 ^ (2 : ℕ)) ^ ((3 / 4 : ℝ) + x2)) := by
  intro S ε hε
  have hevent : ∀ᶠ n : ℕ in atTop, ‖Real.log (n : ℝ)‖ ≤ ‖(n : ℝ) ^ ε‖ :=
    tendsto_natCast_atTop_atTop.eventually (isLittleO_log_rpow_atTop hε).eventuallyLE
  obtain ⟨N, hlog⟩ := (eventually_atTop.1 hevent)
  refine ⟨N, ?_⟩
  intro p hp q hN a _ X _ hX
  let B := q ^ 2
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpq : p ≤ q := by
    have hp1 : 1 ≤ p := hp.two_le.trans' (by decide)
    simpa [q, pow_two] using Nat.mul_le_mul_left p hp1
  have hXB : X ≤ B := hX.trans (by simpa [B, pow_two] using Nat.mul_le_mul_left q hpq)
  have hb : (B : ℝ) = (p : ℝ) ^ (4 : ℕ) := by
    dsimp [B, q]
    push_cast
    ring
  have hBpos : (0 : ℝ) < (B : ℝ) := hb.symm ▸ pow_pos hp0 _
  have hThree : ((q * p : ℕ) : ℝ) = (B : ℝ) ^ (3 / 4 : ℝ) := by
    calc
      _ = (p : ℝ) ^ (3 : ℕ) := by simp [q, Nat.cast_mul, pow_succ]
      _ = (p : ℝ) ^ ((4 : ℕ) * (3 / 4 : ℝ)) := by norm_num [Real.rpow_natCast]
      _ = _ := by rw [Real.rpow_natCast_mul hp0.le, hb]
  have hLog : Real.log (B : ℝ) ≤ (B : ℝ) ^ ε := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg B),
      abs_of_nonneg (Real.rpow_nonneg hBpos.le ε)] using hlog B hN
  have hSum : ‖S X ((a : ℝ) / (q : ℝ))‖ ≤ (X : ℝ) * Real.log (B : ℝ) := by
    dsimp only [S]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _m ∈ Finset.range X, Real.log (B : ℝ) := by
        apply Finset.sum_le_sum
        intro m hm
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        apply ArithmeticFunction.vonMangoldt_le_log.trans
        by_cases hm0 : m = 0
        · subst m
          simpa only [Nat.cast_zero, Real.log_zero] using Real.log_natCast_nonneg B
        · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm0)
            (by exact_mod_cast (Finset.mem_range.mp hm).le.trans hXB)
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ (X : ℝ) * Real.log (B : ℝ) := hSum
    _ ≤ (B : ℝ) ^ (3 / 4 : ℝ) * (B : ℝ) ^ ε := by
      have hX' : (X : ℝ) ≤ ((q * p : ℕ) : ℝ) := by exact_mod_cast hX
      exact mul_le_mul (hX'.trans_eq hThree) hLog (Real.log_natCast_nonneg B)
        (Real.rpow_nonneg hBpos.le _)
    _ = _ := (Real.rpow_add hBpos _ _).symm
