import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

namespace Taskebc944e8Aux

private lemma log_le_Le (N : ℕ)
    (hN : ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < N) :
    Real.log (N : ℝ) ≤ ((Nat.log 2 (101 * N / 800) - 2 : ℕ) : ℝ) := by
  set L : ℕ := Nat.log 2 (101 * N / 800)
  have hL70 : 70 ≤ L := by
    apply Nat.le_log_of_pow_le (by norm_num)
    omega
  have hlt : 101 * N / 800 < 2 ^ (L + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) (101 * N / 800)
  have hN_lt : N < 2 ^ (L + 4) := by
    have hpow : 2 ^ (L + 4) = 8 * 2 ^ (L + 1) := by ring
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_le_pow : (N : ℝ) ≤ (2 : ℝ) ^ (L + 4) := by exact_mod_cast le_of_lt hN_lt
  have hlog2 : Real.log 2 ≤ 7 / 10 := le_trans (le_of_lt Real.log_two_lt_d9) (by norm_num)
  have hlogN : Real.log (N : ℝ) ≤ ((L + 4 : ℕ) : ℝ) * Real.log 2 := by
    calc Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (L + 4)) := Real.log_le_log hN_pos hN_le_pow
      _ = ((L + 4 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
  have hLe_eq : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ L)]
    norm_num
  have hL70r : (70 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL70
  have hstep : ((L + 4 : ℕ) : ℝ) * Real.log 2 ≤ ((L : ℝ) + 4) * (7 / 10 : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left hlog2 (by linarith)
  linarith

private lemma sqrt_log_le_div_1000 (N : ℕ)
    (hN : ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < N) :
    1000 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) / 1000 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge : (4000 : ℝ) ^ (6 : ℕ) ≤ (N : ℝ) := by
    have : 4000 ^ 6 ≤ N := by omega
    exact_mod_cast this
  set y : ℝ := (N : ℝ) ^ (1 / 6 : ℝ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hN_pos _
  have hy6 : y ^ (6 : ℕ) = (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]
    norm_num
  have hy_ge : 4000 ≤ y := by
    by_contra hlt
    push Not at hlt
    have hpow : y ^ (6 : ℕ) < (4000 : ℝ) ^ (6 : ℕ) :=
      pow_lt_pow_left₀ hlt (le_of_lt hy_pos) (by norm_num)
    linarith
  have hlogN : Real.log (N : ℝ) = 6 * Real.log y := by
    rw [← hy6, Real.log_pow]
    norm_num
  have hlogy : Real.log y ≤ y := le_trans (Real.log_le_sub_one_of_pos hy_pos) (by linarith)
  have hy3 : y ^ (3 : ℕ) = Real.sqrt (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos), Real.sqrt_eq_rpow]
    norm_num
  have hkey : 1000000 * Real.log (N : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [hlogN, ← hy3]
    have h1 : (4000 : ℝ) ^ (2 : ℕ) * y ≤ y ^ (3 : ℕ) := by
      have h2 : (4000 : ℝ) ^ (2 : ℕ) ≤ y ^ (2 : ℕ) := by nlinarith
      have h3 : y ^ (3 : ℕ) = y ^ (2 : ℕ) * y := by ring
      nlinarith
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hkey (Real.sqrt_nonneg (N : ℝ))
  have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (le_of_lt hN_pos)
  linarith

private lemma bad_le_four_pow (j : ℕ) :
    (∑ f : Fin j → Fin 4, if ∑ i : Fin j, (2 : ℕ) ^ ((f i : ℕ) + 1) < 24 then (1 : ℕ) else 0) ≤ 4 ^ j := by
  calc (∑ f : Fin j → Fin 4, if ∑ i : Fin j, (2 : ℕ) ^ ((f i : ℕ) + 1) < 24 then (1 : ℕ) else 0)
      ≤ ∑ _f : Fin j → Fin 4, (1 : ℕ) := by
        refine Finset.sum_le_sum (fun f _ => ?_)
        split_ifs <;> omega
    _ = 4 ^ j := by simp

private lemma binom_coeff_bound (d : ℕ) (hd7 : 7 ≤ d) (hd10 : d ≤ 10) :
    ∑ r ∈ Finset.Icc 1 d,
      |(Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d| * (16 * (1 / 17 : ℝ) ^ (10 - r)) ≤ 1 / 1000 := by
  have hsub : ∑ r ∈ Finset.Icc 1 d,
      |(Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d| * (16 * (1 / 17 : ℝ) ^ (10 - r)) ≤
    ∑ r ∈ Finset.range (d + 1),
      |(Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d| * (16 * (1 / 17 : ℝ) ^ (10 - r)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => ?_)
    · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
    · exact mul_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
  have hterm : ∀ r ∈ Finset.range (d + 1),
      |(Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d| * (16 * (1 / 17 : ℝ) ^ (10 - r)) =
      (16 * (1 / 17 : ℝ) ^ (10 - d) / (4 / 5 : ℝ) ^ d) *
        ((1 / 5 : ℝ) ^ r * (1 / 17 : ℝ) ^ (d - r) * (Nat.choose d r : ℝ)) := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) d)]
    have habs : |(-1 / 5 : ℝ)| = 1 / 5 := by norm_num
    rw [habs]
    have hexp : 10 - r = (10 - d) + (d - r) := by omega
    rw [hexp, pow_add]
    ring
  have hsum_eq :
      ∑ r ∈ Finset.range (d + 1),
        |(Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d| * (16 * (1 / 17 : ℝ) ^ (10 - r)) =
      16 * (1 / 17 : ℝ) ^ (10 - d) * (11 / 34 : ℝ) ^ d := by
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow]
    have hdiv : (1 / 5 + 1 / 17 : ℝ) ^ d / (4 / 5 : ℝ) ^ d = (11 / 34 : ℝ) ^ d := by
      rw [← div_pow]
      norm_num
    calc (16 * (1 / 17 : ℝ) ^ (10 - d) / (4 / 5 : ℝ) ^ d) * (1 / 5 + 1 / 17 : ℝ) ^ d
        = 16 * (1 / 17 : ℝ) ^ (10 - d) * ((1 / 5 + 1 / 17 : ℝ) ^ d / (4 / 5 : ℝ) ^ d) := by ring
      _ = 16 * (1 / 17 : ℝ) ^ (10 - d) * (11 / 34 : ℝ) ^ d := by rw [hdiv]
  have hfin : 16 * (1 / 17 : ℝ) ^ (10 - d) * (11 / 34 : ℝ) ^ d ≤ 1 / 1000 := by
    interval_cases d <;> norm_num
  linarith

end Taskebc944e8Aux

theorem Conjectures.Cuts.Taskebc944e87b06f3d8d298d8dc : (∀ (x1 x2 : ℕ),   ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x1 →     (7 : ℕ) ≤ x2 →       x2 ≤ (10 : ℕ) →         have x6 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x1 / (800 : ℕ));         have x7 : ℝ := ↑(x6 - (2 : ℕ));         have x8 : ℕ → ℝ := fun (x8 : ℕ) => ↑(x2.choose x8) * (-1 / 5 : ℝ) ^ x8 / (4 / 5 : ℝ) ^ x2;         have x9 : ℕ → ℕ := fun (x9 : ℕ) => ∑ x10 : Fin x9 → Fin (4 : ℕ), if ∑ x11 : Fin x9, (2 : ℕ) ^ (↑(x10 x11) + (1 : ℕ)) < (24 : ℕ) then (1 : ℕ) else (0 : ℕ);         have x10 : ℝ := ∑ x10 ∈ Finset.Icc (1 : ℕ) x2, |x8 x10| * ↑(x9 ((12 : ℕ) - x10)) * ↑x1 * Real.log ↑x1 ^ (2 : ℕ) / x7 ^ ((12 : ℕ) - x10);         x10 + (1000 : ℝ) * √↑x1 * Real.log ↑x1 ≤ ↑x1 / (500 : ℝ)) := by
  intro N d hN hd7 hd10
  dsimp only
  set L : ℕ := Nat.log 2 (101 * N / 800)
  set Le : ℝ := ((L - 2 : ℕ) : ℝ)
  set c : ℕ → ℝ := fun r => (Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d
  set bad : ℕ → ℕ := fun j => ∑ f : Fin j → Fin 4, if ∑ i : Fin j, (2 : ℕ) ^ ((f i : ℕ) + 1) < 24 then (1 : ℕ) else 0
  have hL70 : 70 ≤ L := by
    apply Nat.le_log_of_pow_le (by norm_num)
    omega
  have hLe68 : (68 : ℝ) ≤ Le := by
    dsimp only [Le]
    exact_mod_cast (by omega : 68 ≤ L - 2)
  have hLe_pos : (0 : ℝ) < Le := by linarith
  have hlog_le : Real.log (N : ℝ) ≤ Le := Taskebc944e8Aux.log_le_Le N hN
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hU_le :
      (∑ r ∈ Finset.Icc 1 d, |c r| * (bad (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r)) ≤
      (N : ℝ) / 1000 := by
    have hterm : ∀ r ∈ Finset.Icc 1 d,
        |c r| * (bad (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r) ≤
        (N : ℝ) * (|c r| * (16 * (1 / 17 : ℝ) ^ (10 - r))) := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      have hbad : (bad (12 - r) : ℝ) ≤ (4 : ℝ) ^ (12 - r) := by
        exact_mod_cast Taskebc944e8Aux.bad_le_four_pow (12 - r)
      have hexp : 12 - r = (10 - r) + 2 := by omega
      have h4pow : (4 : ℝ) ^ (12 - r) = 16 * (4 : ℝ) ^ (10 - r) := by
        rw [hexp, pow_add]; ring
      have hLepow : Le ^ (12 - r) = Le ^ (10 - r) * Le ^ 2 := by
        rw [hexp, pow_add]
      have hlogsq : Real.log (N : ℝ) ^ 2 ≤ Le ^ 2 := by nlinarith
      have hratio : (4 : ℝ) ^ (10 - r) / Le ^ (10 - r) ≤ (1 / 17 : ℝ) ^ (10 - r) := by
        rw [← div_pow]
        apply pow_le_pow_left₀ (div_nonneg (by norm_num) (le_of_lt hLe_pos))
        rw [div_le_div_iff₀ hLe_pos (by norm_num : (0 : ℝ) < 17)]
        linarith
      have hfrac : (bad (12 - r) : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r) ≤ 16 * (1 / 17 : ℝ) ^ (10 - r) := by
        rw [hLepow]
        calc (bad (12 - r) : ℝ) * Real.log (N : ℝ) ^ 2 / (Le ^ (10 - r) * Le ^ 2)
            ≤ ((4 : ℝ) ^ (12 - r) * Le ^ 2) / (Le ^ (10 - r) * Le ^ 2) := by
              apply div_le_div_of_nonneg_right _ (mul_nonneg (pow_nonneg (le_of_lt hLe_pos) _) (sq_nonneg _))
              exact mul_le_mul hbad hlogsq (sq_nonneg _) (pow_nonneg (by norm_num) _)
          _ = 16 * ((4 : ℝ) ^ (10 - r) / Le ^ (10 - r)) := by
              rw [h4pow]
              have hLe2_ne : Le ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hLe_pos)
              field_simp [hLe2_ne]
          _ ≤ 16 * (1 / 17 : ℝ) ^ (10 - r) := mul_le_mul_of_nonneg_left hratio (by norm_num)
      calc |c r| * (bad (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r)
          = (N : ℝ) * (|c r| * ((bad (12 - r) : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r))) := by ring
        _ ≤ (N : ℝ) * (|c r| * (16 * (1 / 17 : ℝ) ^ (10 - r))) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
            exact mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)
    calc (∑ r ∈ Finset.Icc 1 d, |c r| * (bad (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r))
        ≤ ∑ r ∈ Finset.Icc 1 d, (N : ℝ) * (|c r| * (16 * (1 / 17 : ℝ) ^ (10 - r))) :=
          Finset.sum_le_sum hterm
      _ = (N : ℝ) * ∑ r ∈ Finset.Icc 1 d, |c r| * (16 * (1 / 17 : ℝ) ^ (10 - r)) := by
          rw [← Finset.mul_sum]
      _ ≤ (N : ℝ) * (1 / 1000) :=
          mul_le_mul_of_nonneg_left (Taskebc944e8Aux.binom_coeff_bound d hd7 hd10) (Nat.cast_nonneg N)
      _ = (N : ℝ) / 1000 := by ring
  have hsqrt := Taskebc944e8Aux.sqrt_log_le_div_1000 N hN
  dsimp only [c, bad] at hU_le
  linarith
