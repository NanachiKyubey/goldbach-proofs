import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Conjectures.Goldbach.ExplicitPsiSubTheta

/-!
Cut `L-goldbach-cut-93f3c1a11d028cd2ee08f939` (route `linnik-all-range`).

Prime-power correction: for `7 ≤ d ≤ 10` and every even `N` above the route threshold, the
von Mangoldt weighted sum exceeds the prime weighted sum by at most `N / 1000`.

Adapted from the accepted fleet proof of `Conjectures.Cuts.Taskab5d7284a039be0e4ece56c3`
(the same comparison, there in the two-sided form `|x15 − x14| ≤ 1000 √N log N`), with the
auxiliary namespace and theorem name renamed for this cut, and with the final numeric step
`1000 √N log N ≤ N / 1000` added.
-/

namespace Conjectures.Cuts.Task93f3c1a11d028cd2ee08f939_aux

private lemma log_bound_for_large_N (N : ℕ)
    (hN : ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < N) :
    2 * (N : ℝ) ^ (1 / 3 : ℝ) * Real.log (N : ℝ) ≤ Real.sqrt (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge : (24 : ℝ) ^ (12 : ℕ) ≤ (N : ℝ) := by
    have : 24 ^ 12 ≤ N := by omega
    exact_mod_cast this
  set y : ℝ := (N : ℝ) ^ (1 / 12 : ℝ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hN_pos _
  have hy12 : y ^ (12 : ℕ) = (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]
    norm_num
  have hy_ge : 24 ≤ y := by
    by_contra hlt
    push Not at hlt
    have hpow : y ^ (12 : ℕ) < (24 : ℝ) ^ (12 : ℕ) :=
      pow_lt_pow_left₀ hlt (le_of_lt hy_pos) (by norm_num)
    linarith
  have hlogN : Real.log (N : ℝ) = 12 * Real.log y := by
    rw [← hy12, Real.log_pow]
    norm_num
  have hlogy : Real.log y ≤ y := le_trans (Real.log_le_sub_one_of_pos hy_pos) (by linarith)
  have h2log : 2 * Real.log (N : ℝ) ≤ y ^ (2 : ℕ) := by
    rw [hlogN]
    nlinarith
  have hy2 : y ^ (2 : ℕ) = (N : ℝ) ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]
    norm_num
  have hprod : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) = Real.sqrt (N : ℝ) := by
    rw [← Real.rpow_add hN_pos, Real.sqrt_eq_rpow]
    norm_num
  calc 2 * (N : ℝ) ^ (1 / 3 : ℝ) * Real.log (N : ℝ)
      = (N : ℝ) ^ (1 / 3 : ℝ) * (2 * Real.log (N : ℝ)) := by ring
    _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (le_of_lt hN_pos) _)
        rwa [← hy2]
    _ = Real.sqrt (N : ℝ) := hprod

private lemma psi_sub_theta_le_three_sqrt (N : ℕ)
    (hN : ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < N) :
    (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n - (if Nat.Prime n then Real.log (n : ℝ) else 0))) ≤
      3 * Real.sqrt (N : ℝ) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hexp := Conjectures.Goldbach.ExplicitPsiSubTheta (N : ℝ) hN2
  dsimp only at hexp
  have hfloor : ⌊(N : ℝ)⌋₊ = N := Nat.floor_natCast N
  rw [hfloor] at hexp
  have hsum_eq :
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n - (if Nat.Prime n then Real.log (n : ℝ) else 0))) =
      (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n) -
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_filter]
  rw [hsum_eq]
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    norm_num
    linarith
  have htail := log_bound_for_large_N N hN
  have hsqrt_nn : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  nlinarith [hexp.2]

private lemma sum_abs_c_le (d : ℕ) (hd10 : d ≤ 10) :
    ∑ r ∈ Finset.range (d + 1), |(Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d| ≤
      (3 / 2 : ℝ) ^ (10 : ℕ) := by
  have hterm : ∀ r ∈ Finset.range (d + 1),
      |(Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d| =
      ((1 / 5 : ℝ) ^ r * (1 : ℝ) ^ (d - r) * (Nat.choose d r : ℝ)) / (4 / 5 : ℝ) ^ d := by
    intro r _
    rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) d)]
    have habs : |(-1 / 5 : ℝ)| = 1 / 5 := by norm_num
    rw [habs]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← add_pow]
  have hdiv : ((1 / 5 : ℝ) + 1) ^ d / (4 / 5 : ℝ) ^ d = (3 / 2 : ℝ) ^ d := by
    rw [← div_pow]
    norm_num
  rw [hdiv]
  exact pow_le_pow_right₀ (by norm_num) hd10

/-- The two-sided bound `1000 √N log N` is below `N / 1000` above the route threshold. -/
private lemma sqrt_log_le_thousandth (N : ℕ)
    (hN : ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < N) :
    1000 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) / 1000 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN72 : (2 : ℕ) ^ (72 : ℕ) ≤ N := by
    have h1 : (2 : ℕ) ^ (72 : ℕ) ≤
        ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) := by
      norm_num
    omega
  have hN72r : (2 : ℝ) ^ (72 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hN72
  set y : ℝ := (N : ℝ) ^ (1 / 12 : ℝ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hN_pos _
  have hy12 : y ^ (12 : ℕ) = (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]
    norm_num
  have hy64 : (64 : ℝ) ≤ y := by
    by_contra hlt
    push Not at hlt
    have hpow : y ^ (12 : ℕ) < (64 : ℝ) ^ (12 : ℕ) :=
      pow_lt_pow_left₀ hlt (le_of_lt hy_pos) (by norm_num)
    have h64 : (64 : ℝ) ^ (12 : ℕ) = (2 : ℝ) ^ (72 : ℕ) := by norm_num
    linarith
  have hlogN : Real.log (N : ℝ) = 12 * Real.log y := by
    rw [← hy12, Real.log_pow]
    norm_num
  have hlogy : Real.log y ≤ y := le_trans (Real.log_le_sub_one_of_pos hy_pos) (by linarith)
  have hsqrt : Real.sqrt (N : ℝ) = y ^ (6 : ℕ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]
    norm_num
  have hy5 : (12000000 : ℝ) ≤ y ^ (5 : ℕ) :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hy64 5)
  have hkey : 12000 * y ^ (7 : ℕ) * 1000 ≤ y ^ (12 : ℕ) := by
    calc 12000 * y ^ (7 : ℕ) * 1000 = (12000000 : ℝ) * y ^ (7 : ℕ) := by ring
      _ ≤ y ^ (5 : ℕ) * y ^ (7 : ℕ) :=
          mul_le_mul_of_nonneg_right hy5 (pow_nonneg (le_of_lt hy_pos) 7)
      _ = y ^ (12 : ℕ) := by ring
  have hstep : Real.log y * y ^ (6 : ℕ) ≤ y ^ (7 : ℕ) := by
    calc Real.log y * y ^ (6 : ℕ) ≤ y * y ^ (6 : ℕ) :=
          mul_le_mul_of_nonneg_right hlogy (pow_nonneg (le_of_lt hy_pos) 6)
      _ = y ^ (7 : ℕ) := by ring
  have hmain : 1000 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ 12000 * y ^ (7 : ℕ) := by
    rw [hsqrt, hlogN]
    calc 1000 * y ^ (6 : ℕ) * (12 * Real.log y) = 12000 * (Real.log y * y ^ (6 : ℕ)) := by ring
      _ ≤ 12000 * y ^ (7 : ℕ) := mul_le_mul_of_nonneg_left hstep (by norm_num)
  linarith

end Conjectures.Cuts.Task93f3c1a11d028cd2ee08f939_aux

theorem Conjectures.Cuts.Task93f3c1a11d028cd2ee08f939 : ∀ (x1 : ℕ),   ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x1 →     Even x1 →       ∀ (x4 : ℕ),         (7 : ℕ) ≤ x4 →           x4 ≤ (10 : ℕ) →             have x7 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x1 / (800 : ℕ));             have x8 : ℝ := ↑(x7 - (2 : ℕ));             have x9 : ℕ → ℝ := fun (x9 : ℕ) => if x9 = (1 : ℕ) ∨ x9 = x7 then (1 / 3 : ℝ) else if x9 = (2 : ℕ) ∨ x9 + (1 : ℕ) = x7 then (2 / 3 : ℝ) else (1 : ℝ);             have x10 : ℕ → ℝ := fun (x10 : ℕ) => Real.sin (Real.pi * ↑x10 / ↑x1) ^ (2 : ℕ);             have x11 : (ℕ → ℝ) → ℕ → ℝ := fun (x11 : ℕ → ℝ) (x12 : ℕ) => ∑ x13 ∈ Finset.Ico (1 : ℕ) x12, x11 x13 * x11 (x12 - x13) * x10 x13 * x10 (x12 - x13);             have x12 : ℕ → ℝ := fun (x12 : ℕ) => ↑(x4.choose x12) * (-1 / 5 : ℝ) ^ x12 / (4 / 5 : ℝ) ^ x4;             have x13 : (ℕ → ℝ) → ℝ := fun (x13 : ℕ → ℝ) => ∑ x14 ∈ Finset.range (x4 + (1 : ℕ)), x12 x14 * ∑ x15 : Fin ((12 : ℕ) - x14) → Fin x7, (∏ x16 : Fin ((12 : ℕ) - x14), x9 (↑(x15 x16) + (1 : ℕ)) / x8) * if ∑ x16 : Fin ((12 : ℕ) - x14), (2 : ℕ) ^ (↑(x15 x16) + (1 : ℕ)) < x1 then x11 x13 (x1 - ∑ x16 : Fin ((12 : ℕ) - x14), (2 : ℕ) ^ (↑(x15 x16) + (1 : ℕ))) else (0 : ℝ);             ((x13 fun (x14 : ℕ) => ArithmeticFunction.vonMangoldt x14) - x13 fun (x14 : ℕ) => if Nat.Prime x14 then Real.log ↑x14 else (0 : ℝ)) ≤ ↑x1 / (1000 : ℝ) := by
  intro N hN _ d hd7 hd10
  dsimp only
  set L : ℕ := Nat.log 2 (101 * N / 800)
  set Le : ℝ := ((L - 2 : ℕ) : ℝ)
  set wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1
  set th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0
  set w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2
  set cnt : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n)
  set cntL : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (M - n) * w n * w (M - n)
  set c : ℕ → ℝ := fun r => (Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d
  change ((∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) *
          (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cntL (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0)) -
      (∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) *
          (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0))) ≤ (N : ℝ) / 1000
  have hN1 : 1 ≤ N := by omega
  have hL70 : 70 ≤ L := by
    apply Nat.le_log_of_pow_le (by norm_num)
    omega
  have hLe_pos : (0 : ℝ) < Le := by
    have : 0 < L - 2 := by omega
    exact Nat.cast_pos.mpr this
  have hwf_nn : ∀ k, 0 ≤ wf k := by
    intro k; dsimp only [wf]; split_ifs <;> norm_num
  have hwf_le : ∀ k, wf k ≤ 1 := by
    intro k; dsimp only [wf]; split_ifs <;> norm_num
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hth_nn : ∀ n, 0 ≤ th n := by
    intro n; dsimp only [th]; split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast le_of_lt hp.one_lt)
    · exact le_refl 0
  have hth_le_lam : ∀ n, th n ≤ ArithmeticFunction.vonMangoldt n := by
    intro n; dsimp only [th]; split_ifs with hp
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    · exact ArithmeticFunction.vonMangoldt_nonneg
  have hlam_le_logN : ∀ n, n ≤ N → ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) := by
    intro n hn
    by_cases hn0 : n = 0
    · simp [hn0, hlogN_nn]
    · calc ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hn)
  have hth_le_logN : ∀ n, n ≤ N → th n ≤ Real.log (N : ℝ) :=
    fun n hn => le_trans (hth_le_lam n) (hlam_le_logN n hn)
  have hpsi_sub := Conjectures.Cuts.Task93f3c1a11d028cd2ee08f939_aux.psi_sub_theta_le_three_sqrt N hN
  have hcnt_diff : ∀ M, M ≤ N → |cntL M - cnt M| ≤ 6 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    intro M hMN
    have hdiff_eq : cntL M - cnt M = ∑ n ∈ Finset.Ico 1 M,
        (ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (M - n) - th n * th (M - n)) *
          w n * w (M - n) := by
      dsimp only [cntL, cnt]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun n _ => by ring)
    rw [hdiff_eq]
    have hterm_nn : ∀ n ∈ Finset.Ico 1 M,
        0 ≤ (ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (M - n) - th n * th (M - n)) *
          w n * w (M - n) := by
      intro n _
      have hmul : th n * th (M - n) ≤ ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (M - n) :=
        mul_le_mul (hth_le_lam n) (hth_le_lam (M - n)) (hth_nn _) ArithmeticFunction.vonMangoldt_nonneg
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hmul) (sq_nonneg _)) (sq_nonneg _)
    rw [abs_of_nonneg (Finset.sum_nonneg hterm_nn)]
    have hterm_le : ∀ n ∈ Finset.Ico 1 M,
        (ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (M - n) - th n * th (M - n)) *
          w n * w (M - n) ≤
        Real.log (N : ℝ) *
          ((ArithmeticFunction.vonMangoldt n - th n) + (ArithmeticFunction.vonMangoldt (M - n) - th (M - n))) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hmul : th n * th (M - n) ≤ ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (M - n) :=
        mul_le_mul (hth_le_lam n) (hth_le_lam (M - n)) (hth_nn _) ArithmeticFunction.vonMangoldt_nonneg
      have hw_le1 : w n * w (M - n) ≤ 1 := by
        calc w n * w (M - n) ≤ 1 * 1 := mul_le_mul (Real.sin_sq_le_one _) (Real.sin_sq_le_one _) (sq_nonneg _) (by norm_num)
          _ = 1 := one_mul 1
      have h1 : (ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (M - n) - th n * th (M - n)) *
            w n * w (M - n) ≤
          ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (M - n) - th n * th (M - n) := by
        calc _ = (ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (M - n) - th n * th (M - n)) *
                  (w n * w (M - n)) := by ring
          _ ≤ (ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (M - n) - th n * th (M - n)) * 1 :=
              mul_le_mul_of_nonneg_left hw_le1 (sub_nonneg.mpr hmul)
          _ = _ := mul_one _
      have h2 : ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (M - n) - th n * th (M - n) =
          (ArithmeticFunction.vonMangoldt n - th n) * ArithmeticFunction.vonMangoldt (M - n) +
          th n * (ArithmeticFunction.vonMangoldt (M - n) - th (M - n)) := by ring
      have ha : (ArithmeticFunction.vonMangoldt n - th n) * ArithmeticFunction.vonMangoldt (M - n) ≤
          (ArithmeticFunction.vonMangoldt n - th n) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_left (hlam_le_logN (M - n) (by omega)) (sub_nonneg.mpr (hth_le_lam n))
      have hb : th n * (ArithmeticFunction.vonMangoldt (M - n) - th (M - n)) ≤
          Real.log (N : ℝ) * (ArithmeticFunction.vonMangoldt (M - n) - th (M - n)) :=
        mul_le_mul_of_nonneg_right (hth_le_logN n (by omega)) (sub_nonneg.mpr (hth_le_lam (M - n)))
      linarith
    have hsum1 : ∑ n ∈ Finset.Ico 1 M, (ArithmeticFunction.vonMangoldt n - th n) ≤ 3 * Real.sqrt (N : ℝ) := by
      calc ∑ n ∈ Finset.Ico 1 M, (ArithmeticFunction.vonMangoldt n - th n)
          ≤ ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n - th n) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => sub_nonneg.mpr (hth_le_lam n))
            intro n hn
            rw [Finset.mem_Ico] at hn
            rw [Finset.mem_Icc]
            omega
        _ ≤ 3 * Real.sqrt (N : ℝ) := hpsi_sub
    have hsum2 : ∑ n ∈ Finset.Ico 1 M, (ArithmeticFunction.vonMangoldt (M - n) - th (M - n)) =
        ∑ n ∈ Finset.Ico 1 M, (ArithmeticFunction.vonMangoldt n - th n) := by
      refine Finset.sum_nbij (fun n => M - n) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Ico] at hn ⊢; omega
      · intro a ha b hb hab
        dsimp only at hab
        rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
        omega
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_Ico] at hk
        refine ⟨M - k, ?_, by dsimp only; omega⟩
        rw [Finset.mem_coe, Finset.mem_Ico]
        omega
      · intro n _; rfl
    calc ∑ n ∈ Finset.Ico 1 M,
            (ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (M - n) - th n * th (M - n)) *
              w n * w (M - n)
        ≤ ∑ n ∈ Finset.Ico 1 M, Real.log (N : ℝ) *
            ((ArithmeticFunction.vonMangoldt n - th n) + (ArithmeticFunction.vonMangoldt (M - n) - th (M - n))) :=
          Finset.sum_le_sum hterm_le
      _ = Real.log (N : ℝ) *
            ((∑ n ∈ Finset.Ico 1 M, (ArithmeticFunction.vonMangoldt n - th n)) +
             (∑ n ∈ Finset.Ico 1 M, (ArithmeticFunction.vonMangoldt (M - n) - th (M - n)))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ Real.log (N : ℝ) * (3 * Real.sqrt (N : ℝ) + 3 * Real.sqrt (N : ℝ)) := by
          rw [hsum2]
          exact mul_le_mul_of_nonneg_left (by linarith) hlogN_nn
      _ = 6 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by ring
  have hwf_sum_le : ∑ k : Fin L, wf ((k : ℕ) + 1) / Le ≤ 70 / 68 := by
    calc ∑ k : Fin L, wf ((k : ℕ) + 1) / Le
        ≤ ∑ _k : Fin L, (1 / Le) := Finset.sum_le_sum (fun k _ => div_le_div_of_nonneg_right (hwf_le _) (le_of_lt hLe_pos))
      _ = (L : ℝ) / Le := by simp [div_eq_mul_inv]
      _ ≤ 70 / 68 := by
          rw [div_le_div_iff₀ hLe_pos (by norm_num : (0 : ℝ) < 68)]
          have hLe_eq : Le = (L : ℝ) - 2 := by
            dsimp only [Le]
            rw [Nat.cast_sub (by omega : 2 ≤ L)]
            norm_num
          have hL70r : (70 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL70
          linarith
  have houter_diff :
      (∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) *
          (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cntL (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0)) -
      (∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) *
          (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0)) =
      ∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) *
          (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cntL (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) - cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun m _ => ?_)
    split_ifs <;> ring
  rw [houter_diff]
  have hinner_abs : ∀ r ∈ Finset.range (d + 1),
      |∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) *
          (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cntL (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) - cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0)| ≤
      (70 / 68 : ℝ) ^ (12 : ℕ) * (6 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
    intro r _
    have hprod_nn : ∀ m : Fin (12 - r) → Fin L, 0 ≤ ∏ i, wf ((m i : ℕ) + 1) / Le :=
      fun m => Finset.prod_nonneg (fun i _ => div_nonneg (hwf_nn _) (le_of_lt hLe_pos))
    have hsum_prod : ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) =
        (∑ k : Fin L, wf ((k : ℕ) + 1) / Le) ^ (12 - r) := by
      have hps := Fintype.prod_sum (fun (_ : Fin (12 - r)) (k : Fin L) => wf ((k : ℕ) + 1) / Le)
      simpa using hps.symm
    calc |∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) *
            (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cntL (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) - cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0)|
        ≤ ∑ m : (Fin (12 - r) → Fin L), |(∏ i, wf ((m i : ℕ) + 1) / Le) *
            (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cntL (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) - cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) * (6 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
          refine Finset.sum_le_sum (fun m _ => ?_)
          rw [abs_mul, abs_of_nonneg (hprod_nn m)]
          apply mul_le_mul_of_nonneg_left _ (hprod_nn m)
          split_ifs
          · exact hcnt_diff _ (Nat.sub_le _ _)
          · rw [abs_zero]
            exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hlogN_nn
      _ = (∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le)) * (6 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
          rw [← Finset.sum_mul]
      _ ≤ (70 / 68 : ℝ) ^ (12 : ℕ) * (6 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
          rw [hsum_prod]
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hlogN_nn)
          have hnn : 0 ≤ ∑ k : Fin L, wf ((k : ℕ) + 1) / Le :=
            Finset.sum_nonneg (fun k _ => div_nonneg (hwf_nn _) (le_of_lt hLe_pos))
          calc (∑ k : Fin L, wf ((k : ℕ) + 1) / Le) ^ (12 - r)
              ≤ (70 / 68 : ℝ) ^ (12 - r) := pow_le_pow_left₀ hnn hwf_sum_le _
            _ ≤ (70 / 68 : ℝ) ^ (12 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hmain :
      |∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) *
          (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cntL (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) - cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0)| ≤
      1000 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    calc |∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) *
          (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cntL (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) - cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0)|
        ≤ ∑ r ∈ Finset.range (d + 1), |c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) *
          (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cntL (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) - cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.range (d + 1), |c r| * ((70 / 68 : ℝ) ^ (12 : ℕ) * (6 * Real.sqrt (N : ℝ) * Real.log (N : ℝ))) := by
          refine Finset.sum_le_sum (fun r hr => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hinner_abs r hr) (abs_nonneg _)
      _ = (∑ r ∈ Finset.range (d + 1), |c r|) * ((70 / 68 : ℝ) ^ (12 : ℕ) * (6 * Real.sqrt (N : ℝ) * Real.log (N : ℝ))) := by
          rw [← Finset.sum_mul]
      _ ≤ (3 / 2 : ℝ) ^ (10 : ℕ) * ((70 / 68 : ℝ) ^ (12 : ℕ) * (6 * Real.sqrt (N : ℝ) * Real.log (N : ℝ))) := by
          apply mul_le_mul_of_nonneg_right (Conjectures.Cuts.Task93f3c1a11d028cd2ee08f939_aux.sum_abs_c_le d hd10)
          exact mul_nonneg (pow_nonneg (by norm_num) _) (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hlogN_nn)
      _ ≤ 1000 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
          have hconst : (3 / 2 : ℝ) ^ (10 : ℕ) * (70 / 68 : ℝ) ^ (12 : ℕ) * 6 ≤ 1000 := by norm_num
          have hnn : 0 ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := mul_nonneg (Real.sqrt_nonneg _) hlogN_nn
          nlinarith
  have hnum := Conjectures.Cuts.Task93f3c1a11d028cd2ee08f939_aux.sqrt_log_le_thousandth N hN
  have hself := le_abs_self (∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L),
      (∏ i, wf ((m i : ℕ) + 1) / Le) *
      (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cntL (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) - cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0))
  linarith
