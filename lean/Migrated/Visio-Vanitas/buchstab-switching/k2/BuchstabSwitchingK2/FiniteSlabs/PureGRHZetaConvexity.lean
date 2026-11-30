import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import BuchstabSwitchingK2.FiniteSlabs.PureGRHHadamard

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Phragmén–Lindelöf Convexity Bound for `riemannZeta` on `0 ≤ Re(s) ≤ 3 / 2`

Proves 100% axiom-free bounds on `riemannZeta`:
1. `norm_riemannZeta_re_gt_one_le`: `‖riemannZeta s‖ ≤ 1 + 1 / (s.re - 1)` for `1 < s.re`;
   `norm_riemannZeta_re_ge_three_halves`: `‖riemannZeta s‖ ≤ 273 / 100` for `3 / 2 ≤ s.re`;
   `norm_riemannZeta_sub_one_of_re_ge_three`: `‖riemannZeta s - 1‖ ≤ 1 / 4` for `3 ≤ s.re`.
2. `norm_riemannZeta_re_one_le`: Euler–Maclaurin bound `‖riemannZeta (1 + t * I)‖ ≤ 4 + Real.log (|t| + 2)`
   for `1 ≤ |t|` (and `≤ 11 / 2` for `1 / 2 ≤ |t| ≤ 1`).
3. `norm_riemannZeta_re_zero_le`: functional-equation + reflection-formula bound
   `‖riemannZeta (t * I)‖ ≤ (40 / 17) * (|t| + 3) ^ (3 / 5 : ℝ)` for all `t : ℝ`.
4. `norm_riemannZeta_strip_le`: Gaussian three-lines (`PhragmenLindelof.vertical_strip`)
   convexity bound `‖riemannZeta s‖ ≤ (16 / 5) * (|s.im| + 3) ^ ((3 / 5 : ℝ) * (1 - 2 * s.re / 3))`
   for all `0 ≤ s.re ≤ 3 / 2` and `14 ≤ |s.im|`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open Complex Set Filter Topology Metric MeasureTheory
open scoped BigOperators

noncomputable section

/-! ## Section 1: Right Half-Plane Dirichlet Series Bounds (`Re(s) > 1`) -/

private lemma tsum_nat_rpow_tail_le {σ : ℝ} (hσ : 1 < σ) (K : ℕ) (hK : 1 ≤ K) :
    (∑' n : ℕ, ((n + K + 1 : ℕ) : ℝ) ^ (-σ)) ≤ ((K : ℝ) ^ (1 - σ)) / (σ - 1) := by
  have hsum : Summable (fun n : ℕ => ((n + K + 1 : ℕ) : ℝ) ^ (-σ)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).comp_injective fun _ _ h => by lia
  have hstep : ∀ n : ℕ,
      ((n + K + 1 : ℕ) : ℝ) ^ (-σ) ≤
        ∫ t in ((n + K : ℕ) : ℝ)..((n + K + 1 : ℕ) : ℝ), t ^ (-σ) := by
    intro n
    have ha : (0 : ℝ) < ((n + K : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
    have hab : ((n + K : ℕ) : ℝ) ≤ ((n + K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    have hint : IntervalIntegrable (fun t : ℝ => t ^ (-σ)) volume ((n + K : ℕ) : ℝ) ((n + K + 1 : ℕ) : ℝ) :=
      (continuousOn_id.rpow_const fun t ht => Or.inl (by
        rw [Set.uIcc_of_le hab] at ht; exact (lt_of_lt_of_le ha ht.1).ne')).intervalIntegrable
    have hm := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint fun t ht =>
      Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha ht.1) ht.2 (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show ((n + K + 1 : ℕ) : ℝ) - ((n + K : ℕ) : ℝ) = 1 by push_cast; ring, one_mul] at hm
    exact hm
  refine hsum.tsum_le_of_sum_range_le fun N => ?_
  have hsum_int : ∀ m : ℕ,
      ∑ n ∈ Finset.range m, ∫ t in ((n + K : ℕ) : ℝ)..((n + K + 1 : ℕ) : ℝ), t ^ (-σ) =
        ∫ t in (K : ℝ)..((m + K : ℕ) : ℝ), t ^ (-σ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by lia)
      have h1 : (K : ℝ) ≤ ((m + K : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left K m
      have h2 : ((m + K : ℕ) : ℝ) ≤ ((m + K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      have hi1 : IntervalIntegrable (fun t : ℝ => t ^ (-σ)) volume (K : ℝ) ((m + K : ℕ) : ℝ) :=
        (continuousOn_id.rpow_const fun t ht => Or.inl (by
          rw [Set.uIcc_of_le h1] at ht; exact (lt_of_lt_of_le hK_pos ht.1).ne')).intervalIntegrable
      have hi2 : IntervalIntegrable (fun t : ℝ => t ^ (-σ)) volume ((m + K : ℕ) : ℝ) ((m + K + 1 : ℕ) : ℝ) :=
        (continuousOn_id.rpow_const fun t ht => Or.inl (by
          rw [Set.uIcc_of_le h2] at ht; exact (lt_of_lt_of_le (lt_of_lt_of_le hK_pos h1) ht.1).ne')).intervalIntegrable
      have hcast : ((m + 1 + K : ℕ) : ℝ) = ((m + K + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by lia)
  have hKN : (K : ℝ) ≤ ((N + K : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left K N
  have h0 : (0 : ℝ) ∉ Set.uIcc (K : ℝ) ((N + K : ℕ) : ℝ) :=
    Set.notMem_uIcc_of_lt hK_pos (lt_of_lt_of_le hK_pos hKN)
  calc ∑ n ∈ Finset.range N, ((n + K + 1 : ℕ) : ℝ) ^ (-σ)
      ≤ ∑ n ∈ Finset.range N, ∫ t in ((n + K : ℕ) : ℝ)..((n + K + 1 : ℕ) : ℝ), t ^ (-σ) :=
        Finset.sum_le_sum fun n _ => hstep n
    _ = ∫ t in (K : ℝ)..((N + K : ℕ) : ℝ), t ^ (-σ) := hsum_int N
    _ = (((N + K : ℕ) : ℝ) ^ (-σ + 1) - (K : ℝ) ^ (-σ + 1)) / (-σ + 1) :=
        integral_rpow (Or.inr ⟨by linarith, h0⟩)
    _ = ((K : ℝ) ^ (1 - σ) - ((N + K : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
        rw [show -σ + 1 = 1 - σ by ring]
        field_simp [(show 1 - σ ≠ 0 by linarith), (show σ - 1 ≠ 0 by linarith)]; ring
    _ ≤ (K : ℝ) ^ (1 - σ) / (σ - 1) := by
        have hnn : 0 ≤ ((N + K : ℕ) : ℝ) ^ (1 - σ) := Real.rpow_nonneg (by positivity) _
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)

lemma norm_riemannZeta_re_gt_one_le {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ 1 + 1 / (s.re - 1) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  have hsum_r : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-s.re)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).comp_injective fun _ _ h => Nat.succ.inj h
  have hnorm_term : ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ = ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by
    intro n
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [norm_div, norm_one, show ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Real.rpow_neg hn_pos.le, one_div]
  have hsum_c : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖) := by
    simpa only [hnorm_term] using hsum_r
  have hsplit := hsum_r.tsum_eq_zero_add
  calc ‖∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ s‖
      ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ := norm_tsum_le_tsum_norm hsum_c
    _ = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by simp_rw [hnorm_term]
    _ = 1 + ∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (-s.re) := by
        rw [hsplit]; simp
    _ ≤ 1 + (1 : ℝ) ^ (1 - s.re) / (s.re - 1) := by
        linarith [tsum_nat_rpow_tail_le hs 1 le_rfl]
    _ = 1 + 1 / (s.re - 1) := by rw [Real.one_rpow]

lemma norm_riemannZeta_re_ge_three_halves {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖riemannZeta s‖ ≤ 273 / 100 := by
  have hs1 : 1 < s.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  have hsum_r : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).comp_injective fun _ _ h => Nat.succ.inj h
  have hle_t : ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ ≤ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro n
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    rw [norm_div, norm_one, show ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, one_div, ← Real.rpow_neg hn_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hsum_c : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_t hsum_r
  have h3 := hsum_r.sum_add_tsum_nat_add 3
  have htail := tsum_nat_rpow_tail_le (show (1 : ℝ) < 3 / 2 by norm_num) 3 (by norm_num)
  have h2_le : (2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 36 / 100 := by
    rw [Real.rpow_neg zero_le_two]
    have hsq : (100 / 36 : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul zero_le_two]; norm_num
    have hge : (100 / 36 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
      nlinarith [Real.rpow_nonneg zero_le_two (3 / 2 : ℝ)]
    have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 100 / 36) hge
    norm_num at hi ⊢; linarith
  have h3_le : (3 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 20 / 100 := by
    rw [Real.rpow_neg (by norm_num)]
    have hsq : (5 : ℝ) ^ 2 ≤ ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]; norm_num
    have hge : (5 : ℝ) ≤ (3 : ℝ) ^ (3 / 2 : ℝ) := by
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (3 / 2 : ℝ)]
    have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 5) hge
    norm_num at hi ⊢; linarith
  have h3half : (3 : ℝ) ^ (1 - (3 / 2 : ℝ)) ≤ 58 / 100 := by
    rw [show 1 - (3 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow]
    have hge : (100 / 58 : ℝ) ≤ Real.sqrt 3 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 100 / 58) hge
    norm_num at hi ⊢; linarith
  calc ‖∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ s‖
      ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ := norm_tsum_le_tsum_norm hsum_c
    _ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Summable.tsum_le_tsum hle_t hsum_c hsum_r
    _ = (∑ n ∈ Finset.range 3, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) +
        ∑' n : ℕ, ((n + 3 + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← h3]
    _ ≤ (1 + 36 / 100 + 20 / 100) + (58 / 100) / (3 / 2 - 1) := by
        have hfin : ∑ n ∈ Finset.range 3, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
            1 + (2 : ℝ) ^ (-(3 / 2 : ℝ)) + (3 : ℝ) ^ (-(3 / 2 : ℝ)) := by
          norm_num [Finset.sum_range_succ]
        rw [hfin]
        have ht2 : (3 : ℝ) ^ (1 - (3 / 2 : ℝ)) / (3 / 2 - 1) ≤ (58 / 100) / (3 / 2 - 1) :=
          div_le_div_of_nonneg_right h3half (by norm_num)
        linarith
    _ ≤ 273 / 100 := by norm_num

lemma norm_riemannZeta_sub_one_of_re_ge_three {s : ℂ} (hs : 3 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ 1 / 4 := by
  have hs1 : 1 < s.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  have hsum_r : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).comp_injective fun _ _ h => Nat.succ.inj h
  have hle_t : ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ ≤ ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ)) := by
    intro n
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    rw [norm_div, norm_one, show ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, one_div, ← Real.rpow_neg hn_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hsum_c : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ s) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_t hsum_r).of_norm
  rw [hsum_c.tsum_eq_zero_add]
  simp only [CharP.cast_eq_zero, zero_add, one_cpow, div_one, add_sub_cancel_left]
  have hsum_shift_r : Summable (fun n : ℕ => ((n + 1 + 1 : ℕ) : ℝ) ^ (-(3 : ℝ))) :=
    hsum_r.comp_injective fun _ _ h => Nat.succ.inj h
  have hsum_shift_c : Summable (fun n : ℕ => ‖(1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hle_t (n + 1)) hsum_shift_r
  have h2 := hsum_shift_r.sum_add_tsum_nat_add 2
  have htail := tsum_nat_rpow_tail_le (show (1 : ℝ) < 3 by norm_num) 3 (by norm_num)
  calc ‖∑' n : ℕ, (1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖
      ≤ ∑' n : ℕ, ‖(1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ := norm_tsum_le_tsum_norm hsum_shift_c
    _ ≤ ∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (-(3 : ℝ)) :=
        Summable.tsum_le_tsum (fun n => hle_t (n + 1)) hsum_shift_c hsum_shift_r
    _ = (∑ n ∈ Finset.range 2, ((n + 1 + 1 : ℕ) : ℝ) ^ (-(3 : ℝ))) +
        ∑' n : ℕ, ((n + 3 + 1 : ℕ) : ℝ) ^ (-(3 : ℝ)) := by
        rw [← h2]
    _ ≤ ((2 : ℝ) ^ (-(3 : ℝ)) + (3 : ℝ) ^ (-(3 : ℝ))) + (3 : ℝ) ^ (1 - (3 : ℝ)) / (3 - 1) := by
        have hfin : ∑ n ∈ Finset.range 2, ((n + 1 + 1 : ℕ) : ℝ) ^ (-(3 : ℝ)) =
            (2 : ℝ) ^ (-(3 : ℝ)) + (3 : ℝ) ^ (-(3 : ℝ)) := by
          norm_num [Finset.sum_range_succ]
        rw [hfin]; linarith
    _ ≤ 1 / 4 := by
        have h2p : (2 : ℝ) ^ (-(3 : ℝ)) = 1 / 8 := by
          rw [Real.rpow_neg zero_le_two, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
        have h3p : (3 : ℝ) ^ (-(3 : ℝ)) = 1 / 27 := by
          rw [Real.rpow_neg (by norm_num), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
        have h3m2 : (3 : ℝ) ^ (1 - (3 : ℝ)) = 1 / 9 := by
          rw [show (1 - (3 : ℝ)) = -(2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
        rw [h2p, h3p, h3m2]; norm_num

lemma norm_riemannZeta_re_ge_three {s : ℂ} (hs : 3 ≤ s.re) :
    ‖riemannZeta s‖ ≤ 5 / 4 := by
  have h := norm_riemannZeta_sub_one_of_re_ge_three hs
  have htri := norm_add_le (riemannZeta s - 1) 1
  simp only [sub_add_cancel, norm_one] at htri
  linarith

lemma three_quarters_le_re_riemannZeta_of_re_ge_three {s : ℂ} (hs : 3 ≤ s.re) :
    (3 / 4 : ℝ) ≤ (riemannZeta s).re := by
  have h := norm_riemannZeta_sub_one_of_re_ge_three hs
  have hre := (Complex.abs_re_le_norm (riemannZeta s - 1)).trans h
  simp only [sub_re, one_re, abs_le] at hre
  linarith

/-! ## Section 2: Euler–Maclaurin Bound on `Re(s) = 1` -/

private def emEint (w : ℂ) (k : ℕ) : ℂ :=
  ∫ x in ((k + 1 : ℕ) : ℝ)..(((k + 1 : ℕ) : ℝ) + 1),
    ((x : ℂ) ^ (-w) - ((((k + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) ^ (-w))

private def emFk (w : ℂ) (k : ℕ) : ℂ :=
  (((k + 1 : ℕ) : ℂ) ^ (1 - w) - ((k + 2 : ℕ) : ℂ) ^ (1 - w)) -
    (w - 1) * ((k + 2 : ℕ) : ℂ) ^ (-w)

private lemma emFk_eq (w : ℂ) (k : ℕ) : emFk w k = (w - 1) * emEint w k := by
  by_cases hw1 : w = 1
  · subst hw1; simp [emFk, emEint]
  set a : ℝ := ((k + 1 : ℕ) : ℝ)
  have ha : 0 < a := by positivity
  have h0 : (0 : ℝ) ∉ Set.uIcc a (a + 1) := Set.notMem_uIcc_of_lt ha (by linarith)
  have hr : -w ≠ -1 := fun h => hw1 (by linear_combination -h)
  have hint1 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-w)) volume a (a + 1) :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr h0)
  dsimp only [emFk, emEint]
  change (((k + 1 : ℕ) : ℂ) ^ (1 - w) - ((k + 2 : ℕ) : ℂ) ^ (1 - w)) -
      (w - 1) * ((k + 2 : ℕ) : ℂ) ^ (-w) =
    (w - 1) * ∫ x in a..(a + 1), ((x : ℂ) ^ (-w) - ((a + 1 : ℝ) : ℂ) ^ (-w))
  rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const,
    integral_cpow (Or.inr ⟨hr, h0⟩), intervalIntegral.integral_const, Complex.real_smul]
  have hca : (a : ℂ) = ((k + 1 : ℕ) : ℂ) := Complex.ofReal_natCast (k + 1)
  have hcb : ((a + 1 : ℝ) : ℂ) = ((k + 2 : ℕ) : ℂ) := by simp [a]; ring
  have hexp : -w + 1 = 1 - w := by ring
  have h1mw : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
  have hlen : ((a + 1 - a : ℝ) : ℂ) = 1 := by push_cast; ring
  rw [hexp, hca, hcb, hlen]
  set A : ℂ := ((k + 1 : ℕ) : ℂ) ^ (1 - w)
  set B : ℂ := ((k + 2 : ℕ) : ℂ) ^ (1 - w)
  set C : ℂ := ((k + 2 : ℕ) : ℂ) ^ (-w)
  field_simp [h1mw]; ring

private lemma norm_emEint_le {w : ℂ} (hw : 0 < w.re) (k : ℕ) :
    ‖emEint w k‖ ≤ ‖w‖ * ((k + 1 : ℕ) : ℝ) ^ (-w.re - 1) := by
  set a : ℝ := ((k + 1 : ℕ) : ℝ)
  have ha : 0 < a := by positivity
  have hC : ∀ x ∈ Set.uIoc a (a + 1),
      ‖(x : ℂ) ^ (-w) - ((a + 1 : ℝ) : ℂ) ^ (-w)‖ ≤ ‖w‖ * a ^ (-w.re - 1) := by
    intro x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1.le
    have h0 : (0 : ℝ) ∉ Set.uIcc x (a + 1) := Set.notMem_uIcc_of_lt hxpos (by linarith [hx.2])
    have hint : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (-w - 1)) volume x (a + 1) :=
      intervalIntegral.intervalIntegrable_cpow (Or.inr h0)
    have hderiv : ∀ t ∈ Set.uIcc x (a + 1),
        HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-w)) ((-w) * (t : ℂ) ^ (-w - 1)) t := by
      intro t ht
      rw [Set.uIcc_of_le hx.2] at ht
      have htpos : 0 < t := lt_of_lt_of_le hxpos ht.1
      have h1 : HasDerivAt (fun z : ℂ => z ^ (-w)) ((-w) * (t : ℂ) ^ (-w - 1)) (t : ℂ) := by
        simpa [mul_one] using (hasDerivAt_id (t : ℂ)).cpow_const (c := -w) (Or.inl (by simp [htpos]))
      exact h1.comp_ofReal
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint.const_mul (-w))
    have heq : (x : ℂ) ^ (-w) - ((a + 1 : ℝ) : ℂ) ^ (-w) =
        w * ∫ t in x..(a + 1), (t : ℂ) ^ (-w - 1) := by
      rw [intervalIntegral.integral_const_mul] at hftc
      linear_combination hftc
    rw [heq, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hpt : ∀ t ∈ Set.uIoc x (a + 1), ‖(t : ℂ) ^ (-w - 1)‖ ≤ a ^ (-w.re - 1) := by
      intro t ht
      rw [Set.uIoc_of_le hx.2] at ht
      have hta : a ≤ t := le_trans hx.1.le ht.1.le
      have htpos : 0 < t := lt_of_lt_of_le ha hta
      rw [Complex.norm_cpow_eq_rpow_re_of_pos htpos, sub_re, neg_re, one_re]
      exact Real.rpow_le_rpow_of_nonpos ha hta (by linarith)
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |a + 1 - x| ≤ 1 := by rw [abs_of_nonneg (by linarith [hx.2])]; linarith [hx.1]
    exact hb.trans (by nlinarith [Real.rpow_nonneg ha.le (-w.re - 1)])
  dsimp only [emEint]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hC
  rw [show a + 1 - a = 1 by ring, abs_one, mul_one] at hb
  exact hb

private lemma summable_emEint {w : ℂ} (hw : 0 < w.re) : Summable (emEint w) := by
  refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_emEint_le hw) ?_).of_norm
  exact ((Real.summable_nat_rpow.mpr (by linarith)).comp_injective
    fun _ _ h => Nat.succ.inj h).mul_left ‖w‖

private lemma riemannZeta₁_eq_emGz {w : ℂ} (hw : 0 < w.re) :
    riemannZeta₁ w = w - ∑' k : ℕ, emFk w k := by
  have hFk_norm : ∀ {z : ℂ}, 0 < z.re → ∀ k : ℕ,
      ‖emFk z k‖ ≤ ‖z - 1‖ * ‖z‖ * ((k + 1 : ℕ) : ℝ) ^ (-z.re - 1) := fun hz k => by
    rw [emFk_eq, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_emEint_le hz k) (norm_nonneg _)
  have hFk_sum : ∀ {z : ℂ}, 0 < z.re → Summable (emFk z) := fun hz =>
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hFk_norm hz)
      (((Real.summable_nat_rpow.mpr (by linarith)).comp_injective
        fun _ _ h => Nat.succ.inj h).mul_left _)).of_norm
  let Gz : ℂ → ℂ := fun z => z - ∑' k : ℕ, emFk z k
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hGz_diff : DifferentiableOn ℂ Gz {z : ℂ | 0 < z.re} := by
    intro s0 hs0
    have hs0' : 0 < s0.re := hs0
    let U : Set ℂ := {z : ℂ | s0.re / 2 < z.re} ∩ ball 0 (‖s0‖ + 1)
    have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball
    have hs0U : s0 ∈ U := ⟨by show s0.re / 2 < s0.re; linarith, by simp⟩
    have htsum_diff : DifferentiableOn ℂ (fun z => ∑' k : ℕ, emFk z k) U := by
      refine Complex.differentiableOn_tsum_of_summable_norm
        (u := fun k : ℕ => ((‖s0‖ + 2) * (‖s0‖ + 1)) * ((k + 1 : ℕ) : ℝ) ^ (-(s0.re / 2) - 1))
        (((Real.summable_nat_rpow.mpr (by linarith)).comp_injective
          fun _ _ h => Nat.succ.inj h).mul_left _) ?_ hUo ?_
      · intro k z _
        refine DifferentiableAt.differentiableWithinAt ?_
        dsimp only [emFk]
        have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hk2 : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
        exact (((differentiableAt_const (1 : ℂ)).fun_sub differentiableAt_id).const_cpow (Or.inl hk1)
          |>.fun_sub (((differentiableAt_const (1 : ℂ)).fun_sub differentiableAt_id).const_cpow (Or.inl hk2)))
          |>.fun_sub ((differentiableAt_id.sub_const 1).fun_mul
            (differentiableAt_id.fun_neg.const_cpow (Or.inl hk2)))
      · intro k z hz
        have h1 : s0.re / 2 < z.re := hz.1
        have h2 : ‖z‖ < ‖s0‖ + 1 := by simpa using hz.2
        have hz1 : ‖z - 1‖ ≤ ‖s0‖ + 2 := by
          have := norm_sub_le z 1; rw [norm_one] at this; linarith
        refine (hFk_norm (by linarith) k).trans ?_
        exact mul_le_mul (mul_le_mul hz1 h2.le (norm_nonneg _) (by positivity))
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos k) (by linarith))
          (Real.rpow_nonneg (by positivity) _) (by positivity)
    exact differentiableWithinAt_id.fun_sub
      (htsum_diff.differentiableAt (hUo.mem_nhds hs0U)).differentiableWithinAt
  have h1_an : AnalyticOnNhd ℂ riemannZeta₁ {z : ℂ | 0 < z.re} :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hU
  have h2_an : AnalyticOnNhd ℂ Gz {z : ℂ | 0 < z.re} := hGz_diff.analyticOnNhd hU
  have hev : riemannZeta₁ =ᶠ[𝓝 (2 : ℂ)] Gz := by
    have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    have hz_ne1 : z ≠ 1 := fun h => by rw [h, one_re] at hz; exact lt_irrefl 1 hz
    have hzeta1 : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz_ne1, mul_inv_cancel_left₀ (sub_ne_zero.mpr hz_ne1)]
    rw [hzeta1, zeta_eq_tsum_one_div_nat_add_one_cpow hz]
    have hsum_z : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ z) := by
      have hs' := Real.summable_nat_rpow.mpr (show -z.re < -1 by linarith)
      refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        (hs'.comp_injective fun _ _ h => Nat.succ.inj h)).of_norm
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      dsimp only [Function.comp_apply]
      rw [norm_div, norm_one, show ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Real.rpow_neg hn_pos.le, one_div]
    have ht_z := ((hsum_z.hasSum.tendsto_sum_nat).const_mul (z - 1)).comp (tendsto_add_atTop_nat 1)
    have ht_F := (tendsto_const_nhds (x := z)).sub ((hFk_sum (by linarith)).hasSum.tendsto_sum_nat)
    have hpart : ∀ M : ℕ,
        (z - ∑ k ∈ Finset.range M, emFk z k) - ((M + 1 : ℕ) : ℂ) ^ (1 - z) =
          (z - 1) * ∑ n ∈ Finset.range (M + 1), 1 / ((n : ℂ) + 1) ^ z := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ _ (M + 1)]
        have hc1 : ((M + 1 + 1 : ℕ) : ℂ) = ((M + 2 : ℕ) : ℂ) := rfl
        have hc2 : (((M + 1 : ℕ) : ℂ) + 1) = ((M + 2 : ℕ) : ℂ) := by push_cast; ring
        rw [hc1, hc2, one_div, ← Complex.cpow_neg, show emFk z M =
          (((M + 1 : ℕ) : ℂ) ^ (1 - z) - ((M + 2 : ℕ) : ℂ) ^ (1 - z)) -
            (z - 1) * ((M + 2 : ℕ) : ℂ) ^ (-z) from rfl]
        linear_combination ih
    have ht_rem : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℂ) ^ (1 - z)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (-(z.re - 1))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (show 0 < z.re - 1 by linarith)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      exact h1.congr fun M => by
        have hm : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm, sub_re, one_re]
        congr 1; ring
    have ht_eq : Tendsto (fun M : ℕ => (z - 1) * ∑ n ∈ Finset.range (M + 1), 1 / ((n : ℂ) + 1) ^ z)
        atTop (𝓝 (Gz z)) := by
      have hs := ht_F.sub ht_rem
      rw [sub_zero] at hs
      exact hs.congr fun M => hpart M
    exact tendsto_nhds_unique ht_z ht_eq
  have hconn : IsPreconnected {z : ℂ | 0 < z.re} :=
    (convex_halfSpace_re_gt 0).isPreconnected
  exact h1_an.eqOn_of_preconnected_of_eventuallyEq h2_an hconn (by norm_num : (0 : ℝ) < (2 : ℂ).re) hev hw

lemma norm_riemannZeta_re_one_le {t : ℝ} (ht : 1 / 2 ≤ |t|) :
    ‖riemannZeta (1 + (t : ℂ) * I)‖ ≤ 3 + 1 / |t| + Real.log (|t| + 2) := by
  set w : ℂ := 1 + (t : ℂ) * I
  have hw_re : w.re = 1 := by simp [w]
  have hw_ne1 : w ≠ 1 := fun h => by
    have him := congrArg Complex.im h; simp [w] at him; rw [him, abs_zero] at ht; linarith
  have hw1_ne : w - 1 ≠ 0 := sub_ne_zero.mpr hw_ne1
  have hw1_norm : ‖w - 1‖ = |t| := by
    rw [show w - 1 = (t : ℂ) * I by dsimp [w]; ring, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hw_norm : ‖w‖ ≤ 1 + |t| := by
    dsimp [w]; exact (norm_add_le _ _).trans_eq (by simp [Complex.norm_real])
  have hgz := riemannZeta₁_eq_emGz (w := w) (by linarith)
  have hz1 : riemannZeta₁ w = (w - 1) * riemannZeta w := by
    rw [riemannZeta_eq_inv_sub_mul hw_ne1, mul_inv_cancel_left₀ hw1_ne]
  have hsumE := summable_emEint (w := w) (by linarith)
  have htsum_F : ∑' k : ℕ, emFk w k = (w - 1) * ∑' k : ℕ, emEint w k := by
    simp_rw [emFk_eq]; exact tsum_mul_left
  have hzw : riemannZeta w = w / (w - 1) - ∑' k : ℕ, emEint w k := by
    have h : (w - 1) * riemannZeta w = (w - 1) * (w / (w - 1) - ∑' k : ℕ, emEint w k) := by
      rw [← hz1, hgz, htsum_F]; field_simp [hw1_ne]
    exact mul_left_cancel₀ hw1_ne h
  let N : ℕ := Nat.ceil |t|
  have hN_pos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have hle : |t| ≤ (N : ℝ) := Nat.le_ceil |t|; rw [h0, Nat.cast_zero] at hle; linarith)
  have hN_ge : |t| ≤ (N : ℝ) := Nat.le_ceil |t|
  have hN_lt : (N : ℝ) < |t| + 1 := Nat.ceil_lt_add_one (abs_nonneg t)
  rw [← hsumE.sum_add_tsum_nat_add N] at hzw
  have htel : ∑ k ∈ Finset.range N, emEint w k =
      ((1 : ℂ) - ((N + 1 : ℕ) : ℂ) ^ (1 - w)) / (w - 1) -
        ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℂ) ^ (-w) := by
    have hmul : (w - 1) * ∑ k ∈ Finset.range N, emEint w k =
        ((1 : ℂ) - ((N + 1 : ℕ) : ℂ) ^ (1 - w)) -
          (w - 1) * ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℂ) ^ (-w) := by
      rw [Finset.mul_sum]
      simp_rw [← emFk_eq]
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ _ m, mul_add]
        have hc : ((m + 1 + 1 : ℕ) : ℂ) = ((m + 2 : ℕ) : ℂ) := rfl
        rw [hc, show emFk w m = (((m + 1 : ℕ) : ℂ) ^ (1 - w) - ((m + 2 : ℕ) : ℂ) ^ (1 - w)) -
          (w - 1) * ((m + 2 : ℕ) : ℂ) ^ (-w) from rfl]
        linear_combination ih
    have h2 : (w - 1) * ∑ k ∈ Finset.range N, emEint w k =
        (w - 1) * (((1 : ℂ) - ((N + 1 : ℕ) : ℂ) ^ (1 - w)) / (w - 1) -
          ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℂ) ^ (-w)) := by
      rw [hmul]; field_simp [hw1_ne]
    exact mul_left_cancel₀ hw1_ne h2
  have hzw2 : riemannZeta w =
      1 + ((N + 1 : ℕ) : ℂ) ^ (1 - w) / (w - 1) +
        (∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℂ) ^ (-w)) -
        ∑' k : ℕ, emEint w (k + N) := by
    rw [hzw, htel]; field_simp [hw1_ne]; ring
  rw [hzw2]
  have hb1 : ‖((N + 1 : ℕ) : ℂ) ^ (1 - w) / (w - 1)‖ = 1 / |t| := by
    rw [norm_div, hw1_norm, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp [hw_re]
  have hb2 : ‖∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℂ) ^ (-w)‖ ≤ Real.log (|t| + 2) := by
    have hstep : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ)⁻¹ ≤ ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x⁻¹ := by
      intro k
      have ha : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hab : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      have hint : IntervalIntegrable (fun x : ℝ => x⁻¹) volume ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) :=
        (continuousOn_inv₀.mono fun x hx => by
          rw [Set.uIcc_of_le hab] at hx; exact (lt_of_lt_of_le ha hx.1).ne').intervalIntegrable
      have hm := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint fun x hx =>
        inv_anti₀ (lt_of_lt_of_le ha hx.1) hx.2
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 by push_cast; ring, one_mul] at hm
      exact hm
    have hsum_int : ∀ m : ℕ,
        ∑ k ∈ Finset.range m, ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x⁻¹ =
          ∫ x in (1 : ℝ)..((m + 1 : ℕ) : ℝ), x⁻¹ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have h2 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
        have hi1 : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 1 ((m + 1 : ℕ) : ℝ) :=
          (continuousOn_inv₀.mono fun x hx => by
            rw [Set.uIcc_of_le h1] at hx; exact (lt_of_lt_of_le zero_lt_one hx.1).ne').intervalIntegrable
        have hi2 : IntervalIntegrable (fun x : ℝ => x⁻¹) volume ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ) :=
          (continuousOn_inv₀.mono fun x hx => by
            rw [Set.uIcc_of_le h2] at hx; exact (lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one h1) hx.1).ne').intervalIntegrable
        exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) ((N + 1 : ℕ) : ℝ) :=
      Set.notMem_uIcc_of_lt zero_lt_one (by exact_mod_cast Nat.succ_pos N)
    calc ‖∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℂ) ^ (-w)‖
        ≤ ∑ k ∈ Finset.range N, ‖((k + 2 : ℕ) : ℂ) ^ (-w)‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
            neg_re, hw_re, Real.rpow_neg_one]
      _ ≤ ∑ k ∈ Finset.range N, ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x⁻¹ :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), x⁻¹ := hsum_int N
      _ = Real.log (((N + 1 : ℕ) : ℝ) / 1) := integral_inv_of_pos zero_lt_one (by positivity)
      _ ≤ Real.log (|t| + 2) := by
          rw [div_one]; exact Real.log_le_log (by positivity) (by push_cast; linarith)
  have hb3 : ‖∑' k : ℕ, emEint w (k + N)‖ ≤ 2 := by
    have hsum_tail_r : Summable (fun k : ℕ => ‖w‖ * ((k + N + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) :=
      ((Real.summable_nat_rpow.mpr (by norm_num)).comp_injective fun _ _ h => by lia).mul_left _
    have hpt : ∀ k : ℕ, ‖emEint w (k + N)‖ ≤ ‖w‖ * ((k + N + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) := fun k => by
      have h := norm_emEint_le (w := w) (by linarith) (k + N)
      rw [hw_re] at h; norm_num at h ⊢; exact h
    have hsum_c : Summable (fun k : ℕ => ‖emEint w (k + N)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hsum_tail_r
    have htail := tsum_nat_rpow_tail_le (show (1 : ℝ) < 2 by norm_num) N hN_pos
    have hN_inv : (N : ℝ) ^ (1 - (2 : ℝ)) = (N : ℝ)⁻¹ := by
      rw [show (1 - (2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
    calc ‖∑' k : ℕ, emEint w (k + N)‖
        ≤ ∑' k : ℕ, ‖emEint w (k + N)‖ := norm_tsum_le_tsum_norm hsum_c
      _ ≤ ∑' k : ℕ, ‖w‖ * ((k + N + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
          Summable.tsum_le_tsum hpt hsum_c hsum_tail_r
      _ = ‖w‖ * ∑' k : ℕ, ((k + N + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) := tsum_mul_left
      _ ≤ ‖w‖ * ((N : ℝ) ^ (1 - (2 : ℝ)) / (2 - 1)) :=
          mul_le_mul_of_nonneg_left htail (norm_nonneg _)
      _ = ‖w‖ / (N : ℝ) := by rw [hN_inv, show (2 : ℝ) - 1 = 1 by norm_num, div_one, div_eq_mul_inv]
      _ ≤ (1 + |t|) / (N : ℝ) := div_le_div_of_nonneg_right hw_norm (by positivity)
      _ ≤ 2 := by
          rw [div_le_iff₀ (by exact_mod_cast hN_pos : (0 : ℝ) < (N : ℝ))]
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
          linarith
  have t1 := norm_sub_le (1 + ((N + 1 : ℕ) : ℂ) ^ (1 - w) / (w - 1) +
    ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℂ) ^ (-w)) (∑' k : ℕ, emEint w (k + N))
  have t2 := norm_add_le (1 + ((N + 1 : ℕ) : ℂ) ^ (1 - w) / (w - 1))
    (∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℂ) ^ (-w))
  have t3 := norm_add_le (1 : ℂ) (((N + 1 : ℕ) : ℂ) ^ (1 - w) / (w - 1))
  rw [norm_one] at t3
  linarith

/-! ## Section 3: Functional-Equation Bound on `Re(s) = 0` -/

private lemma norm_Gamma_le_real_Gamma {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs]
  unfold Complex.GammaIntegral
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hxpos : 0 < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hxpos, sub_re, one_re]

private lemma norm_Gamma_one_sub_mul_sin_le (t : ℝ) :
    ‖Complex.Gamma (1 - (t : ℂ) * I) * Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * I) / 2)‖ ≤
      Real.sqrt (Real.pi * |t| / 2) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  have hit_ne : (t : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0) I_ne_zero
  have hconj : starRingEnd ℂ (1 - (t : ℂ) * I) = 1 + (t : ℂ) * I := by
    simp [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hGprod : Complex.Gamma (1 - (t : ℂ) * I) * Complex.Gamma (1 + (t : ℂ) * I) =
      ((Real.pi * t / Real.sinh (Real.pi * t) : ℝ) : ℂ) := by
    have h1 := Complex.Gamma_add_one ((t : ℂ) * I) hit_ne
    rw [add_comm] at h1
    have h2 := Complex.Gamma_mul_Gamma_one_sub ((t : ℂ) * I)
    have hsin : Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * I)) = ((Real.sinh (Real.pi * t) : ℝ) : ℂ) * I := by
      rw [show (Real.pi : ℂ) * ((t : ℂ) * I) = ((Real.pi * t : ℝ) : ℂ) * I by push_cast; ring,
        Complex.sin_mul_I, ← Complex.ofReal_sinh]
    have hsinh_ne_r : ∀ u : ℝ, u ≠ 0 → Real.sinh u ≠ 0 := fun u hu h => by
      rw [Real.sinh_eq] at h
      have he : Real.exp u = Real.exp (-u) := by linarith
      have hu0 := Real.exp_injective he
      exact hu (by linarith)
    have hsh_ne : ((Real.sinh (Real.pi * t) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hsinh_ne_r _ (mul_ne_zero Real.pi_ne_zero ht0))
    calc Complex.Gamma (1 - (t : ℂ) * I) * Complex.Gamma (1 + (t : ℂ) * I)
        = (t : ℂ) * I * (Complex.Gamma ((t : ℂ) * I) * Complex.Gamma (1 - (t : ℂ) * I)) := by
          rw [h1]; ring
      _ = (t : ℂ) * I * ((Real.pi : ℂ) / (((Real.sinh (Real.pi * t) : ℝ) : ℂ) * I)) := by
          rw [h2, hsin]
      _ = ((Real.pi * t / Real.sinh (Real.pi * t) : ℝ) : ℂ) := by
          push_cast; field_simp [I_ne_zero, hsh_ne]
  have hGsq : ‖Complex.Gamma (1 - (t : ℂ) * I)‖ ^ 2 = Real.pi * t / Real.sinh (Real.pi * t) := by
    have hnorm := congrArg Complex.re (show Complex.Gamma (1 - (t : ℂ) * I) *
        starRingEnd ℂ (Complex.Gamma (1 - (t : ℂ) * I)) =
        ((Real.pi * t / Real.sinh (Real.pi * t) : ℝ) : ℂ) by
      rw [← Complex.Gamma_conj, hconj]; exact hGprod)
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hnorm
    exact hnorm
  have hsin_norm : ‖Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * I) / 2)‖ = |Real.sinh (Real.pi * t / 2)| := by
    rw [show (Real.pi : ℂ) * ((t : ℂ) * I) / 2 = ((Real.pi * t / 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.sin_mul_I, ← Complex.ofReal_sinh, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  have hsq_le : ‖Complex.Gamma (1 - (t : ℂ) * I) * Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * I) / 2)‖ ^ 2 ≤
      Real.pi * |t| / 2 := by
    rw [norm_mul, mul_pow, hGsq, hsin_norm, sq_abs]
    have h2 : Real.sinh (Real.pi * t) = 2 * Real.sinh (Real.pi * t / 2) * Real.cosh (Real.pi * t / 2) := by
      conv_lhs => rw [show Real.pi * t = 2 * (Real.pi * t / 2) by ring]
      exact Real.sinh_two_mul _
    have hsh_ne : Real.sinh (Real.pi * t / 2) ≠ 0 := by
      intro h
      have hu : Real.pi * t / 2 ≠ 0 := div_ne_zero (mul_ne_zero Real.pi_ne_zero ht0) two_ne_zero
      rw [Real.sinh_eq] at h
      have he : Real.exp (Real.pi * t / 2) = Real.exp (-(Real.pi * t / 2)) := by linarith
      have hu0 := Real.exp_injective he
      exact hu (by linarith)
    have hch_pos : 0 < Real.cosh (Real.pi * t / 2) := Real.cosh_pos _
    have hquot : Real.pi * t / Real.sinh (Real.pi * t) * Real.sinh (Real.pi * t / 2) ^ 2 =
        (Real.pi / 2) * (t * Real.sinh (Real.pi * t / 2) / Real.cosh (Real.pi * t / 2)) := by
      rw [h2]; field_simp [hsh_ne, hch_pos.ne']
    rw [hquot]
    have hts : t * Real.sinh (Real.pi * t / 2) ≤ |t| * Real.cosh (Real.pi * t / 2) := by
      have habs : |Real.sinh (Real.pi * t / 2)| ≤ Real.cosh (Real.pi * t / 2) := by
        rw [abs_le]
        have h1 : Real.exp (Real.pi * t / 2) > 0 := Real.exp_pos _
        have h2 : Real.exp (-(Real.pi * t / 2)) > 0 := Real.exp_pos _
        rw [Real.sinh_eq, Real.cosh_eq]; constructor <;> linarith
      calc t * Real.sinh (Real.pi * t / 2)
          ≤ |t * Real.sinh (Real.pi * t / 2)| := le_abs_self _
        _ = |t| * |Real.sinh (Real.pi * t / 2)| := abs_mul _ _
        _ ≤ |t| * Real.cosh (Real.pi * t / 2) := mul_le_mul_of_nonneg_left habs (abs_nonneg t)
    have hdiv : t * Real.sinh (Real.pi * t / 2) / Real.cosh (Real.pi * t / 2) ≤ |t| :=
      (div_le_iff₀ hch_pos).mpr hts
    nlinarith [Real.pi_pos]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq_le)

lemma norm_riemannZeta_re_zero_le (t : ℝ) :
    ‖riemannZeta ((t : ℂ) * I)‖ ≤ (40 / 17 : ℝ) * (|t| + 3) ^ (3 / 5 : ℝ) := by
  have h3pow : (19 / 10 : ℝ) ≤ (3 : ℝ) ^ (3 / 5 : ℝ) := by
    have h5 : (19 / 10 : ℝ) ^ (5 : ℕ) ≤ ((3 : ℝ) ^ (3 / 5 : ℝ)) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ (3 / 5 : ℝ)) 5, ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hlt
    push Not at hlt
    have h5lt : ((3 : ℝ) ^ (3 / 5 : ℝ)) ^ (5 : ℕ) < (19 / 10 : ℝ) ^ (5 : ℕ) :=
      pow_lt_pow_left₀ hlt (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    linarith
  have hpow_ge : (19 / 10 : ℝ) ≤ (|t| + 3) ^ (3 / 5 : ℝ) :=
    h3pow.trans (Real.rpow_le_rpow (by norm_num) (by linarith [abs_nonneg t]) (by norm_num))
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [Complex.ofReal_zero, zero_mul, riemannZeta_zero, norm_neg, norm_div, norm_one,
      Complex.norm_ofNat, abs_zero, zero_add]
    linarith
  -- Functional equation at s = 1 - t*I: 1 - s = t*I
  set s : ℂ := 1 - (t : ℂ) * I
  have hs_nneg : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n h => by
    have hre := congrArg Complex.re h; simp [s] at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs_ne1 : s ≠ 1 := fun h => by
    have him := congrArg Complex.im h; simp [s] at him; exact ht0 him
  have hfe := riemannZeta_one_sub hs_nneg hs_ne1
  rw [show (1 : ℂ) - s = (t : ℂ) * I by dsimp [s]; ring] at hfe
  have hcos : Complex.cos ((Real.pi : ℂ) * s / 2) = Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * I) / 2) := by
    rw [show (Real.pi : ℂ) * s / 2 = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * ((t : ℂ) * I) / 2 by dsimp [s]; ring,
      Complex.cos_pi_div_two_sub]
  have h2pi_norm : ‖(2 : ℂ) * ((2 * (Real.pi : ℂ)) ^ (-s))‖ = 1 / Real.pi := by
    rw [norm_mul, Complex.norm_ofNat,
      show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re,
      show s.re = 1 by simp [s], Real.rpow_neg_one]
    field_simp [Real.pi_pos.ne']
  rw [hfe, hcos]
  rcases le_or_gt (1 / 2 : ℝ) |t| with ht_hi | ht_lo
  · have hnorm_eq : ‖2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
        Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * I) / 2) * riemannZeta s‖ =
        (1 / Real.pi) * ‖Complex.Gamma s * Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * I) / 2)‖ *
          ‖riemannZeta s‖ := by
      rw [mul_assoc (2 * (2 * (Real.pi : ℂ)) ^ (-s)), norm_mul, norm_mul, h2pi_norm, norm_mul]
    rw [hnorm_eq]
    have hGs := norm_Gamma_one_sub_mul_sin_le t
    have hz1 : ‖riemannZeta s‖ ≤ 3 + 1 / |t| + Real.log (|t| + 2) := by
      have hs_eq : s = 1 + ((-t : ℝ) : ℂ) * I := by dsimp [s]; push_cast; ring
      rw [hs_eq]
      simpa [abs_neg] using norm_riemannZeta_re_one_le (t := -t) (by simpa using ht_hi)
    have hsqrt_le : (1 / Real.pi) * Real.sqrt (Real.pi * |t| / 2) ≤ (2 / 5 : ℝ) * (|t| + 3) ^ (1 / 2 : ℝ) := by
      have hsq : ((1 / Real.pi) * Real.sqrt (Real.pi * |t| / 2)) ^ 2 ≤
          ((2 / 5 : ℝ) * (|t| + 3) ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt (by linarith [abs_nonneg t])]
        have hpi : (25 / 8 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
        have h1 : (1 / Real.pi) ^ 2 * (Real.pi * |t| / 2) = |t| / (2 * Real.pi) := by
          field_simp [Real.pi_pos.ne']
        rw [h1]
        rw [div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg t]
      nlinarith [Real.sqrt_nonneg (Real.pi * |t| / 2), Real.pi_pos,
        Real.rpow_nonneg (by linarith [abs_nonneg t] : (0 : ℝ) ≤ |t| + 3) (1 / 2 : ℝ)]
    rcases le_or_gt (1 : ℝ) |t| with ht1 | ht1
    · have hz1' : ‖riemannZeta s‖ ≤ 4 + Real.log (|t| + 3) := by
        have hinv : 1 / |t| ≤ 1 := (div_le_one (by linarith)).mpr ht1
        have hlog : Real.log (|t| + 2) ≤ Real.log (|t| + 3) :=
          Real.log_le_log (by linarith) (by linarith)
        linarith
      have hlog_pow : 4 + Real.log (|t| + 3) ≤ (100 / 17 : ℝ) * (|t| + 3) ^ (1 / 10 : ℝ) := by
        set u : ℝ := |t| + 3
        have hu : 0 < u := by linarith
        have hy : 0 < u ^ (1 / 10 : ℝ) / (17 / 10 : ℝ) := by positivity
        have h1 := Real.log_le_sub_one_of_pos hy
        rw [Real.log_div (Real.rpow_pos_of_pos hu _).ne' (by norm_num),
          Real.log_rpow hu] at h1
        have hl17 : Real.log (17 / 10 : ℝ) ≤ 6 / 10 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (17 / 10 : ℝ) / Real.exp (3 / 5) by positivity)
          -- even simpler: 17/10 <= 1.7 <= exp(0.6) = 1.822
          have hexp : (17 / 10 : ℝ) ≤ Real.exp (6 / 10) := by
            have := Real.add_one_le_exp (6 / 10 : ℝ)
            have h2 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 6 / 10 by norm_num) 3
            simp [Finset.sum_range_succ, Nat.factorial] at h2; linarith
          have hl := Real.log_le_log (by norm_num) hexp
          rwa [Real.log_exp] at hl
        linarith
      calc (1 / Real.pi) * ‖Complex.Gamma s * Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * I) / 2)‖ * ‖riemannZeta s‖
          ≤ ((2 / 5 : ℝ) * (|t| + 3) ^ (1 / 2 : ℝ)) * ((100 / 17 : ℝ) * (|t| + 3) ^ (1 / 10 : ℝ)) := by
            have hA : (1 / Real.pi) * ‖Complex.Gamma s * Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * I) / 2)‖ ≤
                (2 / 5 : ℝ) * (|t| + 3) ^ (1 / 2 : ℝ) :=
              (mul_le_mul_of_nonneg_left hGs (by positivity)).trans hsqrt_le
            exact mul_le_mul hA (hz1'.trans hlog_pow) (norm_nonneg _) (by positivity)
        _ = (40 / 17 : ℝ) * ((|t| + 3) ^ (1 / 2 : ℝ) * (|t| + 3) ^ (1 / 10 : ℝ)) := by ring
        _ = (40 / 17 : ℝ) * (|t| + 3) ^ (3 / 5 : ℝ) := by
            rw [← Real.rpow_add (by linarith [abs_nonneg t])]; congr 2; norm_num
    · -- 1/2 <= |t| < 1
      have hinv : 1 / |t| ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hl3 : Real.log (|t| + 2) ≤ 12 / 10 := by
        have hexp : (|t| + 2 : ℝ) ≤ Real.exp (12 / 10) := by
          have h2 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 12 / 10 by norm_num) 4
          norm_num [Finset.sum_range_succ, Nat.factorial] at h2; linarith
        have hl := Real.log_le_log (by linarith) hexp
        rwa [Real.log_exp] at hl
      have hz_bd : ‖riemannZeta s‖ ≤ 62 / 10 := by linarith
      have hsq_bd : (1 / Real.pi) * Real.sqrt (Real.pi * |t| / 2) ≤ 2 / 5 := by
        have hsq : ((1 / Real.pi) * Real.sqrt (Real.pi * |t| / 2)) ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have h1 : (1 / Real.pi) ^ 2 * (Real.pi * |t| / 2) = |t| / (2 * Real.pi) := by
            field_simp [Real.pi_pos.ne']
          rw [h1, div_le_iff₀ (by positivity)]
          have hpi : (314 / 100 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d4]
          nlinarith
        nlinarith [Real.sqrt_nonneg (Real.pi * |t| / 2), Real.pi_pos]
      calc (1 / Real.pi) * ‖Complex.Gamma s * Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * I) / 2)‖ * ‖riemannZeta s‖
          ≤ (2 / 5 : ℝ) * (62 / 10) :=
            mul_le_mul ((mul_le_mul_of_nonneg_left hGs (by positivity)).trans hsq_bd) hz_bd
              (norm_nonneg _) (by norm_num)
        _ ≤ (40 / 17 : ℝ) * (19 / 10) := by norm_num
        _ ≤ (40 / 17 : ℝ) * (|t| + 3) ^ (3 / 5 : ℝ) := by nlinarith
  · -- 0 < |t| < 1/2: cancel pole at s = 1 with sin(π*t*I/2) / (s - 1)!
    have hs1_eq : s - 1 = -((t : ℂ) * I) := by dsimp [s]; ring
    have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
    have hzeta_split : riemannZeta s = (s - 1)⁻¹ * riemannZeta₁ s :=
      riemannZeta_eq_inv_sub_mul hs_ne1
    have hnorm_G : ‖Complex.Gamma s‖ ≤ 1 := by
      have h := norm_Gamma_le_real_Gamma (show 0 < s.re by simp [s])
      simpa [s, Real.Gamma_one] using h
    have hnorm_z1 : ‖riemannZeta₁ s‖ ≤ 3 := by
      rw [riemannZeta₁_eq_emGz (show 0 < s.re by simp [s])]
      have hs_norm : ‖s‖ ≤ 5 / 4 := by
        have hsq : ‖s‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]
          have : t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
          nlinarith
        nlinarith [norm_nonneg s]
      have hs1_n : ‖s - 1‖ ≤ 1 / 2 := by
        rw [hs1_eq, norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
        exact ht_lo.le
      have hsum_r : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) :=
        (Real.summable_nat_rpow.mpr (by norm_num)).comp_injective fun _ _ h => Nat.succ.inj h
      have hpt : ∀ k : ℕ, ‖emFk s k‖ ≤ (5 / 8 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) := fun k => by
        rw [emFk_eq, norm_mul]
        have he := norm_emEint_le (w := s) (by simp [s]) k
        simp only [show s.re = 1 by simp [s]] at he
        have hprod : ‖s - 1‖ * ‖s‖ ≤ 5 / 8 := by nlinarith [norm_nonneg (s - 1), norm_nonneg s]
        calc ‖s - 1‖ * ‖emEint s k‖ ≤ ‖s - 1‖ * (‖s‖ * ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left he (norm_nonneg _)
          _ = (‖s - 1‖ * ‖s‖) * ((k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) := by norm_num; ring
          _ ≤ (5 / 8 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg (by positivity) _)
      have hsum_c : Summable (fun k : ℕ => ‖emFk s k‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt (hsum_r.mul_left _)
      have htsum_2 : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) ≤ 2 := by
        rw [hsum_r.tsum_eq_zero_add]
        have htail := tsum_nat_rpow_tail_le (show (1 : ℝ) < 2 by norm_num) 1 le_rfl
        simp only [Nat.cast_one, Real.one_rpow, zero_add] at htail ⊢
        linarith
      have htsum_F : ‖∑' k : ℕ, emFk s k‖ ≤ 5 / 4 := by
        calc ‖∑' k : ℕ, emFk s k‖ ≤ ∑' k : ℕ, ‖emFk s k‖ := norm_tsum_le_tsum_norm hsum_c
          _ ≤ ∑' k : ℕ, (5 / 8 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
              Summable.tsum_le_tsum hpt hsum_c (hsum_r.mul_left _)
          _ = (5 / 8 : ℝ) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) := tsum_mul_left
          _ ≤ (5 / 8 : ℝ) * 2 := mul_le_mul_of_nonneg_left htsum_2 (by norm_num)
          _ = 5 / 4 := by norm_num
      have htri := norm_sub_le s (∑' k : ℕ, emFk s k)
      linarith
    have hsin_div : ‖Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * I) / 2) / (s - 1)‖ ≤ Real.pi := by
      rw [norm_div, show (Real.pi : ℂ) * ((t : ℂ) * I) / 2 = ((Real.pi * t / 2 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.sin_mul_I, ← Complex.ofReal_sinh, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, hs1_eq, norm_neg, norm_mul, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_eq_abs]
      rw [div_le_iff₀ (abs_pos.mpr ht0)]
      set u : ℝ := Real.pi * |t| / 2
      have hu_nn : 0 ≤ u := by positivity
      have hu_le : u ≤ 1 := by dsimp [u]; nlinarith [Real.pi_le_four, Real.pi_pos, abs_nonneg t, ht_lo]
      have hsinh_nn : ∀ v : ℝ, 0 ≤ v → 0 ≤ Real.sinh v := fun v hv => by
        rw [Real.sinh_eq]
        have h1 : Real.exp (-v) ≤ Real.exp v := Real.exp_le_exp.mpr (by linarith)
        linarith
      have hsinh_abs : |Real.sinh (Real.pi * t / 2)| = Real.sinh u := by
        rcases le_or_gt 0 t with ht_pos | ht_neg
        · have heq : Real.pi * t / 2 = u := by dsimp [u]; rw [abs_of_nonneg ht_pos]
          rw [heq, abs_of_nonneg (hsinh_nn u hu_nn)]
        · have heq : Real.pi * t / 2 = -u := by dsimp [u]; rw [abs_of_neg ht_neg]; ring
          rw [heq, Real.sinh_neg, abs_neg, abs_of_nonneg (hsinh_nn u hu_nn)]
      rw [hsinh_abs]
      -- For 0 <= u <= 1: exp u <= 1 + 2*u (since exp(-u) >= 1 - u => exp u <= 1/(1 - u) for u < 1; even simpler: Real.exp_bound!)
      have he_up : Real.exp u ≤ 1 + 2 * u := by
        have h := Real.exp_bound (x := u) (by rw [abs_of_nonneg hu_nn]; exact hu_le) (n := 2) (by norm_num)
        rw [abs_of_nonneg hu_nn] at h
        have h1 := (abs_le.mp h).2
        rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
        norm_num [Nat.factorial] at h1
        nlinarith
      have he_lo : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
      rw [Real.sinh_eq]
      dsimp [u] at he_up he_lo ⊢
      have hp : 0 ≤ Real.pi * |t| := mul_nonneg Real.pi_pos.le (abs_nonneg t)
      linarith
    have hrearr : 2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
        Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * I) / 2) * riemannZeta s =
        (2 * (2 * (Real.pi : ℂ)) ^ (-s)) * Complex.Gamma s *
          (Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * I) / 2) / (s - 1)) * riemannZeta₁ s := by
      rw [hzeta_split, div_eq_mul_inv]; ring
    rw [hrearr, norm_mul, norm_mul, norm_mul, h2pi_norm]
    have hprod1 : (1 / Real.pi) * ‖Complex.Gamma s‖ ≤ 1 / Real.pi := by
      simpa using mul_le_mul_of_nonneg_left hnorm_G (by positivity : (0 : ℝ) ≤ 1 / Real.pi)
    have hprod2 : (1 / Real.pi) * ‖Complex.Gamma s‖ *
        ‖Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * I) / 2) / (s - 1)‖ ≤ 1 := by
      calc (1 / Real.pi) * ‖Complex.Gamma s‖ *
            ‖Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * I) / 2) / (s - 1)‖
          ≤ (1 / Real.pi) * Real.pi := mul_le_mul hprod1 hsin_div (norm_nonneg _) (by positivity)
        _ = 1 := one_div_mul_cancel Real.pi_ne_zero
    calc (1 / Real.pi) * ‖Complex.Gamma s‖ *
          ‖Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * I) / 2) / (s - 1)‖ * ‖riemannZeta₁ s‖
        ≤ 1 * 3 := mul_le_mul hprod2 hnorm_z1 (norm_nonneg _) zero_le_one
      _ ≤ (40 / 17 : ℝ) * (19 / 10) := by norm_num
      _ ≤ (40 / 17 : ℝ) * (|t| + 3) ^ (3 / 5 : ℝ) := by nlinarith

/-! ## Section 4: Phragmén–Lindelöf Convexity on `0 ≤ Re(s) ≤ 3 / 2` -/

private lemma norm_zeta1_div_strip_le {z : ℂ} (hz0 : 0 ≤ z.re) (hz32 : z.re ≤ 3 / 2)
    (hz_im_ge : 1000 ≤ |z.im|) :
    ‖riemannZeta₁ z / (z + 1)‖ ≤ 500 * (|z.im| + 4) ^ 3 * Real.exp (2 * |z.im|) := by
  have hnorm_z : ‖z‖ ≤ |z.im| + 2 := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg hz0] at h; linarith
  have hz_p1 : 1 ≤ ‖z + 1‖ := (show (1 : ℝ) ≤ (z + 1).re by simp; linarith).trans (Complex.re_le_norm _)
  rw [norm_div]
  rcases le_or_gt (1 / 16 : ℝ) z.re with h16 | h16
  · have h1 := SmoothExplicitFormula.norm_riemannZeta₁_le_of_sixteenth_le_re h16
    have hexp1 : (1 : ℝ) ≤ Real.exp (2 * |z.im|) := Real.one_le_exp (by positivity)
    have h1z : (1 + ‖z‖) ^ 2 ≤ (|z.im| + 4) ^ 2 := by nlinarith [abs_nonneg z.im, norm_nonneg z, hnorm_z]
    have h23 : (|z.im| + 4) ^ 2 ≤ (|z.im| + 4) ^ 3 := by nlinarith [abs_nonneg z.im, sq_nonneg (|z.im| + 4)]
    calc ‖riemannZeta₁ z‖ / ‖z + 1‖ ≤ ‖riemannZeta₁ z‖ := div_le_self (norm_nonneg _) hz_p1
      _ ≤ 36 * (1 + ‖z‖) ^ 2 := h1
      _ ≤ 500 * (|z.im| + 4) ^ 3 * 1 := by linarith [pow_nonneg (show (0 : ℝ) ≤ |z.im| + 4 by linarith) 3]
      _ ≤ 500 * (|z.im| + 4) ^ 3 * Real.exp (2 * |z.im|) :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
  · set w : ℂ := 1 - z
    have hw_re_lo : 15 / 16 < w.re := by simp [w]; linarith
    have hw_re_hi : w.re ≤ 1 := by simp [w]; linarith
    have hw_nneg : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n h => by
      have hr := congrArg Complex.re h; simp [w] at hr; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_ne1 : w ≠ 1 := fun h => by
      have hi := congrArg Complex.im h; simp [w] at hi; rw [hi, abs_zero] at hz_im_ge; linarith
    have hz_ne1 : z ≠ 1 := fun h => by
      have hi := congrArg Complex.im h; simp at hi; rw [hi, abs_zero] at hz_im_ge; linarith
    have hfe := riemannZeta_one_sub hw_nneg hw_ne1
    rw [show (1 : ℂ) - w = z by dsimp [w]; ring] at hfe
    have hz1_eq : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz_ne1, mul_inv_cancel_left₀ (sub_ne_zero.mpr hz_ne1)]
    have hw1_eq : riemannZeta w = (w - 1)⁻¹ * riemannZeta₁ w := riemannZeta_eq_inv_sub_mul hw_ne1
    have hG_le : ‖Complex.Gamma w‖ ≤ 2 := by
      have h1 := norm_Gamma_le_real_Gamma (show 0 < w.re by linarith)
      have h2 : Real.Gamma w.re ≤ 2 := by
        have hconv := Real.convexOn_Gamma
        have hmem : w.re + 1 ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
        have h12 : Real.Gamma (w.re + 1) ≤ max (Real.Gamma 1) (Real.Gamma 2) :=
          hconv.le_max_of_mem_Icc (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
            (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) hmem
        rw [Real.Gamma_one, show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
          Real.Gamma_one, mul_one, max_self] at h12
        rw [Real.Gamma_add_one (by linarith)] at h12
        nlinarith
      exact h1.trans h2
    have hcos_le : ‖Complex.cos ((Real.pi : ℂ) * w / 2)‖ ≤ Real.exp (2 * |z.im|) := by
      rw [Complex.cos]
      have h1 : ‖Complex.exp ((Real.pi : ℂ) * w / 2 * I)‖ ≤ Real.exp (2 * |z.im|) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have hre : ((Real.pi : ℂ) * w / 2 * I).re = -(Real.pi * w.im / 2) := by
          simp [mul_re, div_ofNat_re, mul_im, div_ofNat_im]
        rw [hre, show w.im = -z.im by simp [w]]
        have hle1 : z.im ≤ |z.im| := le_abs_self z.im
        have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
        nlinarith [Real.pi_pos, abs_nonneg z.im]
      have h2 : ‖Complex.exp (-((Real.pi : ℂ) * w / 2) * I)‖ ≤ Real.exp (2 * |z.im|) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have hre : (-((Real.pi : ℂ) * w / 2) * I).re = Real.pi * w.im / 2 := by
          simp [mul_re, div_ofNat_re, mul_im, div_ofNat_im]
        rw [hre, show w.im = -z.im by simp [w]]
        have hle2 : -z.im ≤ |z.im| := neg_le_abs z.im
        have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
        nlinarith [Real.pi_pos, abs_nonneg z.im]
      rw [norm_div, Complex.norm_ofNat]
      linarith [norm_add_le (Complex.exp ((Real.pi : ℂ) * w / 2 * I)) (Complex.exp (-((Real.pi : ℂ) * w / 2) * I))]
    have h2pi_le : ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ ≤ 1 := by
      rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_d4]) (by linarith)
    have hw_norm : ‖w‖ ≤ |z.im| + 2 := by
      have h := Complex.norm_le_abs_re_add_abs_im w
      rw [abs_of_pos (by linarith : 0 < w.re), show w.im = -z.im by simp [w], abs_neg] at h
      linarith
    have hzw_le : ‖riemannZeta₁ w‖ ≤ 36 * (|z.im| + 3) ^ 2 := by
      have h := SmoothExplicitFormula.norm_riemannZeta₁_le_of_sixteenth_le_re (s := w) (by linarith)
      nlinarith [norm_nonneg w]
    have hrat_le : ‖(z - 1) / (z + 1)‖ ≤ 1 := by
      rw [norm_div, div_le_one (by linarith)]
      have hsq : ‖z - 1‖ ^ 2 ≤ ‖z + 1‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp; nlinarith
      nlinarith [norm_nonneg (z - 1), norm_nonneg (z + 1)]
    have hw1_inv : ‖(w - 1)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      have hge : (1 : ℝ) ≤ ‖w - 1‖ := by
        rw [show w - 1 = -z by dsimp [w]; ring, norm_neg]
        linarith [Complex.abs_im_le_norm z]
      exact (inv_le_one₀ (by linarith)).mpr hge
    have hrew : riemannZeta₁ z / (z + 1) =
        ((z - 1) / (z + 1)) * 2 * (2 * (Real.pi : ℂ)) ^ (-w) *
          Complex.Gamma w * Complex.cos ((Real.pi : ℂ) * w / 2) *
          (w - 1)⁻¹ * riemannZeta₁ w := by
      rw [hz1_eq, hfe, hw1_eq]; ring
    rw [← norm_div, hrew, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have hprod1 : ‖(z - 1) / (z + 1)‖ * 2 * ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ * ‖Complex.Gamma w‖ ≤ 4 := by
      have a1 : ‖(z - 1) / (z + 1)‖ * 2 ≤ 2 := by linarith
      have a2 : ‖(z - 1) / (z + 1)‖ * 2 * ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ ≤ 2 :=
        (mul_le_mul a1 h2pi_le (norm_nonneg _) (by norm_num)).trans (by norm_num)
      exact (mul_le_mul a2 hG_le (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have hprod2 : ‖(z - 1) / (z + 1)‖ * 2 * ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ * ‖Complex.Gamma w‖ *
        ‖Complex.cos ((Real.pi : ℂ) * w / 2)‖ * ‖(w - 1)⁻¹‖ ≤ 4 * Real.exp (2 * |z.im|) := by
      have a1 := mul_le_mul hprod1 hcos_le (norm_nonneg _) (by norm_num)
      exact (mul_le_mul a1 hw1_inv (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hprod3 := mul_le_mul hprod2 hzw_le (norm_nonneg _) (by positivity)
    have hpoly : 4 * Real.exp (2 * |z.im|) * (36 * (|z.im| + 3) ^ 2) ≤
        500 * (|z.im| + 4) ^ 3 * Real.exp (2 * |z.im|) := by
      have he : 0 ≤ Real.exp (2 * |z.im|) := (Real.exp_pos _).le
      have hp : 4 * (36 * (|z.im| + 3) ^ 2) ≤ 500 * (|z.im| + 4) ^ 3 := by nlinarith [abs_nonneg z.im]
      nlinarith
    exact hprod3.trans hpoly

theorem norm_riemannZeta_strip_le {s : ℂ} (hs0 : 0 ≤ s.re) (hs32 : s.re ≤ 3 / 2)
    (him : 14 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ (16 / 5 : ℝ) * (|s.im| + 3) ^ ((3 / 5 : ℝ) * (1 - 2 * s.re / 3)) := by
  set t₀ : ℝ := s.im
  set B₀ : ℝ := |t₀| + 3
  have hB₀_pos : 0 < B₀ := by dsimp [B₀]; linarith [abs_nonneg t₀]
  have hB₀_ge3 : 3 ≤ B₀ := by dsimp [B₀]; linarith [abs_nonneg t₀]
  let H : ℂ → ℂ := fun z =>
    (riemannZeta₁ z / (z + 1)) *
      ((B₀ : ℂ) ^ (-(3 / 5 : ℂ) * (1 - (2 / 3 : ℂ) * z))) *
      Complex.exp ((z - (t₀ : ℂ) * I) ^ 2 / 20)
  have hcpow_norm : ∀ z : ℂ,
      ‖(B₀ : ℂ) ^ (-(3 / 5 : ℂ) * (1 - (2 / 3 : ℂ) * z))‖ =
        B₀ ^ (-(3 / 5 : ℝ) * (1 - 2 * z.re / 3)) := by
    intro z
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hB₀_pos]
    congr 1
    simp only [mul_re, neg_re, sub_re, one_re, div_ofNat_re, mul_im, neg_im, sub_im,
      one_im, div_ofNat_im, show (3 : ℂ).re = 3 by norm_num,
      show (2 : ℂ).re = 2 by norm_num, show (3 : ℂ).im = 0 by norm_num,
      show (2 : ℂ).im = 0 by norm_num]
    ring
  have hexp_norm : ∀ z : ℂ,
      ‖Complex.exp ((z - (t₀ : ℂ) * I) ^ 2 / 20)‖ =
        Real.exp ((z.re ^ 2 - (z.im - t₀) ^ 2) / 20) := by
    intro z
    rw [Complex.norm_exp]
    congr 1
    rw [div_ofNat_re, sq, mul_re, sub_re, sub_im]
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
      sub_zero, add_zero, sub_zero]
    ring
  have hdiff_half : DifferentiableOn ℂ H {z : ℂ | -1 / 2 < z.re} := by
    intro z hz
    have hz1 : z + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith [Set.mem_ofPred.mp hz])
    have hd1 : DifferentiableAt ℂ (fun w : ℂ => riemannZeta₁ w / (w + 1)) z :=
      (differentiable_riemannZeta₁ z).fun_div (differentiableAt_id.add_const 1) hz1
    have hd2 : DifferentiableAt ℂ (fun w : ℂ => (B₀ : ℂ) ^ (-(3 / 5 : ℂ) * (1 - (2 / 3 : ℂ) * w))) z :=
      (((differentiableAt_const (1 : ℂ)).fun_sub ((differentiableAt_const (2 / 3 : ℂ)).fun_mul differentiableAt_id)).const_mul
        (-(3 / 5 : ℂ))).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hB₀_pos.ne'))
    have hd3 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp ((w - (t₀ : ℂ) * I) ^ 2 / 20)) z :=
      (((differentiableAt_id.sub_const ((t₀ : ℂ) * I)).pow 2).div_const 20).cexp
    exact ((hd1.fun_mul hd2).fun_mul hd3).differentiableWithinAt
  set T : ℝ := max (2 * |t₀| + 100) 1000
  have hT_ge200 : 1000 ≤ T := le_max_right _ _
  have hT_ge_t0 : 2 * |t₀| + 100 ≤ T := le_max_left _ _
  -- Horizontal boundary |z.im| = T, 0 ≤ z.re ≤ 3/2: ‖H z‖ ≤ 1 ≤ 31 / 10!
  have hle_horiz : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 3 / 2 → |z.im| = T → ‖H z‖ ≤ 31 / 10 := by
    intro z hz0 hz32 hzim_eq
    have hz_im_ge : 1000 ≤ |z.im| := by linarith
    have hz_im_t0 : 2 * |t₀| + 100 ≤ |z.im| := by linarith
    have hdiff_t : |z.im| / 2 ≤ |z.im - t₀| := by
      have := abs_sub_abs_le_abs_sub z.im t₀; linarith
    have hnorm_z : ‖z‖ ≤ |z.im| + 2 := by
      have h := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_nonneg hz0] at h; linarith
    have hz1_div := norm_zeta1_div_strip_le hz0 hz32 hz_im_ge
    have hB_le1 : ‖(B₀ : ℂ) ^ (-(3 / 5 : ℂ) * (1 - (2 / 3 : ℂ) * z))‖ ≤ 1 := by
      rw [hcpow_norm]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by nlinarith)
    have hgauss_crush : 500 * (|z.im| + 4) ^ 3 * Real.exp (2 * |z.im|) *
        Real.exp ((z.re ^ 2 - (z.im - t₀) ^ 2) / 20) ≤ 1 := by
      have hsq_t : |z.im| ^ 2 / 4 ≤ (z.im - t₀) ^ 2 := by
        rw [← sq_abs (z.im - t₀)]; nlinarith [abs_nonneg z.im]
      have hexp_comb : 2 * |z.im| + (z.re ^ 2 - (z.im - t₀) ^ 2) / 20 ≤ -(|z.im| / 2) := by
        nlinarith [abs_nonneg z.im, hz_im_ge, hz0, hz32, hsq_t]
      have hpoly_exp : 500 * (|z.im| + 4) ^ 3 ≤ Real.exp (|z.im| / 2) := by
        -- exp(u) = (exp(u/7))^7 >= (u/7)^7 (via 1 + x <= exp x -> x <= exp x!) — 3 lines, ZERO Finset!
        have hu1 : |z.im| / 14 ≤ Real.exp (|z.im| / 14) := by linarith [Real.add_one_le_exp (|z.im| / 14)]
        have hexp7 : (|z.im| / 14) ^ 7 ≤ Real.exp (|z.im| / 2) := by
          have hp := pow_le_pow_left₀ (by linarith) hu1 7
          rwa [← Real.exp_nat_mul, show ((7 : ℕ) : ℝ) * (|z.im| / 14) = |z.im| / 2 by push_cast; ring] at hp
        have ha : |z.im| + 4 ≤ 2 * |z.im| := by linarith
        have ha3 : (|z.im| + 4) ^ 3 ≤ 8 * |z.im| ^ 3 := by
          calc (|z.im| + 4) ^ 3 ≤ (2 * |z.im|) ^ 3 := pow_le_pow_left₀ (by linarith) ha 3
            _ = 8 * |z.im| ^ 3 := by ring
        have h4 : (1000 : ℝ) ^ 4 ≤ |z.im| ^ 4 := pow_le_pow_left₀ (by norm_num) hz_im_ge 4
        have hnum : 500 * (8 * |z.im| ^ 3) ≤ (|z.im| / 14) ^ 7 := by
          have hc : (4000 : ℝ) * 14 ^ 7 ≤ (1000 : ℝ) ^ 4 := by norm_num
          have h7eq : (|z.im| / 14) ^ 7 = |z.im| ^ 3 * |z.im| ^ 4 / (14 : ℝ) ^ 7 := by ring
          rw [h7eq, le_div_iff₀ (by positivity)]
          have hm1 : |z.im| ^ 3 * ((4000 : ℝ) * (14 : ℝ) ^ 7) ≤ |z.im| ^ 3 * (1000 : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_left hc (pow_nonneg (abs_nonneg z.im) 3)
          have hm2 : |z.im| ^ 3 * (1000 : ℝ) ^ 4 ≤ |z.im| ^ 3 * |z.im| ^ 4 :=
            mul_le_mul_of_nonneg_left h4 (pow_nonneg (abs_nonneg z.im) 3)
          have hrew : 500 * (8 * |z.im| ^ 3) * (14 : ℝ) ^ 7 = |z.im| ^ 3 * ((4000 : ℝ) * (14 : ℝ) ^ 7) := by ring
          rw [hrew]; exact hm1.trans hm2
        linarith
      calc 500 * (|z.im| + 4) ^ 3 * Real.exp (2 * |z.im|) *
            Real.exp ((z.re ^ 2 - (z.im - t₀) ^ 2) / 20)
          = 500 * (|z.im| + 4) ^ 3 * Real.exp (2 * |z.im| + (z.re ^ 2 - (z.im - t₀) ^ 2) / 20) := by
            rw [mul_assoc, ← Real.exp_add]
        _ ≤ Real.exp (|z.im| / 2) * Real.exp (-(|z.im| / 2)) :=
            mul_le_mul hpoly_exp (Real.exp_le_exp.mpr hexp_comb) (Real.exp_pos _).le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hH_le1 : ‖H z‖ ≤ 1 := by
      dsimp only [H]
      rw [norm_mul, norm_mul, hexp_norm]
      have h1 := mul_le_mul hz1_div hB_le1 (norm_nonneg _) (by positivity)
      rw [mul_one] at h1
      exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans hgauss_crush
    linarith
  -- Left boundary Re(z) = 0: ‖H z‖ ≤ 31 / 10
  have hle_left : ∀ z : ℂ, z.re = 0 → ‖H z‖ ≤ 31 / 10 := by
    intro z hz
    have hz_eq : z = (z.im : ℂ) * I := by apply Complex.ext <;> simp [hz]
    have hz_ne1 : z ≠ 1 := fun h => by rw [h, one_re] at hz; norm_num at hz
    have hz1_eq : riemannZeta₁ z / (z + 1) = ((z - 1) / (z + 1)) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz_ne1]; field_simp [sub_ne_zero.mpr hz_ne1]
    have hrat1 : ‖(z - 1) / (z + 1)‖ = 1 := by
      rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (Complex.ne_zero_of_re_pos (by simp [hz])))]
      have hsq : ‖z - 1‖ ^ 2 = ‖z + 1‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp [hz]
      nlinarith [norm_nonneg (z - 1), norm_nonneg (z + 1)]
    dsimp only [H]
    rw [norm_mul, norm_mul, hz1_eq, norm_mul, hrat1, one_mul, hcpow_norm, hexp_norm, hz]
    have hz0 := norm_riemannZeta_re_zero_le z.im
    rw [← hz_eq] at hz0
    set u : ℝ := |z.im - t₀|
    have htri : |z.im| + 3 ≤ B₀ * (1 + u / 3) := by
      have h1 : |z.im| ≤ |t₀| + u := by
        have := abs_sub_abs_le_abs_sub z.im t₀; linarith
      dsimp [B₀]; nlinarith [abs_nonneg t₀, abs_nonneg (z.im - t₀)]
    have hpow_rat : (|z.im| + 3) ^ (3 / 5 : ℝ) * B₀ ^ (-(3 / 5 : ℝ) * (1 - 2 * 0 / 3)) ≤
        (1 + u / 3) ^ (3 / 5 : ℝ) := by
      rw [show -(3 / 5 : ℝ) * (1 - 2 * 0 / 3) = -(3 / 5 : ℝ) by ring]
      have h1 := Real.rpow_le_rpow (by linarith [abs_nonneg z.im]) htri (by norm_num : (0 : ℝ) ≤ 3 / 5)
      rw [Real.mul_rpow hB₀_pos.le (by positivity)] at h1
      calc (|z.im| + 3) ^ (3 / 5 : ℝ) * B₀ ^ (-(3 / 5 : ℝ))
          ≤ (B₀ ^ (3 / 5 : ℝ) * (1 + u / 3) ^ (3 / 5 : ℝ)) * B₀ ^ (-(3 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hB₀_pos.le _)
        _ = (B₀ ^ (3 / 5 : ℝ) * B₀ ^ (-(3 / 5 : ℝ))) * (1 + u / 3) ^ (3 / 5 : ℝ) := by ring
        _ = (1 + u / 3) ^ (3 / 5 : ℝ) := by
            rw [← Real.rpow_add hB₀_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    have hexp_u : (1 + u / 3) ^ (3 / 5 : ℝ) * Real.exp ((0 ^ 2 - (z.im - t₀) ^ 2) / 20) ≤ Real.exp (1 / 5) := by
      have h1 : (1 + u / 3) ^ (3 / 5 : ℝ) ≤ Real.exp (u / 5) := by
        have hle := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 1 + u / 3)
          (by linarith [Real.add_one_le_exp (u / 3)] : 1 + u / 3 ≤ Real.exp (u / 3))
          (by norm_num : (0 : ℝ) ≤ 3 / 5)
        rwa [← Real.exp_mul, show u / 3 * (3 / 5) = u / 5 by ring] at hle
      have h2 : Real.exp (u / 5) * Real.exp ((0 ^ 2 - (z.im - t₀) ^ 2) / 20) ≤ Real.exp (1 / 5) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hsq : u ^ 2 = (z.im - t₀) ^ 2 := sq_abs _
        nlinarith [sq_nonneg (u - 2)]
      exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h2
    have he15 : Real.exp (1 / 5 : ℝ) ≤ 123 / 100 := by
      have hb := Real.exp_bound (x := (1 / 5 : ℝ)) (by norm_num) (n := 4) (by norm_num)
      have h1 := (abs_le.mp hb).2
      norm_num [Finset.sum_range_succ, Nat.factorial] at h1; linarith
    calc ‖riemannZeta z‖ * B₀ ^ (-(3 / 5 : ℝ) * (1 - 2 * 0 / 3)) *
          Real.exp ((0 ^ 2 - (z.im - t₀) ^ 2) / 20)
        ≤ ((40 / 17 : ℝ) * (|z.im| + 3) ^ (3 / 5 : ℝ)) * B₀ ^ (-(3 / 5 : ℝ) * (1 - 2 * 0 / 3)) *
          Real.exp ((0 ^ 2 - (z.im - t₀) ^ 2) / 20) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz0 (Real.rpow_nonneg hB₀_pos.le _))
            (Real.exp_pos _).le
      _ = (40 / 17 : ℝ) * ((|z.im| + 3) ^ (3 / 5 : ℝ) * B₀ ^ (-(3 / 5 : ℝ) * (1 - 2 * 0 / 3))) *
          Real.exp ((0 ^ 2 - (z.im - t₀) ^ 2) / 20) := by ring
      _ ≤ (40 / 17 : ℝ) * (1 + u / 3) ^ (3 / 5 : ℝ) *
          Real.exp ((0 ^ 2 - (z.im - t₀) ^ 2) / 20) := by
          gcongr
      _ = (40 / 17 : ℝ) * ((1 + u / 3) ^ (3 / 5 : ℝ) *
          Real.exp ((0 ^ 2 - (z.im - t₀) ^ 2) / 20)) := by ring
      _ ≤ (40 / 17 : ℝ) * Real.exp (1 / 5) := by gcongr
      _ ≤ (40 / 17 : ℝ) * (123 / 100) := by linarith
      _ ≤ 31 / 10 := by norm_num
  -- Right boundary Re(z) = 3/2: ‖H z‖ ≤ 31 / 10
  have hle_right : ∀ z : ℂ, z.re = 3 / 2 → ‖H z‖ ≤ 31 / 10 := by
    intro z hz
    have hz_ne1 : z ≠ 1 := fun h => by rw [h, one_re] at hz; norm_num at hz
    have hz1_eq : riemannZeta₁ z / (z + 1) = ((z - 1) / (z + 1)) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz_ne1]; field_simp [sub_ne_zero.mpr hz_ne1]
    have hrat_le : ‖(z - 1) / (z + 1)‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.mpr (Complex.ne_zero_of_re_pos (by simp [hz]; norm_num)))]
      have hsq : ‖z - 1‖ ^ 2 ≤ ‖z + 1‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp [hz]; norm_num
      nlinarith [norm_nonneg (z - 1), norm_nonneg (z + 1)]
    have hz32 := norm_riemannZeta_re_ge_three_halves (s := z) (by linarith)
    have he980 : Real.exp (9 / 80 : ℝ) ≤ 113 / 100 := by
      have hb := Real.exp_bound (x := (9 / 80 : ℝ)) (by norm_num) (n := 4) (by norm_num)
      have h1 := (abs_le.mp hb).2
      norm_num [Finset.sum_range_succ, Nat.factorial] at h1; linarith
    dsimp only [H]
    rw [norm_mul, norm_mul, hz1_eq, norm_mul, hcpow_norm, hexp_norm, hz]
    rw [show -(3 / 5 : ℝ) * (1 - 2 * (3 / 2) / 3) = 0 by ring, Real.rpow_zero, mul_one]
    have hexp_le : Real.exp (((3 / 2 : ℝ) ^ 2 - (z.im - t₀) ^ 2) / 20) ≤ Real.exp (9 / 80) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (z.im - t₀)])
    calc ‖(z - 1) / (z + 1)‖ * ‖riemannZeta z‖ * Real.exp (((3 / 2 : ℝ) ^ 2 - (z.im - t₀) ^ 2) / 20)
        ≤ 1 * (273 / 100) * Real.exp (9 / 80) := by
          have h1 := mul_le_mul hrat_le hz32 (norm_nonneg _) zero_le_one
          exact mul_le_mul h1 hexp_le (Real.exp_pos _).le (by norm_num)
      _ ≤ (273 / 100) * (113 / 100) := by linarith
      _ ≤ 31 / 10 := by norm_num
  -- Apply Maximum Modulus Principle on bounded open rectangle U = (0, 3/2) × (-T, T)!
  let U : Set ℂ := Set.Ioo (0 : ℝ) (3 / 2) ×ℂ Set.Ioo (-T) T
  have hU_open : IsOpen U :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have hU_bdd : Bornology.IsBounded U := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := T + 2)).subset fun z hz => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hz
    rw [abs_of_pos hz.1.1] at h
    have him_le : |z.im| ≤ T := abs_le.mpr ⟨hz.2.1.le, hz.2.2.le⟩
    linarith [hz.1.2]
  have hU_cl : closure U ⊆ Set.Icc (0 : ℝ) (3 / 2) ×ℂ Set.Icc (-T) T := by
    refine closure_minimal (fun z hz => ?_)
      ((isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im))
    rw [mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hz
    exact ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have hU_diff : DiffContOnCl ℂ H U :=
    ⟨hdiff_half.mono fun z hz => by show -1 / 2 < z.re; linarith [(mem_reProdIm.mp hz).1.1],
      hdiff_half.continuousOn.mono (hU_cl.trans fun z hz => by show -1 / 2 < z.re; linarith [(mem_reProdIm.mp hz).1.1])⟩
  have hU_front : ∀ z ∈ frontier U, ‖H z‖ ≤ 31 / 10 := by
    intro z hz
    have hzcl := hU_cl hz.1
    rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hzcl
    have hnot : z ∉ U := fun h => hz.2 (by rwa [hU_open.interior_eq])
    rcases eq_or_lt_of_le hzcl.1.1 with hre0 | hre0
    · exact hle_left z hre0.symm
    · rcases eq_or_lt_of_le hzcl.1.2 with hre32 | hre32
      · exact hle_right z hre32
      · rcases eq_or_lt_of_le hzcl.2.1 with him1 | him1
        · exact hle_horiz z hzcl.1.1 hzcl.1.2 (by rw [← him1, abs_neg, abs_of_pos (by linarith)])
        · rcases eq_or_lt_of_le hzcl.2.2 with him2 | him2
          · exact hle_horiz z hzcl.1.1 hzcl.1.2 (by rw [him2, abs_of_pos (by linarith)])
          · exact absurd ⟨⟨hre0, hre32⟩, ⟨him1, him2⟩⟩ hnot
  have hs_cl : s ∈ closure U := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
    set x' : ℝ := if s.re ≤ 3 / 4 then s.re + δ else s.re - δ
    refine ⟨(x' : ℂ) + (t₀ : ℂ) * I, ?_, ?_⟩
    · rw [mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo]
      have hre' : ((x' : ℂ) + (t₀ : ℂ) * I).re = x' := by simp
      have him' : ((x' : ℂ) + (t₀ : ℂ) * I).im = t₀ := by simp
      rw [hre', him']
      refine ⟨?_, ⟨by linarith [neg_le_abs t₀], by linarith [le_abs_self t₀]⟩⟩
      dsimp [x']; split_ifs <;> constructor <;> linarith
    · rw [dist_eq_norm]
      have hdiff : s - ((x' : ℂ) + (t₀ : ℂ) * I) = ((s.re - x' : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [t₀]
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
      have habs : |s.re - x'| = δ := by
        dsimp [x']; split_ifs
        · rw [show s.re - (s.re + δ) = -δ by ring, abs_neg, abs_of_pos hδ_pos]
        · rw [show s.re - (s.re - δ) = δ by ring, abs_of_pos hδ_pos]
      linarith
  have hHs : ‖H s‖ ≤ 31 / 10 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hU_diff hU_front hs_cl
  have hs_ne1 : s ≠ 1 := fun h => by
    have hi := congrArg Complex.im h; simp at hi; dsimp [t₀] at him; rw [hi, abs_zero] at him; linarith
  have hs1_eq : riemannZeta₁ s / (s + 1) = ((s - 1) / (s + 1)) * riemannZeta s := by
    rw [riemannZeta_eq_inv_sub_mul hs_ne1]; field_simp [sub_ne_zero.mpr hs_ne1]
  dsimp only [H] at hHs
  rw [norm_mul, norm_mul, hs1_eq, norm_mul, hcpow_norm, hexp_norm] at hHs
  have hexp_ge1 : 1 ≤ Real.exp ((s.re ^ 2 - (s.im - t₀) ^ 2) / 20) := by
    dsimp [t₀]; rw [sub_self, zero_pow two_ne_zero, sub_zero]; exact Real.one_le_exp (by positivity)
  have hrat_ge : (31 / 32 : ℝ) ≤ ‖(s - 1) / (s + 1)‖ := by
    have hs1_pos : 0 < ‖s + 1‖ := norm_pos_iff.mpr (Complex.ne_zero_of_re_pos (by simp; linarith))
    rw [norm_div, le_div_iff₀ hs1_pos]
    have hsq : ((31 / 32 : ℝ) * ‖s + 1‖) ^ 2 ≤ ‖s - 1‖ ^ 2 := by
      rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [add_re, one_re, add_im, one_im, add_zero, sub_re, sub_im, sub_zero]
      have him2 : (14 : ℝ) ^ 2 ≤ s.im ^ 2 := by rw [← sq_abs s.im]; dsimp [t₀] at him; nlinarith
      nlinarith
    nlinarith [norm_nonneg (s - 1), norm_nonneg (s + 1)]
  have hmul1 : (31 / 32 : ℝ) * ‖riemannZeta s‖ * B₀ ^ (-(3 / 5 : ℝ) * (1 - 2 * s.re / 3)) ≤ 31 / 10 := by
    have ha : (31 / 32 : ℝ) * ‖riemannZeta s‖ ≤ ‖(s - 1) / (s + 1)‖ * ‖riemannZeta s‖ :=
      mul_le_mul_of_nonneg_right hrat_ge (norm_nonneg _)
    have hb := mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hB₀_pos.le (-(3 / 5 : ℝ) * (1 - 2 * s.re / 3)))
    have hc := mul_le_mul hb hexp_ge1 zero_le_one (by positivity)
    rw [mul_one] at hc
    exact hc.trans hHs
  have hpos_B : 0 < B₀ ^ ((3 / 5 : ℝ) * (1 - 2 * s.re / 3)) := Real.rpow_pos_of_pos hB₀_pos _
  have hcancel : B₀ ^ (-(3 / 5 : ℝ) * (1 - 2 * s.re / 3)) * B₀ ^ ((3 / 5 : ℝ) * (1 - 2 * s.re / 3)) = 1 := by
    rw [← Real.rpow_add hB₀_pos, show -(3 / 5 : ℝ) * (1 - 2 * s.re / 3) + (3 / 5 : ℝ) * (1 - 2 * s.re / 3) = 0 by ring,
      Real.rpow_zero]
  have hfinal := mul_le_mul_of_nonneg_right hmul1 hpos_B.le
  rw [mul_assoc, hcancel, mul_one] at hfinal
  linarith

lemma norm_riemannZeta_sub_one_of_re_ge_five_halves {s : ℂ} (hs : 5 / 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ 371 / 1000 := by
  have hs1 : 1 < s.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  have hsum_r : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).comp_injective fun _ _ h => Nat.succ.inj h
  have hle_t : ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ ≤ ((n + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) := by
    intro n
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    rw [norm_div, norm_one, show ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, one_div, ← Real.rpow_neg hn_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hsum_c : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ s) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_t hsum_r).of_norm
  rw [hsum_c.tsum_eq_zero_add]
  simp only [CharP.cast_eq_zero, zero_add, one_cpow, div_one, add_sub_cancel_left]
  have hsum_shift_r : Summable (fun n : ℕ => ((n + 1 + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))) :=
    hsum_r.comp_injective fun _ _ h => Nat.succ.inj h
  have hsum_shift_c : Summable (fun n : ℕ => ‖(1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hle_t (n + 1)) hsum_shift_r
  have h2 := hsum_shift_r.sum_add_tsum_nat_add 2
  have htail := tsum_nat_rpow_tail_le (show (1 : ℝ) < 5 / 2 by norm_num) 3 (by norm_num)
  have h2p : (2 : ℝ) ^ (-(5 / 2 : ℝ)) ≤ 177 / 1000 := by
    rw [Real.rpow_neg zero_le_two]
    have hsq : (1000 / 177 : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (5 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul zero_le_two]; norm_num
    have hge : (1000 / 177 : ℝ) ≤ (2 : ℝ) ^ (5 / 2 : ℝ) := by
      nlinarith [Real.rpow_nonneg zero_le_two (5 / 2 : ℝ)]
    have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 1000 / 177) hge
    norm_num at hi ⊢; linarith
  have h3p : (3 : ℝ) ^ (-(5 / 2 : ℝ)) ≤ 65 / 1000 := by
    rw [Real.rpow_neg (by norm_num)]
    have hsq : (1000 / 65 : ℝ) ^ 2 ≤ ((3 : ℝ) ^ (5 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]; norm_num
    have hge : (1000 / 65 : ℝ) ≤ (3 : ℝ) ^ (5 / 2 : ℝ) := by
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (5 / 2 : ℝ)]
    have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 1000 / 65) hge
    norm_num at hi ⊢; linarith
  have h3m : (3 : ℝ) ^ (1 - (5 / 2 : ℝ)) ≤ 193 / 1000 := by
    rw [show 1 - (5 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num)]
    have hsq : (1000 / 193 : ℝ) ^ 2 ≤ ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]; norm_num
    have hge : (1000 / 193 : ℝ) ≤ (3 : ℝ) ^ (3 / 2 : ℝ) := by
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (3 / 2 : ℝ)]
    have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 1000 / 193) hge
    norm_num at hi ⊢; linarith
  calc ‖∑' n : ℕ, (1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖
      ≤ ∑' n : ℕ, ‖(1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ := norm_tsum_le_tsum_norm hsum_shift_c
    _ ≤ ∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) :=
        Summable.tsum_le_tsum (fun n => hle_t (n + 1)) hsum_shift_c hsum_shift_r
    _ = (∑ n ∈ Finset.range 2, ((n + 1 + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))) +
        ∑' n : ℕ, ((n + 3 + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) := by rw [← h2]
    _ ≤ ((2 : ℝ) ^ (-(5 / 2 : ℝ)) + (3 : ℝ) ^ (-(5 / 2 : ℝ))) + (3 : ℝ) ^ (1 - (5 / 2 : ℝ)) / (5 / 2 - 1) := by
        have hfin : ∑ n ∈ Finset.range 2, ((n + 1 + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) =
            (2 : ℝ) ^ (-(5 / 2 : ℝ)) + (3 : ℝ) ^ (-(5 / 2 : ℝ)) := by
          norm_num [Finset.sum_range_succ]
        rw [hfin]; linarith
    _ ≤ (177 / 1000 + 65 / 1000) + (193 / 1000) / (5 / 2 - 1) := by
        have ht2 : (3 : ℝ) ^ (1 - (5 / 2 : ℝ)) / (5 / 2 - 1) ≤ (193 / 1000) / (5 / 2 - 1) :=
          div_le_div_of_nonneg_right h3m (by norm_num)
        linarith
    _ ≤ 371 / 1000 := by norm_num

lemma norm_riemannZeta_re_ge_five_halves {s : ℂ} (hs : 5 / 2 ≤ s.re) :
    ‖riemannZeta s‖ ≤ 1371 / 1000 := by
  have h := norm_riemannZeta_sub_one_of_re_ge_five_halves hs
  have htri := norm_add_le (riemannZeta s - 1) 1
  simp only [sub_add_cancel, norm_one] at htri
  linarith

lemma re_riemannZeta_of_re_ge_five_halves {s : ℂ} (hs : 5 / 2 ≤ s.re) :
    (629 / 1000 : ℝ) ≤ (riemannZeta s).re := by
  have h := norm_riemannZeta_sub_one_of_re_ge_five_halves hs
  have hre := (Complex.abs_re_le_norm (riemannZeta s - 1)).trans h
  simp only [sub_re, one_re, abs_le] at hre
  linarith

end

end BuchstabSwitchingK2.FiniteSlabs
