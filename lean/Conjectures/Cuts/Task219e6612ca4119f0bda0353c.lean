import Mathlib
import Conjectures.Goldbach.DyadicCellShortPrimeFloor
import Conjectures.Cuts.Task0ca92a344cd3bff02389c0ef

set_option maxHeartbeats 2000000 in
section

open Finset Filter MeasureTheory Complex Set
open scoped BigOperators Topology Interval

namespace Conjectures.Cuts.Task219e6612ca4119f0bda0353c_aux

/-! ### Section 1: Functional-equation growth bounds and Huxley's Large Values Theorem -/

section HuxleyLargeValues

open OAI.Ostmann

private noncomputable def cGammaRatio : ℝ :=
  Real.exp ((59 + |Real.eulerMascheroniConstant|) * (3 / 4 : ℝ))

private lemma cGammaRatio_pos : 0 < cGammaRatio := Real.exp_pos _

/-- Bound on `‖Gammaℝ (1 - z) / Gammaℝ z‖` for `-1/4 ≤ Re(z) ≤ 1/2` and `z ≠ 0`. -/
lemma norm_gammaR_ratio_le (z : ℂ) (hz1 : -(1 / 4 : ℝ) ≤ z.re) (hz2 : z.re ≤ 1 / 2)
    (hz0 : z ≠ 0) :
    ‖Complex.Gammaℝ (1 - z) / Complex.Gammaℝ z‖ ≤
      cGammaRatio * (|z.im| + 2) ^ (1 / 2 - z.re) := by
  have h1z_re : 0 < (1 - z).re := by simp; linarith
  have h1z_ne : (1 : ℂ) - z ≠ 0 := by
    intro h; rw [h] at h1z_re; simp at h1z_re
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hpiC
  have hG1 : Complex.Gammaℝ (3 - z) = ((1 - z) / (2 * (Real.pi : ℂ))) * Complex.Gammaℝ (1 - z) := by
    have h := Complex.Gammaℝ_add_two h1z_ne
    have heq : (1 : ℂ) - z + 2 = 3 - z := by ring
    rw [heq] at h
    rw [h]
    field_simp [hpiC]
  have hGz := OAI.Ostmann.Vfu z
  have hratio : Complex.Gammaℝ (1 - z) / Complex.Gammaℝ z =
      (z / (1 - z)) * (Complex.Gammaℝ (3 - z) / Complex.Gammaℝ (z + 2)) := by
    rw [div_eq_mul_inv, hGz]
    have hG1' : Complex.Gammaℝ (1 - z) = (2 * (Real.pi : ℂ) / (1 - z)) * Complex.Gammaℝ (3 - z) := by
      rw [hG1]
      field_simp [h1z_ne, h2pi]
    rw [hG1']
    field_simp [h1z_ne, h2pi]
  rw [hratio, norm_mul]
  have hz_le_1z : ‖z / (1 - z)‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr h1z_ne)]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    nlinarith
  have hGratio : ‖Complex.Gammaℝ (3 - z) / Complex.Gammaℝ (z + 2)‖ ≤
      cGammaRatio * (|z.im| + 2) ^ (1 / 2 - z.re) := by
    rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, mul_div_mul_comm, norm_mul]
    have hpi_le : ‖(Real.pi : ℂ) ^ (-(3 - z) / 2) / (Real.pi : ℂ) ^ (-(z + 2) / 2)‖ ≤ 1 := by
      rw [← Complex.cpow_sub _ _ hpiC, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
      have hre : (-(3 - z) / 2 - -(z + 2) / 2).re = z.re - 1 / 2 := by
        simp only [sub_re, div_ofNat_re, neg_re, add_re, re_ofNat]
        ring
      rw [hre]
      linarith
    have hconj : ‖Complex.Gamma ((3 - z) / 2)‖ =
        ‖Complex.Gamma ((((3 - z.re) / 2 : ℝ) : ℂ) + ((z.im / 2 : ℝ) : ℂ) * I)‖ := by
      rw [← Complex.norm_conj, ← Complex.Gamma_conj]
      congr 2
      apply Complex.ext
      · simp only [map_div₀, map_sub, map_ofNat, div_ofNat_re, sub_re, re_ofNat, conj_re, add_re,
          ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
      · simp only [map_div₀, map_sub, map_ofNat, div_ofNat_im, sub_im, im_ofNat, conj_im, zero_sub,
          neg_neg, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
          zero_add]
    have hden_eq : (z + 2) / 2 = (((z.re + 2) / 2 : ℝ) : ℂ) + ((z.im / 2 : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp only [div_ofNat_re, add_re, re_ofNat, ofReal_re, mul_re, I_re, mul_zero,
          ofReal_im, I_im, mul_one, sub_zero, add_zero]
      · simp only [div_ofNat_im, add_im, im_ofNat, add_zero, ofReal_im, mul_im, ofReal_re,
          I_im, mul_one, I_re, mul_zero, zero_add]
    have hnorm_G : ‖Complex.Gamma ((3 - z) / 2) / Complex.Gamma ((z + 2) / 2)‖ =
        ‖Complex.Gamma ((((3 - z.re) / 2 : ℝ) : ℂ) + ((z.im / 2 : ℝ) : ℂ) * I)‖ /
        ‖Complex.Gamma ((((z.re + 2) / 2 : ℝ) : ℂ) + ((z.im / 2 : ℝ) : ℂ) * I)‖ := by
      rw [norm_div, hconj, hden_eq]
    rw [hnorm_G]
    have hut := OAI.Ostmann.V1ut ((z.re + 2) / 2) ((3 - z.re) / 2) (z.im / 2) 0
      (by linarith) (by linarith) (by linarith)
    simp only [Complex.ofReal_zero, add_zero, abs_zero] at hut
    have hba : (3 - z.re) / 2 - (z.re + 2) / 2 = 1 / 2 - z.re := by ring
    rw [hba] at hut
    have hexp_le : Real.exp ((59 + |Real.eulerMascheroniConstant|) * (1 / 2 - z.re)) ≤ cGammaRatio := by
      unfold cGammaRatio
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left (by linarith)
      positivity
    have him_le : (|z.im / 2| + 2) ^ (1 / 2 - z.re) ≤ (|z.im| + 2) ^ (1 / 2 - z.re) := by
      apply Real.rpow_le_rpow (by positivity) _ (by linarith)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_nonneg z.im]
    calc
      ‖(Real.pi : ℂ) ^ (-(3 - z) / 2) / (Real.pi : ℂ) ^ (-(z + 2) / 2)‖ *
          (‖Complex.Gamma ((((3 - z.re) / 2 : ℝ) : ℂ) + ((z.im / 2 : ℝ) : ℂ) * I)‖ /
            ‖Complex.Gamma ((((z.re + 2) / 2 : ℝ) : ℂ) + ((z.im / 2 : ℝ) : ℂ) * I)‖)
          ≤ 1 * (Real.exp ((59 + |Real.eulerMascheroniConstant|) * (1 / 2 - z.re)) *
            (|z.im / 2| + 2) ^ (1 / 2 - z.re)) :=
        mul_le_mul hpi_le hut (by positivity) zero_le_one
      _ ≤ cGammaRatio * (|z.im| + 2) ^ (1 / 2 - z.re) := by
        rw [one_mul]
        exact mul_le_mul hexp_le him_le (by positivity) cGammaRatio_pos.le
  calc
    ‖z / (1 - z)‖ * ‖Complex.Gammaℝ (3 - z) / Complex.Gammaℝ (z + 2)‖
        ≤ 1 * (cGammaRatio * (|z.im| + 2) ^ (1 / 2 - z.re)) :=
      mul_le_mul hz_le_1z hGratio (norm_nonneg _) zero_le_one
    _ = cGammaRatio * (|z.im| + 2) ^ (1 / 2 - z.re) := one_mul _

/-- Functional equation norm identity for `riemannZeta` at `z ≠ 0` with `Re(z) < 1`. -/
lemma norm_riemannZeta_eq_one_sub (z : ℂ) (hz0 : z ≠ 0) (hz1 : z.re < 1) :
    ‖riemannZeta z‖ = ‖riemannZeta (1 - z)‖ * ‖Complex.Gammaℝ (1 - z) / Complex.Gammaℝ z‖ := by
  have h1z_re : 0 < (1 - z).re := by simp; linarith
  have h1z0 : (1 : ℂ) - z ≠ 0 := by intro h; rw [h] at h1z_re; simp at h1z_re
  rw [riemannZeta_def_of_ne_zero hz0, riemannZeta_def_of_ne_zero h1z0,
    ← completedRiemannZeta_one_sub z, norm_div, norm_div, norm_div]
  have hGne : ‖Complex.Gammaℝ (1 - z)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Complex.Gammaℝ_ne_zero_of_re_pos h1z_re)
  field_simp [hGne]

/-- Elementary Dirichlet series bound `‖ζ(s)‖ ≤ 1 + 1/(Re(s)-1)` for `Re(s) > 1`. -/
lemma norm_riemannZeta_re_gt_one (s : ℂ) (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ 1 + 1 / (s.re - 1) := by
  rw [zeta_eq_tsum_one_div_nat_cpow hs]
  have hs0_ne : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  have hsre_sub_pos : 0 < s.re - 1 := by linarith
  have hsum : Summable (fun n : ℕ => ‖(1 : ℂ) / (n : ℂ) ^ s‖) := by
    refine ((Real.summable_one_div_nat_rpow (p := s.re)).mpr hs).congr (fun n => ?_)
    by_cases hn : n = 0
    · subst n
      have hsr0 : s.re ≠ 0 := by linarith
      simp [Complex.zero_cpow hs0_ne, Real.zero_rpow hsr0]
    · have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  have hpart : ∀ N : ℕ, (∑ n ∈ Finset.range N, ‖(1 : ℂ) / (n : ℂ) ^ s‖) ≤ 1 + 1 / (s.re - 1) := by
    intro N
    have hterm (k : ℕ) (hk : 2 ≤ k) :
        ‖(1 : ℂ) / (k : ℂ) ^ s‖ ≤
          (((k - 1 : ℕ) : ℝ) ^ (1 - s.re) - (k : ℝ) ^ (1 - s.re)) / (s.re - 1) := by
      have hkpos : 0 < k := by omega
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
      have hkm1_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
      rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hkpos]
      have hderiv : ∀ x ∈ Set.uIcc (((k - 1 : ℕ) : ℝ)) (k : ℝ),
          HasDerivAt (fun t : ℝ => t ^ (1 - s.re) / (1 - s.re)) (x ^ (-s.re)) x := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        have hxp : 0 < x := lt_of_lt_of_le hkm1_pos hx.1
        have hd := (Real.hasDerivAt_rpow_const (Or.inl hxp.ne') (p := 1 - s.re)).div_const (1 - s.re)
        have hne : (1 : ℝ) - s.re ≠ 0 := by linarith
        have heq : (1 - s.re) * x ^ (1 - s.re - 1) / (1 - s.re) = x ^ (-s.re) := by
          rw [mul_div_cancel_left₀ _ hne]
          congr 1; ring
        rwa [heq] at hd
      have hcont : ContinuousOn (fun t : ℝ => t ^ (-s.re)) (Set.uIcc (((k - 1 : ℕ) : ℝ)) (k : ℝ)) := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        exact (Real.continuousAt_rpow_const x (-s.re) (Or.inl (lt_of_lt_of_le hkm1_pos hx.1).ne')).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
      have hmono : ∀ x ∈ Set.uIoc (((k - 1 : ℕ) : ℝ)) (k : ℝ),
          (k : ℝ) ^ (-s.re) ≤ x ^ (-s.re) := by
        intro x hx
        rw [Set.uIoc_of_le (by linarith)] at hx
        exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hkm1_pos hx.1.le) hx.2 (by linarith)
      have hint := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
        intervalIntegrable_const hcont.intervalIntegrable (fun x hx => by
          exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hkm1_pos hx.1) hx.2 (by linarith))
      rw [intervalIntegral.integral_const, smul_eq_mul, hftc,
        show (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 by linarith, one_mul] at hint
      rw [one_div, ← Real.rpow_neg (by positivity)]
      have halg : (k : ℝ) ^ (1 - s.re) / (1 - s.re) - ((k - 1 : ℕ) : ℝ) ^ (1 - s.re) / (1 - s.re) =
          (((k - 1 : ℕ) : ℝ) ^ (1 - s.re) - (k : ℝ) ^ (1 - s.re)) / (s.re - 1) := by
        have h1 : (1 : ℝ) - s.re = -(s.re - 1) := by ring
        rw [h1]
        field_simp [show s.re - 1 ≠ 0 by linarith]
        ring
      linarith [hint, halg]
    -- Induction on N for the telescoping sum
    have htele : ∀ M : ℕ, 1 ≤ M →
        (∑ k ∈ Finset.Icc 2 M, ‖(1 : ℂ) / (k : ℂ) ^ s‖) ≤
          (1 - (M : ℝ) ^ (1 - s.re)) / (s.re - 1) := by
      intro M hM
      induction M with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 0
        · subst m; simp
        · have hm1 : 1 ≤ m := by omega
          have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have h1 := ih hm1
          have h2 := hterm (m + 1) (by omega)
          have hsub : (m + 1 - 1 : ℕ) = m := by omega
          rw [hsub] at h2
          calc
            ‖(1 : ℂ) / ((m + 1 : ℕ) : ℂ) ^ s‖ + ∑ k ∈ Finset.Icc 2 m, ‖(1 : ℂ) / (k : ℂ) ^ s‖
                ≤ ((m : ℝ) ^ (1 - s.re) - ((m + 1 : ℕ) : ℝ) ^ (1 - s.re)) / (s.re - 1) +
                    (1 - (m : ℝ) ^ (1 - s.re)) / (s.re - 1) := add_le_add h2 h1
            _ = (1 - ((m + 1 : ℕ) : ℝ) ^ (1 - s.re)) / (s.re - 1) := by ring
    rcases N with _ | _ | m
    · simp only [Finset.sum_range_zero]; positivity
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero]
      rw [Complex.zero_cpow hs0_ne, div_zero, norm_zero]
      positivity
    · have hsplit : Finset.range (m + 2) = insert 0 (insert 1 (Finset.Icc 2 (m + 1))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have h0 : ‖(1 : ℂ) / ((0 : ℕ) : ℂ) ^ s‖ = 0 := by simp [Complex.zero_cpow hs0_ne]
      have h1 : ‖(1 : ℂ) / ((1 : ℕ) : ℂ) ^ s‖ = 1 := by simp
      rw [h0, h1, zero_add]
      have ht := htele (m + 1) (by omega)
      have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ (1 - s.re) := by positivity
      have hle : (1 - ((m + 1 : ℕ) : ℝ) ^ (1 - s.re)) / (s.re - 1) ≤ 1 / (s.re - 1) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      linarith
  exact Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hpart

/-- Bound on `‖ζ(1 + i t)‖` for `|t| ≥ 1` via `OAI.V2.V1y9`. -/
lemma norm_riemannZeta_one_add_I_le (t : ℝ) (ht : 1 ≤ |t|) :
    ‖riemannZeta (1 + (t : ℂ) * I)‖ ≤ 6 + Real.log (|t| + 1) := by
  let s : ℂ := 1 + (t : ℂ) * I
  have hsre : s.re = 1 := by simp [s]
  have hsim : s.im = t := by simp [s]
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp [s] at this
    have ht0 : |t| = 0 := by simp [this]
    linarith
  let N : ℕ := ⌈|t|⌉₊
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : |t| ≤ 0 := Nat.ceil_eq_zero.mp h0
    linarith)
  have hNge : |t| ≤ (N : ℝ) := Nat.le_ceil |t|
  have hNle : (N : ℝ) ≤ |t| + 1 := (Nat.ceil_lt_add_one (abs_nonneg t)).le
  have happrox := OAI.V2.V1y9 (s := s) (by rw [hsre]; norm_num) hs1 hN1
  have hsum_le : ‖∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ 1 + Real.log (|t| + 1) := by
    calc
      ‖∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s)‖
          ≤ ∑ n ∈ Finset.range N, ‖((n + 1 : ℕ) : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
          simp [hsre, Real.rpow_neg_one, one_div]
      _ = (harmonic N : ℝ) := by
          unfold harmonic
          push_cast
          simp [one_div]
      _ ≤ 1 + Real.log (N : ℝ) := harmonic_le_one_add_log N
      _ ≤ 1 + Real.log (|t| + 1) := by
          linarith [Real.log_le_log (by exact_mod_cast hN1) hNle]
  have h1ms : ‖(1 : ℂ) - s‖ = |t| := by
    have : (1 : ℂ) - s = -((t : ℂ) * I) := by simp [s]
    rw [this, norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hs_norm : ‖s‖ ≤ 1 + |t| := by
    have : ‖(1 : ℂ) + (t : ℂ) * I‖ ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
    simpa [s, Real.norm_eq_abs] using this
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have herr1 : (N : ℝ) ^ (1 - s.re) / ‖1 - s‖ ≤ 1 := by
    rw [hsre, sub_self, Real.rpow_zero, h1ms]
    exact div_le_one_of_le₀ ht (abs_nonneg t)
  have herr2 : (N : ℝ) ^ (-s.re) / 2 ≤ 1 / 2 := by
    rw [hsre, Real.rpow_neg_one]
    have hinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN1)
    linarith
  have herr3 : ‖s‖ * (N : ℝ) ^ (-s.re) / s.re ≤ 2 := by
    rw [hsre, div_one, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hNpos]
    linarith
  have htri := norm_sub_le (riemannZeta s - ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s))
    (-(∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s)))
  simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
  linarith

/-- Growth bound for `riemannZeta (-δ + i t)` with `0 < δ ≤ 1/4`. -/
lemma norm_riemannZeta_neg_le (δ t : ℝ) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ‖riemannZeta ((-δ : ℝ) + (t : ℂ) * I)‖ ≤
      cGammaRatio * (|t| + 2) ^ (1 / 2 + δ) * (1 + 1 / δ) := by
  let z : ℂ := (-δ : ℝ) + (t : ℂ) * I
  have hzre : z.re = -δ := by simp [z]
  have hzim : z.im = t := by simp [z]
  have hz0 : z ≠ 0 := by intro h; rw [h] at hzre; simp at hzre; linarith
  rw [norm_riemannZeta_eq_one_sub z hz0 (by linarith)]
  have h1zre : (1 - z).re = 1 + δ := by simp [z]
  have hzeta := norm_riemannZeta_re_gt_one (1 - z) (by linarith)
  rw [h1zre, add_sub_cancel_left] at hzeta
  have hgam := norm_gammaR_ratio_le z (by linarith) (by linarith) hz0
  rw [hzre, hzim, show 1 / 2 - -δ = 1 / 2 + δ by ring] at hgam
  calc
    ‖riemannZeta (1 - z)‖ * ‖Complex.Gammaℝ (1 - z) / Complex.Gammaℝ z‖
        ≤ (1 + 1 / δ) * (cGammaRatio * (|t| + 2) ^ (1 / 2 + δ)) :=
      mul_le_mul hzeta hgam (norm_nonneg _) (by positivity)
    _ = cGammaRatio * (|t| + 2) ^ (1 / 2 + δ) * (1 + 1 / δ) := by ring

/-- Growth bound for `riemannZeta (i t)` with `|t| ≥ 1`. -/
lemma norm_riemannZeta_zero_re_le (t : ℝ) (ht : 1 ≤ |t|) :
    ‖riemannZeta ((t : ℂ) * I)‖ ≤
      cGammaRatio * (|t| + 2) ^ (1 / 2 : ℝ) * (6 + Real.log (|t| + 1)) := by
  let z : ℂ := (t : ℂ) * I
  have hzre : z.re = 0 := by simp [z]
  have hzim : z.im = t := by simp [z]
  have hz0 : z ≠ 0 := by
    intro h; rw [h] at hzim; simp at hzim
    have ht0 : |t| = 0 := by simp [hzim]
    linarith
  rw [norm_riemannZeta_eq_one_sub z hz0 (by linarith)]
  have h1z : (1 : ℂ) - z = 1 + ((-t : ℝ) : ℂ) * I := by
    simp [z]; ring
  have hzeta : ‖riemannZeta (1 - z)‖ ≤ 6 + Real.log (|t| + 1) := by
    rw [h1z]
    simpa [abs_neg] using norm_riemannZeta_one_add_I_le (-t) (by simpa [abs_neg] using ht)
  have hgam := norm_gammaR_ratio_le z (by linarith) (by linarith) hz0
  rw [hzre, hzim, sub_zero] at hgam
  have hlog_nn : 0 ≤ 6 + Real.log (|t| + 1) := by
    have : 0 ≤ Real.log (|t| + 1) := Real.log_nonneg (by linarith [abs_nonneg t])
    linarith
  calc
    ‖riemannZeta (1 - z)‖ * ‖Complex.Gammaℝ (1 - z) / Complex.Gammaℝ z‖
        ≤ (6 + Real.log (|t| + 1)) * (cGammaRatio * (|t| + 2) ^ (1 / 2 : ℝ)) :=
      mul_le_mul hzeta hgam (norm_nonneg _) hlog_nn
    _ = cGammaRatio * (|t| + 2) ^ (1 / 2 : ℝ) * (6 + Real.log (|t| + 1)) := by ring

/-- Uniform polynomial growth of `riemannZeta` across `-1/4 ≤ Re(z) ≤ 2`, `|Im(z)| ≥ 2`. -/
lemma norm_riemannZeta_strip_le (z : ℂ) (hz1 : -(1 / 4 : ℝ) ≤ z.re) (hz2 : z.re ≤ 2)
    (him : 2 ≤ |z.im|) :
    ‖riemannZeta z‖ ≤ 5 * (cGammaRatio + 1) * (|z.im| + 3) ^ (7 / 4 : ℝ) := by
  have h1_le : (1 : ℝ) ≤ |z.im| + 3 := by linarith
  by_cases hhalf : 1 / 2 ≤ z.re
  · have hd : (1 / 2 : ℝ) ≤ ‖z - 1‖ := by
      have h1 : |z.im| ≤ ‖z - 1‖ := by
        simpa using Complex.abs_im_le_norm (z - 1)
      linarith
    have h := Vin.V1hr z hhalf (by linarith) hd
    have hpow : 3 + |z.im| ≤ (|z.im| + 3) ^ (7 / 4 : ℝ) := by
      calc
        3 + |z.im| = (|z.im| + 3) ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
        _ ≤ (|z.im| + 3) ^ (7 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1_le (by norm_num)
    have hcg : (1 : ℝ) ≤ cGammaRatio + 1 := by linarith [cGammaRatio_pos]
    nlinarith [h, hpow, hcg, Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ |z.im| + 3) (7 / 4 : ℝ)]
  · have hzlt : z.re ≤ 1 / 2 := le_of_not_ge hhalf
    have hz0 : z ≠ 0 := by
      intro h; rw [h] at him; simp at him; linarith
    rw [norm_riemannZeta_eq_one_sub z hz0 (by linarith)]
    have h1z_re1 : 1 / 2 ≤ (1 - z).re := by simp; linarith
    have h1z_re2 : (1 - z).re ≤ 3 := by simp; linarith
    have h1z_im : |(1 - z).im| = |z.im| := by simp
    have hd : (1 / 2 : ℝ) ≤ ‖(1 - z) - 1‖ := by
      have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      simpa using (by linarith : 1 / 2 ≤ ‖z‖)
    have hzeta := Vin.V1hr (1 - z) h1z_re1 h1z_re2 hd
    rw [h1z_im] at hzeta
    have hgam := norm_gammaR_ratio_le z hz1 hzlt hz0
    have hpow_g : (|z.im| + 2) ^ (1 / 2 - z.re) ≤ (|z.im| + 3) ^ (3 / 4 : ℝ) := by
      calc
        (|z.im| + 2) ^ (1 / 2 - z.re) ≤ (|z.im| + 3) ^ (1 / 2 - z.re) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
        _ ≤ (|z.im| + 3) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1_le (by linarith)
    have hprod : (3 + |z.im|) * (|z.im| + 3) ^ (3 / 4 : ℝ) = (|z.im| + 3) ^ (7 / 4 : ℝ) := by
      rw [show 3 + |z.im| = |z.im| + 3 by ring,
        ← Real.rpow_one_add' (by linarith : (0 : ℝ) ≤ |z.im| + 3) (by norm_num)]
      norm_num
    calc
      ‖riemannZeta (1 - z)‖ * ‖Complex.Gammaℝ (1 - z) / Complex.Gammaℝ z‖
          ≤ (5 * (3 + |z.im|)) * (cGammaRatio * (|z.im| + 3) ^ (3 / 4 : ℝ)) :=
        mul_le_mul hzeta (hgam.trans (mul_le_mul_of_nonneg_left hpow_g cGammaRatio_pos.le))
          (norm_nonneg _) (by positivity)
      _ = 5 * cGammaRatio * ((3 + |z.im|) * (|z.im| + 3) ^ (3 / 4 : ℝ)) := by ring
      _ = 5 * cGammaRatio * (|z.im| + 3) ^ (7 / 4 : ℝ) := by rw [hprod]
      _ ≤ 5 * (cGammaRatio + 1) * (|z.im| + 3) ^ (7 / 4 : ℝ) := by
        have : 0 ≤ (|z.im| + 3) ^ (7 / 4 : ℝ) := by positivity
        nlinarith

/-- Smooth Fejér-like Dirichlet kernel `∑_{1 ≤ n ≤ Y} Vh(n/Y) n^{-iτ}`. -/
noncomputable def kernelSum (Y τ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, Vh ((n : ℝ) / Y) * (n : ℂ) ^ (-(I * (τ : ℂ)))

/-- Mellin integrand `ζ(iτ + w) Y^w V1i(w)`. -/
noncomputable def kernelIntegrand (Y τ : ℝ) (w : ℂ) : ℂ :=
  riemannZeta (I * (τ : ℂ) + w) * (Y : ℂ) ^ w * V1i w

/-- Exact Mellin vertical-line identity for `kernelSum Y τ` at `Re(w) = 2`. -/
lemma kernelSum_eq_mellin (Y : ℝ) (hY : 1 ≤ Y) (τ : ℝ) :
    kernelSum Y τ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ u : ℝ, kernelIntegrand Y τ ((2 : ℂ) + (u : ℂ) * I) := by
  have hYpos : 0 < Y := by linarith
  have hYC : (Y : ℂ) ≠ 0 := by exact_mod_cast hYpos.ne'
  let f : ℕ → ℝ → ℂ := fun n u =>
    (if n = 0 then (0 : ℂ) else (n : ℂ) ^ (-(I * (τ : ℂ) + ((2 : ℂ) + (u : ℂ) * I)))) *
      (Y : ℂ) ^ ((2 : ℂ) + (u : ℂ) * I) * V1i ((2 : ℂ) + (u : ℂ) * I)
  have hf_norm (n : ℕ) (u : ℝ) :
      ‖f n u‖ = (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(2 : ℝ))) * Y ^ 2 * ‖V1i ((2 : ℂ) + (u : ℂ) * I)‖ := by
    dsimp only [f]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hYpos]
    have h2re : ((2 : ℂ) + (u : ℂ) * I).re = 2 := by simp
    rw [h2re, Real.rpow_two]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have hre : (-(I * (τ : ℂ) + ((2 : ℂ) + (u : ℂ) * I))).re = -2 := by simp
      rw [hre]
  have hf_cont (n : ℕ) : Continuous (f n) := by
    dsimp only [f]
    have hline : Continuous (fun u : ℝ => (2 : ℂ) + (u : ℂ) * I) := by fun_prop
    have hk : Continuous (fun u : ℝ => V1i ((2 : ℂ) + (u : ℂ) * I)) := by
      unfold V1i
      apply continuous_const.div (by fun_prop)
      intro u
      apply mul_ne_zero
      · apply mul_ne_zero <;> norm_num [Complex.ext_iff]
      · norm_num [Complex.ext_iff]
    have hpow : Continuous (fun u : ℝ => (Y : ℂ) ^ ((2 : ℂ) + (u : ℂ) * I)) :=
      hline.const_cpow (Or.inl hYC)
    by_cases hn : n = 0
    · simp [hn]; exact continuous_const
    · simp only [hn, ↓reduceIte]
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      have hnp : Continuous (fun u : ℝ => (n : ℂ) ^ (-(I * (τ : ℂ) + ((2 : ℂ) + (u : ℂ) * I)))) :=
        (by fun_prop : Continuous (fun u : ℝ => -(I * (τ : ℂ) + ((2 : ℂ) + (u : ℂ) * I)))).const_cpow (Or.inl hnC)
      exact (hnp.mul hpow).mul hk
  have hf_int (n : ℕ) : Integrable (f n) := by
    have hk := (OAI.Ostmann.V9y 2 (by norm_num)).norm
    refine (hk.const_mul ((if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(2 : ℝ))) * Y ^ 2)).mono'
      (hf_cont n).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    rw [hf_norm n u]
    norm_num
  have hf_sum : Summable (fun n : ℕ => ∫ u : ℝ, ‖f n u‖) := by
    have hp : Summable (fun n : ℕ => (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(2 : ℝ)))) := by
      refine ((Real.summable_one_div_nat_rpow (p := 2)).mpr (by norm_num)).congr (fun n => ?_)
      by_cases hn : n = 0
      · simp [hn]
      · simp [hn, Real.rpow_neg (Nat.cast_nonneg n), one_div]
    refine ((hp.mul_right (Y ^ 2)).mul_right (∫ u : ℝ, ‖V1i ((2 : ℂ) + (u : ℂ) * I)‖)).congr (fun n => ?_)
    simp_rw [hf_norm n, integral_const_mul]
  have hf_eval (n : ℕ) : ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ u : ℝ, f n u) =
      if n = 0 then 0 else Vh ((n : ℝ) / Y) * (n : ℂ) ^ (-(I * (τ : ℂ))) := by
    by_cases hn : n = 0
    · simp [f, hn]
    · simp only [hn, ↓reduceIte]
      have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      have heq (u : ℝ) : f n u =
          (n : ℂ) ^ (-(I * (τ : ℂ))) *
            ((((n : ℝ) / Y : ℝ) : ℂ) ^ (-((2 : ℂ) + (u : ℂ) * I)) * V1i ((2 : ℂ) + (u : ℂ) * I)) := by
        dsimp only [f]
        simp only [hn, ↓reduceIte]
        rw [show -(I * (τ : ℂ) + ((2 : ℂ) + (u : ℂ) * I)) = -(I * (τ : ℂ)) + -((2 : ℂ) + (u : ℂ) * I) by ring,
          Complex.cpow_add _ _ hnC, Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hnR.le hYpos.le,
          Complex.cpow_neg (Y : ℂ), Complex.ofReal_natCast, div_inv_eq_mul]
        ring
      simp_rw [heq]
      rw [integral_const_mul]
      have hinv := OAI.Ostmann.Vfk 2 ((n : ℝ) / Y) (by norm_num) (div_pos hnR hYpos)
      change ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ u : ℝ,
        (((n : ℝ) / Y : ℝ) : ℂ) ^ (-((2 : ℂ) + (u : ℂ) * I)) * V1i ((2 : ℂ) + (u : ℂ) * I)) =
        Vh ((n : ℝ) / Y) at hinv
      calc
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ((n : ℂ) ^ (-(I * (τ : ℂ))) *
            ∫ u : ℝ, (((n : ℝ) / Y : ℝ) : ℂ) ^ (-((2 : ℂ) + (u : ℂ) * I)) * V1i ((2 : ℂ) + (u : ℂ) * I))
            = (n : ℂ) ^ (-(I * (τ : ℂ))) * (((1 / (2 * Real.pi) : ℝ) : ℂ) *
                ∫ u : ℝ, (((n : ℝ) / Y : ℝ) : ℂ) ^ (-((2 : ℂ) + (u : ℂ) * I)) * V1i ((2 : ℂ) + (u : ℂ) * I)) := by ring
        _ = (n : ℂ) ^ (-(I * (τ : ℂ))) * Vh ((n : ℝ) / Y) := by rw [hinv]
        _ = Vh ((n : ℝ) / Y) * (n : ℂ) ^ (-(I * (τ : ℂ))) := by ring
  have htsum_eq : kernelSum Y τ = ∑' n : ℕ, (if n = 0 then (0 : ℂ) else Vh ((n : ℝ) / Y) * (n : ℂ) ^ (-(I * (τ : ℂ)))) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 ⌊Y⌋₊)]
    · apply Finset.sum_congr rfl
      intro n hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp [hn0]
    · intro n hn
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte]
        have hgt : ⌊Y⌋₊ < n := by
          by_contra hle
          exact hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, le_of_not_gt hle⟩)
        have hYlt : Y < (n : ℝ) := (Nat.floor_lt hYpos.le).mp hgt
        rw [OAI.Ostmann.Ve2 ((n : ℝ) / Y) ((one_le_div hYpos).mpr hYlt.le), zero_mul]
  rw [htsum_eq]
  simp_rw [← hf_eval]
  rw [tsum_mul_left, integral_tsum_of_summable_integral_norm hf_int hf_sum]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  dsimp only [f, kernelIntegrand]
  rw [tsum_mul_right, tsum_mul_right]
  congr 2
  have hre : 1 < (I * (τ : ℂ) + ((2 : ℂ) + (u : ℂ) * I)).re := by simp
  rw [zeta_eq_tsum_one_div_nat_cpow hre]
  congr 1
  ext n
  by_cases hn : n = 0
  · subst n
    have hne : I * (τ : ℂ) + ((2 : ℂ) + (u : ℂ) * I) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    simp [Complex.zero_cpow hne]
  · simp only [hn, ↓reduceIte, one_div, ← Complex.cpow_neg]

/-- Helper: rectangle integral of `kernelIntegrand Y τ` on `[-δ, 2] × [-T, T]`. -/
private lemma kernelSum_rect_eval (Y τ δ T : ℝ) (hY : 1 ≤ Y) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hT : |τ| + 2 < T) :
    V9 (kernelIntegrand Y τ) (-δ) 2 (-T) T =
      (2 * (Real.pi : ℂ) * I) *
        ((Y : ℂ) ^ (1 - I * (τ : ℂ)) / ((1 - I * (τ : ℂ)) * (2 - I * (τ : ℂ)) * (3 - I * (τ : ℂ))) +
          riemannZeta (I * (τ : ℂ)) / 2) := by
  have hYpos : 0 < Y := by linarith
  have hYC : (Y : ℂ) ≠ 0 := by exact_mod_cast hYpos.ne'
  have hTpos : 0 < T := by linarith [abs_nonneg τ]
  let p : ℂ := 1 - I * (τ : ℂ)
  have hp_re : p.re = 1 := by simp [p]
  have hp_im : p.im = -τ := by simp [p]
  have hp_ne : p ≠ 0 := by intro h; rw [h] at hp_re; simp at hp_re
  let g : ℂ → ℂ := fun w => Vt (I * (τ : ℂ) + w) * (Y : ℂ) ^ w / ((w + 1) * (w + 2))
  have hg_an (w : ℂ) (hw : -1 < w.re) : AnalyticAt ℂ g w := by
    have h1 : w + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    have h2 : w + 2 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    exact (((OAI.Ostmann.V2x (I * (τ : ℂ) + w)).comp (analyticAt_const.add analyticAt_id)).mul
      ((differentiable_id.const_cpow (Or.inl hYC)).analyticAt w)).div
        ((analyticAt_id.add analyticAt_const).mul (analyticAt_id.add analyticAt_const))
        (mul_ne_zero h1 h2)
  have h1 : ∀ w ∈ uIcc (-δ) 2 ×ℂ uIcc (-T) T, AnalyticAt ℂ g w := by
    intro w hw
    have hre : -δ ≤ w.re := by
      have := hw.1
      rw [uIcc_of_le (by linarith : -δ ≤ 2)] at this
      exact this.1
    exact hg_an w (by linarith)
  have h0in : -δ < (0 : ℂ).re ∧ (0 : ℂ).re < 2 ∧ -T < (0 : ℂ).im ∧ (0 : ℂ).im < T := by
    simp only [zero_re, zero_im]
    exact ⟨by linarith, by norm_num, by linarith, hTpos⟩
  have hpin : -δ < p.re ∧ p.re < 2 ∧ -T < p.im ∧ p.im < T := by
    rw [hp_re, hp_im]
    refine ⟨by linarith, by norm_num, ?_, ?_⟩
    · linarith [le_abs_self τ]
    · linarith [neg_le_abs τ]
  have hker_eq : EqOn (kernelIntegrand Y τ)
      (fun w => p⁻¹ * (g w / (w - p) + (-1 : ℂ) * (g w / (w - 0)))) (V3c (-δ) 2 (-T) T) := by
    intro w hw
    have hw0 : w ≠ 0 := V5n h0in hw
    have hwp : w ≠ p := V5n hpin hw
    have hsw1 : I * (τ : ℂ) + w ≠ 1 := by
      intro h; apply hwp; linear_combination h
    have hw1 : w + 1 ≠ 0 := by
      have hre : -δ ≤ w.re := by
        have := hw.1; rw [uIcc_of_le (by linarith : -δ ≤ 2)] at this; exact this.1
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hw2 : w + 2 ≠ 0 := by
      have hre : -δ ≤ w.re := by
        have := hw.1; rw [uIcc_of_le (by linarith : -δ ≤ 2)] at this; exact this.1
      intro h; have := congrArg Complex.re h; simp at this; linarith
    dsimp only [kernelIntegrand, g, V1i]
    rw [OAI.Ostmann.V4y (I * (τ : ℂ) + w) hsw1]
    have hsub : I * (τ : ℂ) + w - 1 = w - p := by dsimp [p]; ring
    rw [hsub]
    field_simp [hp_ne, hw0, hwp, hw1, hw2]
    ring
  have hI1 : RectangleIntegrable (fun w => g w / (w - p)) (-δ) 2 (-T) T := by
    apply V5a
    intro w hw
    have hwp : w ≠ p := V5n hpin hw
    exact ((h1 w ⟨hw.1, hw.2.1⟩).continuousAt.div
      (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hwp)).continuousWithinAt
  have hI2 : RectangleIntegrable (fun w => (-1 : ℂ) * (g w / (w - 0))) (-δ) 2 (-T) T := by
    apply RectangleIntegrable.const_mul
    apply V5a
    intro w hw
    have hw0 : w ≠ 0 := V5n h0in hw
    exact ((h1 w ⟨hw.1, hw.2.1⟩).continuousAt.div
      (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hw0)).continuousWithinAt
  rw [Vav hker_eq, V8r, V99 hI1 hI2, V8r,
    V4e.V1ho g p (-δ) 2 (-T) T hpin.1 hpin.2.1 hpin.2.2.1 hpin.2.2.2 h1,
    V4e.V1ho g 0 (-δ) 2 (-T) T h0in.1 h0in.2.1 h0in.2.2.1 h0in.2.2.2 h1]
  have hgp : g p = (Y : ℂ) ^ p / ((p + 1) * (p + 2)) := by
    dsimp only [g]
    have : I * (τ : ℂ) + p = 1 := by dsimp [p]; ring
    rw [this, OAI.Ostmann.V1wk, one_mul]
  have hg0 : g 0 = -p * riemannZeta (I * (τ : ℂ)) / 2 := by
    dsimp only [g]
    have hne1 : I * (τ : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this
    rw [add_zero, Complex.cpow_zero, mul_one, OAI.Ostmann.V4y (I * (τ : ℂ)) hne1]
    have : I * (τ : ℂ) - 1 = -p := by dsimp [p]; ring
    rw [this]
    ring
  rw [hgp, hg0]
  have hp1 : p + 1 = 2 - I * (τ : ℂ) := by dsimp [p]; ring
  have hp2 : p + 2 = 3 - I * (τ : ℂ) := by dsimp [p]; ring
  rw [hp1, hp2]
  have h1n : (1 - I * (τ : ℂ)) ≠ 0 := hp_ne
  have h2n : (2 - I * (τ : ℂ)) ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  have h3n : (3 - I * (τ : ℂ)) ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  dsimp only [p]
  field_simp [h1n, h2n, h3n]

/-- Helper: integrability of `kernelIntegrand Y τ` on the right line `Re(w) = 2`. -/
private lemma kernelIntegrand_integrable_right (Y τ : ℝ) (hY : 1 ≤ Y) :
    Integrable (fun u : ℝ => kernelIntegrand Y τ ((2 : ℂ) + (u : ℂ) * I)) := by
  have hYpos : 0 < Y := by linarith
  have hYC : (Y : ℂ) ≠ 0 := by exact_mod_cast hYpos.ne'
  have hline : Continuous (fun u : ℝ => (2 : ℂ) + (u : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcont : Continuous (fun u : ℝ => kernelIntegrand Y τ ((2 : ℂ) + (u : ℂ) * I)) := by
    unfold kernelIntegrand V1i
    have hz : Continuous (fun u : ℝ => riemannZeta (I * (τ : ℂ) + ((2 : ℂ) + (u : ℂ) * I))) :=
      continuous_iff_continuousAt.mpr fun u => (differentiableAt_riemannZeta (by
        intro h; have := congrArg Complex.re h; simp at this)).continuousAt.comp
          (continuous_const.add hline).continuousAt
    have hpow : Continuous (fun u : ℝ => (Y : ℂ) ^ ((2 : ℂ) + (u : ℂ) * I)) :=
      hline.const_cpow (Or.inl hYC)
    have hden : Continuous (fun u : ℝ => ((2 : ℂ) + (u : ℂ) * I) *
        (((2 : ℂ) + (u : ℂ) * I) + 1) * (((2 : ℂ) + (u : ℂ) * I) + 2)) :=
      (hline.mul (hline.add continuous_const)).mul (hline.add continuous_const)
    have hk : Continuous (fun u : ℝ => (1 : ℂ) / (((2 : ℂ) + (u : ℂ) * I) *
        (((2 : ℂ) + (u : ℂ) * I) + 1) * (((2 : ℂ) + (u : ℂ) * I) + 2))) :=
      continuous_const.div hden fun u => by
        apply mul_ne_zero
        · apply mul_ne_zero <;> norm_num [Complex.ext_iff]
        · norm_num [Complex.ext_iff]
    exact (hz.mul hpow).mul hk
  have hzeta2 : ∀ u : ℝ, ‖riemannZeta (I * (τ : ℂ) + ((2 : ℂ) + (u : ℂ) * I))‖ ≤ 2 := by
    intro u
    have h := norm_riemannZeta_re_gt_one (I * (τ : ℂ) + ((2 : ℂ) + (u : ℂ) * I)) (by simp)
    have hre : (I * (τ : ℂ) + ((2 : ℂ) + (u : ℂ) * I)).re = 2 := by simp
    rw [hre] at h
    norm_num at h
    exact h
  refine ((OAI.Ostmann.V9y 2 (by norm_num)).norm.const_mul (2 * Y ^ 2)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  dsimp only [kernelIntegrand]
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hYpos]
  have h2re : ((2 : ℂ) + (u : ℂ) * I).re = 2 := by simp
  rw [h2re, Real.rpow_two]
  have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hzeta2 u) (sq_nonneg Y))
    (norm_nonneg (V1i ((2 : ℂ) + (u : ℂ) * I)))
  simpa using hle

/-- Helper: lower bound for `‖V1i (-δ + i u)‖` with `0 < δ ≤ 1/4`. -/
private lemma norm_V1i_neg_le (δ u : ℝ) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ‖V1i (((-δ : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤ (16 / δ) * (1 + |u|) ^ (-(3 : ℝ)) := by
  unfold V1i
  rw [norm_div, norm_one, norm_mul, norm_mul]
  have h0' : (δ / 2) * (1 + |u|) ≤ ‖((-δ : ℝ) : ℂ) + (u : ℂ) * I‖ := by
    have hr : δ ≤ ‖((-δ : ℝ) : ℂ) + (u : ℂ) * I‖ := by
      have h := Complex.abs_re_le_norm (((-δ : ℝ) : ℂ) + (u : ℂ) * I)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero, abs_neg, abs_of_pos hδ0] at h
      exact h
    have hi : |u| ≤ ‖((-δ : ℝ) : ℂ) + (u : ℂ) * I‖ := by
      have h := Complex.abs_im_le_norm (((-δ : ℝ) : ℂ) + (u : ℂ) * I)
      simpa using h
    by_cases hu1 : |u| ≤ 1 <;> nlinarith
  have h1 : (1 / 4 : ℝ) * (1 + |u|) ≤ ‖(((-δ : ℝ) : ℂ) + (u : ℂ) * I) + 1‖ := by
    have hr : 3 / 4 ≤ ‖(((-δ : ℝ) : ℂ) + (u : ℂ) * I) + 1‖ := by
      have h := Complex.abs_re_le_norm ((((-δ : ℝ) : ℂ) + (u : ℂ) * I) + 1)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero, one_re] at h
      rw [abs_of_nonneg (by linarith)] at h
      linarith
    have hi : |u| ≤ ‖(((-δ : ℝ) : ℂ) + (u : ℂ) * I) + 1‖ := by
      have h := Complex.abs_im_le_norm ((((-δ : ℝ) : ℂ) + (u : ℂ) * I) + 1)
      simpa using h
    linarith
  have h2 : (1 / 2 : ℝ) * (1 + |u|) ≤ ‖(((-δ : ℝ) : ℂ) + (u : ℂ) * I) + 2‖ := by
    have hr : 7 / 4 ≤ ‖(((-δ : ℝ) : ℂ) + (u : ℂ) * I) + 2‖ := by
      have h := Complex.abs_re_le_norm ((((-δ : ℝ) : ℂ) + (u : ℂ) * I) + 2)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero, re_ofNat] at h
      rw [abs_of_nonneg (by linarith)] at h
      linarith
    have hi : |u| ≤ ‖(((-δ : ℝ) : ℂ) + (u : ℂ) * I) + 2‖ := by
      have h := Complex.abs_im_le_norm ((((-δ : ℝ) : ℂ) + (u : ℂ) * I) + 2)
      simpa using h
    linarith
  have hprod : (δ / 16) * (1 + |u|) ^ (3 : ℕ) ≤
      ‖((-δ : ℝ) : ℂ) + (u : ℂ) * I‖ * ‖(((-δ : ℝ) : ℂ) + (u : ℂ) * I) + 1‖ *
        ‖(((-δ : ℝ) : ℂ) + (u : ℂ) * I) + 2‖ := by
    have hp1 := mul_le_mul h0' h1 (by positivity) (norm_nonneg _)
    have hp2 := mul_le_mul hp1 h2 (by positivity) (by positivity)
    calc (δ / 16) * (1 + |u|) ^ (3 : ℕ)
        = (δ / 2 * (1 + |u|)) * (1 / 4 * (1 + |u|)) * (1 / 2 * (1 + |u|)) := by ring
      _ ≤ _ := hp2
  calc
    1 / (‖((-δ : ℝ) : ℂ) + (u : ℂ) * I‖ * ‖(((-δ : ℝ) : ℂ) + (u : ℂ) * I) + 1‖ *
          ‖(((-δ : ℝ) : ℂ) + (u : ℂ) * I) + 2‖)
        ≤ 1 / ((δ / 16) * (1 + |u|) ^ (3 : ℕ)) := one_div_le_one_div_of_le (by positivity) hprod
    _ = (16 / δ) * (1 + |u|) ^ (-(3 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        field_simp

/-- Helper: integrability of `kernelIntegrand Y τ` on the left line `Re(w) = -δ`. -/
private lemma kernelIntegrand_integrable_left (Y τ δ : ℝ) (hY : 1 ≤ Y) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    Integrable (fun u : ℝ => kernelIntegrand Y τ (((-δ : ℝ) : ℂ) + (u : ℂ) * I)) := by
  have hYpos : 0 < Y := by linarith
  have hYC : (Y : ℂ) ≠ 0 := by exact_mod_cast hYpos.ne'
  have hline : Continuous (fun u : ℝ => ((-δ : ℝ) : ℂ) + (u : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcont : Continuous (fun u : ℝ => kernelIntegrand Y τ (((-δ : ℝ) : ℂ) + (u : ℂ) * I)) := by
    unfold kernelIntegrand V1i
    have hz : Continuous (fun u : ℝ => riemannZeta (I * (τ : ℂ) + (((-δ : ℝ) : ℂ) + (u : ℂ) * I))) :=
      continuous_iff_continuousAt.mpr fun u => (differentiableAt_riemannZeta (by
        intro h; have := congrArg Complex.re h; simp at this; linarith)).continuousAt.comp
          (continuous_const.add hline).continuousAt
    have hpow : Continuous (fun u : ℝ => (Y : ℂ) ^ (((-δ : ℝ) : ℂ) + (u : ℂ) * I)) :=
      hline.const_cpow (Or.inl hYC)
    have hden : Continuous (fun u : ℝ => (((-δ : ℝ) : ℂ) + (u : ℂ) * I) *
        ((((-δ : ℝ) : ℂ) + (u : ℂ) * I) + 1) * ((((-δ : ℝ) : ℂ) + (u : ℂ) * I) + 2)) :=
      (hline.mul (hline.add continuous_const)).mul (hline.add continuous_const)
    have hk : Continuous (fun u : ℝ => (1 : ℂ) / ((((-δ : ℝ) : ℂ) + (u : ℂ) * I) *
        ((((-δ : ℝ) : ℂ) + (u : ℂ) * I) + 1) * ((((-δ : ℝ) : ℂ) + (u : ℂ) * I) + 2))) :=
      continuous_const.div hden fun u => by
        apply mul_ne_zero
        · apply mul_ne_zero
          · intro h; have := congrArg Complex.re h; simp at this; linarith
          · intro h; have := congrArg Complex.re h; simp at this; linarith
        · intro h; have := congrArg Complex.re h; simp at this; linarith
    exact (hz.mul hpow).mul hk
  let Cmaj : ℝ := cGammaRatio * (|τ| + 2) * (1 + 1 / δ) * (16 / δ)
  have hmaj : Integrable (fun u : ℝ => Cmaj * (1 + ‖u‖) ^ (-(9 / 4 : ℝ))) :=
    (integrable_one_add_norm (E := ℝ) (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 9 / 4)).const_mul Cmaj
  refine hmaj.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  dsimp only [kernelIntegrand]
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hYpos]
  have hre : (((-δ : ℝ) : ℂ) + (u : ℂ) * I).re = -δ := by simp
  rw [hre]
  have hYle : Y ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY (by linarith)
  have hz_eq : I * (τ : ℂ) + (((-δ : ℝ) : ℂ) + (u : ℂ) * I) = ((-δ : ℝ) : ℂ) + ((τ + u : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hz_eq]
  have hzeta := norm_riemannZeta_neg_le δ (τ + u) hδ0 hδ4
  have htu : (|τ + u| + 2) ^ (1 / 2 + δ) ≤ (|τ| + 2) * (1 + |u|) ^ (3 / 4 : ℝ) := by
    have h1 : |τ + u| + 2 ≤ (|τ| + 2) * (1 + |u|) := by
      have ht0 := abs_nonneg τ
      have hu0 := abs_nonneg u
      have htri := abs_add_le τ u
      nlinarith
    calc
      (|τ + u| + 2) ^ (1 / 2 + δ) ≤ ((|τ| + 2) * (1 + |u|)) ^ (1 / 2 + δ) :=
        Real.rpow_le_rpow (by positivity) h1 (by linarith)
      _ = (|τ| + 2) ^ (1 / 2 + δ) * (1 + |u|) ^ (1 / 2 + δ) :=
        Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (|τ| + 2) ^ (1 : ℝ) * (1 + |u|) ^ (3 / 4 : ℝ) :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg τ]) (by linarith))
          (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg u]) (by linarith))
          (by positivity) (by positivity)
      _ = (|τ| + 2) * (1 + |u|) ^ (3 / 4 : ℝ) := by rw [Real.rpow_one]
  have hV1i := norm_V1i_neg_le δ u hδ0 hδ4
  have hpow_comb : (1 + |u|) ^ (3 / 4 : ℝ) * (1 + |u|) ^ (-(3 : ℝ)) = (1 + ‖u‖) ^ (-(9 / 4 : ℝ)) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + |u|), Real.norm_eq_abs]
    norm_num
  have h1 := hzeta.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left htu cGammaRatio_pos.le) (by positivity))
  have h2 := mul_le_mul h1 hYle (by positivity) (by positivity [cGammaRatio_pos])
  calc
    ‖riemannZeta ((-δ : ℝ) + ((τ + u : ℝ) : ℂ) * I)‖ * Y ^ (-δ) *
        ‖V1i (((-δ : ℝ) : ℂ) + (u : ℂ) * I)‖
        ≤ (cGammaRatio * ((|τ| + 2) * (1 + |u|) ^ (3 / 4 : ℝ)) * (1 + 1 / δ)) * 1 *
            ((16 / δ) * (1 + |u|) ^ (-(3 : ℝ))) :=
          mul_le_mul h2 hV1i (norm_nonneg _) (by positivity [cGammaRatio_pos])
    _ = Cmaj * ((1 + |u|) ^ (3 / 4 : ℝ) * (1 + |u|) ^ (-(3 : ℝ))) := by dsimp [Cmaj]; ring
    _ = Cmaj * (1 + ‖u‖) ^ (-(9 / 4 : ℝ)) := by rw [hpow_comb]

/-- Helper: horizontal edges of the contour tend to 0 as `T → ∞`. -/
private lemma kernelIntegrand_horiz_tendsto (Y τ δ sgn : ℝ) (hY : 1 ≤ Y) (hδ0 : 0 < δ)
    (hδ4 : δ ≤ 1 / 4) (hsgn : |sgn| = 1) :
    Tendsto (fun T : ℝ => ∫ x in (-δ)..2, kernelIntegrand Y τ ((x : ℂ) + (sgn * T : ℝ) * I))
      atTop (𝓝 0) := by
  have hYpos : 0 < Y := by linarith
  let C0 : ℝ := 5 * (cGammaRatio + 1) * Y ^ 2 * 3
  have hbound : ∀ᶠ T : ℝ in atTop,
      ‖∫ x in (-δ)..2, kernelIntegrand Y τ ((x : ℂ) + (sgn * T : ℝ) * I)‖ ≤
        C0 * (2 * T) ^ (7 / 4 : ℝ) / T ^ 3 := by
    filter_upwards [eventually_gt_atTop (|τ| + 3)] with T hT
    have hTpos : 0 < T := by linarith [abs_nonneg τ]
    have hle : ∀ x ∈ Set.uIoc (-δ) 2,
        ‖kernelIntegrand Y τ ((x : ℂ) + (sgn * T : ℝ) * I)‖ ≤
          5 * (cGammaRatio + 1) * Y ^ 2 * (2 * T) ^ (7 / 4 : ℝ) / T ^ 3 := by
      intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      dsimp only [kernelIntegrand]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hYpos]
      have hxre : ((x : ℂ) + (sgn * T : ℝ) * I).re = x := by simp
      rw [hxre]
      have hYle : Y ^ x ≤ Y ^ 2 := by
        rw [← Real.rpow_natCast Y 2]
        exact Real.rpow_le_rpow_of_exponent_le hY (by norm_num; exact hx.2)
      have hzim_eq : (I * (τ : ℂ) + ((x : ℂ) + (sgn * T : ℝ) * I)).im = τ + sgn * T := by simp
      have hzim_lo : 2 ≤ |(I * (τ : ℂ) + ((x : ℂ) + (sgn * T : ℝ) * I)).im| := by
        rw [hzim_eq]
        have h1 : |sgn * T| = T := by rw [abs_mul, hsgn, one_mul, abs_of_pos hTpos]
        have h2 := abs_sub_abs_le_abs_sub (sgn * T) (-τ)
        rw [sub_neg_eq_add, add_comm, abs_neg, h1] at h2
        linarith
      have hzim_hi : |(I * (τ : ℂ) + ((x : ℂ) + (sgn * T : ℝ) * I)).im| + 3 ≤ 2 * T := by
        rw [hzim_eq]
        have h1 : |sgn * T| = T := by rw [abs_mul, hsgn, one_mul, abs_of_pos hTpos]
        have h2 := abs_add_le τ (sgn * T)
        linarith
      have hzre1 : -(1 / 4 : ℝ) ≤ (I * (τ : ℂ) + ((x : ℂ) + (sgn * T : ℝ) * I)).re := by
        simp; linarith [hx.1]
      have hzre2 : (I * (τ : ℂ) + ((x : ℂ) + (sgn * T : ℝ) * I)).re ≤ 2 := by
        simp; exact hx.2
      have hz := (norm_riemannZeta_strip_le _ hzre1 hzre2 hzim_lo).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hzim_hi (by norm_num))
          (by positivity [cGammaRatio_pos]))
      have hV : ‖V1i ((x : ℂ) + (sgn * T : ℝ) * I)‖ ≤ 1 / T ^ 3 := by
        unfold V1i
        rw [norm_div, norm_one, norm_mul, norm_mul]
        have hT1 : T ≤ ‖(x : ℂ) + (sgn * T : ℝ) * I‖ := by
          have h := Complex.abs_im_le_norm ((x : ℂ) + (sgn * T : ℝ) * I)
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
            zero_add, abs_mul, hsgn, one_mul, abs_of_pos hTpos] at h
          exact h
        have hT2 : T ≤ ‖((x : ℂ) + (sgn * T : ℝ) * I) + 1‖ := by
          have h := Complex.abs_im_le_norm (((x : ℂ) + (sgn * T : ℝ) * I) + 1)
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
            zero_add, one_im, abs_mul, hsgn, one_mul, abs_of_pos hTpos] at h
          exact h
        have hT3 : T ≤ ‖((x : ℂ) + (sgn * T : ℝ) * I) + 2‖ := by
          have h := Complex.abs_im_le_norm (((x : ℂ) + (sgn * T : ℝ) * I) + 2)
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
            zero_add, im_ofNat, abs_mul, hsgn, one_mul, abs_of_pos hTpos] at h
          exact h
        have hprod : T ^ 3 ≤ ‖(x : ℂ) + (sgn * T : ℝ) * I‖ *
            ‖((x : ℂ) + (sgn * T : ℝ) * I) + 1‖ * ‖((x : ℂ) + (sgn * T : ℝ) * I) + 2‖ := by
          calc T ^ 3 = T * T * T := by ring
            _ ≤ _ := mul_le_mul (mul_le_mul hT1 hT2 hTpos.le (norm_nonneg _)) hT3 hTpos.le (by positivity)
        exact one_div_le_one_div_of_le (pow_pos hTpos 3) hprod
      calc
        ‖riemannZeta (I * (τ : ℂ) + ((x : ℂ) + (sgn * T : ℝ) * I))‖ * Y ^ x *
            ‖V1i ((x : ℂ) + (sgn * T : ℝ) * I)‖
            ≤ (5 * (cGammaRatio + 1) * (2 * T) ^ (7 / 4 : ℝ)) * Y ^ 2 * (1 / T ^ 3) :=
          mul_le_mul (mul_le_mul hz hYle (by positivity) (by positivity [cGammaRatio_pos]))
            hV (norm_nonneg _) (by positivity [cGammaRatio_pos])
        _ = 5 * (cGammaRatio + 1) * Y ^ 2 * (2 * T) ^ (7 / 4 : ℝ) / T ^ 3 := by ring
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
    have hlen : |2 - (-δ)| ≤ 3 := by
      rw [abs_of_nonneg (by linarith)]; linarith
    calc
      ‖∫ x in (-δ)..2, kernelIntegrand Y τ ((x : ℂ) + (sgn * T : ℝ) * I)‖
          ≤ (5 * (cGammaRatio + 1) * Y ^ 2 * (2 * T) ^ (7 / 4 : ℝ) / T ^ 3) * |2 - (-δ)| := hint
      _ ≤ (5 * (cGammaRatio + 1) * Y ^ 2 * (2 * T) ^ (7 / 4 : ℝ) / T ^ 3) * 3 :=
          mul_le_mul_of_nonneg_left hlen (by positivity [cGammaRatio_pos])
      _ = C0 * (2 * T) ^ (7 / 4 : ℝ) / T ^ 3 := by dsimp [C0]; ring
  have htend : Tendsto (fun T : ℝ => C0 * (2 * T) ^ (7 / 4 : ℝ) / T ^ 3) atTop (𝓝 0) := by
    have h0 : Tendsto (fun T : ℝ => (C0 * (2 : ℝ) ^ (7 / 4 : ℝ)) * T ^ (-(5 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 4)).const_mul
        (C0 * (2 : ℝ) ^ (7 / 4 : ℝ))
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [Real.mul_rpow (by norm_num) hT.le, ← Real.rpow_natCast T 3, Nat.cast_ofNat]
    have : T ^ (7 / 4 : ℝ) / T ^ (3 : ℝ) = T ^ (-(5 / 4 : ℝ)) := by
      rw [← Real.rpow_sub hT]; norm_num
    rw [mul_assoc, ← this]; ring
  exact squeeze_zero_norm' hbound htend

/-- Contour shift of `kernelSum Y τ` from `Re(w) = 2` to `Re(w) = -δ` for `|τ| ≥ 1`, `0 < δ ≤ 1/4`. -/
lemma kernelSum_contour_shift (Y τ δ : ℝ) (hY : 1 ≤ Y) (_hτ : 1 ≤ |τ|)
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    kernelSum Y τ =
      (Y : ℂ) ^ (1 - I * (τ : ℂ)) / ((1 - I * (τ : ℂ)) * (2 - I * (τ : ℂ)) * (3 - I * (τ : ℂ))) +
      riemannZeta (I * (τ : ℂ)) / 2 +
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ u : ℝ, kernelIntegrand Y τ ((-δ : ℝ) + (u : ℂ) * I) := by
  have hright_int := kernelIntegrand_integrable_right Y τ hY
  have hleft_int := kernelIntegrand_integrable_left Y τ δ hY hδ0 hδ4
  have htop : Tendsto (fun T : ℝ => ∫ x in (-δ)..2, kernelIntegrand Y τ ((x : ℂ) + (T : ℂ) * I))
      atTop (𝓝 0) := by
    simpa using kernelIntegrand_horiz_tendsto Y τ δ 1 hY hδ0 hδ4 (by norm_num)
  have hbot : Tendsto (fun T : ℝ => ∫ x in (-δ)..2, kernelIntegrand Y τ ((x : ℂ) + ((-T : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
    simpa [neg_one_mul] using kernelIntegrand_horiz_tendsto Y τ δ (-1) hY hδ0 hδ4 (by norm_num)
  have hr := intervalIntegral_tendsto_integral hright_int tendsto_neg_atTop_atBot tendsto_id
  have hl := intervalIntegral_tendsto_integral hleft_int tendsto_neg_atTop_atBot tendsto_id
  have hlim : Tendsto (fun T : ℝ => V9 (kernelIntegrand Y τ) (-δ) 2 (-T) T) atTop
      (𝓝 (I * (∫ u : ℝ, kernelIntegrand Y τ ((2 : ℂ) + (u : ℂ) * I)) -
        I * (∫ u : ℝ, kernelIntegrand Y τ (((-δ : ℝ) : ℂ) + (u : ℂ) * I)))) := by
    have h0 := ((hbot.sub htop).add (hr.const_mul I)).sub (hl.const_mul I)
    simpa [V9] using h0
  have heq_lim : I * (∫ u : ℝ, kernelIntegrand Y τ ((2 : ℂ) + (u : ℂ) * I)) -
      I * (∫ u : ℝ, kernelIntegrand Y τ (((-δ : ℝ) : ℂ) + (u : ℂ) * I)) =
      (2 * (Real.pi : ℂ) * I) *
        ((Y : ℂ) ^ (1 - I * (τ : ℂ)) / ((1 - I * (τ : ℂ)) * (2 - I * (τ : ℂ)) * (3 - I * (τ : ℂ))) +
          riemannZeta (I * (τ : ℂ)) / 2) := by
    apply tendsto_nhds_unique hlim
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (|τ| + 2)] with T hT
    exact (kernelSum_rect_eval Y τ δ T hY hδ0 hδ4 hT).symm
  rw [kernelSum_eq_mellin Y hY τ]
  have heq2 : (∫ u : ℝ, kernelIntegrand Y τ ((2 : ℂ) + (u : ℂ) * I)) =
      (2 * (Real.pi : ℂ)) *
        ((Y : ℂ) ^ (1 - I * (τ : ℂ)) / ((1 - I * (τ : ℂ)) * (2 - I * (τ : ℂ)) * (3 - I * (τ : ℂ))) +
          riemannZeta (I * (τ : ℂ)) / 2) +
      (∫ u : ℝ, kernelIntegrand Y τ (((-δ : ℝ) : ℂ) + (u : ℂ) * I)) := by
    apply mul_left_cancel₀ I_ne_zero
    linear_combination heq_lim
  rw [heq2, mul_add]
  have hcancel : ((1 / (2 * Real.pi) : ℝ) : ℂ) * (2 * (Real.pi : ℂ)) = 1 := by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [← mul_assoc, hcancel, one_mul]

/-- Pointwise bound on `‖kernelSum Y τ‖` for `1 ≤ |τ| ≤ T₀`. -/
lemma norm_kernelSum_le :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ Y T₀ τ : ℝ, 1 ≤ Y → 2 ≤ T₀ → 1 ≤ |τ| → |τ| ≤ T₀ →
      ‖kernelSum Y τ‖ ≤ Y / (1 + τ ^ 2) + C_K * Real.sqrt T₀ * (Real.log T₀) ^ 2 := by
  have hint_tail : Integrable (fun u : ℝ => (1 + ‖u‖) ^ (-(9 / 4 : ℝ))) :=
    integrable_one_add_norm (E := ℝ) (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 9 / 4)
  set I0 : ℝ := ∫ u : ℝ, (1 + ‖u‖) ^ (-(9 / 4 : ℝ))
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ => by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_K : ℝ :=
    cGammaRatio * 2 * (10 / (Real.log 2) ^ 2) +
    (1 / (2 * Real.pi)) * cGammaRatio * Real.exp 1 * 2 * 1600 * (I0 + 1) / (Real.log 2) ^ 2
  refine ⟨C_K, by dsimp [C_K]; positivity [cGammaRatio_pos], ?_⟩
  intro Y T₀ τ hY hT₀ hτ1 hτT
  have hL2 : Real.log 2 ≤ Real.log T₀ := Real.log_le_log (by norm_num) hT₀
  have hLpos : 0 < Real.log T₀ := hlog2.trans_le hL2
  have hT₀pos : 0 < T₀ := by linarith
  let δ : ℝ := 1 / (4 + Real.log T₀)
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ4 : δ ≤ 1 / 4 := by
    dsimp [δ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [kernelSum_contour_shift Y τ δ hY hτ1 hδ0 hδ4]
  -- Pole 1 bound: Y / (1 + τ^2)
  have hpole1 : ‖(Y : ℂ) ^ (1 - I * (τ : ℂ)) /
      ((1 - I * (τ : ℂ)) * (2 - I * (τ : ℂ)) * (3 - I * (τ : ℂ)))‖ ≤ Y / (1 + τ ^ 2) := by
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < Y)]
    have hre1 : (1 - I * (τ : ℂ)).re = 1 := by simp
    rw [hre1, Real.rpow_one, norm_mul, norm_mul]
    have h1 : Real.sqrt (1 + τ ^ 2) ≤ ‖1 - I * (τ : ℂ)‖ := by
      rw [Real.sqrt_le_iff]
      refine ⟨norm_nonneg _, ?_⟩
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp; ring_nf; linarith
    have h2 : Real.sqrt (1 + τ ^ 2) ≤ ‖2 - I * (τ : ℂ)‖ := by
      rw [Real.sqrt_le_iff]
      refine ⟨norm_nonneg _, ?_⟩
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp; ring_nf; linarith
    have h3 : (1 : ℝ) ≤ ‖3 - I * (τ : ℂ)‖ := by
      have h := Complex.abs_re_le_norm (3 - I * (τ : ℂ))
      simp at h; linarith
    have hden : 1 + τ ^ 2 ≤ ‖1 - I * (τ : ℂ)‖ * ‖2 - I * (τ : ℂ)‖ * ‖3 - I * (τ : ℂ)‖ := by
      have h12 := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
      rw [Real.mul_self_sqrt (by positivity)] at h12
      calc 1 + τ ^ 2 = (1 + τ ^ 2) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul h12 h3 zero_le_one (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) hden
  -- Pole 2 bound: ‖ζ(iτ)/2‖
  have hpole2 : ‖riemannZeta (I * (τ : ℂ)) / 2‖ ≤
      cGammaRatio * 2 * (10 / (Real.log 2) ^ 2) * Real.sqrt T₀ * (Real.log T₀) ^ 2 := by
    rw [norm_div, Complex.norm_ofNat, mul_comm I (τ : ℂ)]
    have hz := norm_riemannZeta_zero_re_le τ hτ1
    have hsqrt : (|τ| + 2) ^ (1 / 2 : ℝ) ≤ 2 * Real.sqrt T₀ := by
      rw [← Real.sqrt_eq_rpow]
      calc Real.sqrt (|τ| + 2) ≤ Real.sqrt (4 * T₀) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt T₀ := by rw [Real.sqrt_mul (by norm_num)]; norm_num
    have hlog : 6 + Real.log (|τ| + 1) ≤ (10 / (Real.log 2) ^ 2) * (Real.log T₀) ^ 2 := by
      have h1 : Real.log (|τ| + 1) ≤ Real.log (2 * T₀) := Real.log_le_log (by positivity) (by linarith)
      have h2 : Real.log (2 * T₀) = Real.log 2 + Real.log T₀ := Real.log_mul (by norm_num) hT₀pos.ne'
      have h3 : Real.log (|τ| + 1) ≤ 2 * Real.log T₀ := by linarith
      have h4 : (6 : ℝ) ≤ 6 * (Real.log T₀ / Real.log 2) ^ 2 := by
        have : 1 ≤ Real.log T₀ / Real.log 2 := (one_le_div hlog2).mpr hL2
        nlinarith [sq_nonneg (Real.log T₀ / Real.log 2 - 1)]
      have h5 : 2 * Real.log T₀ ≤ 2 * (Real.log T₀) ^ 2 / Real.log 2 := by
        rw [le_div_iff₀ hlog2]
        nlinarith
      have h6 : 2 * (Real.log T₀) ^ 2 / Real.log 2 ≤ 4 * (Real.log T₀) ^ 2 / (Real.log 2) ^ 2 := by
        have hlt1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        rw [div_le_div_iff₀ hlog2 (sq_pos_of_pos hlog2)]
        have h24 : 2 * Real.log 2 ≤ 4 := by linarith
        have hm := mul_le_mul_of_nonneg_left h24 (mul_nonneg (sq_nonneg (Real.log T₀)) hlog2.le)
        linarith
      have h4' : 6 * (Real.log T₀ / Real.log 2) ^ 2 = 6 * (Real.log T₀) ^ 2 / (Real.log 2) ^ 2 := by
        rw [div_pow]; ring
      have hsum_eq : 6 * (Real.log T₀) ^ 2 / (Real.log 2) ^ 2 + 4 * (Real.log T₀) ^ 2 / (Real.log 2) ^ 2 =
          (10 / (Real.log 2) ^ 2) * (Real.log T₀) ^ 2 := by ring
      linarith
    have hmul : cGammaRatio * (|τ| + 2) ^ (1 / 2 : ℝ) * (6 + Real.log (|τ| + 1)) / 2 ≤
        cGammaRatio * (2 * Real.sqrt T₀) * ((10 / (Real.log 2) ^ 2) * (Real.log T₀) ^ 2) := by
      have hlog_nn : 0 ≤ 6 + Real.log (|τ| + 1) := by
        have : 0 ≤ Real.log (|τ| + 1) := Real.log_nonneg (by linarith [abs_nonneg τ])
        linarith
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt cGammaRatio_pos.le) hlog
        hlog_nn (by positivity [cGammaRatio_pos])
      have hnn : 0 ≤ cGammaRatio * (2 * Real.sqrt T₀) * ((10 / (Real.log 2) ^ 2) * (Real.log T₀) ^ 2) := by
        positivity [cGammaRatio_pos]
      linarith
    linarith [div_le_div_of_nonneg_right hz (by norm_num : (0 : ℝ) ≤ 2)]
  -- Left line integral bound
  have hleft : ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ u : ℝ, kernelIntegrand Y τ (((-δ : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤
      ((1 / (2 * Real.pi)) * cGammaRatio * Real.exp 1 * 2 * 1600 * (I0 + 1) / (Real.log 2) ^ 2) *
        Real.sqrt T₀ * (Real.log T₀) ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    have hT0δ : (T₀ + 2) ^ δ ≤ Real.exp 1 := by
      rw [Real.rpow_def_of_pos (by linarith)]
      apply Real.exp_le_exp.mpr
      have hlog : Real.log (T₀ + 2) ≤ 4 + Real.log T₀ := by
        calc Real.log (T₀ + 2) ≤ Real.log (2 * T₀) := Real.log_le_log (by linarith) (by linarith)
          _ = Real.log 2 + Real.log T₀ := Real.log_mul (by norm_num) hT₀pos.ne'
          _ ≤ 4 + Real.log T₀ := by linarith [Real.log_two_lt_d9]
      dsimp [δ]
      rw [mul_one_div, div_le_one (by linarith)]
      exact hlog
    have hsqrt2 : (T₀ + 2) ^ (1 / 2 : ℝ) ≤ 2 * Real.sqrt T₀ := by
      rw [← Real.sqrt_eq_rpow]
      calc Real.sqrt (T₀ + 2) ≤ Real.sqrt (4 * T₀) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt T₀ := by rw [Real.sqrt_mul (by norm_num)]; norm_num
    have hδ_inv : 1 + 1 / δ ≤ 10 / Real.log 2 * Real.log T₀ := by
      have hinv : 1 / δ = 4 + Real.log T₀ := by dsimp [δ]; field_simp
      rw [hinv]
      have h5 : (5 : ℝ) ≤ 5 / Real.log 2 * Real.log T₀ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
      have h1 : Real.log T₀ ≤ 5 / Real.log 2 * Real.log T₀ := by
        have hlt1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; nlinarith
      have hsum10 : 5 / Real.log 2 * Real.log T₀ + 5 / Real.log 2 * Real.log T₀ =
          10 / Real.log 2 * Real.log T₀ := by ring
      linarith
    have h16δ : 16 / δ ≤ 160 / Real.log 2 * Real.log T₀ := by
      have h1 : 16 / δ ≤ 16 * (1 + 1 / δ) := by
        have : 16 * (1 + 1 / δ) = 16 + 16 / δ := by ring
        linarith
      have h2 : 16 * (10 / Real.log 2 * Real.log T₀) = 160 / Real.log 2 * Real.log T₀ := by ring
      linarith
    have hpt (u : ℝ) : ‖kernelIntegrand Y τ (((-δ : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤
        (cGammaRatio * Real.exp 1 * 2 * 1600 / (Real.log 2) ^ 2 * Real.sqrt T₀ * (Real.log T₀) ^ 2) *
          (1 + ‖u‖) ^ (-(9 / 4 : ℝ)) := by
      dsimp only [kernelIntegrand]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < Y)]
      have hre : (((-δ : ℝ) : ℂ) + (u : ℂ) * I).re = -δ := by simp
      rw [hre]
      have hYle : Y ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY (by linarith)
      have hz_eq : I * (τ : ℂ) + (((-δ : ℝ) : ℂ) + (u : ℂ) * I) =
          ((-δ : ℝ) : ℂ) + ((τ + u : ℝ) : ℂ) * I := by push_cast; ring
      rw [hz_eq]
      have hzeta := norm_riemannZeta_neg_le δ (τ + u) hδ0 hδ4
      have htu : (|τ + u| + 2) ^ (1 / 2 + δ) ≤ Real.exp 1 * (2 * Real.sqrt T₀) * (1 + |u|) ^ (3 / 4 : ℝ) := by
        have h1 : |τ + u| + 2 ≤ (T₀ + 2) * (1 + |u|) := by
          have := abs_add_le τ u
          nlinarith [abs_nonneg u]
        calc
          (|τ + u| + 2) ^ (1 / 2 + δ) ≤ ((T₀ + 2) * (1 + |u|)) ^ (1 / 2 + δ) :=
            Real.rpow_le_rpow (by positivity) h1 (by linarith)
          _ = (T₀ + 2) ^ (1 / 2 + δ) * (1 + |u|) ^ (1 / 2 + δ) :=
            Real.mul_rpow (by positivity) (by positivity)
          _ = ((T₀ + 2) ^ δ * (T₀ + 2) ^ (1 / 2 : ℝ)) * (1 + |u|) ^ (1 / 2 + δ) := by
            rw [Real.rpow_add (by linarith)]; ring
          _ ≤ (Real.exp 1 * (2 * Real.sqrt T₀)) * (1 + |u|) ^ (3 / 4 : ℝ) :=
            mul_le_mul (mul_le_mul hT0δ hsqrt2 (by positivity) (Real.exp_pos 1).le)
              (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg u]) (by linarith))
              (by positivity) (by positivity)
          _ = Real.exp 1 * (2 * Real.sqrt T₀) * (1 + |u|) ^ (3 / 4 : ℝ) := by ring
      have hV1i := norm_V1i_neg_le δ u hδ0 hδ4
      have hpow_comb : (1 + |u|) ^ (3 / 4 : ℝ) * (1 + |u|) ^ (-(3 : ℝ)) = (1 + ‖u‖) ^ (-(9 / 4 : ℝ)) := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + |u|), Real.norm_eq_abs]; norm_num
      have hprod_δ : (1 + 1 / δ) * (16 / δ) ≤ 1600 / (Real.log 2) ^ 2 * (Real.log T₀) ^ 2 := by
        have h1 := mul_le_mul hδ_inv h16δ (by positivity) (by positivity)
        calc
          (1 + 1 / δ) * (16 / δ) ≤ (10 / Real.log 2 * Real.log T₀) * (160 / Real.log 2 * Real.log T₀) := h1
          _ = 1600 / (Real.log 2) ^ 2 * (Real.log T₀) ^ 2 := by ring
      calc
        ‖riemannZeta ((-δ : ℝ) + ((τ + u : ℝ) : ℂ) * I)‖ * Y ^ (-δ) *
            ‖V1i (((-δ : ℝ) : ℂ) + (u : ℂ) * I)‖
            ≤ (cGammaRatio * (Real.exp 1 * (2 * Real.sqrt T₀) * (1 + |u|) ^ (3 / 4 : ℝ)) * (1 + 1 / δ)) * 1 *
                ((16 / δ) * (1 + |u|) ^ (-(3 : ℝ))) := by
              have h1 := hzeta.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left htu cGammaRatio_pos.le) (by positivity))
              exact mul_le_mul (mul_le_mul h1 hYle (by positivity) (by positivity [cGammaRatio_pos])) hV1i
                (norm_nonneg _) (by positivity [cGammaRatio_pos])
        _ = (cGammaRatio * Real.exp 1 * 2 * Real.sqrt T₀) * ((1 + 1 / δ) * (16 / δ)) *
              ((1 + |u|) ^ (3 / 4 : ℝ) * (1 + |u|) ^ (-(3 : ℝ))) := by ring
        _ ≤ (cGammaRatio * Real.exp 1 * 2 * Real.sqrt T₀) *
              (1600 / (Real.log 2) ^ 2 * (Real.log T₀) ^ 2) * (1 + ‖u‖) ^ (-(9 / 4 : ℝ)) := by
            rw [hpow_comb]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hprod_δ (by positivity [cGammaRatio_pos])) (by positivity)
        _ = _ := by ring
    have hint_le : ‖∫ u : ℝ, kernelIntegrand Y τ (((-δ : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤
        (cGammaRatio * Real.exp 1 * 2 * 1600 / (Real.log 2) ^ 2 * Real.sqrt T₀ * (Real.log T₀) ^ 2) * I0 := by
      calc
        ‖∫ u : ℝ, kernelIntegrand Y τ (((-δ : ℝ) : ℂ) + (u : ℂ) * I)‖
            ≤ ∫ u : ℝ, ‖kernelIntegrand Y τ (((-δ : ℝ) : ℂ) + (u : ℂ) * I)‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ u : ℝ, (cGammaRatio * Real.exp 1 * 2 * 1600 / (Real.log 2) ^ 2 * Real.sqrt T₀ * (Real.log T₀) ^ 2) *
              (1 + ‖u‖) ^ (-(9 / 4 : ℝ)) := by
            apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (hint_tail.const_mul _) (Filter.Eventually.of_forall hpt)
        _ = (cGammaRatio * Real.exp 1 * 2 * 1600 / (Real.log 2) ^ 2 * Real.sqrt T₀ * (Real.log T₀) ^ 2) * I0 :=
            integral_const_mul _ _
    have hI0_le : I0 ≤ I0 + 1 := by linarith
    calc
      (1 / (2 * Real.pi)) * ‖∫ u : ℝ, kernelIntegrand Y τ (((-δ : ℝ) : ℂ) + (u : ℂ) * I)‖
          ≤ (1 / (2 * Real.pi)) *
              ((cGammaRatio * Real.exp 1 * 2 * 1600 / (Real.log 2) ^ 2 * Real.sqrt T₀ * (Real.log T₀) ^ 2) * I0) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ ≤ (1 / (2 * Real.pi)) *
            ((cGammaRatio * Real.exp 1 * 2 * 1600 / (Real.log 2) ^ 2 * Real.sqrt T₀ * (Real.log T₀) ^ 2) * (I0 + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI0_le (by positivity [cGammaRatio_pos])) (by positivity)
      _ = _ := by ring
  have htri1 := norm_add_le
    ((Y : ℂ) ^ (1 - I * (τ : ℂ)) / ((1 - I * (τ : ℂ)) * (2 - I * (τ : ℂ)) * (3 - I * (τ : ℂ))) +
      riemannZeta (I * (τ : ℂ)) / 2)
    (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ u : ℝ, kernelIntegrand Y τ (((-δ : ℝ) : ℂ) + (u : ℂ) * I))
  have htri2 := norm_add_le
    ((Y : ℂ) ^ (1 - I * (τ : ℂ)) / ((1 - I * (τ : ℂ)) * (2 - I * (τ : ℂ)) * (3 - I * (τ : ℂ))))
    (riemannZeta (I * (τ : ℂ)) / 2)
  have hsum : cGammaRatio * 2 * (10 / (Real.log 2) ^ 2) * Real.sqrt T₀ * (Real.log T₀) ^ 2 +
      ((1 / (2 * Real.pi)) * cGammaRatio * Real.exp 1 * 2 * 1600 * (I0 + 1) / (Real.log 2) ^ 2) *
        Real.sqrt T₀ * (Real.log T₀) ^ 2 = C_K * Real.sqrt T₀ * (Real.log T₀) ^ 2 := by
    dsimp [C_K]; ring
  linarith

/-- Sum of `1 / (1 + (τ i - t₀)^2)` over a 1-spaced set `S` is `≤ 7`. -/
private lemma sum_inv_one_add_sq_le {ι : Type*} (S : Finset ι) (τ : ι → ℝ) (t₀ : ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |τ i - τ j|) :
    (∑ i ∈ S, 1 / (1 + (τ i - t₀) ^ 2)) ≤ 7 := by
  classical
  -- Bucket each i by k = ⌊τ i - t₀⌋ : ℤ; each bucket has at most 1 element
  have hinj : Set.InjOn (fun i => ⌊τ i - t₀⌋) (S : Set ι) := by
    intro i hi j hj heq
    by_contra hne
    have h1 := hsep i hi j hj hne
    have hfi := Int.floor_le (τ i - t₀)
    have hci := Int.lt_floor_add_one (τ i - t₀)
    have hfj := Int.floor_le (τ j - t₀)
    have hcj := Int.lt_floor_add_one (τ j - t₀)
    dsimp only at heq
    rw [heq] at hfi hci
    have hdiff : |τ i - τ j| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    linarith
  have hterm (i : ι) : 1 / (1 + (τ i - t₀) ^ 2) ≤
      if (⌊τ i - t₀⌋.natAbs : ℕ) ≤ 1 then 1
      else 1 / (((⌊τ i - t₀⌋.natAbs - 1 : ℕ) : ℝ) ^ 2) := by
    split_ifs with h
    · exact div_le_one_of_le₀ (by nlinarith [sq_nonneg (τ i - t₀)]) (by positivity)
    · have hge2 : 2 ≤ ⌊τ i - t₀⌋.natAbs := by omega
      have hdist : (((⌊τ i - t₀⌋.natAbs - 1 : ℕ) : ℝ)) ≤ |τ i - t₀| := by
        have hfl := Int.floor_le (τ i - t₀)
        have hcl := Int.lt_floor_add_one (τ i - t₀)
        have hcast : ((⌊τ i - t₀⌋.natAbs - 1 : ℕ) : ℝ) = (⌊τ i - t₀⌋.natAbs : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast]
        by_cases hpos : 0 ≤ ⌊τ i - t₀⌋
        · have habs : (⌊τ i - t₀⌋.natAbs : ℝ) = (⌊τ i - t₀⌋ : ℝ) := by
            rw [← Int.cast_natCast, Int.natAbs_of_nonneg hpos]
          have hnn : 0 ≤ τ i - t₀ := by
            have : (0 : ℝ) ≤ (⌊τ i - t₀⌋ : ℝ) := by exact_mod_cast hpos
            linarith
          rw [habs, abs_of_nonneg hnn]; linarith
        · have hneg : ⌊τ i - t₀⌋ < 0 := lt_of_not_ge hpos
          have habs : (⌊τ i - t₀⌋.natAbs : ℝ) = -(⌊τ i - t₀⌋ : ℝ) := by
            rw [← Int.cast_natCast, show (⌊τ i - t₀⌋.natAbs : ℤ) = -⌊τ i - t₀⌋ by omega, Int.cast_neg]
          have hle0 : τ i - t₀ ≤ 0 := by
            have : (⌊τ i - t₀⌋ : ℝ) ≤ -1 := by exact_mod_cast (show ⌊τ i - t₀⌋ ≤ -1 by omega)
            linarith
          rw [habs, abs_of_nonpos hle0]; linarith
      have hsq : (((⌊τ i - t₀⌋.natAbs - 1 : ℕ) : ℝ) ^ 2) ≤ 1 + (τ i - t₀) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hdist 2
        rw [sq_abs] at h1
        linarith
      have hpos_m : (0 : ℝ) < ((⌊τ i - t₀⌋.natAbs - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < ⌊τ i - t₀⌋.natAbs - 1 by omega)
      exact one_div_le_one_div_of_le (sq_pos_of_pos hpos_m) hsq
  let K : Finset ℤ := S.image (fun i => ⌊τ i - t₀⌋)
  have hsum_K : (∑ i ∈ S, 1 / (1 + (τ i - t₀) ^ 2)) ≤
      ∑ k ∈ K, if k.natAbs ≤ 1 then (1 : ℝ) else 1 / (((k.natAbs - 1 : ℕ) : ℝ) ^ 2) := by
    calc
      (∑ i ∈ S, 1 / (1 + (τ i - t₀) ^ 2))
          ≤ ∑ i ∈ S, (if ⌊τ i - t₀⌋.natAbs ≤ 1 then (1 : ℝ)
              else 1 / (((⌊τ i - t₀⌋.natAbs - 1 : ℕ) : ℝ) ^ 2)) := Finset.sum_le_sum fun i _ => hterm i
      _ = ∑ k ∈ K, (if k.natAbs ≤ 1 then (1 : ℝ) else 1 / (((k.natAbs - 1 : ℕ) : ℝ) ^ 2)) :=
          (Finset.sum_image (f := fun k : ℤ => if k.natAbs ≤ 1 then (1 : ℝ) else 1 / (((k.natAbs - 1 : ℕ) : ℝ) ^ 2))
            (fun a ha b hb h => hinj ha hb h)).symm
  let M : ℕ := K.sup (fun k => k.natAbs)
  have hKsub : K ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    intro k hk
    have hle : k.natAbs ≤ M := Finset.le_sup (f := fun k : ℤ => k.natAbs) hk
    rw [Finset.mem_Icc]
    omega
  have hnn_term : ∀ k : ℤ, 0 ≤ (if k.natAbs ≤ 1 then (1 : ℝ) else 1 / (((k.natAbs - 1 : ℕ) : ℝ) ^ 2)) := by
    intro k; split_ifs <;> positivity
  have hinv_sq : ∀ N : ℕ, (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / ((m : ℝ) ^ 2)) ≤ 2 := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      by_cases hn : n = 0
      · subst n; norm_num
      · have htele : ∀ k : ℕ, 1 ≤ k → (∑ m ∈ Finset.Icc 1 k, (1 : ℝ) / ((m : ℝ) ^ 2)) ≤ 2 - 1 / (k : ℝ) := by
          intro k hk
          induction k with
          | zero => omega
          | succ r ihr =>
            by_cases hr : r = 0
            · subst r; norm_num
            · have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc, Finset.sum_insert (by simp)]
              have h1 := ihr (by omega)
              have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
              have hstep : (1 : ℝ) / (((r + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
                push_cast
                rw [div_sub_div _ _ hrpos.ne' (by linarith), div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith
              linarith
        have h := htele (n + 1) (by omega)
        have : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
        linarith
  -- Split Icc (-M) M into {-1, 0, 1} (sum ≤ 3) and positive/negative tails (each ≤ ∑_{m=1}^M 1/m^2 ≤ 2)
  have htot : (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      if k.natAbs ≤ 1 then (1 : ℝ) else 1 / (((k.natAbs - 1 : ℕ) : ℝ) ^ 2)) ≤ 7 := by
    let S0 := (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun k => k.natAbs ≤ 1)
    let Sp := (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun k => 2 ≤ k)
    let Sn := (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun k => k ≤ -2)
    have hcov : Finset.Icc (-(M : ℤ)) (M : ℤ) ⊆ S0 ∪ (Sp ∪ Sn) := by
      intro k hk
      by_cases h1 : k.natAbs ≤ 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, h1⟩)
      · by_cases h2 : 2 ≤ k
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hk, by omega⟩))
    have hS0 : (∑ k ∈ S0, if k.natAbs ≤ 1 then (1 : ℝ) else 1 / (((k.natAbs - 1 : ℕ) : ℝ) ^ 2)) ≤ 3 := by
      have hsub : S0 ⊆ ({-1, 0, 1} : Finset ℤ) := by
        intro k hk
        have := (Finset.mem_filter.mp hk).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      calc
        _ = ∑ _k ∈ S0, (1 : ℝ) := Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_filter.mp hk).2]
        _ = (S0.card : ℝ) := by simp
        _ ≤ (({-1, 0, 1} : Finset ℤ).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ = 3 := by norm_num
    have hSp : (∑ k ∈ Sp, if k.natAbs ≤ 1 then (1 : ℝ) else 1 / (((k.natAbs - 1 : ℕ) : ℝ) ^ 2)) ≤ 2 := by
      have hinj_p : Set.InjOn (fun k : ℤ => k.natAbs - 1) (Sp : Set ℤ) := by
        intro a ha b hb h
        dsimp only at h
        have ha2 := (Finset.mem_filter.mp ha).2
        have hb2 := (Finset.mem_filter.mp hb).2
        omega
      have hsub_p : Sp.image (fun k : ℤ => k.natAbs - 1) ⊆ Finset.Icc 1 M := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        have hkM := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
        have hk2 := (Finset.mem_filter.mp hk).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc
        _ = ∑ k ∈ Sp, (1 : ℝ) / (((k.natAbs - 1 : ℕ) : ℝ) ^ 2) :=
          Finset.sum_congr rfl fun k hk => by
            have := (Finset.mem_filter.mp hk).2
            simp only [show ¬(k.natAbs ≤ 1) by omega, ↓reduceIte]
        _ = ∑ m ∈ Sp.image (fun k : ℤ => k.natAbs - 1), (1 : ℝ) / ((m : ℝ) ^ 2) :=
          (Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / ((m : ℝ) ^ 2)) (fun a ha b hb h => hinj_p ha hb h)).symm
        _ ≤ ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / ((m : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_p fun _ _ _ => by positivity
        _ ≤ 2 := hinv_sq M
    have hSn : (∑ k ∈ Sn, if k.natAbs ≤ 1 then (1 : ℝ) else 1 / (((k.natAbs - 1 : ℕ) : ℝ) ^ 2)) ≤ 2 := by
      have hinj_n : Set.InjOn (fun k : ℤ => k.natAbs - 1) (Sn : Set ℤ) := by
        intro a ha b hb h
        dsimp only at h
        have ha2 := (Finset.mem_filter.mp ha).2
        have hb2 := (Finset.mem_filter.mp hb).2
        omega
      have hsub_n : Sn.image (fun k : ℤ => k.natAbs - 1) ⊆ Finset.Icc 1 M := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        have hkM := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
        have hk2 := (Finset.mem_filter.mp hk).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc
        _ = ∑ k ∈ Sn, (1 : ℝ) / (((k.natAbs - 1 : ℕ) : ℝ) ^ 2) :=
          Finset.sum_congr rfl fun k hk => by
            have := (Finset.mem_filter.mp hk).2
            simp only [show ¬(k.natAbs ≤ 1) by omega, ↓reduceIte]
        _ = ∑ m ∈ Sn.image (fun k : ℤ => k.natAbs - 1), (1 : ℝ) / ((m : ℝ) ^ 2) :=
          (Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / ((m : ℝ) ^ 2)) (fun a ha b hb h => hinj_n ha hb h)).symm
        _ ≤ ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / ((m : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_n fun _ _ _ => by positivity
        _ ≤ 2 := hinv_sq M
    have hd1 : Disjoint S0 (Sp ∪ Sn) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h1 := (Finset.mem_filter.mp hk1).2
      rcases Finset.mem_union.mp hk2 with h2 | h2
      · have := (Finset.mem_filter.mp h2).2; omega
      · have := (Finset.mem_filter.mp h2).2; omega
    have hd2 : Disjoint Sp Sn := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h1 := (Finset.mem_filter.mp hk1).2
      have h2 := (Finset.mem_filter.mp hk2).2
      omega
    calc
      _ ≤ ∑ k ∈ S0 ∪ (Sp ∪ Sn), (if k.natAbs ≤ 1 then (1 : ℝ) else 1 / (((k.natAbs - 1 : ℕ) : ℝ) ^ 2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun k _ _ => hnn_term k
      _ = (∑ k ∈ S0, if k.natAbs ≤ 1 then (1 : ℝ) else 1 / (((k.natAbs - 1 : ℕ) : ℝ) ^ 2)) +
            ((∑ k ∈ Sp, if k.natAbs ≤ 1 then (1 : ℝ) else 1 / (((k.natAbs - 1 : ℕ) : ℝ) ^ 2)) +
             (∑ k ∈ Sn, if k.natAbs ≤ 1 then (1 : ℝ) else 1 / (((k.natAbs - 1 : ℕ) : ℝ) ^ 2))) := by
        rw [Finset.sum_union hd1, Finset.sum_union hd2]
      _ ≤ 3 + (2 + 2) := by linarith
      _ = 7 := by norm_num
  exact hsum_K.trans ((Finset.sum_le_sum_of_subset_of_nonneg hKsub fun k _ _ => hnn_term k).trans htot)

/-- Halász-Montgomery inequality on a subinterval of diameter `≤ T₀`. -/
private lemma halasz_subinterval (C_K : ℝ) (hCK : 0 < C_K)
    (hker : ∀ Y T₀ τ : ℝ, 1 ≤ Y → 2 ≤ T₀ → 1 ≤ |τ| → |τ| ≤ T₀ →
      ‖kernelSum Y τ‖ ≤ Y / (1 + τ ^ 2) + C_K * Real.sqrt T₀ * (Real.log T₀) ^ 2)
    (N : ℕ) (hN : 1 ≤ N) (T₀ V : ℝ) (hT₀ : 2 ≤ T₀) (hV : 0 < V)
    {ι : Type*} (S : Finset ι) (τ : ι → ℝ) (a : ℕ → ℂ)
    (hdiam : ∀ i ∈ S, ∀ j ∈ S, |τ i - τ j| ≤ T₀)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |τ i - τ j|)
    (hlarge : ∀ i ∈ S, V ≤ ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(I * (τ i : ℂ)))‖) :
    let G := ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2
    (S.card : ℝ) * V ^ 2 ≤
      128 * G * (N : ℝ) + 4 * C_K * G * (S.card : ℝ) * Real.sqrt T₀ * (Real.log T₀) ^ 2 := by
  classical
  intro G
  by_cases hSempty : S = ∅
  · subst hSempty
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast Finset.Nonempty.card_pos (Finset.nonempty_iff_ne_empty.mpr hSempty)
  let Y : ℝ := 4 * (N : ℝ)
  have hY1 : 1 ≤ Y := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [Y]
    linarith
  have hYpos : 0 < Y := by linarith
  have hN_le_Y : N ≤ ⌊Y⌋₊ := by
    rw [Nat.le_floor_iff hYpos.le]
    dsimp [Y]
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 ⌊Y⌋₊ := fun n hn =>
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans hN_le_Y⟩
  let w : ℕ → ℝ := fun n => (max (1 - (n : ℝ) / Y) 0) ^ 2 / 2
  have hw_nn : ∀ n, 0 ≤ w n := fun n => by dsimp [w]; positivity
  have hw_eq (n : ℕ) : (w n : ℂ) = Vh ((n : ℝ) / Y) := by
    dsimp [w, Vh]; push_cast; rfl
  have hw_ge (n : ℕ) (hn : n ∈ Finset.Icc 1 N) : (1 / 4 : ℝ) ≤ w n := by
    have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hdiv : (n : ℝ) / Y ≤ 1 / 4 := by
      dsimp [Y]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    dsimp [w]
    rw [max_eq_left (by linarith : 0 ≤ 1 - (n : ℝ) / Y)]
    nlinarith
  -- Unit phases c i so c i * D(τ i) = ‖D(τ i)‖
  let D : ι → ℂ := fun i => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(I * (τ i : ℂ)))
  let c : ι → ℂ := fun i => if D i = 0 then 0 else starRingEnd ℂ (D i) / (‖D i‖ : ℂ)
  have hc_norm (i : ι) : ‖c i‖ ≤ 1 := by
    dsimp [c]
    split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hcD (i : ι) (hi : i ∈ S) : (‖D i‖ : ℂ) = c i * D i := by
    have hDne : D i ≠ 0 := by
      intro h0
      have := hlarge i hi
      change V ≤ ‖D i‖ at this
      rw [h0, norm_zero] at this
      linarith
    dsimp [c]
    simp only [hDne, ↓reduceIte]
    rw [div_mul_eq_mul_div, Complex.conj_mul']
    have hneR : (‖D i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hDne)
    field_simp [hneR]
  -- (R * V)^2 ≤ (∑_{n ≤ N} |a n|^2 / w n) * (∑_{n ≤ ⌊Y⌋} w n * |∑_{i ∈ S} c i * n^{-i τ i}|^2)
  have hRV : (S.card : ℝ) * V ≤ ‖∑ n ∈ Finset.Icc 1 N, a n * (∑ i ∈ S, c i * (n : ℂ) ^ (-(I * (τ i : ℂ))))‖ := by
    have h1 : (S.card : ℝ) * V ≤ ∑ i ∈ S, ‖D i‖ := by
      calc (S.card : ℝ) * V = ∑ _i ∈ S, V := by simp
        _ ≤ ∑ i ∈ S, ‖D i‖ := Finset.sum_le_sum fun i hi => hlarge i hi
    have hsum_eq : ((∑ i ∈ S, ‖D i‖ : ℝ) : ℂ) =
        ∑ n ∈ Finset.Icc 1 N, a n * (∑ i ∈ S, c i * (n : ℂ) ^ (-(I * (τ i : ℂ)))) := by
      rw [Complex.ofReal_sum]
      calc
        ∑ i ∈ S, (‖D i‖ : ℂ) = ∑ i ∈ S, c i * D i := Finset.sum_congr rfl fun i hi => hcD i hi
        _ = ∑ i ∈ S, ∑ n ∈ Finset.Icc 1 N, c i * (a n * (n : ℂ) ^ (-(I * (τ i : ℂ)))) := by
            apply Finset.sum_congr rfl; intro i _; dsimp [D]; rw [Finset.mul_sum]
        _ = ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ S, c i * (a n * (n : ℂ) ^ (-(I * (τ i : ℂ)))) := Finset.sum_comm
        _ = ∑ n ∈ Finset.Icc 1 N, a n * (∑ i ∈ S, c i * (n : ℂ) ^ (-(I * (τ i : ℂ)))) := by
            apply Finset.sum_congr rfl; intro n _; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; ring
    have hnorm_sum : ‖((∑ i ∈ S, ‖D i‖ : ℝ) : ℂ)‖ = ∑ i ∈ S, ‖D i‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    rw [← hsum_eq, hnorm_sum]
    exact h1
  have hCS : ((S.card : ℝ) * V) ^ 2 ≤
      (4 * G) * (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, w n * ‖∑ i ∈ S, c i * (n : ℂ) ^ (-(I * (τ i : ℂ)))‖ ^ 2) := by
    have htri : ‖∑ n ∈ Finset.Icc 1 N, a n * (∑ i ∈ S, c i * (n : ℂ) ^ (-(I * (τ i : ℂ))))‖ ≤
        ∑ n ∈ Finset.Icc 1 N, (‖a n‖ / Real.sqrt (w n)) *
          (Real.sqrt (w n) * ‖∑ i ∈ S, c i * (n : ℂ) ^ (-(I * (τ i : ℂ)))‖) := by
      calc
        _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n * (∑ i ∈ S, c i * (n : ℂ) ^ (-(I * (τ i : ℂ))))‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.Icc 1 N, (‖a n‖ / Real.sqrt (w n)) *
              (Real.sqrt (w n) * ‖∑ i ∈ S, c i * (n : ℂ) ^ (-(I * (τ i : ℂ)))‖) := by
            apply Finset.sum_congr rfl
            intro n hn
            have hwp : 0 < Real.sqrt (w n) := Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (hw_ge n hn))
            rw [norm_mul]
            field_simp [hwp.ne']
    have hsq := pow_le_pow_left₀ (by positivity) (hRV.trans htri) 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N)
      (fun n => ‖a n‖ / Real.sqrt (w n))
      (fun n => Real.sqrt (w n) * ‖∑ i ∈ S, c i * (n : ℂ) ^ (-(I * (τ i : ℂ)))‖)
    have hfirst : (∑ n ∈ Finset.Icc 1 N, (‖a n‖ / Real.sqrt (w n)) ^ 2) ≤ 4 * G := by
      dsimp [G]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      have hwn := hw_ge n hn
      rw [div_pow, Real.sq_sqrt (hw_nn n), div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg ‖a n‖]
    have hsecond : (∑ n ∈ Finset.Icc 1 N,
        (Real.sqrt (w n) * ‖∑ i ∈ S, c i * (n : ℂ) ^ (-(I * (τ i : ℂ)))‖) ^ 2) ≤
        ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, w n * ‖∑ i ∈ S, c i * (n : ℂ) ^ (-(I * (τ i : ℂ)))‖ ^ 2 := by
      have heq : (∑ n ∈ Finset.Icc 1 N,
          (Real.sqrt (w n) * ‖∑ i ∈ S, c i * (n : ℂ) ^ (-(I * (τ i : ℂ)))‖) ^ 2) =
          ∑ n ∈ Finset.Icc 1 N, w n * ‖∑ i ∈ S, c i * (n : ℂ) ^ (-(I * (τ i : ℂ)))‖ ^ 2 := by
        apply Finset.sum_congr rfl; intro n _; rw [mul_pow, Real.sq_sqrt (hw_nn n)]
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => mul_nonneg (hw_nn n) (sq_nonneg _)
    exact hsq.trans (hcs.trans (mul_le_mul hfirst hsecond (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))))
  -- Expand the weighted quadratic form into kernelSum
  have hexpand : (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, w n * ‖∑ i ∈ S, c i * (n : ℂ) ^ (-(I * (τ i : ℂ)))‖ ^ 2) ≤
      ∑ i ∈ S, ∑ j ∈ S, ‖kernelSum Y (τ i - τ j)‖ := by
    have hC : (((∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, w n * ‖∑ i ∈ S, c i * (n : ℂ) ^ (-(I * (τ i : ℂ)))‖ ^ 2) : ℝ) : ℂ) =
        ∑ i ∈ S, ∑ j ∈ S, (c i * starRingEnd ℂ (c j)) * kernelSum Y (τ i - τ j) := by
      rw [Complex.ofReal_sum]
      have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 ⌊Y⌋₊) :
          ((w n * ‖∑ i ∈ S, c i * (n : ℂ) ^ (-(I * (τ i : ℂ)))‖ ^ 2 : ℝ) : ℂ) =
          ∑ i ∈ S, ∑ j ∈ S, (c i * starRingEnd ℂ (c j)) *
            (Vh ((n : ℝ) / Y) * (n : ℂ) ^ (-(I * ((τ i - τ j : ℝ) : ℂ)))) := by
        have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := (Finset.mem_Icc.mp hn).1; omega)
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        rw [Complex.ofReal_mul, Complex.ofReal_pow, hw_eq n, ← Complex.mul_conj', map_sum, Finset.sum_mul]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_mul]
        have hconj_pow : starRingEnd ℂ ((n : ℂ) ^ (-(I * (τ j : ℂ)))) = (n : ℂ) ^ (I * (τ j : ℂ)) := by
          rw [Complex.cpow_def_of_ne_zero hn0, Complex.cpow_def_of_ne_zero hn0,
            ← Complex.exp_conj, map_mul, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
            ← Complex.ofReal_natCast, ← Complex.ofReal_log hnR.le, Complex.conj_ofReal]
          congr 1; ring
        rw [hconj_pow]
        have hpow_comb : (n : ℂ) ^ (-(I * (τ i : ℂ))) * (n : ℂ) ^ (I * (τ j : ℂ)) =
            (n : ℂ) ^ (-(I * ((τ i - τ j : ℝ) : ℂ))) := by
          rw [← Complex.cpow_add _ _ hn0]
          congr 1; push_cast; ring
        calc
          Vh ((n : ℝ) / Y) * (c i * (n : ℂ) ^ (-(I * (τ i : ℂ))) *
              (starRingEnd ℂ (c j) * (n : ℂ) ^ (I * (τ j : ℂ))))
              = (c i * starRingEnd ℂ (c j)) * (Vh ((n : ℝ) / Y) *
                  ((n : ℂ) ^ (-(I * (τ i : ℂ))) * (n : ℂ) ^ (I * (τ j : ℂ)))) := by ring
          _ = (c i * starRingEnd ℂ (c j)) * (Vh ((n : ℝ) / Y) * (n : ℂ) ^ (-(I * ((τ i - τ j : ℝ) : ℂ)))) := by
              rw [hpow_comb]
      calc
        ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ((w n * ‖∑ i ∈ S, c i * (n : ℂ) ^ (-(I * (τ i : ℂ)))‖ ^ 2 : ℝ) : ℂ)
            = ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ i ∈ S, ∑ j ∈ S, (c i * starRingEnd ℂ (c j)) *
                (Vh ((n : ℝ) / Y) * (n : ℂ) ^ (-(I * ((τ i - τ j : ℝ) : ℂ)))) :=
              Finset.sum_congr rfl hterm
        _ = ∑ i ∈ S, ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ j ∈ S, (c i * starRingEnd ℂ (c j)) *
              (Vh ((n : ℝ) / Y) * (n : ℂ) ^ (-(I * ((τ i - τ j : ℝ) : ℂ)))) := Finset.sum_comm
        _ = ∑ i ∈ S, ∑ j ∈ S, ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (c i * starRingEnd ℂ (c j)) *
              (Vh ((n : ℝ) / Y) * (n : ℂ) ^ (-(I * ((τ i - τ j : ℝ) : ℂ)))) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i ∈ S, ∑ j ∈ S, (c i * starRingEnd ℂ (c j)) * kernelSum Y (τ i - τ j) := by
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro j _
              rw [← Finset.mul_sum]; rfl
    have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, w n * ‖∑ i ∈ S, c i * (n : ℂ) ^ (-(I * (τ i : ℂ)))‖ ^ 2 :=
      Finset.sum_nonneg fun n _ => mul_nonneg (hw_nn n) (sq_nonneg _)
    calc
      _ = ‖(((∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, w n * ‖∑ i ∈ S, c i * (n : ℂ) ^ (-(I * (τ i : ℂ)))‖ ^ 2) : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      _ = ‖∑ i ∈ S, ∑ j ∈ S, (c i * starRingEnd ℂ (c j)) * kernelSum Y (τ i - τ j)‖ := by rw [hC]
      _ ≤ ∑ i ∈ S, ‖∑ j ∈ S, (c i * starRingEnd ℂ (c j)) * kernelSum Y (τ i - τ j)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ S, ∑ j ∈ S, ‖(c i * starRingEnd ℂ (c j)) * kernelSum Y (τ i - τ j)‖ :=
            Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ ≤ ∑ i ∈ S, ∑ j ∈ S, ‖kernelSum Y (τ i - τ j)‖ := by
            apply Finset.sum_le_sum; intro i _
            apply Finset.sum_le_sum; intro j _
            rw [norm_mul, norm_mul, Complex.norm_conj]
            have h1 : ‖c i‖ * ‖c j‖ ≤ 1 := by
              calc ‖c i‖ * ‖c j‖ ≤ 1 * 1 := mul_le_mul (hc_norm i) (hc_norm j) (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            exact mul_le_of_le_one_left (norm_nonneg _) h1
  -- Bound the double sum over i, j ∈ S
  have hker0 : ‖kernelSum Y 0‖ ≤ Y := by
    dsimp [kernelSum]
    calc
      ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, Vh ((n : ℝ) / Y) * (n : ℂ) ^ (-(I * (0 : ℂ)))‖
          ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ‖Vh ((n : ℝ) / Y) * (n : ℂ) ^ (-(I * (0 : ℂ)))‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊Y⌋₊, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro n hn
          rw [mul_zero, neg_zero, Complex.cpow_zero, mul_one]
          exact OAI.Ostmann.V10h _ (div_nonneg (Nat.cast_nonneg n) hYpos.le)
      _ = (⌊Y⌋₊ : ℝ) := by simp [Nat.card_Icc]
      _ ≤ Y := Nat.floor_le hYpos.le
  have hdouble : (∑ i ∈ S, ∑ j ∈ S, ‖kernelSum Y (τ i - τ j)‖) ≤
      32 * (N : ℝ) * (S.card : ℝ) + C_K * Real.sqrt T₀ * (Real.log T₀) ^ 2 * (S.card : ℝ) ^ 2 := by
    have hinner (j : ι) (hj : j ∈ S) :
        (∑ i ∈ S, ‖kernelSum Y (τ i - τ j)‖) ≤
          32 * (N : ℝ) + C_K * Real.sqrt T₀ * (Real.log T₀) ^ 2 * (S.card : ℝ) := by
      have hterm (i : ι) (hi : i ∈ S) :
          ‖kernelSum Y (τ i - τ j)‖ ≤
            Y / (1 + (τ i - τ j) ^ 2) + C_K * Real.sqrt T₀ * (Real.log T₀) ^ 2 := by
        by_cases hij : i = j
        · subst hij
          rw [sub_self]
          have hnn : 0 ≤ C_K * Real.sqrt T₀ * (Real.log T₀) ^ 2 := by positivity
          simpa using hker0.trans (le_add_of_nonneg_right hnn)
        · exact hker Y T₀ (τ i - τ j) hY1 hT₀ (hsep i hi j hj hij) (hdiam i hi j hj)
      calc
        (∑ i ∈ S, ‖kernelSum Y (τ i - τ j)‖)
            ≤ ∑ i ∈ S, (Y / (1 + (τ i - τ j) ^ 2) + C_K * Real.sqrt T₀ * (Real.log T₀) ^ 2) :=
          Finset.sum_le_sum hterm
        _ = Y * (∑ i ∈ S, 1 / (1 + (τ i - τ j) ^ 2)) +
              (S.card : ℝ) * (C_K * Real.sqrt T₀ * (Real.log T₀) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl; intro i _; ring
        _ ≤ Y * 7 + (S.card : ℝ) * (C_K * Real.sqrt T₀ * (Real.log T₀) ^ 2) := by
          have := mul_le_mul_of_nonneg_left (sum_inv_one_add_sq_le S τ (τ j) hsep) hYpos.le
          linarith
        _ ≤ 32 * (N : ℝ) + C_K * Real.sqrt T₀ * (Real.log T₀) ^ 2 * (S.card : ℝ) := by
          dsimp [Y]; nlinarith
    calc
      (∑ i ∈ S, ∑ j ∈ S, ‖kernelSum Y (τ i - τ j)‖)
          = ∑ j ∈ S, ∑ i ∈ S, ‖kernelSum Y (τ i - τ j)‖ := Finset.sum_comm
      _ ≤ ∑ _j ∈ S, (32 * (N : ℝ) + C_K * Real.sqrt T₀ * (Real.log T₀) ^ 2 * (S.card : ℝ)) :=
          Finset.sum_le_sum hinner
      _ = 32 * (N : ℝ) * (S.card : ℝ) + C_K * Real.sqrt T₀ * (Real.log T₀) ^ 2 * (S.card : ℝ) ^ 2 := by
          simp; ring
  have hGnn : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcomb : (S.card : ℝ) * ((S.card : ℝ) * V ^ 2) ≤
      (S.card : ℝ) * (128 * G * (N : ℝ) + 4 * C_K * G * (S.card : ℝ) * Real.sqrt T₀ * (Real.log T₀) ^ 2) := by
    have h1 := hCS.trans (mul_le_mul_of_nonneg_left (hexpand.trans hdouble) (by positivity))
    nlinarith
  exact le_of_mul_le_mul_left hcomb hSpos

/-- Huxley's Large Values Theorem for Dirichlet polynomials of length `N` at 1-spaced points in `[-T, T]`. -/
theorem huxley_large_values :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (T V : ℝ), 2 ≤ T → 0 < V →
      ∀ {ι : Type*} (S : Finset ι) (τ : ι → ℝ) (a : ℕ → ℂ),
      (∀ i ∈ S, |τ i| ≤ T) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |τ i - τ j|) →
      (∀ i ∈ S, V ≤ ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(I * (τ i : ℂ)))‖) →
      let G := ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2
      (S.card : ℝ) ≤ C * (G * (N : ℝ) / V ^ 2 + T * G ^ 3 * (N : ℝ) * (Real.log T) ^ 6 / V ^ 6) := by
  classical
  obtain ⟨C_K, hCK, hker⟩ := norm_kernelSum_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C1 : ℝ := max 512 (max (524288 * C_K ^ 2 / (Real.log 2) ^ 2) (442368 * C_K ^ 3))
  refine ⟨C1, by dsimp [C1]; positivity, ?_⟩
  intro N hN T V hT hV ι S τ a hτ hsep hlarge G
  have hGnn : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hLpos : 0 < Real.log T := hlog2.trans_le hL2
  have hlog2T : Real.log (2 * T) ≤ 2 * Real.log T := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith
  -- If G = 0, then every a n = 0, so D(τ i) = 0, forcing S = ∅
  by_cases hG0 : G = 0
  · have ha0 : ∀ n ∈ Finset.Icc 1 N, a n = 0 := by
      intro n hn
      have hsq : ‖a n‖ ^ 2 = 0 := by
        have hle := Finset.single_le_sum (f := fun k => ‖a k‖ ^ 2) (fun k _ => sq_nonneg _) hn
        nlinarith [sq_nonneg ‖a n‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hS0 : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have h1 := hlarge i hi
      have h2 : ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(I * (τ i : ℂ))) = 0 :=
        Finset.sum_eq_zero fun n hn => by rw [ha0 n hn, zero_mul]
      rw [h2, norm_zero] at h1
      linarith
    rw [hS0, Finset.card_empty, Nat.cast_zero]
    positivity
  have hGpos : 0 < G := lt_of_le_of_ne hGnn (Ne.symm hG0)
  -- Helper: covering [-T, T] by M subintervals of length L0 ≥ 2
  have hsub_cover (L0 : ℝ) (hL0 : 2 ≤ L0) (hL0T : L0 ≤ 2 * T)
      (hpiece : ∀ F : Finset ι, F ⊆ S → (∀ i ∈ F, ∀ j ∈ F, |τ i - τ j| ≤ L0) → (F.card : ℝ) ≤ 256 * G * (N : ℝ) / V ^ 2) :
      (S.card : ℝ) ≤ (2 * T / L0 + 1) * (256 * G * (N : ℝ) / V ^ 2) := by
    let M : ℕ := ⌊2 * T / L0⌋₊ + 1
    have hML0 : 2 * T < (M : ℝ) * L0 := by
      have h1 : 2 * T / L0 < (M : ℝ) := by
        dsimp [M]; push_cast; exact Nat.lt_floor_add_one _
      exact (div_lt_iff₀ (by linarith)).mp h1
    let piece (k : ℕ) : Finset ι :=
      S.filter (fun i => -T + (k : ℝ) * L0 ≤ τ i ∧ τ i ≤ -T + ((k + 1 : ℕ) : ℝ) * L0)
    have hcov : S ⊆ (Finset.range M).biUnion piece := by
      intro i hi
      have hlo : 0 ≤ τ i + T := by linarith [(abs_le.mp (hτ i hi)).1]
      have hhi : τ i + T ≤ 2 * T := by linarith [(abs_le.mp (hτ i hi)).2]
      let k : ℕ := ⌊(τ i + T) / L0⌋₊
      have hk_lt : k < M := by
        have h1 : (k : ℝ) ≤ (τ i + T) / L0 := Nat.floor_le (by positivity)
        have h2 : (τ i + T) / L0 ≤ 2 * T / L0 := div_le_div_of_nonneg_right hhi (by linarith)
        have h3 : (k : ℝ) < (M : ℝ) := by
          have : 2 * T / L0 < (M : ℝ) := by dsimp [M]; push_cast; exact Nat.lt_floor_add_one _
          linarith
        exact_mod_cast h3
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_filter.mpr ⟨hi, ?_, ?_⟩⟩
      · have hk1 : (k : ℝ) ≤ (τ i + T) / L0 := Nat.floor_le (by positivity)
        have hk2 := (le_div_iff₀ (by linarith : 0 < L0)).mp hk1
        linarith
      · have hk1 : (τ i + T) / L0 < ((k + 1 : ℕ) : ℝ) := by
          push_cast; exact Nat.lt_floor_add_one _
        have hk2 := (div_lt_iff₀ (by linarith : 0 < L0)).mp hk1
        linarith
    have hcard_le : (S.card : ℝ) ≤ ∑ k ∈ Finset.range M, ((piece k).card : ℝ) := by
      have h1 := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      exact_mod_cast h1
    have hMle : (M : ℝ) ≤ 2 * T / L0 + 1 := by
      dsimp [M]; push_cast
      linarith [Nat.floor_le (by positivity : 0 ≤ 2 * T / L0)]
    calc
      (S.card : ℝ) ≤ ∑ k ∈ Finset.range M, ((piece k).card : ℝ) := hcard_le
      _ ≤ ∑ _k ∈ Finset.range M, (256 * G * (N : ℝ) / V ^ 2) := by
          apply Finset.sum_le_sum; intro k _
          apply hpiece (piece k) (Finset.filter_subset _ _)
          intro i hi j hj
          have hi' := (Finset.mem_filter.mp hi).2
          have hj' := (Finset.mem_filter.mp hj).2
          rw [abs_le]
          push_cast at hi' hj'
          constructor <;> linarith
      _ = (M : ℝ) * (256 * G * (N : ℝ) / V ^ 2) := by simp
      _ ≤ (2 * T / L0 + 1) * (256 * G * (N : ℝ) / V ^ 2) :=
          mul_le_mul_of_nonneg_right hMle (by positivity)
  let Lcand : ℝ := (V ^ 2 / (32 * C_K * G * (Real.log T) ^ 2)) ^ 2
  by_cases hsmall : Lcand < 2
  · -- Small Lcand: V^2 / (32 C_K G (log T)^2) < √2 ≤ 3/2, so 1 ≤ 48 C_K G (log T)^2 / V^2
    -- Every 1-spaced subset of [-T, T] has card ≤ 2*T + 3 ≤ 4*T
    have hcard_triv : (S.card : ℝ) ≤ 4 * T := by
      have hinj : Set.InjOn (fun i => ⌊τ i⌋) (S : Set ι) := by
        intro i hi j hj heq
        by_contra hne
        have h1 := hsep i hi j hj hne
        have hfi := Int.floor_le (τ i)
        have hci := Int.lt_floor_add_one (τ i)
        have hfj := Int.floor_le (τ j)
        have hcj := Int.lt_floor_add_one (τ j)
        dsimp only at heq
        rw [heq] at hfi hci
        have : |τ i - τ j| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        linarith
      let K : Finset ℤ := S.image (fun i => ⌊τ i⌋)
      let M : ℕ := ⌈T⌉₊
      have hsub : K ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
        intro k hk
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
        have h1 := abs_le.mp (hτ i hi)
        have hM : T ≤ (M : ℝ) := Nat.le_ceil T
        rw [Finset.mem_Icc]
        constructor
        · have : (-(M : ℤ) : ℝ) ≤ τ i := by push_cast; linarith
          exact Int.le_floor.mpr this
        · have : (⌊τ i⌋ : ℝ) < (M : ℝ) + 1 := (Int.floor_le (τ i)).trans_lt (by linarith)
          have : ⌊τ i⌋ < (M : ℤ) + 1 := by exact_mod_cast this
          omega
      have hcardK : S.card = K.card := (Finset.card_image_of_injOn hinj).symm
      have hIcc : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
        rw [Int.card_Icc]; omega
      have hMle : (M : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ T)).le
      have hle : (S.card : ℝ) ≤ 2 * (M : ℝ) + 1 := by
        have := (hcardK ▸ Finset.card_le_card hsub).trans_eq hIcc
        exact_mod_cast this
      linarith
    have hsqrt2' : V ^ 2 / (32 * C_K * G * (Real.log T) ^ 2) ≤ 3 / 2 := by
      have hsq : (V ^ 2 / (32 * C_K * G * (Real.log T) ^ 2)) ^ 2 ≤ (3 / 2) ^ 2 := by linarith
      exact le_of_sq_le_sq hsq (by norm_num)
    have hratio' : 1 ≤ 48 * C_K * G * (Real.log T) ^ 2 / V ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hsqrt2'
      rw [one_le_div (sq_pos_of_pos hV)]
      linarith
    have hcube'' : 1 ≤ (110592 * C_K ^ 3) * (G ^ 3 * (Real.log T) ^ 6 / V ^ 6) := by
      calc 1 ≤ (48 * C_K * G * (Real.log T) ^ 2 / V ^ 2) ^ 3 := one_le_pow₀ hratio'
        _ = (110592 * C_K ^ 3) * (G ^ 3 * (Real.log T) ^ 6 / V ^ 6) := by ring
    have h4T : 4 * T ≤ (442368 * C_K ^ 3) * (T * G ^ 3 * (N : ℝ) * (Real.log T) ^ 6 / V ^ 6) := by
      have hTN := mul_le_mul_of_nonneg_left hcube'' (show 0 ≤ 4 * T * (N : ℝ) by positivity)
      calc
        4 * T ≤ 4 * T * (N : ℝ) := le_mul_of_one_le_right (by positivity) hN1
        _ = 4 * T * (N : ℝ) * 1 := (mul_one _).symm
        _ ≤ 4 * T * (N : ℝ) * ((110592 * C_K ^ 3) * (G ^ 3 * (Real.log T) ^ 6 / V ^ 6)) := hTN
        _ = (442368 * C_K ^ 3) * (T * G ^ 3 * (N : ℝ) * (Real.log T) ^ 6 / V ^ 6) := by ring
    have hC1_ge : 442368 * C_K ^ 3 ≤ C1 := (le_max_right _ _).trans (le_max_right _ _)
    calc
      (S.card : ℝ) ≤ 4 * T := hcard_triv
      _ ≤ C1 * (T * G ^ 3 * (N : ℝ) * (Real.log T) ^ 6 / V ^ 6) :=
        h4T.trans (mul_le_mul_of_nonneg_right hC1_ge (by positivity))
      _ ≤ C1 * (G * (N : ℝ) / V ^ 2 + T * G ^ 3 * (N : ℝ) * (Real.log T) ^ 6 / V ^ 6) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by dsimp [C1]; positivity)
  · have hLge2 : 2 ≤ Lcand := le_of_not_gt hsmall
    let L0 : ℝ := min (2 * T) Lcand
    have hL0_ge2 : 2 ≤ L0 := le_min (by linarith) hLge2
    have hL0_le2T : L0 ≤ 2 * T := min_le_left _ _
    have hL0_le_cand : L0 ≤ Lcand := min_le_right _ _
    have hpiece (F : Finset ι) (hF : F ⊆ S) (hdiam : ∀ i ∈ F, ∀ j ∈ F, |τ i - τ j| ≤ L0) :
        (F.card : ℝ) ≤ 256 * G * (N : ℝ) / V ^ 2 := by
      have hhal := halasz_subinterval C_K hCK hker N hN L0 V hL0_ge2 hV F τ a hdiam
        (fun i hi j hj hij => hsep i (hF hi) j (hF hj) hij)
        (fun i hi => hlarge i (hF hi))
      have hsqrt_le : Real.sqrt L0 ≤ V ^ 2 / (32 * C_K * G * (Real.log T) ^ 2) := by
        calc
          Real.sqrt L0 ≤ Real.sqrt Lcand := Real.sqrt_le_sqrt hL0_le_cand
          _ = V ^ 2 / (32 * C_K * G * (Real.log T) ^ 2) := Real.sqrt_sq (by positivity)
      have hlogL0 : (Real.log L0) ^ 2 ≤ 4 * (Real.log T) ^ 2 := by
        have h1 : Real.log L0 ≤ Real.log (2 * T) := Real.log_le_log (by linarith) hL0_le2T
        have h2 : 0 ≤ Real.log L0 := Real.log_nonneg (by linarith)
        have h3 := pow_le_pow_left₀ h2 (h1.trans hlog2T) 2
        linarith [show (2 * Real.log T) ^ 2 = 4 * (Real.log T) ^ 2 by ring]
      have habsorb : 4 * C_K * G * (F.card : ℝ) * Real.sqrt L0 * (Real.log L0) ^ 2 ≤
          (F.card : ℝ) * V ^ 2 / 2 := by
        have h1 : Real.sqrt L0 * (Real.log L0) ^ 2 ≤ V ^ 2 / (8 * C_K * G) := by
          have hm := mul_le_mul hsqrt_le hlogL0 (sq_nonneg _) (by positivity)
          refine hm.trans_eq ?_
          field_simp [hCK.ne', hGpos.ne', hLpos.ne']
          ring
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * C_K * G * (F.card : ℝ) by positivity)
        refine (by linarith : 4 * C_K * G * (F.card : ℝ) * Real.sqrt L0 * (Real.log L0) ^ 2 =
          4 * C_K * G * (F.card : ℝ) * (Real.sqrt L0 * (Real.log L0) ^ 2)).trans_le ?_
        refine h2.trans_eq ?_
        field_simp [hCK.ne', hGpos.ne']
        ring
      have hhalf : (F.card : ℝ) * V ^ 2 / 2 ≤ 128 * G * (N : ℝ) := by linarith
      rw [le_div_iff₀ (sq_pos_of_pos hV)]
      linarith
    have hcov := hsub_cover L0 hL0_ge2 hL0_le2T hpiece
    -- Now split on L0 = 2*T vs L0 = Lcand
    by_cases hmin : 2 * T ≤ Lcand
    · have hL0_eq : L0 = 2 * T := min_eq_left hmin
      rw [hL0_eq, div_self (by linarith : 2 * T ≠ 0)] at hcov
      have hC512 : 512 ≤ C1 := le_max_left _ _
      calc
        (S.card : ℝ) ≤ (1 + 1) * (256 * G * (N : ℝ) / V ^ 2) := hcov
        _ = 512 * (G * (N : ℝ) / V ^ 2) := by ring
        _ ≤ C1 * (G * (N : ℝ) / V ^ 2) := mul_le_mul_of_nonneg_right hC512 (by positivity)
        _ ≤ C1 * (G * (N : ℝ) / V ^ 2 + T * G ^ 3 * (N : ℝ) * (Real.log T) ^ 6 / V ^ 6) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by dsimp [C1]; positivity)
    · have hL0_eq : L0 = Lcand := min_eq_right (le_of_not_ge hmin)
      rw [hL0_eq] at hcov
      have h1 : 256 ≤ C1 := (by norm_num : (256 : ℝ) ≤ 512).trans (le_max_left _ _)
      have hlog_raise : (Real.log T) ^ 4 ≤ (Real.log T) ^ 6 / (Real.log 2) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hlog2)]
        have hsq : (Real.log 2) ^ 2 ≤ (Real.log T) ^ 2 := pow_le_pow_left₀ hlog2.le hL2 2
        have hm := mul_le_mul_of_nonneg_left hsq (pow_nonneg hLpos.le 4)
        simpa only [show (Real.log T) ^ 4 * (Real.log T) ^ 2 = (Real.log T) ^ 6 by ring] using hm
      have h2 : (2 * T / Lcand) * (256 * G * (N : ℝ) / V ^ 2) ≤
          (524288 * C_K ^ 2 / (Real.log 2) ^ 2) * (T * G ^ 3 * (N : ℝ) * (Real.log T) ^ 6 / V ^ 6) := by
        have heq : (2 * T / Lcand) * (256 * G * (N : ℝ) / V ^ 2) =
            524288 * C_K ^ 2 * (T * G ^ 3 * (N : ℝ) / V ^ 6) * (Real.log T) ^ 4 := by
          dsimp [Lcand]
          field_simp [hCK.ne', hGpos.ne', hLpos.ne', hV.ne']
          ring
        rw [heq]
        have hm := mul_le_mul_of_nonneg_left hlog_raise
          (show 0 ≤ 524288 * C_K ^ 2 * (T * G ^ 3 * (N : ℝ) / V ^ 6) by positivity)
        refine hm.trans_eq ?_
        ring
      have hC1_ge2 : 524288 * C_K ^ 2 / (Real.log 2) ^ 2 ≤ C1 :=
        (le_max_left _ _).trans (le_max_right _ _)
      calc
        (S.card : ℝ) ≤ (2 * T / Lcand) * (256 * G * (N : ℝ) / V ^ 2) + 256 * (G * (N : ℝ) / V ^ 2) := by
            linarith [show (2 * T / Lcand + 1) * (256 * G * (N : ℝ) / V ^ 2) =
              (2 * T / Lcand) * (256 * G * (N : ℝ) / V ^ 2) + 256 * (G * (N : ℝ) / V ^ 2) by ring]
        _ ≤ C1 * (T * G ^ 3 * (N : ℝ) * (Real.log T) ^ 6 / V ^ 6) + C1 * (G * (N : ℝ) / V ^ 2) := by
            exact add_le_add (h2.trans (mul_le_mul_of_nonneg_right hC1_ge2 (by positivity)))
              (mul_le_mul_of_nonneg_right h1 (by positivity))
        _ = C1 * (G * (N : ℝ) / V ^ 2 + T * G ^ 3 * (N : ℝ) * (Real.log T) ^ 6 / V ^ 6) := by ring

end HuxleyLargeValues

/-! ### Section 2: Huxley's 12/5 Zero-Density Estimate for `riemannZeta` and fixed `χ` -/

section HuxleyDensity125

open OAI.Ostmann

/-- Large-values wrapper in `V3` / `2π`-frequency normalization. -/
theorem huxley_large_values_V0 :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (N : ℕ), 1 ≤ N → ∀ (T V : ℝ), 2 ≤ T → 0 < V →
      ∀ {ι : Type*} (S : Finset ι) (t : ι → ℝ) (a : ℕ → ℂ),
      (∀ i ∈ S, |t i| ≤ T) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |t i - t j|) →
      (∀ i ∈ S, V ≤ ‖OAI.Ostmann.V3 (Finset.Icc 1 N) a χ (t i)‖) →
      let G := ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2
      (S.card : ℝ) ≤ C * (G * (N : ℝ) / V ^ 2 + T * G ^ 3 * (N : ℝ) * (Real.log T) ^ 6 / V ^ 6) := by
  obtain ⟨C0, hC0, hlv⟩ := huxley_large_values
  refine ⟨C0 * (2 * Real.pi * 4 ^ 6), by positivity, ?_⟩
  intro q _ χ N hN T V hT hV ι S t a ht hsep hlarge G
  let τ : ι → ℝ := fun i => 2 * Real.pi * t i
  let T' : ℝ := 2 * Real.pi * T
  let b : ℕ → ℂ := fun n => a n * χ (n : ZMod q)
  have h2pi_gt1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hT'2 : 2 ≤ T' := by dsimp [T']; nlinarith [Real.pi_gt_three]
  have hτ_le : ∀ i ∈ S, |τ i| ≤ T' := by
    intro i hi
    dsimp [τ, T']
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left (ht i hi) (by positivity)
  have hτ_sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |τ i - τ j| := by
    intro i hi j hj hij
    dsimp [τ]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith [hsep i hi j hj hij, Real.pi_gt_three]
  have hsum_eq (i : ι) :
      OAI.Ostmann.V3 (Finset.Icc 1 N) a χ (t i) =
        ∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(I * (τ i : ℂ))) := by
    unfold OAI.Ostmann.V3
    apply Finset.sum_congr rfl
    intro n hn
    have hnp : 0 < n := (Finset.mem_Icc.mp hn).1
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hnp.ne'
    have hlog : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
      simpa only [Complex.ofReal_natCast] using
        (Complex.ofReal_log (show (0 : ℝ) ≤ n by positivity)).symm
    have hv : OAI.Ostmann.Vv (-(Real.log n * t i)) = (n : ℂ) ^ (-(I * (τ i : ℂ))) := by
      rw [Complex.cpow_def_of_ne_zero hnC, hlog]
      unfold OAI.Ostmann.Vv
      dsimp [τ]
      congr 1
      push_cast
      ring
    rw [hv]
  have hlarge' : ∀ i ∈ S, V ≤ ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(I * (τ i : ℂ)))‖ := by
    intro i hi; rw [← hsum_eq i]; exact hlarge i hi
  have hG_le : (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) ≤ G := by
    dsimp [G, b]
    apply Finset.sum_le_sum
    intro n _
    rw [norm_mul, mul_pow]
    have hχ1 : ‖χ (n : ZMod q)‖ ^ 2 ≤ 1 := by
      have h1 := χ.norm_le_one (n : ZMod q)
      nlinarith [norm_nonneg (χ (n : ZMod q))]
    exact mul_le_of_le_one_right (sq_nonneg _) hχ1
  have hlogT' : Real.log T' ≤ 4 * Real.log T := by
    have hL2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    calc
      Real.log T' ≤ Real.log (8 * T) := Real.log_le_log (by dsimp [T']; positivity)
        (by dsimp [T']; nlinarith [Real.pi_lt_four])
      _ = Real.log 8 + Real.log T := Real.log_mul (by norm_num) (by linarith)
      _ = 3 * Real.log 2 + Real.log T := by
          have : Real.log (8 : ℝ) = Real.log ((2 : ℝ) ^ (3 : ℕ)) := by norm_num
          rw [this, Real.log_pow]; norm_num
      _ ≤ 4 * Real.log T := by linarith
  have hGnn : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hLnn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hL'nn : 0 ≤ Real.log T' := Real.log_nonneg (by linarith)
  have hmain := hlv N hN T' V hT'2 hV S τ b hτ_le hτ_sep hlarge'
  have hgb_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hterm1 : (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) * (N : ℝ) / V ^ 2 ≤
      (2 * Real.pi * 4 ^ 6) * (G * (N : ℝ) / V ^ 2) := by
    have h1 : (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) * (N : ℝ) / V ^ 2 ≤ G * (N : ℝ) / V ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hG_le (Nat.cast_nonneg N)) (sq_nonneg V)
    exact h1.trans (le_mul_of_one_le_left (by positivity) (by nlinarith [Real.pi_gt_three]))
  have hterm2 : T' * (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) ^ 3 * (N : ℝ) * (Real.log T') ^ 6 / V ^ 6 ≤
      (2 * Real.pi * 4 ^ 6) * (T * G ^ 3 * (N : ℝ) * (Real.log T) ^ 6 / V ^ 6) := by
    have hG3 := pow_le_pow_left₀ hgb_nn hG_le 3
    have hL6 := pow_le_pow_left₀ hL'nn hlogT' 6
    calc
      T' * (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) ^ 3 * (N : ℝ) * (Real.log T') ^ 6 / V ^ 6
          ≤ (2 * Real.pi * T) * G ^ 3 * (N : ℝ) * (4 * Real.log T) ^ 6 / V ^ 6 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hG3 (by positivity)) (Nat.cast_nonneg N)) hL6
              (by positivity) (by positivity)
      _ = (2 * Real.pi * 4 ^ 6) * (T * G ^ 3 * (N : ℝ) * (Real.log T) ^ 6 / V ^ 6) := by ring
  calc
    (S.card : ℝ) ≤ C0 * ((∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) * (N : ℝ) / V ^ 2 +
        T' * (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) ^ 3 * (N : ℝ) * (Real.log T') ^ 6 / V ^ 6) := hmain
    _ ≤ C0 * ((2 * Real.pi * 4 ^ 6) * (G * (N : ℝ) / V ^ 2) +
          (2 * Real.pi * 4 ^ 6) * (T * G ^ 3 * (N : ℝ) * (Real.log T) ^ 6 / V ^ 6)) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hC0.le
    _ = C0 * (2 * Real.pi * 4 ^ 6) *
          (G * (N : ℝ) / V ^ 2 + T * G ^ 3 * (N : ℝ) * (Real.log T) ^ 6 / V ^ 6) := by ring

/-- Subset version of `huxley_large_values_V0` for any `U ⊆ Finset.Icc 1 N`. -/
private lemma huxley_large_values_V0_subset :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (N : ℕ), 1 ≤ N → ∀ (U : Finset ℕ), U ⊆ Finset.Icc 1 N →
      ∀ (T V : ℝ), 2 ≤ T → 0 < V →
      ∀ {ι : Type*} (S : Finset ι) (t : ι → ℝ) (a : ℕ → ℂ),
      (∀ i ∈ S, |t i| ≤ T) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |t i - t j|) →
      (∀ i ∈ S, V ≤ ‖OAI.Ostmann.V3 U a χ (t i)‖) →
      let G := ∑ n ∈ U, ‖a n‖ ^ 2
      (S.card : ℝ) ≤ C * (G * (N : ℝ) / V ^ 2 + T * G ^ 3 * (N : ℝ) * (Real.log T) ^ 6 / V ^ 6) := by
  classical
  obtain ⟨C, hC, hlv⟩ := huxley_large_values_V0
  refine ⟨C, hC, ?_⟩
  intro q _ χ N hN U hU T V hT hV ι S t a ht hsep hlarge G
  let a' : ℕ → ℂ := fun n => if n ∈ U then a n else 0
  have hsum_eq (u : ℝ) : OAI.Ostmann.V3 (Finset.Icc 1 N) a' χ u = OAI.Ostmann.V3 U a χ u := by
    unfold OAI.Ostmann.V3
    symm
    apply Finset.sum_subset_zero_on_sdiff hU
    · intro n hn; simp [a', (Finset.mem_sdiff.mp hn).2]
    · intro n hn; simp [a', hn]
  have hG_eq : (∑ n ∈ Finset.Icc 1 N, ‖a' n‖ ^ 2) = G := by
    dsimp [G]
    symm
    apply Finset.sum_subset_zero_on_sdiff hU
    · intro n hn; simp [a', (Finset.mem_sdiff.mp hn).2]
    · intro n hn; simp [a', hn]
  have h := hlv q χ N hN T V hT hV S t a' ht hsep (fun i hi => by rw [hsum_eq]; exact hlarge i hi)
  rwa [hG_eq] at h

/-- Dyadic `β_i`-decoupling via power series of `(n / M)^{-(β_i - σ)}` on `Ioc M (2 * M)`. -/
private lemma huxley_dyadic_beta_decouple :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (M : ℕ), 1 ≤ M → ∀ (T V σ : ℝ), 2 ≤ T → 0 < V → 3 / 4 ≤ σ → σ ≤ 1 →
      ∀ (a : ℕ → ℂ) {ι : Type*} (R : Finset ι) (t β : ι → ℝ),
      (∀ i ∈ R, |t i| ≤ T) →
      (∀ i ∈ R, ∀ j ∈ R, i ≠ j → 1 ≤ |t i - t j|) →
      (∀ i ∈ R, σ ≤ β i ∧ β i ≤ 1) →
      (∀ i ∈ R, V ≤ ‖OAI.Ostmann.V3 (Finset.Ioc M (2 * M)) (OAI.Ostmann.V6 a (β i)) χ (t i)‖) →
      let G := ∑ n ∈ Finset.Ioc M (2 * M), ‖OAI.Ostmann.V6 a σ n‖ ^ 2
      (R.card : ℝ) ≤ C * (G * (M : ℝ) / V ^ 2 + T * G ^ 3 * (M : ℝ) * (Real.log T) ^ 6 / V ^ 6) := by
  classical
  obtain ⟨C0, hC0, hlv⟩ := huxley_large_values_V0_subset
  refine ⟨512 * C0, by positivity, ?_⟩
  intro q _ χ M hM T V σ hT hV hσ hσ1 a ι R t β ht hsep hβ hlarge G
  let U := Finset.Ioc M (2 * M)
  have hU_sub : U ⊆ Finset.Icc 1 (2 * M) := by
    intro n hn
    have h1 := (Finset.mem_Ioc.mp hn).1
    have h2 := (Finset.mem_Ioc.mp hn).2
    exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
  have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  let ak : ℕ → ℕ → ℂ := fun k n =>
    OAI.Ostmann.V6 a σ n * (((Real.log ((n : ℝ) / (M : ℝ))) ^ k : ℝ) : ℂ)
  let Dk : ℕ → ℝ → ℂ := fun k u => OAI.Ostmann.V3 U (ak k) χ u
  -- Bound on log(n / M) for n ∈ U
  have hlog_bd (n : ℕ) (hn : n ∈ U) : 0 ≤ Real.log ((n : ℝ) / (M : ℝ)) ∧
      Real.log ((n : ℝ) / (M : ℝ)) ≤ 3 / 4 := by
    have hn1 : (M : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
    have hn2 : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).2
    constructor
    · exact Real.log_nonneg ((one_le_div hMp).mpr hn1.le)
    · calc
        Real.log ((n : ℝ) / (M : ℝ)) ≤ Real.log 2 :=
          Real.log_le_log (div_pos (by linarith) hMp) ((div_le_iff₀ hMp).mpr hn2)
        _ ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
  -- For every i ∈ R, expand V3 U (V6 a (β i)) χ (t i) in powers of (-(β i - σ))
  have hexists_k (i : ι) (hi : i ∈ R) : ∃ k : ℕ, (V / 2) * (2 : ℝ) ^ k ≤ ‖Dk k (t i)‖ := by
    let δ : ℝ := β i - σ
    have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith [(hβ i hi).1]
    have hδ4 : δ ≤ 1 / 4 := by dsimp [δ]; linarith [(hβ i hi).2]
    have hterm_eq (n : ℕ) (hn : n ∈ U) :
        OAI.Ostmann.V6 a (β i) n * χ (n : ZMod q) * OAI.Ostmann.Vv (-(Real.log n * t i)) =
          ((M : ℝ) ^ (-δ) : ℝ) •
            ∑' k : ℕ, (((-δ) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) *
              (ak k n * χ (n : ZMod q) * OAI.Ostmann.Vv (-(Real.log n * t i))) := by
      have hnpos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
      have hfactor : OAI.Ostmann.V6 a (β i) n =
          OAI.Ostmann.V6 a σ n * (((M : ℝ) ^ (-δ) * Real.exp ((-δ) * Real.log ((n : ℝ) / (M : ℝ))) : ℝ) : ℂ) := by
        unfold OAI.Ostmann.V6
        have hβ_eq : (β i : ℂ) = (σ : ℂ) + (δ : ℂ) := by dsimp [δ]; push_cast; ring
        rw [hβ_eq, Complex.cpow_add _ _ hnC, ← div_div, div_eq_mul_inv]
        congr 1
        have hpow_real : ((n : ℂ) ^ (δ : ℂ))⁻¹ = (((n : ℝ) ^ (-δ) : ℝ) : ℂ) := by
          rw [← Complex.cpow_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
            Complex.ofReal_cpow hnR.le]
        rw [hpow_real]
        congr 1
        rw [mul_comm (-δ), ← Real.rpow_def_of_pos (div_pos hnR hMp), Real.div_rpow hnR.le hMp.le]
        field_simp [(Real.rpow_pos_of_pos hMp (-δ)).ne']
      rw [hfactor]
      have hexp : ((Real.exp ((-δ) * Real.log ((n : ℝ) / (M : ℝ))) : ℝ) : ℂ) =
          ∑' k : ℕ, ((((-δ) * Real.log ((n : ℝ) / (M : ℝ))) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, Complex.ofReal_tsum]
      rw [Complex.ofReal_mul, hexp, Complex.real_smul]
      rw [show OAI.Ostmann.V6 a σ n * ((((M : ℝ) ^ (-δ) : ℝ) : ℂ) *
            (∑' k : ℕ, ((((-δ) * Real.log ((n : ℝ) / (M : ℝ))) ^ k / (k.factorial : ℝ) : ℝ) : ℂ))) *
            χ (n : ZMod q) * OAI.Ostmann.Vv (-(Real.log n * t i)) =
          (((M : ℝ) ^ (-δ) : ℝ) : ℂ) *
            ((∑' k : ℕ, ((((-δ) * Real.log ((n : ℝ) / (M : ℝ))) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) *
              (OAI.Ostmann.V6 a σ n * χ (n : ZMod q) * OAI.Ostmann.Vv (-(Real.log n * t i)))) by ring]
      congr 1
      rw [← tsum_mul_right]
      congr 1; ext k
      dsimp only [ak]
      rw [mul_pow, mul_div_right_comm]
      push_cast; ring
    have hsum_k (n : ℕ) (hn : n ∈ U) :
        Summable (fun k : ℕ => (((-δ) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) *
          (ak k n * χ (n : ZMod q) * OAI.Ostmann.Vv (-(Real.log n * t i)))) := by
      have hbd : ∀ k : ℕ, ‖((((-δ) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) *
          (ak k n * χ (n : ZMod q) * OAI.Ostmann.Vv (-(Real.log n * t i))))‖ ≤
          ‖OAI.Ostmann.V6 a σ n‖ * (1 / 4 : ℝ) ^ k := by
        intro k
        rw [norm_mul, norm_mul, norm_mul, OAI.Ostmann.V1r1, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg hδ0,
          abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ))]
        have hfac : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
        have hdiv : δ ^ k / (k.factorial : ℝ) ≤ (1 / 4 : ℝ) ^ k :=
          (div_le_self (pow_nonneg hδ0 k) hfac).trans (pow_le_pow_left₀ hδ0 hδ4 k)
        have hlog1 : ‖ak k n‖ ≤ ‖OAI.Ostmann.V6 a σ n‖ := by
          dsimp [ak]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (pow_nonneg (hlog_bd n hn).1 k)]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (pow_le_one₀ (hlog_bd n hn).1 (by linarith [(hlog_bd n hn).2]))
        have hχ1 := χ.norm_le_one (n : ZMod q)
        calc
          δ ^ k / (k.factorial : ℝ) * (‖ak k n‖ * ‖χ (n : ZMod q)‖)
              ≤ (1 / 4 : ℝ) ^ k * (‖OAI.Ostmann.V6 a σ n‖ * 1) :=
            mul_le_mul hdiv (mul_le_mul hlog1 hχ1 (norm_nonneg _) (norm_nonneg _))
              (by positivity) (by positivity)
          _ = ‖OAI.Ostmann.V6 a σ n‖ * (1 / 4 : ℝ) ^ k := by ring
      exact Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) hbd
    have hV_eq : OAI.Ostmann.V3 U (OAI.Ostmann.V6 a (β i)) χ (t i) =
        ((M : ℝ) ^ (-δ) : ℝ) • ∑' k : ℕ, (((-δ) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * Dk k (t i) := by
      unfold OAI.Ostmann.V3
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.smul_sum]
      congr 1
      rw [← Summable.tsum_finsetSum (fun n hn => hsum_k n hn)]
      congr 1; ext k
      dsimp [Dk, OAI.Ostmann.V3]
      rw [Finset.mul_sum]
    have hDk_bound (k : ℕ) : ‖(((-δ) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * Dk k (t i)‖ ≤
        (1 / 4 : ℝ) ^ k * ‖Dk k (t i)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
        abs_of_nonneg hδ0, abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ))]
      have hfac : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      exact mul_le_mul_of_nonneg_right
        ((div_le_self (pow_nonneg hδ0 k) hfac).trans (pow_le_pow_left₀ hδ0 hδ4 k)) (norm_nonneg _)
    have hDk_triv (k : ℕ) : ‖Dk k (t i)‖ ≤ ∑ n ∈ U, ‖OAI.Ostmann.V6 a σ n‖ := by
      apply (OAI.Ostmann.V89 U (ak k) χ (t i)).trans
      apply Finset.sum_le_sum
      intro n hn
      dsimp [ak]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (hlog_bd n hn).1 k)]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (hlog_bd n hn).1 (by linarith [(hlog_bd n hn).2]))
    have hsummable_norm : Summable (fun k : ℕ => ‖(((-δ) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * Dk k (t i)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => (hDk_bound k).trans (mul_le_mul_of_nonneg_left (hDk_triv k) (by positivity)))
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
    have hsummable_rhs : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ k * ‖Dk k (t i)‖) :=
      Summable.of_nonneg_of_le (fun _ => by positivity)
        (fun k => mul_le_mul_of_nonneg_left (hDk_triv k) (by positivity))
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
    have hV_le_tsum : V ≤ ∑' k : ℕ, (1 / 4 : ℝ) ^ k * ‖Dk k (t i)‖ := by
      have hMle1 : (M : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith)
      have h1 := hlarge i hi
      rw [hV_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hMp _)] at h1
      have h2 : ‖∑' k : ℕ, (((-δ) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * Dk k (t i)‖ ≤
          ∑' k : ℕ, (1 / 4 : ℝ) ^ k * ‖Dk k (t i)‖ :=
        (norm_tsum_le_tsum_norm hsummable_norm).trans
          (Summable.tsum_le_tsum hDk_bound hsummable_norm hsummable_rhs)
      nlinarith [norm_nonneg (∑' k : ℕ, (((-δ) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * Dk k (t i))]
    by_contra hall
    push Not at hall
    have hgeom_sum : Summable (fun k : ℕ => (V / 2) * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (V / 2)
    have hlt_tsum : (∑' k : ℕ, (1 / 4 : ℝ) ^ k * ‖Dk k (t i)‖) <
        ∑' k : ℕ, (V / 2) * (1 / 2 : ℝ) ^ k := by
      apply Summable.tsum_lt_tsum (i := 0)
      · intro k
        have hk := (hall k).le
        calc (1 / 4 : ℝ) ^ k * ‖Dk k (t i)‖
            ≤ (1 / 4 : ℝ) ^ k * ((V / 2) * (2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left hk (by positivity)
          _ = (V / 2) * ((1 / 4 : ℝ) * 2) ^ k := by rw [mul_pow]; ring
          _ = (V / 2) * (1 / 2 : ℝ) ^ k := by norm_num
      · have h0 := hall 0
        norm_num at h0 ⊢
        exact h0
      · exact hsummable_rhs
      · exact hgeom_sum
    have heval : (∑' k : ℕ, (V / 2) * (1 / 2 : ℝ) ^ k) = V := by
      rw [tsum_mul_left, tsum_geometric_two]; ring
    linarith
  choose kf hkf using hexists_k
  let kf' : ι → ℕ := fun i => if hi : i ∈ R then kf i hi else 0
  let K : ℕ := R.sup kf' + 1
  have hcov : R ⊆ (Finset.range K).biUnion (fun k => R.filter (fun i => (V / 2) * (2 : ℝ) ^ k ≤ ‖Dk k (t i)‖)) := by
    intro i hi
    have hlt : kf' i < K := Nat.lt_succ_of_le (Finset.le_sup (f := kf') hi)
    have hkfeq : kf' i = kf i hi := dif_pos hi
    exact Finset.mem_biUnion.mpr ⟨kf' i, Finset.mem_range.mpr hlt,
      Finset.mem_filter.mpr ⟨hi, by rw [hkfeq]; exact hkf i hi⟩⟩
  have hcard_sum : (R.card : ℝ) ≤ ∑ k ∈ Finset.range K,
      ((R.filter (fun i => (V / 2) * (2 : ℝ) ^ k ≤ ‖Dk k (t i)‖)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hGk_le (k : ℕ) : (∑ n ∈ U, ‖ak k n‖ ^ 2) ≤ (9 / 16 : ℝ) ^ k * G := by
    dsimp [G]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    dsimp [ak]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (hlog_bd n hn).1 k), mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
    have hsq : Real.log ((n : ℝ) / (M : ℝ)) ^ 2 ≤ 9 / 16 := by
      have h1 := hlog_bd n hn
      nlinarith
    have hpow := pow_le_pow_left₀ (sq_nonneg _) hsq k
    calc ‖OAI.Ostmann.V6 a σ n‖ ^ 2 * (Real.log ((n : ℝ) / (M : ℝ)) ^ 2) ^ k
        ≤ ‖OAI.Ostmann.V6 a σ n‖ ^ 2 * (9 / 16 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
      _ = (9 / 16 : ℝ) ^ k * ‖OAI.Ostmann.V6 a σ n‖ ^ 2 := by ring
  have hGnn : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hLnn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hpiece (k : ℕ) :
      ((R.filter (fun i => (V / 2) * (2 : ℝ) ^ k ≤ ‖Dk k (t i)‖)).card : ℝ) ≤
        C0 * ((9 / 64 : ℝ) ^ k * (8 * G * (M : ℝ) / V ^ 2) +
          (729 / 262144 : ℝ) ^ k * (128 * T * G ^ 3 * (M : ℝ) * (Real.log T) ^ 6 / V ^ 6)) := by
    let Vk : ℝ := (V / 2) * (2 : ℝ) ^ k
    have hVk : 0 < Vk := by dsimp [Vk]; positivity
    have h := hlv q χ (2 * M) (by omega) U hU_sub T Vk hT hVk
      (R.filter (fun i => Vk ≤ ‖Dk k (t i)‖)) t (ak k)
      (fun i hi => ht i (Finset.mem_filter.mp hi).1)
      (fun i hi j hj hij => hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij)
      (fun i hi => (Finset.mem_filter.mp hi).2)
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ hC0.le
    have hGk := hGk_le k
    have hGknn : 0 ≤ ∑ n ∈ U, ‖ak k n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    apply add_le_add
    · calc
        (∑ n ∈ U, ‖ak k n‖ ^ 2) * ((2 * M : ℕ) : ℝ) / Vk ^ 2
            ≤ ((9 / 16 : ℝ) ^ k * G) * (2 * (M : ℝ)) / ((V / 2) * (2 : ℝ) ^ k) ^ 2 := by
              push_cast
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hGk (by positivity)) (sq_nonneg _)
        _ = (9 / 64 : ℝ) ^ k * (8 * G * (M : ℝ) / V ^ 2) := by
              rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
              have hpow : (9 / 16 : ℝ) ^ k / (4 : ℝ) ^ k = (9 / 64 : ℝ) ^ k := by rw [← div_pow]; norm_num
              calc ((9 / 16 : ℝ) ^ k * G) * (2 * (M : ℝ)) / ((V / 2) ^ 2 * (4 : ℝ) ^ k)
                  = ((9 / 16 : ℝ) ^ k / (4 : ℝ) ^ k) * (2 * G * (M : ℝ) / (V / 2) ^ 2) := by ring
                _ = (9 / 64 : ℝ) ^ k * (8 * G * (M : ℝ) / V ^ 2) := by rw [hpow]; field_simp [hV.ne']; ring
    · have hGk3 := pow_le_pow_left₀ hGknn hGk 3
      calc
        T * (∑ n ∈ U, ‖ak k n‖ ^ 2) ^ 3 * ((2 * M : ℕ) : ℝ) * (Real.log T) ^ 6 / Vk ^ 6
            ≤ T * ((9 / 16 : ℝ) ^ k * G) ^ 3 * (2 * (M : ℝ)) * (Real.log T) ^ 6 / ((V / 2) * (2 : ℝ) ^ k) ^ 6 := by
              push_cast
              apply div_le_div_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hGk3 (by linarith)) (by positivity)) (by positivity)
        _ = (729 / 262144 : ℝ) ^ k * (128 * T * G ^ 3 * (M : ℝ) * (Real.log T) ^ 6 / V ^ 6) := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 3, mul_comm k 6, pow_mul, pow_mul]
              have hpow : ((9 / 16 : ℝ) ^ 3) ^ k / ((2 : ℝ) ^ 6) ^ k = (729 / 262144 : ℝ) ^ k := by
                rw [← div_pow]; norm_num
              calc T * (((9 / 16 : ℝ) ^ 3) ^ k * G ^ 3) * (2 * (M : ℝ)) * (Real.log T) ^ 6 /
                    ((V / 2) ^ 6 * ((2 : ℝ) ^ 6) ^ k)
                  = (((9 / 16 : ℝ) ^ 3) ^ k / ((2 : ℝ) ^ 6) ^ k) *
                      (2 * T * G ^ 3 * (M : ℝ) * (Real.log T) ^ 6 / (V / 2) ^ 6) := by ring
                _ = (729 / 262144 : ℝ) ^ k * (128 * T * G ^ 3 * (M : ℝ) * (Real.log T) ^ 6 / V ^ 6) := by
                      rw [hpow]; field_simp [hV.ne']; ring
  have hgeom1 : (∑ k ∈ Finset.range K, (9 / 64 : ℝ) ^ k) ≤ 2 := by
    calc (∑ k ∈ Finset.range K, (9 / 64 : ℝ) ^ k)
        ≤ ∑' k : ℕ, (9 / 64 : ℝ) ^ k :=
          Summable.sum_le_tsum (Finset.range K) (fun _ _ => by positivity)
            (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      _ = (1 - 9 / 64 : ℝ)⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
      _ ≤ 2 := by norm_num
  have hgeom2 : (∑ k ∈ Finset.range K, (729 / 262144 : ℝ) ^ k) ≤ 2 := by
    calc (∑ k ∈ Finset.range K, (729 / 262144 : ℝ) ^ k)
        ≤ ∑' k : ℕ, (729 / 262144 : ℝ) ^ k :=
          Summable.sum_le_tsum (Finset.range K) (fun _ _ => by positivity)
            (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      _ = (1 - 729 / 262144 : ℝ)⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
      _ ≤ 2 := by norm_num
  calc
    (R.card : ℝ)
        ≤ ∑ k ∈ Finset.range K,
            C0 * ((9 / 64 : ℝ) ^ k * (8 * G * (M : ℝ) / V ^ 2) +
              (729 / 262144 : ℝ) ^ k * (128 * T * G ^ 3 * (M : ℝ) * (Real.log T) ^ 6 / V ^ 6)) :=
          hcard_sum.trans (Finset.sum_le_sum fun k _ => hpiece k)
    _ = C0 * ((∑ k ∈ Finset.range K, (9 / 64 : ℝ) ^ k) * (8 * G * (M : ℝ) / V ^ 2) +
          (∑ k ∈ Finset.range K, (729 / 262144 : ℝ) ^ k) *
            (128 * T * G ^ 3 * (M : ℝ) * (Real.log T) ^ 6 / V ^ 6)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ C0 * (2 * (8 * G * (M : ℝ) / V ^ 2) +
          2 * (128 * T * G ^ 3 * (M : ℝ) * (Real.log T) ^ 6 / V ^ 6)) := by
          apply mul_le_mul_of_nonneg_left _ hC0.le
          exact add_le_add (mul_le_mul_of_nonneg_right hgeom1 (by positivity))
            (mul_le_mul_of_nonneg_right hgeom2 (by positivity))
    _ ≤ C0 * (512 * (G * (M : ℝ) / V ^ 2 + T * G ^ 3 * (M : ℝ) * (Real.log T) ^ 6 / V ^ 6)) := by
          apply mul_le_mul_of_nonneg_left _ hC0.le
          have h1 : 0 ≤ G * (M : ℝ) / V ^ 2 := by positivity
          have h2 : 0 ≤ T * G ^ 3 * (M : ℝ) * (Real.log T) ^ 6 / V ^ 6 := by positivity
          have heq1 : 2 * (8 * G * (M : ℝ) / V ^ 2) = 16 * (G * (M : ℝ) / V ^ 2) := by ring
          have heq2 : 2 * (128 * T * G ^ 3 * (M : ℝ) * (Real.log T) ^ 6 / V ^ 6) =
              256 * (T * G ^ 3 * (M : ℝ) * (Real.log T) ^ 6 / V ^ 6) := by ring
          linarith
    _ = 512 * C0 * (G * (M : ℝ) / V ^ 2 + T * G ^ 3 * (M : ℝ) * (Real.log T) ^ 6 / V ^ 6) := by ring

/-- Type I bound on `3/4 ≤ σ ≤ 1` with `X = ⌊T^(17/10 - 6σ/5)⌋₊` and `Y = T^(6/5)`. -/
private lemma huxley_typeI_34 :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (T σ : ℝ), 4096 ≤ T → 3 / 4 ≤ σ → σ ≤ 1 →
      let X : ℕ := ⌊T ^ (17 / 10 - 6 * σ / 5 : ℝ)⌋₊
      let Y : ℝ := T ^ (6 / 5 : ℝ)
      ∀ {ι : Type*} (R : Finset ι) (t β : ι → ℝ),
      (∀ i ∈ R, |t i| ≤ T) →
      (∀ i ∈ R, ∀ j ∈ R, i ≠ j → 1 ≤ |t i - t j|) →
      (∀ i ∈ R, σ ≤ β i ∧ β i ≤ 1) →
      (∀ i ∈ R, (1 / 8 : ℝ) ≤ ‖OAI.Ostmann.V3 (Finset.Icc 1 ⌊Y⌋₊)
        (OAI.Ostmann.V6 (OAI.Ostmann.V10 X Y) (β i)) χ (t i)‖) →
      (R.card : ℝ) ≤ C * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 22 := by
  classical
  obtain ⟨Cdec, hCdec, hdec⟩ := huxley_dyadic_beta_decouple
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C1 : ℝ := 4 * Cdec * (2 * 64 * 1024 + 4 * 8 * 262144 * 262144 * 4096) / (Real.log 2) ^ 17
  refine ⟨C1, by dsimp [C1]; positivity, ?_⟩
  intro q _ χ T σ hT hσ hσ1 X Y ι R t β ht hsep hβ hlarge
  have hTp : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hL2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have hLpos : 0 < Real.log T := hlog2.trans_le hL2
  have hL1 : 1 ≤ Real.log T := by
    have h4096 : Real.log (4096 : ℝ) = 12 * Real.log 2 := by
      have h := Real.log_pow (2 : ℝ) 12
      norm_num at h; exact h
    have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 4096) hT
    rw [h4096] at hle
    linarith [Real.log_two_gt_d9]
  have hXreal_ge : 64 ≤ T ^ (17 / 10 - 6 * σ / 5 : ℝ) := by
    have h1 : (4096 : ℝ) ^ (1 / 2 : ℝ) = 64 := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num) |>.mpr (by norm_num)
    calc (64 : ℝ) = (4096 : ℝ) ^ (1 / 2 : ℝ) := h1.symm
      _ ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hT (by norm_num)
      _ ≤ T ^ (17 / 10 - 6 * σ / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hX_ge : 1 ≤ X := by
    dsimp [X]
    exact (Nat.le_floor_iff (by positivity)).mpr (by linarith)
  have hX_le : (X : ℝ) ≤ T ^ (17 / 10 - 6 * σ / 5 : ℝ) := Nat.floor_le (by positivity)
  have hX_half : (1 / 2 : ℝ) * T ^ (17 / 10 - 6 * σ / 5 : ℝ) ≤ (X : ℝ) := by
    have hlt := Nat.lt_floor_add_one (T ^ (17 / 10 - 6 * σ / 5 : ℝ))
    change T ^ (17 / 10 - 6 * σ / 5 : ℝ) < (X : ℝ) + 1 at hlt
    linarith
  have hY_ge2 : 2 ≤ Y := by
    dsimp [Y]
    calc (2 : ℝ) ≤ T ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
      _ ≤ T ^ (6 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have hYp : 0 < Y := by linarith
  obtain ⟨J, hJ1, hJcov, hJbd⟩ := OAI.Ostmann.Vnb X hX_ge Y hY_ge2
  have hJ_le : (J : ℝ) ≤ 4 * Real.log T := by
    have hlogY : Real.log Y = (6 / 5 : ℝ) * Real.log T := by dsimp [Y]; rw [Real.log_rpow hTp]
    rw [hlogY] at hJbd
    have h1 : (2 / Real.log 2) * ((6 / 5 : ℝ) * Real.log T) = (12 / (5 * Real.log 2)) * Real.log T := by ring
    have h2 : 12 / (5 * Real.log 2) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [Real.log_two_gt_d9]
    nlinarith
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  -- Dyadic decomposition of V3 (Icc 1 ⌊Y⌋₊)
  have hsplit (i : ι) :
      OAI.Ostmann.V3 (Finset.Icc 1 ⌊Y⌋₊) (OAI.Ostmann.V6 (OAI.Ostmann.V10 X Y) (β i)) χ (t i) =
        ∑ j ∈ Finset.range J,
          OAI.Ostmann.V3 (Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)))
            (OAI.Ostmann.V6 (OAI.Ostmann.V10 X Y) (β i)) χ (t i) := by
    have hpad : OAI.Ostmann.V3 (Finset.Icc 1 ⌊Y⌋₊) (OAI.Ostmann.V6 (OAI.Ostmann.V10 X Y) (β i)) χ (t i) =
        OAI.Ostmann.V3 (Finset.Icc 1 (2 ^ J * X)) (OAI.Ostmann.V6 (OAI.Ostmann.V10 X Y) (β i)) χ (t i) := by
      unfold OAI.Ostmann.V3
      apply Finset.sum_subset
      · intro n hn; exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans hJcov⟩
      · intro n hn hn'
        have hn1 := (Finset.mem_Icc.mp hn).1
        have hfl : ⌊Y⌋₊ < n := by
          have : ¬ n ≤ ⌊Y⌋₊ := fun h => hn' (Finset.mem_Icc.mpr ⟨hn1, h⟩)
          omega
        have hyn : Y < (n : ℝ) := (Nat.floor_lt hYp.le).mp hfl
        rw [OAI.Ostmann.V6, OAI.Ostmann.V9g X n Y hYp hyn.le]; simp
    rw [hpad]
    unfold OAI.Ostmann.V3
    rw [OAI.Ostmann.Vfw X J hX_ge]
    have hhead : (∑ n ∈ Finset.Icc 1 X,
        OAI.Ostmann.V6 (OAI.Ostmann.V10 X Y) (β i) n * χ (n : ZMod q) *
          OAI.Ostmann.Vv (-(Real.log n * t i))) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      rw [OAI.Ostmann.V6, OAI.Ostmann.Vhs X n Y (Finset.mem_Icc.mp hn).2]; simp
    rw [hhead, zero_add]
    apply Finset.sum_congr rfl
    intro j _
    congr 2; rw [pow_succ]; ring
  let V0_th : ℝ := 1 / (8 * (J : ℝ))
  have hV0_pos : 0 < V0_th := by dsimp [V0_th]; positivity
  let piece (j : ℕ) : Finset ι :=
    R.filter (fun i => V0_th ≤ ‖OAI.Ostmann.V3 (Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)))
      (OAI.Ostmann.V6 (OAI.Ostmann.V10 X Y) (β i)) χ (t i)‖)
  have hcov : R ⊆ (Finset.range J).biUnion piece := by
    intro i hi
    have h1 := hlarge i hi
    rw [hsplit i] at h1
    have h2 := h1.trans (norm_sum_le _ _)
    by_contra hnot
    have hlt : ∀ j ∈ Finset.range J,
        ‖OAI.Ostmann.V3 (Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)))
          (OAI.Ostmann.V6 (OAI.Ostmann.V10 X Y) (β i)) χ (t i)‖ < V0_th := by
      intro j hj
      by_contra hge
      exact hnot (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hi, le_of_not_gt hge⟩⟩)
    have hsum_lt : (∑ j ∈ Finset.range J,
        ‖OAI.Ostmann.V3 (Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)))
          (OAI.Ostmann.V6 (OAI.Ostmann.V10 X Y) (β i)) χ (t i)‖) < ∑ _j ∈ Finset.range J, V0_th :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hlt
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lt
    have heq : (J : ℝ) * V0_th = 1 / 8 := by dsimp [V0_th]; field_simp [hJpos.ne']
    linarith
  have hcard_le : (R.card : ℝ) ≤ ∑ j ∈ Finset.range J, ((piece j).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hblock (j : ℕ) : ((piece j).card : ℝ) ≤
      (Cdec * (2 * 64 * 1024 + 4 * 8 * 262144 * 262144 * 4096) / (Real.log 2) ^ 17) *
        T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 21 := by
    let M : ℕ := 2 ^ j * X
    have hXM : X ≤ M := Nat.le_mul_of_pos_left X (by positivity)
    have hM1 : 1 ≤ M := hX_ge.trans hXM
    have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    by_cases hMY : (M : ℝ) ≤ Y
    · have hUsub : Finset.Ioc M (2 * M) ⊆ Finset.Icc M (2 * M) := fun n hn =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp hn).1.le, (Finset.mem_Ioc.mp hn).2⟩
      have hG_voy := OAI.Ostmann.Voy (Finset.Ioc M (2 * M)) M (2 * M) hM1 hUsub
        (OAI.Ostmann.V10 X Y) (fun n _ => OAI.Ostmann.Vil X Y hYp n) σ (by linarith)
      have hlog2M : 1 + Real.log ((2 * M : ℕ) : ℝ) ≤ 4 * Real.log T := by
        have h2M_le : ((2 * M : ℕ) : ℝ) ≤ T ^ (2 : ℕ) := by
          push_cast
          calc 2 * (M : ℝ) ≤ 2 * Y := by linarith
            _ = 2 * T ^ (6 / 5 : ℝ) := rfl
            _ ≤ T ^ (4 / 5 : ℝ) * T ^ (6 / 5 : ℝ) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                calc (2 : ℝ) ≤ (4096 : ℝ) ^ (1 / 2 : ℝ) := by
                      rw [← Real.sqrt_eq_rpow]
                      have : Real.sqrt 4096 = 64 := Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num) |>.mpr (by norm_num)
                      linarith
                  _ ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hT (by norm_num)
                  _ ≤ T ^ (4 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
            _ = T ^ (2 : ℕ) := by
                rw [← Real.rpow_add hTp, ← Real.rpow_natCast]; norm_num
        have h1 := Real.log_le_log (by positivity) h2M_le
        rw [Real.log_pow, Nat.cast_ofNat] at h1
        linarith
      have hG_le : (∑ n ∈ Finset.Ioc M (2 * M), ‖OAI.Ostmann.V6 (OAI.Ostmann.V10 X Y) σ n‖ ^ 2) ≤
          2 * (M : ℝ) ^ (1 - 2 * σ) * (4 * Real.log T) ^ 3 := by
        apply hG_voy.trans
        have hpow_log : (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ 3 ≤ (4 * Real.log T) ^ 3 :=
          pow_le_pow_left₀ (by have := Real.log_nonneg (show (1 : ℝ) ≤ ((2 * M : ℕ) : ℝ) by exact_mod_cast (show 1 ≤ 2 * M by omega)); linarith) hlog2M 3
        calc
          ((2 * M : ℕ) : ℝ) * (1 + Real.log ((2 * M : ℕ) : ℝ)) ^ 3 / (M : ℝ) ^ (2 * σ)
              ≤ (2 * (M : ℝ)) * (4 * Real.log T) ^ 3 / (M : ℝ) ^ (2 * σ) := by
                push_cast at hpow_log ⊢
                exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_log (by positivity)) (by positivity)
          _ = 2 * ((M : ℝ) ^ (1 : ℝ) / (M : ℝ) ^ (2 * σ)) * (4 * Real.log T) ^ 3 := by
                rw [Real.rpow_one]; ring
          _ = 2 * (M : ℝ) ^ (1 - 2 * σ) * (4 * Real.log T) ^ 3 := by
                rw [← Real.rpow_sub hMp]
      have hlv := hdec q χ M hM1 T V0_th σ (by linarith) hV0_pos hσ hσ1 (OAI.Ostmann.V10 X Y)
        (piece j) t β
        (fun i hi => ht i (Finset.mem_filter.mp hi).1)
        (fun i hi j' hj' hij => hsep i (Finset.mem_filter.mp hi).1 j' (Finset.mem_filter.mp hj').1 hij)
        (fun i hi => hβ i (Finset.mem_filter.mp hi).1)
        (fun i hi => (Finset.mem_filter.mp hi).2)
      let G := ∑ n ∈ Finset.Ioc M (2 * M), ‖OAI.Ostmann.V6 (OAI.Ostmann.V10 X Y) σ n‖ ^ 2
      have hGnn : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1_V2 : 1 / V0_th ^ 2 ≤ 1024 * (Real.log T) ^ 2 := by
        have heq : 1 / V0_th ^ 2 = 64 * (J : ℝ) ^ 2 := by dsimp [V0_th]; field_simp [hJpos.ne']; ring
        rw [heq]
        have hsq := pow_le_pow_left₀ hJpos.le hJ_le 2
        nlinarith
      have h1_V6 : 1 / V0_th ^ 6 ≤ 262144 * 4096 * (Real.log T) ^ 6 := by
        have heq : 1 / V0_th ^ 6 = 262144 * (J : ℝ) ^ 6 := by dsimp [V0_th]; field_simp [hJpos.ne']; ring
        rw [heq]
        have h6 := pow_le_pow_left₀ hJpos.le hJ_le 6
        have h46 : (4 * Real.log T) ^ 6 = 4096 * (Real.log T) ^ 6 := by ring
        nlinarith
      have hM_term1 : G * (M : ℝ) / V0_th ^ 2 ≤
          2 * 64 * 1024 * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 5 := by
        have hMpow : (M : ℝ) ^ (1 - 2 * σ) * (M : ℝ) = (M : ℝ) ^ (2 - 2 * σ) := by
          conv_lhs => rhs; rw [← Real.rpow_one (M : ℝ)]
          rw [← Real.rpow_add hMp]; congr 1; ring
        have hMYpow : (M : ℝ) ^ (2 - 2 * σ) ≤ T ^ ((12 / 5 : ℝ) * (1 - σ)) := by
          calc (M : ℝ) ^ (2 - 2 * σ) ≤ Y ^ (2 - 2 * σ) :=
                Real.rpow_le_rpow hMp.le hMY (by linarith)
            _ = T ^ ((6 / 5 : ℝ) * (2 - 2 * σ)) := by dsimp [Y]; rw [← Real.rpow_mul hTp.le]
            _ = T ^ ((12 / 5 : ℝ) * (1 - σ)) := by congr 1; ring
        calc
          G * (M : ℝ) / V0_th ^ 2 = (G * (M : ℝ)) * (1 / V0_th ^ 2) := by ring
          _ ≤ ((2 * (M : ℝ) ^ (1 - 2 * σ) * (4 * Real.log T) ^ 3) * (M : ℝ)) * (1024 * (Real.log T) ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hG_le hMp.le) h1_V2 (by positivity) (by positivity)
          _ = 2 * 64 * 1024 * ((M : ℝ) ^ (1 - 2 * σ) * (M : ℝ)) * (Real.log T) ^ 5 := by ring
          _ = 2 * 64 * 1024 * (M : ℝ) ^ (2 - 2 * σ) * (Real.log T) ^ 5 := by rw [hMpow]
          _ ≤ 2 * 64 * 1024 * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 5 := by gcongr
      have hM_term2 : T * G ^ 3 * (M : ℝ) * (Real.log T) ^ 6 / V0_th ^ 6 ≤
          4 * 8 * 262144 * 262144 * 4096 * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 21 := by
        have hG3 := pow_le_pow_left₀ hGnn hG_le 3
        have hMpow3 : ((M : ℝ) ^ (1 - 2 * σ)) ^ (3 : ℕ) * (M : ℝ) = (M : ℝ) ^ (4 - 6 * σ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hMp.le]
          conv_lhs => rhs; rw [← Real.rpow_one (M : ℝ)]
          rw [← Real.rpow_add hMp]; congr 1; push_cast; ring
        have hMXpow : T * (M : ℝ) ^ (4 - 6 * σ) ≤ 4 * T ^ ((12 / 5 : ℝ) * (1 - σ)) := by
          have hXp : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
          have h1 : (M : ℝ) ^ (4 - 6 * σ) ≤ (X : ℝ) ^ (4 - 6 * σ) :=
            Real.rpow_le_rpow_of_nonpos hXp (by exact_mod_cast hXM) (by linarith)
          have h2 : (X : ℝ) ^ (4 - 6 * σ) ≤ ((1 / 2 : ℝ) * T ^ (17 / 10 - 6 * σ / 5 : ℝ)) ^ (4 - 6 * σ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hX_half (by linarith)
          have h3 : ((1 / 2 : ℝ) * T ^ (17 / 10 - 6 * σ / 5 : ℝ)) ^ (4 - 6 * σ) =
              (1 / 2 : ℝ) ^ (4 - 6 * σ) * T ^ ((17 / 10 - 6 * σ / 5) * (4 - 6 * σ)) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hTp.le]
          have h4 : (1 / 2 : ℝ) ^ (4 - 6 * σ) ≤ 4 := by
            rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
            calc (2 : ℝ) ^ (-(4 - 6 * σ)) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 4 := by norm_num
          have hexp : 1 + (17 / 10 - 6 * σ / 5) * (4 - 6 * σ) ≤ (12 / 5 : ℝ) * (1 - σ) := by
            nlinarith
          calc
            T * (M : ℝ) ^ (4 - 6 * σ)
                ≤ T * ((1 / 2 : ℝ) ^ (4 - 6 * σ) * T ^ ((17 / 10 - 6 * σ / 5) * (4 - 6 * σ))) :=
                  mul_le_mul_of_nonneg_left (h1.trans (h2.trans_eq h3)) hTp.le
            _ ≤ T * (4 * T ^ ((17 / 10 - 6 * σ / 5) * (4 - 6 * σ))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (by positivity)) hTp.le
            _ = 4 * (T ^ (1 : ℝ) * T ^ ((17 / 10 - 6 * σ / 5) * (4 - 6 * σ))) := by
                  rw [Real.rpow_one]; ring
            _ = 4 * T ^ (1 + (17 / 10 - 6 * σ / 5) * (4 - 6 * σ)) := by rw [← Real.rpow_add hTp]
            _ ≤ 4 * T ^ ((12 / 5 : ℝ) * (1 - σ)) :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1 hexp) (by norm_num)
        calc
          T * G ^ 3 * (M : ℝ) * (Real.log T) ^ 6 / V0_th ^ 6
              = (T * G ^ 3 * (M : ℝ) * (Real.log T) ^ 6) * (1 / V0_th ^ 6) := by ring
          _ ≤ (T * (2 * (M : ℝ) ^ (1 - 2 * σ) * (4 * Real.log T) ^ 3) ^ 3 * (M : ℝ) * (Real.log T) ^ 6) *
                (262144 * 4096 * (Real.log T) ^ 6) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hG3 hTp.le) hMp.le) (by positivity)) h1_V6 (by positivity) (by positivity)
          _ = 8 * 262144 * 262144 * 4096 * (T * (((M : ℝ) ^ (1 - 2 * σ)) ^ (3 : ℕ) * (M : ℝ))) * (Real.log T) ^ 21 := by
              ring
          _ = 8 * 262144 * 262144 * 4096 * (T * (M : ℝ) ^ (4 - 6 * σ)) * (Real.log T) ^ 21 := by rw [hMpow3]
          _ ≤ 8 * 262144 * 262144 * 4096 * (4 * T ^ ((12 / 5 : ℝ) * (1 - σ))) * (Real.log T) ^ 21 := by gcongr
          _ = 4 * 8 * 262144 * 262144 * 4096 * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 21 := by ring
      have hlog_raise : (Real.log T) ^ 5 ≤ (Real.log T) ^ 21 := by
        exact pow_le_pow_right₀ hL1 (by norm_num)
      have hlog2_le1 : (Real.log 2) ^ 17 ≤ 1 := pow_le_one₀ hlog2.le (by linarith [Real.log_two_lt_d9])
      have hdiv_ge : (1 : ℝ) ≤ 1 / (Real.log 2) ^ 17 := (one_le_div (by positivity)).mpr hlog2_le1
      have hsum_le : G * (M : ℝ) / V0_th ^ 2 + T * G ^ 3 * (M : ℝ) * (Real.log T) ^ 6 / V0_th ^ 6 ≤
          (2 * 64 * 1024 + 4 * 8 * 262144 * 262144 * 4096) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 21 := by
        have h1' : 2 * 64 * 1024 * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 5 ≤
            2 * 64 * 1024 * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 21 := by gcongr
        linarith [hM_term1, hM_term2, h1']
      calc
        ((piece j).card : ℝ)
            ≤ Cdec * ((2 * 64 * 1024 + 4 * 8 * 262144 * 262144 * 4096) *
                T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 21) :=
              hlv.trans (mul_le_mul_of_nonneg_left hsum_le hCdec.le)
        _ ≤ (1 / (Real.log 2) ^ 17) * (Cdec * ((2 * 64 * 1024 + 4 * 8 * 262144 * 262144 * 4096) *
                T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 21)) :=
              le_mul_of_one_le_left (by positivity) hdiv_ge
        _ = (Cdec * (2 * 64 * 1024 + 4 * 8 * 262144 * 262144 * 4096) / (Real.log 2) ^ 17) *
              T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 21 := by ring
    · have hemp : piece j = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hge := (Finset.mem_filter.mp hi).2
        have h0 : OAI.Ostmann.V3 (Finset.Ioc M (2 * M)) (OAI.Ostmann.V6 (OAI.Ostmann.V10 X Y) (β i)) χ (t i) = 0 := by
          unfold OAI.Ostmann.V3
          apply Finset.sum_eq_zero
          intro n hn
          have hyn : Y ≤ (n : ℝ) := (le_of_not_ge hMY).trans (by exact_mod_cast (Finset.mem_Ioc.mp hn).1.le)
          rw [OAI.Ostmann.V6, OAI.Ostmann.V9g X n Y hYp hyn]; simp
        rw [h0, norm_zero] at hge
        linarith
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
  calc
    (R.card : ℝ)
        ≤ ∑ _j ∈ Finset.range J,
            (Cdec * (2 * 64 * 1024 + 4 * 8 * 262144 * 262144 * 4096) / (Real.log 2) ^ 17) *
              T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 21 :=
          hcard_le.trans (Finset.sum_le_sum fun j _ => hblock j)
    _ = (J : ℝ) * ((Cdec * (2 * 64 * 1024 + 4 * 8 * 262144 * 262144 * 4096) / (Real.log 2) ^ 17) *
          T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 21) := by simp
    _ ≤ (4 * Real.log T) * ((Cdec * (2 * 64 * 1024 + 4 * 8 * 262144 * 262144 * 4096) / (Real.log 2) ^ 17) *
          T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 21) :=
          mul_le_mul_of_nonneg_right hJ_le (by positivity)
    _ = C1 * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 22 := by dsimp [C1]; ring

/-- Elementary subadditivity `(a + b) ^ (3 / 4) ≤ a ^ (3 / 4) + b ^ (3 / 4)` for `a, b ≥ 0`. -/
private lemma rpow_three_fourths_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (3 / 4 : ℝ) ≤ a ^ (3 / 4 : ℝ) + b ^ (3 / 4 : ℝ) := by
  have h1 : (a + b) ^ (3 : ℕ) ≤ (a ^ (3 / 4 : ℝ) + b ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
    let x := a ^ (1 / 4 : ℝ)
    let y := b ^ (1 / 4 : ℝ)
    have hx : 0 ≤ x := by positivity
    have hy : 0 ≤ y := by positivity
    have ha_eq : a = x ^ (4 : ℕ) := by
      dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
    have hb_eq : b = y ^ (4 : ℕ) := by
      dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
    have ha3 : a ^ (3 / 4 : ℝ) = x ^ (3 : ℕ) := by
      dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
    have hb3 : b ^ (3 / 4 : ℝ) = y ^ (3 : ℕ) := by
      dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
    rw [ha3, hb3, ha_eq, hb_eq]
    -- (x^4 + y^4)^3 ≤ (x^3 + y^3)^4 iff 0 ≤ (x^3+y^3)^4 - (x^4+y^4)^3
    -- = 4 x^9 y^3 + 6 x^6 y^6 + 4 x^3 y^9 - 3 x^8 y^4 - 3 x^4 y^8
    -- = x^3 y^3 (4 x^6 - 3 x^5 y + 6 x^3 y^3 - 3 x y^5 + 4 y^6)
    -- = x^3 y^3 ((x^6 + y^6) + 3(x^6 - x^5 y - x y^5 + y^6) + 6 x^3 y^3)
    -- = x^3 y^3 ((x^6 + y^6) + 3(x - y)(x^5 - y^5) + 6 x^3 y^3) ≥ 0!
    have hdiff : (x ^ 3 + y ^ 3) ^ 4 - (x ^ 4 + y ^ 4) ^ 3 =
        x ^ 3 * y ^ 3 * (x ^ 6 + y ^ 6 + 3 * (x - y) ^ 2 * (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4) +
          6 * x ^ 3 * y ^ 3) := by ring
    have hnn : 0 ≤ x ^ 3 * y ^ 3 *
        (x ^ 6 + y ^ 6 + 3 * (x - y) ^ 2 * (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4) +
          6 * x ^ 3 * y ^ 3) := by positivity
    linarith
  have h4 : ((a + b) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) ≤ (a ^ (3 / 4 : ℝ) + b ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    simpa [show (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast] using h1
  exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) h4

/-- Abstract Type II bound on `3/4 ≤ σ ≤ 1` with `X = ⌊T^(17/10 - 6σ/5)⌋₊`, `Y = T^(6/5)`. -/
private lemma huxley_typeII_34 :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (T σ C4 : ℝ), 4096 ≤ T → 3 / 4 ≤ σ → σ ≤ 1 → 0 < C4 →
      let X : ℕ := ⌊T ^ (17 / 10 - 6 * σ / 5 : ℝ)⌋₊
      let Y : ℝ := T ^ (6 / 5 : ℝ)
      ∀ (L : ℝ → ℝ), Continuous L → (∀ v, 0 ≤ L v) →
      ∀ {ι : Type*} (R : Finset ι) (t : ι → ℝ),
      (∀ i ∈ R, |t i| ≤ T) →
      (∀ i ∈ R, ∀ j ∈ R, i ≠ j → 1 ≤ |t i - t j|) →
      (∀ i ∈ R, Integrable (fun v => OAI.Ostmann.Vc (v - t i) * L v ^ 4)) →
      (∑ i ∈ R, ∫ v, OAI.Ostmann.Vc (v - t i) * L v ^ 4) ≤ C4 * T * (Real.log T) ^ 6 →
      (∀ i ∈ R, (1 / 8 : ℝ) ≤ (16 * Y ^ (1 / 2 - σ) / (σ - 1 / 2)) *
        ∫ v, OAI.Ostmann.Vc (v - t i) * L v * ‖OAI.Ostmann.V1u X χ (OAI.Ostmann.V0 (1 / 2) v)‖) →
      (R.card : ℝ) ≤ C * (C4 + 1) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 9 := by
  classical
  obtain ⟨Clv, hClv, hlv⟩ := huxley_large_values_V0
  set I_Vc : ℝ := ∫ u : ℝ, OAI.Ostmann.Vc u
  have hIVc_nn : 0 ≤ I_Vc := integral_nonneg fun u => OAI.Ostmann.V1q u
  let W0 : ℝ := I_Vc + 1
  have hW0 : 0 < W0 := by dsimp [W0]; linarith
  let C_A : ℝ := 1024 ^ 4 * W0 ^ 3
  let C_B : ℝ := 1024 * 16 * (W0 * Clv) ^ (3 / 4 : ℝ) * 12
  refine ⟨C_A + C_B, by dsimp [C_A, C_B]; positivity, ?_⟩
  intro q _ χ T σ C4 hT hσ hσ1 hC4 X Y L hLcont hLnn ι R t ht hsep hL4_int hL4_sum hlarge
  have hTp : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hL1 : 1 ≤ Real.log T := by
    have h4096 : Real.log (4096 : ℝ) = 12 * Real.log 2 := by
      have h := Real.log_pow (2 : ℝ) 12; norm_num at h; exact h
    have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 4096) hT
    rw [h4096] at hle; linarith [Real.log_two_gt_d9]
  have hLpos : 0 < Real.log T := by linarith
  by_cases hRempty : R = ∅
  · subst hRempty; simp; positivity
  have hRpos : (0 : ℝ) < (R.card : ℝ) := by
    exact_mod_cast Finset.Nonempty.card_pos (Finset.nonempty_iff_ne_empty.mpr hRempty)
  have hXreal_ge : 64 ≤ T ^ (17 / 10 - 6 * σ / 5 : ℝ) := by
    have h1 : (4096 : ℝ) ^ (1 / 2 : ℝ) = 64 := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num) |>.mpr (by norm_num)
    calc (64 : ℝ) = (4096 : ℝ) ^ (1 / 2 : ℝ) := h1.symm
      _ ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hT (by norm_num)
      _ ≤ T ^ (17 / 10 - 6 * σ / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hX_ge : 1 ≤ X := (Nat.le_floor_iff (by positivity)).mpr (by linarith)
  have hX_le : (X : ℝ) ≤ T ^ (17 / 10 - 6 * σ / 5 : ℝ) := Nat.floor_le (by positivity)
  have hYp : 0 < Y := by dsimp [Y]; positivity
  let W : ℝ := T ^ (1 / 20 + σ / 5 : ℝ)
  have hW1 : 1 ≤ W := Real.one_le_rpow hT1 (by linarith)
  have hWp : 0 < W := by linarith
  let Mfn : ℝ → ℂ := fun v => OAI.Ostmann.V1u X χ (OAI.Ostmann.V0 (1 / 2) v)
  have hMfn_cont : Continuous Mfn := by
    unfold Mfn OAI.Ostmann.V1u
    apply continuous_finsetSum
    intro n hn
    have hnp : 0 < n := (Finset.mem_Icc.mp hn).1
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hnp.ne'
    have hV0c : Continuous (fun v : ℝ => OAI.Ostmann.V0 (1 / 2) v) := by
      unfold OAI.Ostmann.V0
      exact continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
    exact continuous_const.div (hV0c.const_cpow (Or.inl hnC))
      (fun _ => Complex.cpow_ne_zero_iff.mpr (Or.inl hnC))
  have hMfn_le (v : ℝ) : ‖Mfn v‖ ≤ (X : ℝ) := by
    unfold Mfn OAI.Ostmann.V1u
    apply (norm_sum_le _ _).trans
    calc
      (∑ n ∈ Finset.Icc 1 X, ‖χ (n : ZMod q) * (ArithmeticFunction.moebius n : ℂ) /
          (n : ℂ) ^ OAI.Ostmann.V0 (1 / 2) v‖)
          ≤ ∑ _n ∈ Finset.Icc 1 X, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro n hn
            have hnp : 0 < n := (Finset.mem_Icc.mp hn).1
            rw [norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hnp]
            have hre : (OAI.Ostmann.V0 (1 / 2) v).re = 1 / 2 := by simp [OAI.Ostmann.V0]
            rw [hre]
            have h1 : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _
            have h2 : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_intCast, ← Int.cast_abs]
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one
            have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast hnp) (by norm_num)
            exact div_le_one_of_le₀ ((mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (by norm_num; exact h3)) (by positivity)
      _ = (X : ℝ) := by simp [Nat.card_Icc]
  -- Choose K with X < 2^K * W
  let K : ℕ := ⌈Real.log ((X : ℝ) + 2) / Real.log 2⌉₊ + 1
  have hX_lt_2KW : (X : ℝ) < (2 : ℝ) ^ K * W := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : Real.log ((X : ℝ) + 2) / Real.log 2 < (K : ℝ) := by
      dsimp [K]; push_cast
      linarith [Nat.le_ceil (Real.log ((X : ℝ) + 2) / Real.log 2)]
    have h2 : Real.log ((X : ℝ) + 2) < (K : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp h1
    have h3 : (X : ℝ) + 2 < (2 : ℝ) ^ K := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow]
      exact h2
    nlinarith
  let ind : ℕ → ℝ → ℝ := fun k v =>
    if (2 : ℝ) ^ k * W < ‖Mfn v‖ ∧ ‖Mfn v‖ ≤ (2 : ℝ) ^ (k + 1) * W then 1 else 0
  have hind_nn (k : ℕ) (v : ℝ) : 0 ≤ ind k v := by dsimp [ind]; split_ifs <;> norm_num
  have hind_le1 (k : ℕ) (v : ℝ) : ind k v ≤ 1 := by dsimp [ind]; split_ifs <;> norm_num
  have hind_meas (k : ℕ) : Measurable (ind k) := by
    dsimp [ind]
    have hm : Measurable (fun v => ‖Mfn v‖) := hMfn_cont.norm.measurable
    have hs : MeasurableSet {v : ℝ | (2 : ℝ) ^ k * W < ‖Mfn v‖ ∧ ‖Mfn v‖ ≤ (2 : ℝ) ^ (k + 1) * W} :=
      (measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const)
    exact Measurable.ite hs measurable_const measurable_const
  -- Pointwise dyadic bound on ‖Mfn v‖
  have hMfn_decomp (v : ℝ) :
      ‖Mfn v‖ ≤ W + ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (k + 1) * W) * ind k v := by
    by_cases hleW : ‖Mfn v‖ ≤ W
    · exact hleW.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (hind_nn k v)))
    · have hgtW : W < ‖Mfn v‖ := lt_of_not_ge hleW
      have hratio1 : 1 ≤ ‖Mfn v‖ / W := (one_le_div hWp).mpr hgtW.le
      obtain ⟨k, hklo, hkhi⟩ := exists_nat_pow_near hratio1 (by norm_num : (1 : ℝ) < 2)
      -- Wait: if ‖Mfn v‖ / W = 2^k exactly, shift down if k > 0 (since ‖Mfn v‖ / W > 1, k ≥ 1 or strict!)
      have h_exists : ∃ k ∈ Finset.range K, (2 : ℝ) ^ k * W < ‖Mfn v‖ ∧ ‖Mfn v‖ ≤ (2 : ℝ) ^ (k + 1) * W := by
        by_cases heq : (2 : ℝ) ^ k = ‖Mfn v‖ / W
        · have hkpos : 1 ≤ k := by
            by_contra hk0
            have hk0' : k = 0 := by omega
            subst hk0'; simp at heq
            have : ‖Mfn v‖ = W := by simpa using (div_eq_iff hWp.ne').mp heq.symm
            linarith
          have hkm1_lt : k - 1 < K := by
            have h2k : (2 : ℝ) ^ k * W < (2 : ℝ) ^ K * W := by
              have : (2 : ℝ) ^ k * W = ‖Mfn v‖ := by rw [heq, div_mul_cancel₀ _ hWp.ne']
              linarith [hMfn_le v, hX_lt_2KW]
            have hpow : (2 : ℝ) ^ k < (2 : ℝ) ^ K := lt_of_mul_lt_mul_right h2k hWp.le
            have hkK : k < K := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow
            omega
          refine ⟨k - 1, Finset.mem_range.mpr hkm1_lt, ?_, ?_⟩
          · have hsub : k - 1 + 1 = k := by omega
            have h2k : (2 : ℝ) ^ k * W = ‖Mfn v‖ := by rw [heq, div_mul_cancel₀ _ hWp.ne']
            rw [← h2k]
            have hlt2 : (2 : ℝ) ^ (k - 1) < (2 : ℝ) ^ k :=
              pow_lt_pow_right₀ (by norm_num) (by omega)
            exact mul_lt_mul_of_pos_right hlt2 hWp
          · have hsub : k - 1 + 1 = k := by omega
            rw [hsub, heq, div_mul_cancel₀ _ hWp.ne']
        · have hstrict : (2 : ℝ) ^ k < ‖Mfn v‖ / W := lt_of_le_of_ne hklo heq
          have hkK : k < K := by
            have h2k : (2 : ℝ) ^ k * W < (2 : ℝ) ^ K * W := by
              have h1 := (lt_div_iff₀ hWp).mp hstrict
              linarith [hMfn_le v, hX_lt_2KW]
            have hpow : (2 : ℝ) ^ k < (2 : ℝ) ^ K := lt_of_mul_lt_mul_right h2k hWp.le
            exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow
          exact ⟨k, Finset.mem_range.mpr hkK, (lt_div_iff₀ hWp).mp hstrict, ((div_lt_iff₀ hWp).mp hkhi).le⟩
      obtain ⟨k0, hk0_mem, hk0_cond⟩ := h_exists
      have hsingle : ((2 : ℝ) ^ (k0 + 1) * W) * ind k0 v ≤
          ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (k + 1) * W) * ind k v :=
        Finset.single_le_sum (f := fun k => ((2 : ℝ) ^ (k + 1) * W) * ind k v)
          (fun k _ => mul_nonneg (by positivity) (hind_nn k v)) hk0_mem
      have hind_eq : ind k0 v = 1 := by dsimp [ind]; simp [hk0_cond]
      rw [hind_eq, mul_one] at hsingle
      linarith [hk0_cond.2]
  -- Shifted integrability facts for each i ∈ R
  have hL4_shift (i : ι) (hi : i ∈ R) : Integrable (fun u => OAI.Ostmann.Vc u * L (t i + u) ^ 4) := by
    have h := (hL4_int i hi).comp_add_left (t i)
    convert h using 1
    ext u; simp [add_sub_cancel_left]
  have hL4_shift_eq (i : ι) :
      (∫ u, OAI.Ostmann.Vc u * L (t i + u) ^ 4) = ∫ v, OAI.Ostmann.Vc (v - t i) * L v ^ 4 := by
    have h := integral_add_left_eq_self (μ := volume) (fun v => OAI.Ostmann.Vc (v - t i) * L v ^ 4) (t i)
    convert h using 1
    apply integral_congr_ae; filter_upwards with u; simp [add_sub_cancel_left]
  have hL2_shift (i : ι) (hi : i ∈ R) : Integrable (fun u => OAI.Ostmann.Vc u * L (t i + u) ^ 2) := by
    refine (OAI.Ostmann.V1b6.add (hL4_shift i hi)).mono'
      ((OAI.Ostmann.Vnf.mul ((hLcont.comp (continuous_const.add continuous_id)).pow 2)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => ?_)
    change ‖OAI.Ostmann.Vc u * L (t i + u) ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (OAI.Ostmann.V1q u) (sq_nonneg _))]
    have h : L (t i + u) ^ 2 ≤ 1 + L (t i + u) ^ 4 := by nlinarith [sq_nonneg (L (t i + u) ^ 2 - 1)]
    have hm := mul_le_mul_of_nonneg_left h (OAI.Ostmann.V1q u)
    simpa only [mul_add, mul_one, Pi.add_apply] using hm
  have hL1_shift (i : ι) (hi : i ∈ R) : Integrable (fun u => OAI.Ostmann.Vc u * L (t i + u)) := by
    refine (OAI.Ostmann.V1b6.add (hL2_shift i hi)).mono'
      ((OAI.Ostmann.Vnf.mul (hLcont.comp (continuous_const.add continuous_id))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => ?_)
    change ‖OAI.Ostmann.Vc u * L (t i + u)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (OAI.Ostmann.V1q u) (hLnn _))]
    have h : L (t i + u) ≤ 1 + L (t i + u) ^ 2 := by nlinarith [sq_nonneg (L (t i + u) - 1)]
    have hm := mul_le_mul_of_nonneg_left h (OAI.Ostmann.V1q u)
    simpa only [mul_add, mul_one, Pi.add_apply] using hm
  have h_ind_int (i : ι) (k : ℕ) : Integrable (fun u => OAI.Ostmann.Vc u * ind k (t i + u)) := by
    refine OAI.Ostmann.V1b6.mono'
      (OAI.Ostmann.Vnf.measurable.mul ((hind_meas k).comp (measurable_const.add measurable_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    change ‖OAI.Ostmann.Vc u * ind k (t i + u)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (OAI.Ostmann.V1q u) (hind_nn k _))]
    exact mul_le_of_le_one_right (OAI.Ostmann.V1q u) (hind_le1 k _)
  have h_ind_L1 (i : ι) (hi : i ∈ R) (k : ℕ) :
      Integrable (fun u => OAI.Ostmann.Vc u * ind k (t i + u) * L (t i + u)) := by
    refine (hL1_shift i hi).mono'
      ((OAI.Ostmann.Vnf.measurable.mul ((hind_meas k).comp (measurable_const.add measurable_id))).mul
        (hLcont.measurable.comp (measurable_const.add measurable_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    change ‖OAI.Ostmann.Vc u * ind k (t i + u) * L (t i + u)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (OAI.Ostmann.V1q u) (hind_nn k _)) (hLnn _))]
    calc OAI.Ostmann.Vc u * ind k (t i + u) * L (t i + u)
        ≤ OAI.Ostmann.Vc u * 1 * L (t i + u) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hind_le1 k _) (OAI.Ostmann.V1q u)) (hLnn _)
      _ = OAI.Ostmann.Vc u * L (t i + u) := by ring
  have h_ind_L2 (i : ι) (hi : i ∈ R) (k : ℕ) :
      Integrable (fun u => OAI.Ostmann.Vc u * ind k (t i + u) * L (t i + u) ^ 2) := by
    refine (hL2_shift i hi).mono'
      ((OAI.Ostmann.Vnf.measurable.mul ((hind_meas k).comp (measurable_const.add measurable_id))).mul
        ((hLcont.measurable.comp (measurable_const.add measurable_id)).pow_const 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    change ‖OAI.Ostmann.Vc u * ind k (t i + u) * L (t i + u) ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (OAI.Ostmann.V1q u) (hind_nn k _)) (sq_nonneg _))]
    calc OAI.Ostmann.Vc u * ind k (t i + u) * L (t i + u) ^ 2
        ≤ OAI.Ostmann.Vc u * 1 * L (t i + u) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hind_le1 k _) (OAI.Ostmann.V1q u)) (sq_nonneg _)
      _ = OAI.Ostmann.Vc u * L (t i + u) ^ 2 := by ring
  have h_ind_L4 (i : ι) (hi : i ∈ R) (k : ℕ) :
      Integrable (fun u => OAI.Ostmann.Vc u * ind k (t i + u) * L (t i + u) ^ 4) := by
    refine (hL4_shift i hi).mono'
      ((OAI.Ostmann.Vnf.measurable.mul ((hind_meas k).comp (measurable_const.add measurable_id))).mul
        ((hLcont.measurable.comp (measurable_const.add measurable_id)).pow_const 4)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    change ‖OAI.Ostmann.Vc u * ind k (t i + u) * L (t i + u) ^ 4‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (OAI.Ostmann.V1q u) (hind_nn k _)) (by positivity))]
    calc OAI.Ostmann.Vc u * ind k (t i + u) * L (t i + u) ^ 4
        ≤ OAI.Ostmann.Vc u * 1 * L (t i + u) ^ 4 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hind_le1 k _) (OAI.Ostmann.V1q u)) (by positivity)
      _ = OAI.Ostmann.Vc u * L (t i + u) ^ 4 := by ring
  -- Lower bound on summed integral split into A_sum + B_sum
  let A_sum : ℝ := ∑ i ∈ R, ∫ u, OAI.Ostmann.Vc u * L (t i + u)
  let B_k (k : ℕ) : ℝ := ∑ i ∈ R, ∫ u, OAI.Ostmann.Vc u * ind k (t i + u) * L (t i + u)
  have hA_nn : 0 ≤ A_sum := Finset.sum_nonneg fun i _ => integral_nonneg fun u => mul_nonneg (OAI.Ostmann.V1q u) (hLnn _)
  have hBk_nn (k : ℕ) : 0 ≤ B_k k := Finset.sum_nonneg fun i _ => integral_nonneg fun u =>
    mul_nonneg (mul_nonneg (OAI.Ostmann.V1q u) (hind_nn k _)) (hLnn _)
  have htot_lo : (R.card : ℝ) / 512 * Y ^ (σ - 1 / 2) ≤
      W * A_sum + ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (k + 1) * W) * B_k k := by
    have hpt_i (i : ι) (hi : i ∈ R) :
        (1 / 512 : ℝ) * Y ^ (σ - 1 / 2) ≤
          W * (∫ u, OAI.Ostmann.Vc u * L (t i + u)) +
            ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (k + 1) * W) *
              (∫ u, OAI.Ostmann.Vc u * ind k (t i + u) * L (t i + u)) := by
      have h1 := hlarge i hi
      have hcoef : 16 * Y ^ (1 / 2 - σ) / (σ - 1 / 2) ≤ 64 * Y ^ (1 / 2 - σ) := by
        rw [div_le_iff₀ (by linarith : 0 < σ - 1 / 2)]
        have hnn : 0 ≤ Y ^ (1 / 2 - σ) := by positivity
        nlinarith
      have hint_nn : 0 ≤ ∫ v, OAI.Ostmann.Vc (v - t i) * L v * ‖Mfn v‖ :=
        integral_nonneg fun v => mul_nonneg (mul_nonneg (OAI.Ostmann.V1q _) (hLnn v)) (norm_nonneg _)
      have h2 : (1 / 8 : ℝ) ≤ 64 * Y ^ (1 / 2 - σ) * ∫ v, OAI.Ostmann.Vc (v - t i) * L v * ‖Mfn v‖ :=
        h1.trans (mul_le_mul_of_nonneg_right hcoef hint_nn)
      have h3 : (1 / 512 : ℝ) * Y ^ (σ - 1 / 2) ≤ ∫ v, OAI.Ostmann.Vc (v - t i) * L v * ‖Mfn v‖ := by
        have hinv : Y ^ (1 / 2 - σ) * Y ^ (σ - 1 / 2) = 1 := by
          rw [← Real.rpow_add hYp]; simp
        have hm := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ Y ^ (σ - 1 / 2) / 64)
        have hlhs : (1 / 8 : ℝ) * (Y ^ (σ - 1 / 2) / 64) = (1 / 512 : ℝ) * Y ^ (σ - 1 / 2) := by ring
        have hrhs : (64 * Y ^ (1 / 2 - σ) * ∫ v, OAI.Ostmann.Vc (v - t i) * L v * ‖Mfn v‖) *
            (Y ^ (σ - 1 / 2) / 64) = ∫ v, OAI.Ostmann.Vc (v - t i) * L v * ‖Mfn v‖ := by
          calc _ = (Y ^ (1 / 2 - σ) * Y ^ (σ - 1 / 2)) * ∫ v, OAI.Ostmann.Vc (v - t i) * L v * ‖Mfn v‖ := by ring
            _ = _ := by rw [hinv, one_mul]
        linarith
      have hshift_eq : (∫ v, OAI.Ostmann.Vc (v - t i) * L v * ‖Mfn v‖) =
          ∫ u, OAI.Ostmann.Vc u * L (t i + u) * ‖Mfn (t i + u)‖ := by
        have h := integral_add_left_eq_self (μ := volume)
          (fun v => OAI.Ostmann.Vc (v - t i) * L v * ‖Mfn v‖) (t i)
        rw [← h]
        apply integral_congr_ae; filter_upwards with u; simp [add_sub_cancel_left]
      rw [hshift_eq] at h3
      have hrhs_int : Integrable (fun u => W * (OAI.Ostmann.Vc u * L (t i + u)) +
          ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (k + 1) * W) *
            (OAI.Ostmann.Vc u * ind k (t i + u) * L (t i + u))) :=
        ((hL1_shift i hi).const_mul W).add
          (integrable_finsetSum (Finset.range K) fun k _ => (h_ind_L1 i hi k).const_mul _)
      have hmono : (∫ u, OAI.Ostmann.Vc u * L (t i + u) * ‖Mfn (t i + u)‖) ≤
          ∫ u, (W * (OAI.Ostmann.Vc u * L (t i + u)) +
            ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (k + 1) * W) *
              (OAI.Ostmann.Vc u * ind k (t i + u) * L (t i + u))) := by
        apply integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun u => mul_nonneg (mul_nonneg (OAI.Ostmann.V1q u) (hLnn _)) (norm_nonneg _))
          hrhs_int
        filter_upwards with u
        have hdec := hMfn_decomp (t i + u)
        have hmul := mul_le_mul_of_nonneg_left hdec (mul_nonneg (OAI.Ostmann.V1q u) (hLnn (t i + u)))
        apply hmul.trans_eq
        rw [mul_add, Finset.mul_sum]
        congr 1; · ring
        · apply Finset.sum_congr rfl; intro k _; ring
      have heval_rhs : (∫ u, (W * (OAI.Ostmann.Vc u * L (t i + u)) +
            ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (k + 1) * W) *
              (OAI.Ostmann.Vc u * ind k (t i + u) * L (t i + u)))) =
          W * (∫ u, OAI.Ostmann.Vc u * L (t i + u)) +
            ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (k + 1) * W) *
              (∫ u, OAI.Ostmann.Vc u * ind k (t i + u) * L (t i + u)) := by
        rw [integral_add ((hL1_shift i hi).const_mul W)
          (integrable_finsetSum (Finset.range K) fun k _ => (h_ind_L1 i hi k).const_mul _),
          integral_const_mul,
          integral_finsetSum (Finset.range K) fun k _ => (h_ind_L1 i hi k).const_mul _]
        congr 1
        apply Finset.sum_congr rfl; intro k _; rw [integral_const_mul]
      linarith
    have hsum := Finset.sum_le_sum hpt_i
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [Finset.sum_comm] at hsum
    have hBswap : (∑ k ∈ Finset.range K, ∑ i ∈ R, ((2 : ℝ) ^ (k + 1) * W) *
        ∫ u, OAI.Ostmann.Vc u * ind k (t i + u) * L (t i + u)) =
        ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (k + 1) * W) * B_k k := by
      apply Finset.sum_congr rfl; intro k _; rw [← Finset.mul_sum]
    rw [hBswap] at hsum
    linarith [show (R.card : ℝ) * ((1 / 512 : ℝ) * Y ^ (σ - 1 / 2)) = (R.card : ℝ) / 512 * Y ^ (σ - 1 / 2) by ring]
  -- Split into Case A (W * A_sum ≥ half) and Case B (∑ (2^{k+1} W) B_k ≥ half)
  by_cases hcaseA : (R.card : ℝ) / 1024 * Y ^ (σ - 1 / 2) ≤ W * A_sum
  · -- Case A: Vn7 with w i u = Vc u, f i u = L (t i + u), g i u = 1
    have hVn7 := OAI.Ostmann.Vn7 R (fun _ u => OAI.Ostmann.Vc u) (fun i u => L (t i + u)) (fun _ _ => 1)
      (fun _ _ u => OAI.Ostmann.V1q u)
      (fun _ _ => OAI.Ostmann.V1b6)
      (fun i hi => hL2_shift i hi)
      (fun i hi => hL4_shift i hi)
      (fun _ _ => by simpa using OAI.Ostmann.V1b6)
      (fun i hi => by simpa using hL1_shift i hi)
    simp only [mul_one, one_pow] at hVn7
    have hL4_eq : (∑ i ∈ R, ∫ u, OAI.Ostmann.Vc u * L (t i + u) ^ 4) ≤ C4 * T * (Real.log T) ^ 6 := by
      simpa only [hL4_shift_eq] using hL4_sum
    have hA4 : A_sum ^ 4 ≤ ((R.card : ℝ) * W0) ^ 3 * (C4 * T * (Real.log T) ^ 6) := by
      have hVc_le : (∑ _i ∈ R, ∫ u, OAI.Ostmann.Vc u) ≤ (R.card : ℝ) * W0 := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (by dsimp [W0]; linarith) (Nat.cast_nonneg _)
      have hVc_nn : 0 ≤ ∑ _i ∈ R, ∫ u, OAI.Ostmann.Vc u := Finset.sum_nonneg fun _ _ => hIVc_nn
      have hL4_nn : 0 ≤ ∑ i ∈ R, ∫ u, OAI.Ostmann.Vc u * L (t i + u) ^ 4 :=
        Finset.sum_nonneg fun i _ => integral_nonneg fun u => mul_nonneg (OAI.Ostmann.V1q u) (by positivity)
      calc
        A_sum ^ 4 ≤ (∑ _i ∈ R, ∫ u, OAI.Ostmann.Vc u) *
              (∑ i ∈ R, ∫ u, OAI.Ostmann.Vc u * L (t i + u) ^ 4) *
              (∑ _i ∈ R, ∫ u, OAI.Ostmann.Vc u) ^ 2 := hVn7
        _ ≤ ((R.card : ℝ) * W0) * (C4 * T * (Real.log T) ^ 6) * ((R.card : ℝ) * W0) ^ 2 :=
            mul_le_mul (mul_le_mul hVc_le hL4_eq hL4_nn (by positivity))
              (pow_le_pow_left₀ hVc_nn hVc_le 2) (sq_nonneg _) (by positivity)
        _ = ((R.card : ℝ) * W0) ^ 3 * (C4 * T * (Real.log T) ^ 6) := by ring
    have hpow4 := pow_le_pow_left₀ (by positivity) hcaseA 4
    rw [mul_pow, mul_pow] at hpow4
    have hY4 : (Y ^ (σ - 1 / 2)) ^ (4 : ℕ) = Y ^ (4 * σ - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hYp.le]; congr 1; ring
    rw [hY4] at hpow4
    have hR4 : (R.card : ℝ) ^ 3 * (R.card : ℝ) ≤
        (R.card : ℝ) ^ 3 * (C_A * C4 * T * W ^ 4 * Y ^ (2 - 4 * σ) * (Real.log T) ^ 6) := by
      have hYinv : Y ^ (4 * σ - 2) * Y ^ (2 - 4 * σ) = 1 := by
        rw [← Real.rpow_add hYp]; simp
      have h1 : (R.card : ℝ) ^ 4 * Y ^ (4 * σ - 2) ≤
          1024 ^ 4 * W ^ 4 * (((R.card : ℝ) * W0) ^ 3 * (C4 * T * (Real.log T) ^ 6)) := by
        have h2 := mul_le_mul_of_nonneg_left hA4 (pow_nonneg hWp.le 4)
        have h3 := hpow4.trans h2
        rw [div_pow] at h3
        have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 1024 ^ 4)
        linarith [show 1024 ^ 4 * ((R.card : ℝ) ^ 4 / 1024 ^ 4 * Y ^ (4 * σ - 2)) =
          (R.card : ℝ) ^ 4 * Y ^ (4 * σ - 2) by ring]
      have h5 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Y ^ (2 - 4 * σ))
      calc
        (R.card : ℝ) ^ 3 * (R.card : ℝ) = (R.card : ℝ) ^ 4 * (Y ^ (4 * σ - 2) * Y ^ (2 - 4 * σ)) := by
          rw [hYinv]; ring
        _ = (R.card : ℝ) ^ 4 * Y ^ (4 * σ - 2) * Y ^ (2 - 4 * σ) := by ring
        _ ≤ 1024 ^ 4 * W ^ 4 * (((R.card : ℝ) * W0) ^ 3 * (C4 * T * (Real.log T) ^ 6)) * Y ^ (2 - 4 * σ) := h5
        _ = (R.card : ℝ) ^ 3 * (C_A * C4 * T * W ^ 4 * Y ^ (2 - 4 * σ) * (Real.log T) ^ 6) := by
          dsimp [C_A]; ring
    have hRle : (R.card : ℝ) ≤ C_A * C4 * T * W ^ 4 * Y ^ (2 - 4 * σ) * (Real.log T) ^ 6 :=
      le_of_mul_le_mul_left hR4 (pow_pos hRpos 3)
    have hexpA : T * W ^ 4 * Y ^ (2 - 4 * σ) ≤ T ^ ((12 / 5 : ℝ) * (1 - σ)) := by
      dsimp [W, Y]
      rw [← Real.rpow_natCast (T ^ (1 / 20 + σ / 5 : ℝ)) 4, ← Real.rpow_mul hTp.le,
        ← Real.rpow_mul hTp.le]
      conv_lhs => lhs; lhs; rw [← Real.rpow_one T]
      rw [← Real.rpow_add hTp, ← Real.rpow_add hTp]
      exact Real.rpow_le_rpow_of_exponent_le hT1 (by push_cast; linarith)
    have hlog_raise : (Real.log T) ^ 6 ≤ (Real.log T) ^ 9 := pow_le_pow_right₀ hL1 (by norm_num)
    calc
      (R.card : ℝ) ≤ C_A * C4 * (T * W ^ 4 * Y ^ (2 - 4 * σ)) * (Real.log T) ^ 6 := by linarith
      _ ≤ C_A * (C4 + 1) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 9 := by
            have hC4le : C4 ≤ C4 + 1 := by linarith
            gcongr
      _ ≤ (C_A + C_B) * (C4 + 1) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 9 := by
            have hCBnn : 0 ≤ C_B := by dsimp [C_B]; positivity
            gcongr; linarith
  · -- Case B: ∑ k ∈ range K, (2^{k+1} W) * B_k ≥ (R.card / 1024) * Y^(σ - 1/2)
    have hcaseB : (R.card : ℝ) / 1024 * Y ^ (σ - 1 / 2) ≤
        ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (k + 1) * W) * B_k k := by linarith
    -- Bound G_M = ∑ n ∈ Icc 1 X, 1/n ≤ 1 + log X ≤ 2 * log T
    have hGM_le : (1 + Real.log (X : ℝ)) ≤ 2 * Real.log T := by
      have hX_leT : (X : ℝ) ≤ T := by
        apply hX_le.trans
        calc T ^ (17 / 10 - 6 * σ / 5 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
          _ = T := Real.rpow_one T
      have hlogX : Real.log (X : ℝ) ≤ Real.log T := Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) hX_leT
      linarith
    -- For each k < K and EVERY u ∈ ℝ, large values gives a bound on ∑ i ∈ R, ind k (t i + u)
    let GM : ℝ := 2 * Real.log T
    have hGMp : 0 < GM := by dsimp [GM]; positivity
    have hNk_u (k : ℕ) (u : ℝ) :
        (∑ i ∈ R, ind k (t i + u)) ≤
          Clv * (GM * (X : ℝ) / ((2 : ℝ) ^ k * W) ^ 2 +
            T * GM ^ 3 * (X : ℝ) * (Real.log T) ^ 6 / ((2 : ℝ) ^ k * W) ^ 6) := by
      let Uk : ℝ := (2 : ℝ) ^ k * W
      have hUk : 0 < Uk := by dsimp [Uk]; positivity
      let Sk := R.filter (fun i => Uk ≤ ‖Mfn (t i + u)‖)
      have hsum_le_card : (∑ i ∈ R, ind k (t i + u)) ≤ (Sk.card : ℝ) := by
        calc
          (∑ i ∈ R, ind k (t i + u))
              ≤ ∑ i ∈ R, (if Uk ≤ ‖Mfn (t i + u)‖ then (1 : ℝ) else 0) := by
                apply Finset.sum_le_sum; intro i _
                dsimp [ind, Uk]; split_ifs <;> linarith
          _ = (Sk.card : ℝ) := by
                dsimp [Sk]
                rw [Finset.card_filter, Nat.cast_sum]
                apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
      let au : ℕ → ℂ := fun n =>
        (ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ ((1 / 2 : ℝ) : ℂ) *
          OAI.Ostmann.Vv (-(Real.log n * u))
      have hMfn_V3 (i : ι) : Mfn (t i + u) = OAI.Ostmann.V3 (Finset.Icc 1 X) au χ (t i) := by
        unfold Mfn OAI.Ostmann.V1u OAI.Ostmann.V3
        apply Finset.sum_congr rfl
        intro n hn
        have hnp : 0 < n := (Finset.mem_Icc.mp hn).1
        rw [OAI.Ostmann.Vfh _ (1 / 2) (t i + u) n hnp]
        have hVv : OAI.Ostmann.Vv (-(Real.log n * (t i + u))) =
            OAI.Ostmann.Vv (-(Real.log n * u)) * OAI.Ostmann.Vv (-(Real.log n * t i)) := by
          unfold OAI.Ostmann.Vv
          rw [← Complex.exp_add]
          congr 1; push_cast; ring
        rw [hVv]
        dsimp [au]
        ring
      have hG_au : (∑ n ∈ Finset.Icc 1 X, ‖au n‖ ^ 2) ≤ GM := by
        have hle_harm : (∑ n ∈ Finset.Icc 1 X, ‖au n‖ ^ 2) ≤ (harmonic X : ℝ) := by
          rw [harmonic_eq_sum_Icc]; push_cast
          apply Finset.sum_le_sum; intro n hn
          have hnp : 0 < n := (Finset.mem_Icc.mp hn).1
          dsimp [au]
          rw [norm_mul, OAI.Ostmann.V1r1, mul_one, norm_div, Complex.norm_natCast_cpow_of_pos hnp]
          have hre : ((1 / 2 : ℝ) : ℂ).re = 1 / 2 := rfl
          rw [hre, div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 2,
            ← Real.rpow_mul (Nat.cast_nonneg n), show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
          have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast, ← Int.cast_abs]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          have hμ2 : ‖(ArithmeticFunction.moebius n : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ArithmeticFunction.moebius n : ℂ)]
          rw [← one_div]
          exact div_le_div_of_nonneg_right hμ2 (Nat.cast_nonneg n)
        exact hle_harm.trans ((harmonic_le_one_add_log X).trans hGM_le)
      have hlv_u := hlv q χ X hX_ge T Uk (by linarith) hUk Sk t au
        (fun i hi => ht i (Finset.mem_filter.mp hi).1)
        (fun i hi j hj hij => hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij)
        (fun i hi => by rw [← hMfn_V3 i]; exact (Finset.mem_filter.mp hi).2)
      have hGaunn : 0 ≤ ∑ n ∈ Finset.Icc 1 X, ‖au n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      apply (hsum_le_card.trans hlv_u).trans
      apply mul_le_mul_of_nonneg_left _ hClv.le
      have hG3 := pow_le_pow_left₀ hGaunn hG_au 3
      gcongr
    -- Apply Vn7 to each k ∈ range K
    let E1 : ℝ := GM * (X : ℝ)
    let E2 : ℝ := T * GM ^ 3 * (X : ℝ) * (Real.log T) ^ 6
    have hE1nn : 0 ≤ E1 := by dsimp [E1]; positivity
    have hE2nn : 0 ≤ E2 := by dsimp [E2]; positivity
    have hBk_bound (k : ℕ) :
        ((2 : ℝ) ^ (k + 1) * W) * B_k k ≤
          2 * (W0 * Clv) ^ (3 / 4 : ℝ) * (C4 * T * (Real.log T) ^ 6) ^ (1 / 4 : ℝ) *
            (((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k * (W ^ (-(1 / 2 : ℝ)) * E1 ^ (3 / 4 : ℝ)) +
              ((2 : ℝ) ^ (-(7 / 2 : ℝ))) ^ k * (W ^ (-(7 / 2 : ℝ)) * E2 ^ (3 / 4 : ℝ))) := by
      let Uk : ℝ := (2 : ℝ) ^ k * W
      have hUkp : 0 < Uk := by dsimp [Uk]; positivity
      have hVn7 := OAI.Ostmann.Vn7 R
        (fun i u => OAI.Ostmann.Vc u * ind k (t i + u))
        (fun i u => L (t i + u))
        (fun _ _ => 1)
        (fun i _ u => mul_nonneg (OAI.Ostmann.V1q u) (hind_nn k _))
        (fun i _ => h_ind_int i k)
        (fun i hi => h_ind_L2 i hi k)
        (fun i hi => h_ind_L4 i hi k)
        (fun i _ => by simpa using h_ind_int i k)
        (fun i hi => by simpa using h_ind_L1 i hi k)
      simp only [mul_one, one_pow] at hVn7
      let Nk_val : ℝ := Clv * (E1 / Uk ^ 2 + E2 / Uk ^ 6)
      have hNk_nn : 0 ≤ Nk_val := by dsimp [Nk_val]; positivity
      have hwt_le : (∑ i ∈ R, ∫ u, OAI.Ostmann.Vc u * ind k (t i + u)) ≤ W0 * Nk_val := by
        rw [← integral_finsetSum R (fun i _ => h_ind_int i k)]
        calc
          (∫ u, ∑ i ∈ R, OAI.Ostmann.Vc u * ind k (t i + u))
              = ∫ u, OAI.Ostmann.Vc u * (∑ i ∈ R, ind k (t i + u)) := by
                apply integral_congr_ae; filter_upwards with u; rw [Finset.mul_sum]
          _ ≤ ∫ u, OAI.Ostmann.Vc u * Nk_val := by
                apply integral_mono_of_nonneg
                  (Filter.Eventually.of_forall fun u => mul_nonneg (OAI.Ostmann.V1q u) (Finset.sum_nonneg fun i _ => hind_nn k _))
                  (OAI.Ostmann.V1b6.mul_const Nk_val)
                  (Filter.Eventually.of_forall fun u => mul_le_mul_of_nonneg_left (hNk_u k u) (OAI.Ostmann.V1q u))
          _ = I_Vc * Nk_val := integral_mul_const _ _
          _ ≤ W0 * Nk_val := mul_le_mul_of_nonneg_right (by dsimp [W0]; linarith) hNk_nn
      have hL4_ind : (∑ i ∈ R, ∫ u, OAI.Ostmann.Vc u * ind k (t i + u) * L (t i + u) ^ 4) ≤
          C4 * T * (Real.log T) ^ 6 := by
        calc
          (∑ i ∈ R, ∫ u, OAI.Ostmann.Vc u * ind k (t i + u) * L (t i + u) ^ 4)
              ≤ ∑ i ∈ R, ∫ u, OAI.Ostmann.Vc u * L (t i + u) ^ 4 := by
                apply Finset.sum_le_sum; intro i hi
                apply integral_mono (h_ind_L4 i hi k) (hL4_shift i hi)
                intro u
                calc OAI.Ostmann.Vc u * ind k (t i + u) * L (t i + u) ^ 4
                    ≤ OAI.Ostmann.Vc u * 1 * L (t i + u) ^ 4 :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hind_le1 k _) (OAI.Ostmann.V1q u)) (by positivity)
                  _ = OAI.Ostmann.Vc u * L (t i + u) ^ 4 := by ring
          _ ≤ C4 * T * (Real.log T) ^ 6 := by simpa only [hL4_shift_eq] using hL4_sum
      have hwt_nn : 0 ≤ ∑ i ∈ R, ∫ u, OAI.Ostmann.Vc u * ind k (t i + u) :=
        Finset.sum_nonneg fun i _ => integral_nonneg fun u => mul_nonneg (OAI.Ostmann.V1q u) (hind_nn k _)
      have hL4_ind_nn : 0 ≤ ∑ i ∈ R, ∫ u, OAI.Ostmann.Vc u * ind k (t i + u) * L (t i + u) ^ 4 :=
        Finset.sum_nonneg fun i _ => integral_nonneg fun u => mul_nonneg (mul_nonneg (OAI.Ostmann.V1q u) (hind_nn k _)) (by positivity)
      have hBk4 : (B_k k) ^ 4 ≤ (W0 * Nk_val) ^ 3 * (C4 * T * (Real.log T) ^ 6) := by
        calc
          (B_k k) ^ 4
              ≤ (∑ i ∈ R, ∫ u, OAI.Ostmann.Vc u * ind k (t i + u)) *
                  (∑ i ∈ R, ∫ u, OAI.Ostmann.Vc u * ind k (t i + u) * L (t i + u) ^ 4) *
                  (∑ i ∈ R, ∫ u, OAI.Ostmann.Vc u * ind k (t i + u)) ^ 2 := hVn7
          _ ≤ (W0 * Nk_val) * (C4 * T * (Real.log T) ^ 6) * (W0 * Nk_val) ^ 2 :=
              mul_le_mul (mul_le_mul hwt_le hL4_ind hL4_ind_nn (by positivity))
                (pow_le_pow_left₀ hwt_nn hwt_le 2) (sq_nonneg _) (by positivity)
          _ = (W0 * Nk_val) ^ 3 * (C4 * T * (Real.log T) ^ 6) := by ring
      have hBk1 : B_k k ≤ (W0 * Nk_val) ^ (3 / 4 : ℝ) * (C4 * T * (Real.log T) ^ 6) ^ (1 / 4 : ℝ) := by
        apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity)
        rw [mul_pow, ← Real.rpow_natCast ((W0 * Nk_val) ^ (3 / 4 : ℝ)) 4,
          ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast ((C4 * T * (Real.log T) ^ 6) ^ (1 / 4 : ℝ)) 4,
          ← Real.rpow_mul (by positivity)]
        norm_num
        exact hBk4
      have hsub : (W0 * Nk_val) ^ (3 / 4 : ℝ) ≤
          (W0 * Clv) ^ (3 / 4 : ℝ) * ((E1 / Uk ^ 2) ^ (3 / 4 : ℝ) + (E2 / Uk ^ 6) ^ (3 / 4 : ℝ)) := by
        dsimp [Nk_val]
        rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity)]
        exact mul_le_mul_of_nonneg_left (rpow_three_fourths_add_le (by positivity) (by positivity)) (by positivity)
      have hterm1_eq : Uk * (E1 / Uk ^ 2) ^ (3 / 4 : ℝ) =
          ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k * (W ^ (-(1 / 2 : ℝ)) * E1 ^ (3 / 4 : ℝ)) := by
        rw [Real.div_rpow hE1nn (sq_nonneg Uk), ← Real.rpow_natCast Uk 2, ← Real.rpow_mul hUkp.le,
          show (2 : ℕ) * (3 / 4 : ℝ) = (3 / 2 : ℝ) by norm_num,
          mul_div_left_comm]
        have hUk_comb : Uk / Uk ^ (3 / 2 : ℝ) = Uk ^ (-(1 / 2 : ℝ)) := by
          conv_lhs => lhs; rw [← Real.rpow_one Uk]
          rw [← Real.rpow_sub hUkp]; norm_num
        rw [hUk_comb]
        dsimp [Uk]
        rw [Real.mul_rpow (by positivity) hWp.le, ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ), Real.rpow_mul (by norm_num),
          Real.rpow_natCast]
        ring
      have hterm2_eq : Uk * (E2 / Uk ^ 6) ^ (3 / 4 : ℝ) =
          ((2 : ℝ) ^ (-(7 / 2 : ℝ))) ^ k * (W ^ (-(7 / 2 : ℝ)) * E2 ^ (3 / 4 : ℝ)) := by
        rw [Real.div_rpow hE2nn (by positivity), ← Real.rpow_natCast Uk 6, ← Real.rpow_mul hUkp.le,
          show (6 : ℕ) * (3 / 4 : ℝ) = (9 / 2 : ℝ) by norm_num,
          mul_div_left_comm]
        have hUk_comb : Uk / Uk ^ (9 / 2 : ℝ) = Uk ^ (-(7 / 2 : ℝ)) := by
          conv_lhs => lhs; rw [← Real.rpow_one Uk]
          rw [← Real.rpow_sub hUkp]; norm_num
        rw [hUk_comb]
        dsimp [Uk]
        rw [Real.mul_rpow (by positivity) hWp.le, ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ), Real.rpow_mul (by norm_num),
          Real.rpow_natCast]
        ring
      have h2k1 : (2 : ℝ) ^ (k + 1) * W = 2 * Uk := by dsimp [Uk]; rw [pow_succ]; ring
      rw [h2k1]
      calc
        2 * Uk * B_k k
            ≤ 2 * Uk * (((W0 * Clv) ^ (3 / 4 : ℝ) *
                ((E1 / Uk ^ 2) ^ (3 / 4 : ℝ) + (E2 / Uk ^ 6) ^ (3 / 4 : ℝ))) *
                (C4 * T * (Real.log T) ^ 6) ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left (hBk1.trans (mul_le_mul_of_nonneg_right hsub (by positivity))) (by positivity)
        _ = 2 * (W0 * Clv) ^ (3 / 4 : ℝ) * (C4 * T * (Real.log T) ^ 6) ^ (1 / 4 : ℝ) *
              (Uk * (E1 / Uk ^ 2) ^ (3 / 4 : ℝ) + Uk * (E2 / Uk ^ 6) ^ (3 / 4 : ℝ)) := by ring
        _ = _ := by rw [hterm1_eq, hterm2_eq]
    -- Sum geometric series over k < K
    have hr1_lt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hr2_lt : (2 : ℝ) ^ (-(7 / 2 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hgeom_r1 : (∑ k ∈ Finset.range K, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k) ≤ 8 := by
      have hr1_le : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 7 / 8 := by
        apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      calc
        (∑ k ∈ Finset.range K, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k)
            ≤ ∑' k : ℕ, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k :=
              Summable.sum_le_tsum (Finset.range K) (fun _ _ => by positivity)
                (summable_geometric_of_lt_one (by positivity) hr1_lt)
        _ = (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := tsum_geometric_of_lt_one (by positivity) hr1_lt
        _ ≤ (1 - 7 / 8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
        _ = 8 := by norm_num
    have hgeom_r2 : (∑ k ∈ Finset.range K, ((2 : ℝ) ^ (-(7 / 2 : ℝ))) ^ k) ≤ 8 := by
      have hr2_le : (2 : ℝ) ^ (-(7 / 2 : ℝ)) ≤ 7 / 8 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : -(7 / 2 : ℝ) ≤ -(1 / 2))).trans
          (by
            apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by norm_num)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num)
      calc
        (∑ k ∈ Finset.range K, ((2 : ℝ) ^ (-(7 / 2 : ℝ))) ^ k)
            ≤ ∑' k : ℕ, ((2 : ℝ) ^ (-(7 / 2 : ℝ))) ^ k :=
              Summable.sum_le_tsum (Finset.range K) (fun _ _ => by positivity)
                (summable_geometric_of_lt_one (by positivity) hr2_lt)
        _ = (1 - (2 : ℝ) ^ (-(7 / 2 : ℝ)))⁻¹ := tsum_geometric_of_lt_one (by positivity) hr2_lt
        _ ≤ (1 - 7 / 8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
        _ = 8 := by norm_num
    have hB_sum_le : (∑ k ∈ Finset.range K, ((2 : ℝ) ^ (k + 1) * W) * B_k k) ≤
        16 * (W0 * Clv) ^ (3 / 4 : ℝ) * (C4 * T * (Real.log T) ^ 6) ^ (1 / 4 : ℝ) *
          (W ^ (-(1 / 2 : ℝ)) * E1 ^ (3 / 4 : ℝ) + W ^ (-(7 / 2 : ℝ)) * E2 ^ (3 / 4 : ℝ)) := by
      calc
        (∑ k ∈ Finset.range K, ((2 : ℝ) ^ (k + 1) * W) * B_k k)
            ≤ ∑ k ∈ Finset.range K,
                2 * (W0 * Clv) ^ (3 / 4 : ℝ) * (C4 * T * (Real.log T) ^ 6) ^ (1 / 4 : ℝ) *
                  (((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k * (W ^ (-(1 / 2 : ℝ)) * E1 ^ (3 / 4 : ℝ)) +
                    ((2 : ℝ) ^ (-(7 / 2 : ℝ))) ^ k * (W ^ (-(7 / 2 : ℝ)) * E2 ^ (3 / 4 : ℝ))) :=
              Finset.sum_le_sum fun k _ => hBk_bound k
        _ = 2 * (W0 * Clv) ^ (3 / 4 : ℝ) * (C4 * T * (Real.log T) ^ 6) ^ (1 / 4 : ℝ) *
              ((∑ k ∈ Finset.range K, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k) * (W ^ (-(1 / 2 : ℝ)) * E1 ^ (3 / 4 : ℝ)) +
                (∑ k ∈ Finset.range K, ((2 : ℝ) ^ (-(7 / 2 : ℝ))) ^ k) * (W ^ (-(7 / 2 : ℝ)) * E2 ^ (3 / 4 : ℝ))) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        _ ≤ 2 * (W0 * Clv) ^ (3 / 4 : ℝ) * (C4 * T * (Real.log T) ^ 6) ^ (1 / 4 : ℝ) *
              (8 * (W ^ (-(1 / 2 : ℝ)) * E1 ^ (3 / 4 : ℝ)) +
                8 * (W ^ (-(7 / 2 : ℝ)) * E2 ^ (3 / 4 : ℝ))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact add_le_add (mul_le_mul_of_nonneg_right hgeom_r1 (by positivity))
                (mul_le_mul_of_nonneg_right hgeom_r2 (by positivity))
        _ = _ := by ring
    -- Multiply by 1024 * Y^(1/2 - σ) and bound both terms B1, B2
    have hR_fromB : (R.card : ℝ) ≤
        1024 * 16 * (W0 * Clv) ^ (3 / 4 : ℝ) * (C4 * T * (Real.log T) ^ 6) ^ (1 / 4 : ℝ) *
          Y ^ (1 / 2 - σ) *
          (W ^ (-(1 / 2 : ℝ)) * E1 ^ (3 / 4 : ℝ) + W ^ (-(7 / 2 : ℝ)) * E2 ^ (3 / 4 : ℝ)) := by
      have hYinv : Y ^ (σ - 1 / 2) * Y ^ (1 / 2 - σ) = 1 := by rw [← Real.rpow_add hYp]; simp
      have hm := mul_le_mul_of_nonneg_right (hcaseB.trans hB_sum_le) (by positivity : 0 ≤ 1024 * Y ^ (1 / 2 - σ))
      calc
        (R.card : ℝ) = (R.card : ℝ) / 1024 * Y ^ (σ - 1 / 2) * (1024 * Y ^ (1 / 2 - σ)) := by
          calc (R.card : ℝ) = (R.card : ℝ) * (Y ^ (σ - 1 / 2) * Y ^ (1 / 2 - σ)) := by rw [hYinv, mul_one]
            _ = _ := by ring
        _ ≤ _ := hm.trans_eq (by ring)
    have hC4_14 : C4 ^ (1 / 4 : ℝ) ≤ C4 + 1 := by
      by_cases h1 : C4 ≤ 1
      · exact (Real.rpow_le_one hC4.le h1 (by norm_num)).trans (by linarith)
      · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans
          (by rw [Real.rpow_one]; linarith)
    have hB1 : (C4 * T * (Real.log T) ^ 6) ^ (1 / 4 : ℝ) * Y ^ (1 / 2 - σ) *
        (W ^ (-(1 / 2 : ℝ)) * E1 ^ (3 / 4 : ℝ)) ≤
        4 * (C4 + 1) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 9 := by
      have hL_bd : ((Real.log T) ^ 6) ^ (1 / 4 : ℝ) * GM ^ (3 / 4 : ℝ) ≤ 4 * (Real.log T) ^ 9 := by
        dsimp [GM]
        rw [Real.mul_rpow (by norm_num) hLpos.le, ← Real.rpow_natCast (Real.log T) 6,
          ← Real.rpow_mul hLpos.le, mul_comm ((2 : ℝ) ^ (3 / 4 : ℝ)), ← mul_assoc,
          ← Real.rpow_add hLpos]
        have h2le : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 4 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (3 / 4 : ℝ) ≤ 2)).trans (by norm_num)
        have hLle : (Real.log T) ^ ((6 : ℕ) * (1 / 4 : ℝ) + 3 / 4) ≤ (Real.log T) ^ 9 := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        nlinarith [Real.rpow_nonneg hLpos.le ((6 : ℕ) * (1 / 4 : ℝ) + 3 / 4)]
      have hT_bd : T ^ (1 / 4 : ℝ) * Y ^ (1 / 2 - σ) * W ^ (-(1 / 2 : ℝ)) * (X : ℝ) ^ (3 / 4 : ℝ) ≤
          T ^ ((12 / 5 : ℝ) * (1 - σ)) := by
        have hX34 : (X : ℝ) ^ (3 / 4 : ℝ) ≤ T ^ ((17 / 10 - 6 * σ / 5) * (3 / 4 : ℝ)) := by
          calc (X : ℝ) ^ (3 / 4 : ℝ) ≤ (T ^ (17 / 10 - 6 * σ / 5 : ℝ)) ^ (3 / 4 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg X) hX_le (by norm_num)
            _ = T ^ ((17 / 10 - 6 * σ / 5) * (3 / 4 : ℝ)) := (Real.rpow_mul hTp.le _ _).symm
        dsimp [Y, W]
        rw [← Real.rpow_mul hTp.le, ← Real.rpow_mul hTp.le]
        calc
          T ^ (1 / 4 : ℝ) * T ^ ((6 / 5 : ℝ) * (1 / 2 - σ)) * T ^ ((1 / 20 + σ / 5) * (-(1 / 2 : ℝ))) *
              (X : ℝ) ^ (3 / 4 : ℝ)
              ≤ T ^ (1 / 4 : ℝ) * T ^ ((6 / 5 : ℝ) * (1 / 2 - σ)) * T ^ ((1 / 20 + σ / 5) * (-(1 / 2 : ℝ))) *
                  T ^ ((17 / 10 - 6 * σ / 5) * (3 / 4 : ℝ)) := by gcongr
          _ = T ^ (1 / 4 + (6 / 5) * (1 / 2 - σ) + (1 / 20 + σ / 5) * (-(1 / 2)) +
                (17 / 10 - 6 * σ / 5) * (3 / 4)) := by
                rw [← Real.rpow_add hTp, ← Real.rpow_add hTp, ← Real.rpow_add hTp]
          _ ≤ T ^ ((12 / 5 : ℝ) * (1 - σ)) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      dsimp [E1]
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC4.le hTp.le,
        Real.mul_rpow hGMp.le (Nat.cast_nonneg X)]
      calc
        C4 ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) * ((Real.log T) ^ 6) ^ (1 / 4 : ℝ) * Y ^ (1 / 2 - σ) *
            (W ^ (-(1 / 2 : ℝ)) * (GM ^ (3 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ)))
            = C4 ^ (1 / 4 : ℝ) *
                (T ^ (1 / 4 : ℝ) * Y ^ (1 / 2 - σ) * W ^ (-(1 / 2 : ℝ)) * (X : ℝ) ^ (3 / 4 : ℝ)) *
                (((Real.log T) ^ 6) ^ (1 / 4 : ℝ) * GM ^ (3 / 4 : ℝ)) := by ring
        _ ≤ (C4 + 1) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (4 * (Real.log T) ^ 9) := by gcongr
        _ = 4 * (C4 + 1) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 9 := by ring
    have hB2 : (C4 * T * (Real.log T) ^ 6) ^ (1 / 4 : ℝ) * Y ^ (1 / 2 - σ) *
        (W ^ (-(7 / 2 : ℝ)) * E2 ^ (3 / 4 : ℝ)) ≤
        8 * (C4 + 1) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 9 := by
      have hL_bd : ((Real.log T) ^ 6) ^ (1 / 4 : ℝ) * ((GM ^ 3) ^ (3 / 4 : ℝ) * ((Real.log T) ^ 6) ^ (3 / 4 : ℝ)) ≤
          8 * (Real.log T) ^ 9 := by
        dsimp [GM]
        rw [mul_pow, Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_natCast (Real.log T) 6, ← Real.rpow_natCast (Real.log T) 3,
          ← Real.rpow_mul hLpos.le, ← Real.rpow_mul hLpos.le, ← Real.rpow_mul hLpos.le]
        have h2le : ((2 : ℝ) ^ 3) ^ (3 / 4 : ℝ) ≤ 8 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ 3) (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans (by norm_num)
        have hcomb : (Real.log T) ^ ((6 : ℕ) * (1 / 4 : ℝ)) *
            ((Real.log T) ^ ((3 : ℕ) * (3 / 4 : ℝ)) * (Real.log T) ^ ((6 : ℕ) * (3 / 4 : ℝ))) ≤
            (Real.log T) ^ 9 := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        calc
          (Real.log T) ^ ((6 : ℕ) * (1 / 4 : ℝ)) *
              (((2 : ℝ) ^ 3) ^ (3 / 4 : ℝ) * (Real.log T) ^ ((3 : ℕ) * (3 / 4 : ℝ)) *
                (Real.log T) ^ ((6 : ℕ) * (3 / 4 : ℝ)))
              = ((2 : ℝ) ^ 3) ^ (3 / 4 : ℝ) *
                  ((Real.log T) ^ ((6 : ℕ) * (1 / 4 : ℝ)) *
                    ((Real.log T) ^ ((3 : ℕ) * (3 / 4 : ℝ)) * (Real.log T) ^ ((6 : ℕ) * (3 / 4 : ℝ)))) := by ring
          _ ≤ 8 * (Real.log T) ^ 9 := by gcongr
      have hT_bd : T ^ (1 / 4 : ℝ) * Y ^ (1 / 2 - σ) * W ^ (-(7 / 2 : ℝ)) * (T ^ (3 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ)) ≤
          T ^ ((12 / 5 : ℝ) * (1 - σ)) := by
        have hX34 : (X : ℝ) ^ (3 / 4 : ℝ) ≤ T ^ ((17 / 10 - 6 * σ / 5) * (3 / 4 : ℝ)) := by
          calc (X : ℝ) ^ (3 / 4 : ℝ) ≤ (T ^ (17 / 10 - 6 * σ / 5 : ℝ)) ^ (3 / 4 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg X) hX_le (by norm_num)
            _ = T ^ ((17 / 10 - 6 * σ / 5) * (3 / 4 : ℝ)) := (Real.rpow_mul hTp.le _ _).symm
        dsimp [Y, W]
        rw [← Real.rpow_mul hTp.le, ← Real.rpow_mul hTp.le]
        calc
          T ^ (1 / 4 : ℝ) * T ^ ((6 / 5 : ℝ) * (1 / 2 - σ)) * T ^ ((1 / 20 + σ / 5) * (-(7 / 2 : ℝ))) *
              (T ^ (3 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ))
              ≤ T ^ (1 / 4 : ℝ) * T ^ ((6 / 5 : ℝ) * (1 / 2 - σ)) * T ^ ((1 / 20 + σ / 5) * (-(7 / 2 : ℝ))) *
                  (T ^ (3 / 4 : ℝ) * T ^ ((17 / 10 - 6 * σ / 5) * (3 / 4 : ℝ))) := by gcongr
          _ = T ^ (1 / 4 + (6 / 5) * (1 / 2 - σ) + (1 / 20 + σ / 5) * (-(7 / 2)) +
                (3 / 4 + (17 / 10 - 6 * σ / 5) * (3 / 4))) := by
                rw [← Real.rpow_add hTp, ← Real.rpow_add hTp, ← Real.rpow_add hTp, ← Real.rpow_add hTp]
          _ ≤ T ^ ((12 / 5 : ℝ) * (1 - σ)) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      dsimp [E2]
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC4.le hTp.le,
        Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (Nat.cast_nonneg X),
        Real.mul_rpow hTp.le (by positivity)]
      calc
        C4 ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) * ((Real.log T) ^ 6) ^ (1 / 4 : ℝ) * Y ^ (1 / 2 - σ) *
            (W ^ (-(7 / 2 : ℝ)) * (T ^ (3 / 4 : ℝ) * (GM ^ 3) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) *
              ((Real.log T) ^ 6) ^ (3 / 4 : ℝ)))
            = C4 ^ (1 / 4 : ℝ) *
                (T ^ (1 / 4 : ℝ) * Y ^ (1 / 2 - σ) * W ^ (-(7 / 2 : ℝ)) * (T ^ (3 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ))) *
                (((Real.log T) ^ 6) ^ (1 / 4 : ℝ) * ((GM ^ 3) ^ (3 / 4 : ℝ) * ((Real.log T) ^ 6) ^ (3 / 4 : ℝ))) := by ring
        _ ≤ (C4 + 1) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (8 * (Real.log T) ^ 9) := by gcongr
        _ = 8 * (C4 + 1) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 9 := by ring
    have hsum12 : (C4 * T * (Real.log T) ^ 6) ^ (1 / 4 : ℝ) * Y ^ (1 / 2 - σ) *
        (W ^ (-(1 / 2 : ℝ)) * E1 ^ (3 / 4 : ℝ) + W ^ (-(7 / 2 : ℝ)) * E2 ^ (3 / 4 : ℝ)) ≤
        12 * (C4 + 1) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 9 := by
      have heq : (C4 * T * (Real.log T) ^ 6) ^ (1 / 4 : ℝ) * Y ^ (1 / 2 - σ) *
          (W ^ (-(1 / 2 : ℝ)) * E1 ^ (3 / 4 : ℝ) + W ^ (-(7 / 2 : ℝ)) * E2 ^ (3 / 4 : ℝ)) =
          (C4 * T * (Real.log T) ^ 6) ^ (1 / 4 : ℝ) * Y ^ (1 / 2 - σ) * (W ^ (-(1 / 2 : ℝ)) * E1 ^ (3 / 4 : ℝ)) +
          (C4 * T * (Real.log T) ^ 6) ^ (1 / 4 : ℝ) * Y ^ (1 / 2 - σ) * (W ^ (-(7 / 2 : ℝ)) * E2 ^ (3 / 4 : ℝ)) := by ring
      rw [heq]; linarith [hB1, hB2]
    calc
      (R.card : ℝ)
          ≤ 1024 * 16 * (W0 * Clv) ^ (3 / 4 : ℝ) *
              (12 * (C4 + 1) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 9) := by
            have h1 : 1024 * 16 * (W0 * Clv) ^ (3 / 4 : ℝ) * (C4 * T * (Real.log T) ^ 6) ^ (1 / 4 : ℝ) *
                Y ^ (1 / 2 - σ) *
                (W ^ (-(1 / 2 : ℝ)) * E1 ^ (3 / 4 : ℝ) + W ^ (-(7 / 2 : ℝ)) * E2 ^ (3 / 4 : ℝ)) =
                (1024 * 16 * (W0 * Clv) ^ (3 / 4 : ℝ)) *
                ((C4 * T * (Real.log T) ^ 6) ^ (1 / 4 : ℝ) * Y ^ (1 / 2 - σ) *
                  (W ^ (-(1 / 2 : ℝ)) * E1 ^ (3 / 4 : ℝ) + W ^ (-(7 / 2 : ℝ)) * E2 ^ (3 / 4 : ℝ))) := by ring
            rw [h1] at hR_fromB
            exact hR_fromB.trans (mul_le_mul_of_nonneg_left hsum12 (by positivity))
      _ = C_B * (C4 + 1) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 9 := by dsimp [C_B]; ring
      _ ≤ (C_A + C_B) * (C4 + 1) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 9 := by
            have hCAnn : 0 ≤ C_A := by dsimp [C_A]; positivity
            gcongr; linarith

/-- Dyadic-shell Huxley 12/5 zero-density bound for `riemannZeta` on `3/4 ≤ σ ≤ 1`, `4096 ≤ T`. -/
private lemma zeta_density_125_shell :
    ∃ C : ℝ, 0 < C ∧ ∀ T σ : ℝ, 4096 ≤ T → 3 / 4 ≤ σ → σ ≤ 1 →
      ∀ S : Finset Vx.V1o,
      (∀ c ∈ S, σ ≤ c.val.1.re) → (∀ c ∈ S, |c.val.1.im| ≤ T) → (∀ c ∈ S, T / 2 ≤ |c.val.1.im|) →
      (S.card : ℝ) ≤ C * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 23 := by
  classical
  obtain ⟨CI, hCI, htypeI⟩ := huxley_typeI_34
  obtain ⟨CII, hCII, htypeII⟩ := huxley_typeII_34
  obtain ⟨C4, hC4, h4th⟩ := Vju.Vl8
  let Csep : ℝ := CI + CII * (C4 + 1)
  refine ⟨130 * Csep / Real.log (14 / 13), by dsimp [Csep]; positivity, ?_⟩
  intro T σ hT hσ hσ1 S hr ht hlow
  have hTp : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hL1 : 1 ≤ Real.log T := by
    have h4096 : Real.log (4096 : ℝ) = 12 * Real.log 2 := by
      have h := Real.log_pow (2 : ℝ) 12; norm_num at h; exact h
    have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 4096) hT
    rw [h4096] at hle; linarith [Real.log_two_gt_d9]
  -- 10-colored 1-spaced representative reduction, mirroring Vl0.V1kk
  let K := S.image Vam.Vc2
  let I := {k : ℤ // k ∈ K}
  have hex (k : I) : ∃ c : Vx.V1o, c ∈ S ∧ Vam.Vc2 c = k.val := Finset.mem_image.mp k.property
  choose idx hidx using hex
  let z : I → ℂ := fun k => (idx k).val.1
  let t : I → ℝ := fun k => (z k).im / (2 * Real.pi)
  let β : I → ℝ := fun k => (z k).re
  have hdata (k : I) : |(z k).im| ≤ T ∧ σ ≤ β k ∧ T / 2 ≤ |(z k).im| :=
    ⟨ht _ (hidx k).1, hr _ (hidx k).1, hlow _ (hidx k).1⟩
  have hfloor (k : I) : ⌊(z k).im⌋ = k.val := (hidx k).2
  have hz (k : I) : OAI.Ostmann.V0 (β k) (t k) = z k := by
    apply Complex.ext
    · simp [OAI.Ostmann.V0, β]
    · have him (a b : ℝ) : (OAI.Ostmann.V0 a b).im = 2 * Real.pi * b := by simp [OAI.Ostmann.V0]
      rw [him]; dsimp [t]; field_simp
  let color : I → ℤ := fun k => k.val % 10
  let U : Finset I := Finset.univ
  let X : ℕ := ⌊T ^ (17 / 10 - 6 * σ / 5 : ℝ)⌋₊
  let Y : ℝ := T ^ (6 / 5 : ℝ)
  have hX_ge : 1 ≤ X := by
    dsimp [X]
    refine (Nat.le_floor_iff (by positivity)).mpr ?_
    calc (1 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.one_le_rpow hT1 (by norm_num)
      _ ≤ T ^ (17 / 10 - 6 * σ / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hX_leT : (X : ℝ) ≤ T := by
    calc (X : ℝ) ≤ T ^ (17 / 10 - 6 * σ / 5 : ℝ) := Nat.floor_le (by positivity)
      _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      _ = T := Real.rpow_one T
  have hY4 : 4 ≤ Y := by
    dsimp [Y]
    calc (4 : ℝ) ≤ T ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
      _ ≤ T ^ (6 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have hcount (j : ℤ) : ((U.filter fun k => color k = j).card : ℝ) ≤
      Csep * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 22 := by
    let R := U.filter fun k => color k = j
    have htR : ∀ k ∈ R, |t k| ≤ T := by
      intro k _; dsimp [t]
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      exact (div_le_self (abs_nonneg _) (by nlinarith [Real.pi_gt_three])).trans (hdata k).1
    have hsepR : ∀ k ∈ R, ∀ l ∈ R, k ≠ l → 1 ≤ |t k - t l| := by
      intro k hk l hl hne
      apply OAI.Ostmann.Vk9
      · rw [hfloor k, hfloor l]
        exact (Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hl).2.symm
      · rw [hfloor k, hfloor l]; intro he; exact hne (Subtype.ext he)
    let pI : I → Prop := fun k =>
      (1 / 8 : ℝ) ≤ ‖OAI.Ostmann.V3 (Finset.Icc 1 ⌊Y⌋₊)
        (OAI.Ostmann.V6 (OAI.Ostmann.V10 X Y) (β k)) (1 : DirichletCharacter ℂ 1) (t k)‖
    let R1 := R.filter pI
    let R2 := R.filter (fun k => ¬pI k)
    have hR1 := htypeI 1 (1 : DirichletCharacter ℂ 1) T σ hT hσ hσ1 R1 t β
      (fun k hk => htR k (Finset.mem_filter.mp hk).1)
      (fun k hk l hl hij => hsepR k (Finset.mem_filter.mp hk).1 l (Finset.mem_filter.mp hl).1 hij)
      (fun k _ => ⟨(hdata k).2.1, (idx k).property.1.2.1.le⟩)
      (fun k hk => (Finset.mem_filter.mp hk).2)
    have hR2_large (k : I) (hk : k ∈ R2) :
        (1 / 8 : ℝ) ≤ (16 * Y ^ (1 / 2 - σ) / (σ - 1 / 2)) *
          ∫ v, OAI.Ostmann.Vc (v - t k) * ‖riemannZeta (OAI.Ostmann.V0 (1 / 2) v)‖ *
            ‖OAI.Ostmann.V1u X (1 : DirichletCharacter ℂ 1) (OAI.Ostmann.V0 (1 / 2) v)‖ := by
      obtain ⟨_hkR, hnotI⟩ := Finset.mem_filter.mp hk
      have hne1 : z k ≠ 1 := by
        intro h1; have h := (hdata k).2.2; rw [h1] at h; simp at h; linarith
      have hres : ‖V4b.V5u (V4b.V50 X) Y (z k)‖ ≤ (1 / 32 : ℝ) := by
        unfold V4b.V5u
        rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < Y)]
        have hre : (1 - z k).re = 1 - β k := by simp [β]
        rw [hre]
        have hM50 : ‖V4b.V50 X‖ ≤ 1 + Real.log (16 * T) :=
          (V4b.V1i3 X).trans (add_le_add le_rfl
            (Real.log_le_log (show (0 : ℝ) < (X : ℝ) by exact_mod_cast (show 0 < X by omega)) (by linarith)))
        have hlog16T : 0 ≤ Real.log (16 * T) := Real.log_nonneg (by linarith)
        have hYpow : Y ^ (1 - β k) ≤ T ^ (3 / 10 : ℝ) := by
          dsimp [Y]
          rw [← Real.rpow_mul hTp.le]
          exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [(hdata k).2.1])
        have hden : (T / 2) ^ 3 ≤ ‖(1 - z k) * (2 - z k) * (3 - z k)‖ := by
          rw [norm_mul, norm_mul]
          have h1 : T / 2 ≤ ‖1 - z k‖ := by
            have := Complex.abs_im_le_norm (1 - z k); simp at this; linarith [(hdata k).2.2]
          have h2 : T / 2 ≤ ‖2 - z k‖ := by
            have := Complex.abs_im_le_norm (2 - z k); simp at this; linarith [(hdata k).2.2]
          have h3 : T / 2 ≤ ‖3 - z k‖ := by
            have := Complex.abs_im_le_norm (3 - z k); simp at this; linarith [(hdata k).2.2]
          calc (T / 2) ^ 3 = (T / 2) * (T / 2) * (T / 2) := by ring
            _ ≤ _ := mul_le_mul (mul_le_mul h1 h2 (by positivity) (norm_nonneg _)) h3 (by positivity) (by positivity)
        have hdiv : ‖V4b.V50 X‖ * Y ^ (1 - β k) / ‖(1 - z k) * (2 - z k) * (3 - z k)‖ ≤
            8 * (1 + Real.log (16 * T)) * T ^ (-(5 / 2 : ℝ)) := by
          calc
            _ ≤ ((1 + Real.log (16 * T)) * T ^ (3 / 10 : ℝ)) / (T / 2) ^ 3 :=
                div_le_div₀ (by positivity) (mul_le_mul hM50 hYpow (by positivity) (by positivity))
                  (by positivity) hden
            _ = 8 * (1 + Real.log (16 * T)) * (T ^ (3 / 10 : ℝ) / T ^ (3 : ℝ)) := by
                rw [Real.rpow_ofNat]; ring
            _ = 8 * (1 + Real.log (16 * T)) * T ^ (-(27 / 10 : ℝ)) := by
                rw [← Real.rpow_sub hTp]; norm_num
            _ ≤ 8 * (1 + Real.log (16 * T)) * T ^ (-(5 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)) (by positivity)
        exact hdiv.trans (Vjw.V19k T hT)
      have hdet := Vjw.V1f7 X hX_ge (z k) (by linarith [(hdata k).2.1]) (idx k).property.1.2.1.le
        hne1 (idx k).property.1.2.2 Y hY4 hres
      rcases hdet with hI | hII
      · rw [← hz k, Vnp.V1cj] at hI
        exact False.elim (hnotI hI)
      · rw [← hz k] at hII
        have hre : (OAI.Ostmann.V0 (β k) (t k)).re = β k := by simp [OAI.Ostmann.V0]
        rw [hre] at hII
        exact hII.trans (Vqw.Vto X hX_ge σ (β k) (t k) (by linarith) (hdata k).2.1
          (idx k).property.1.2.1.le Y (by linarith))
    obtain ⟨h4_int, h4_sum⟩ := h4th T (by linarith) R2 t
      (fun k hk => htR k (Finset.mem_filter.mp hk).1)
      (fun k hk l hl hij => hsepR k (Finset.mem_filter.mp hk).1 l (Finset.mem_filter.mp hl).1 hij)
    have hR2 := htypeII 1 (1 : DirichletCharacter ℂ 1) T σ C4 hT hσ hσ1 hC4
      (fun v => ‖riemannZeta (OAI.Ostmann.V0 (1 / 2) v)‖) (Continuous.norm Vha.Vfo) (fun _ => norm_nonneg _)
      R2 t
      (fun k hk => htR k (Finset.mem_filter.mp hk).1)
      (fun k hk l hl hij => hsepR k (Finset.mem_filter.mp hk).1 l (Finset.mem_filter.mp hl).1 hij)
      h4_int h4_sum hR2_large
    have hR2' : (R2.card : ℝ) ≤ CII * (C4 + 1) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 22 :=
      hR2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by norm_num)) (by positivity))
    have hcard : (R.card : ℝ) = (R1.card : ℝ) + (R2.card : ℝ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := R) (p := pI)).symm
    rw [hcard]
    linarith [hR1, hR2', show CI * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 22 +
      CII * (C4 + 1) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 22 =
      Csep * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 22 by dsimp [Csep]; ring]
  have hcolors : U.card = ∑ j ∈ Finset.Ico (0 : ℤ) 10, (U.filter fun k => color k = j).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro k _
    exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  have hK : (K.card : ℝ) ≤ 10 * (Csep * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 22) := by
    have heq : U.card = K.card := by simp [U, I]
    rw [← heq, hcolors, Nat.cast_sum]
    calc _ ≤ ∑ _j ∈ Finset.Ico (0 : ℤ) 10, Csep * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 22 :=
          Finset.sum_le_sum fun j _ => hcount j
      _ = _ := by norm_num
  have hb := Vam.V13z T (by linarith) S (fun c hc => (show (1 / 2 : ℝ) ≤ σ by linarith).trans (hr c hc)) ht
  calc
    (S.card : ℝ) ≤ (K.card : ℝ) * ((13 / Real.log (14 / 13)) * Real.log T) := hb
    _ ≤ (10 * (Csep * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 22)) *
          ((13 / Real.log (14 / 13)) * Real.log T) :=
        mul_le_mul_of_nonneg_right hK (by positivity)
    _ = (130 * Csep / Real.log (14 / 13)) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 23 := by ring

/-- Full Huxley 12/5 zero-density estimate for `riemannZeta` on all `1/2 ≤ σ ≤ 1`, `2 ≤ T`. -/
theorem zeta_density_125 :
    ∃ C : ℝ, 0 < C ∧ ∀ T σ : ℝ, 2 ≤ T → 1 / 2 ≤ σ → σ ≤ 1 →
      ∀ S : Finset Vx.V1o,
      (∀ c ∈ S, σ ≤ c.val.1.re) → (∀ c ∈ S, |c.val.1.im| ≤ T) →
      (S.card : ℝ) ≤ C * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 25 := by
  obtain ⟨C0, hC0, hkk⟩ := Vl0.V1kk
  obtain ⟨Ch, hCh, hsh⟩ := zeta_density_125_shell
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog14 : 0 < Real.log (14 / 13 : ℝ) := Real.log_pos (by norm_num)
  have hlog4096 : 0 < Real.log (4096 : ℝ) := Real.log_pos (by norm_num)
  let Dlow := (39 / Real.log (14 / 13)) * 4096 * Real.log 4096
  let Cnear := (39 / Real.log (14 / 13)) * Real.exp 2 * 8 * 2 * (Real.log 2)⁻¹ ^ 22
  let E_ing := 8 * 2 ^ 10 * C0 * (Real.log 2)⁻¹ ^ 13 + Cnear
  let E_hux := 8 * 2 ^ 23 * Ch
  let Eshell := max E_ing E_hux
  let Ctot := Dlow * (Real.log 2)⁻¹ ^ 25 + 4 * Eshell * (Real.log 2)⁻¹
  refine ⟨Ctot, by dsimp [Ctot, Dlow, Eshell, E_hux]; positivity, ?_⟩
  intro T σ hT hσ hσ1 S hr ht
  have hL2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hL0 : 0 ≤ Real.log T := hlog2.le.trans hL2
  have hpow_nn : 0 ≤ T ^ ((12 / 5 : ℝ) * (1 - σ)) := by positivity
  obtain ⟨J, _hJlo, hJhi, hJlog⟩ := Vio.V1vr T hT
  let Lset := S.filter (fun c => |c.val.1.im| ≤ 4096)
  let U : ℕ → Finset Vx.V1o := fun j => S.filter (fun c =>
    4096 < |c.val.1.im| ∧ (2 : ℝ) ^ j ≤ |c.val.1.im| ∧ |c.val.1.im| ≤ (2 : ℝ) ^ (j + 1))
  have hcover : S ⊆ Lset ∪ (Finset.range (J + 1)).biUnion U := by
    intro c hc
    by_cases hlow : |c.val.1.im| ≤ 4096
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, hlow⟩)
    · have hhigh : 4096 < |c.val.1.im| := lt_of_not_ge hlow
      obtain ⟨j, hlo, hhi⟩ := exists_nat_pow_near (by linarith : (1 : ℝ) ≤ |c.val.1.im|) (by norm_num : (1 : ℝ) < 2)
      have hj : j < J + 1 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
        (hlo.trans (ht c hc) |>.trans_lt hJhi)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨hc, hhigh, hlo, hhi.le⟩⟩)
  have hcard : (S.card : ℝ) ≤ (Lset.card : ℝ) + ∑ j ∈ Finset.range (J + 1), ((U j).card : ℝ) := by
    have hn := (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    exact_mod_cast hn
  have hlow : (Lset.card : ℝ) ≤ Dlow :=
    Vam.Vdt 4096 (by norm_num) Lset
      (fun c hc => hσ.trans (hr c (Finset.mem_filter.mp hc).1))
      (fun c hc => (Finset.mem_filter.mp hc).2)
  have hlog_raise (a b : ℕ) (hab : a ≤ b) :
      (Real.log T) ^ a ≤ (Real.log 2)⁻¹ ^ (b - a) * (Real.log T) ^ b := by
    have hp := pow_le_pow_left₀ hlog2.le hL2 (b - a)
    calc (Real.log T) ^ a
        = (Real.log 2)⁻¹ ^ (b - a) * ((Real.log 2) ^ (b - a) * (Real.log T) ^ a) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hlog2.ne', one_pow, one_mul]
      _ ≤ (Real.log 2)⁻¹ ^ (b - a) * ((Real.log T) ^ (b - a) * (Real.log T) ^ a) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity)
      _ = (Real.log 2)⁻¹ ^ (b - a) * (Real.log T) ^ b := by
          rw [← pow_add, Nat.sub_add_cancel hab]
  have hblock (j : ℕ) (hj : j ∈ Finset.range (J + 1)) :
      ((U j).card : ℝ) ≤ Eshell * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 23 := by
    have hjle : j ≤ J := by have := Finset.mem_range.mp hj; omega
    let H := (2 : ℝ) ^ (j + 1)
    have hHT : H ≤ 2 * T := by
      have hh : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) hjle
      dsimp [H]; rw [pow_succ]; nlinarith
    by_cases hH : 4096 ≤ H
    · have hHpos : 0 < H := by linarith
      have hL_H : Real.log H ≤ 2 * Real.log T := by
        calc Real.log H ≤ Real.log (2 * T) := Real.log_le_log hHpos hHT
          _ = Real.log 2 + Real.log T := Real.log_mul (by norm_num) (by linarith)
          _ ≤ 2 * Real.log T := by linarith
      have hLH0 : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
      have hHpow_125 : H ^ ((12 / 5 : ℝ) * (1 - σ)) ≤ 8 * T ^ ((12 / 5 : ℝ) * (1 - σ)) := by
        have h2 : H ^ ((12 / 5 : ℝ) * (1 - σ)) ≤ (2 * T) ^ ((12 / 5 : ℝ) * (1 - σ)) :=
          Real.rpow_le_rpow hHpos.le hHT (by linarith)
        rw [Real.mul_rpow (by norm_num) (by linarith)] at h2
        have h4 : (2 : ℝ) ^ ((12 / 5 : ℝ) * (1 - σ)) ≤ 8 := by
          calc (2 : ℝ) ^ ((12 / 5 : ℝ) * (1 - σ)) ≤ (2 : ℝ) ^ (3 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 8 := by norm_num
        exact h2.trans (mul_le_mul_of_nonneg_right h4 hpow_nn)
      by_cases hσ34 : 3 / 4 ≤ σ
      · have hh := hsh H σ hH hσ34 hσ1 (U j)
          (fun c hc => hr c (Finset.mem_filter.mp hc).1)
          (fun c hc => (Finset.mem_filter.mp hc).2.2.2)
          (fun c hc => by
            have hp : H / 2 = (2 : ℝ) ^ j := by dsimp [H]; rw [pow_succ]; ring
            rw [hp]; exact (Finset.mem_filter.mp hc).2.2.1)
        calc
          ((U j).card : ℝ) ≤ Ch * H ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log H) ^ 23 := hh
          _ ≤ Ch * (8 * T ^ ((12 / 5 : ℝ) * (1 - σ))) * (2 * Real.log T) ^ 23 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hHpow_125 hCh.le)
                (pow_le_pow_left₀ hLH0 hL_H 23) (by positivity) (by positivity)
          _ = E_hux * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 23 := by dsimp [E_hux]; ring
          _ ≤ Eshell * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 23 := by
              have hle : E_hux ≤ Eshell := le_max_right _ _
              gcongr
      · have hσle : σ ≤ 3 / 4 := le_of_not_ge hσ34
        have hVy_le : OAI.Ostmann.Vy σ ≤ (12 / 5 : ℝ) * (1 - σ) := by
          unfold OAI.Ostmann.Vy
          rw [div_le_iff₀ (by linarith : 0 < 2 - σ)]
          nlinarith
        have hHpow_Vy : H ^ OAI.Ostmann.Vy σ ≤ 8 * T ^ ((12 / 5 : ℝ) * (1 - σ)) :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hVy_le).trans hHpow_125
        by_cases hgapH : 1 / Real.log H ≤ σ - 1 / 2
        · have hσgt : 1 / 2 < σ := by
            have hLHp : 0 < Real.log H := hlog2.trans_le (Real.log_le_log (by norm_num) (by linarith))
            have : 0 < 1 / Real.log H := div_pos one_pos hLHp
            linarith
          have hh := hkk H σ hH hσgt hσ1 hgapH (U j)
            (fun c hc => hr c (Finset.mem_filter.mp hc).1)
            (fun c hc => (Finset.mem_filter.mp hc).2.2.2)
            (fun c hc => by
              have hp : H / 2 = (2 : ℝ) ^ j := by dsimp [H]; rw [pow_succ]; ring
              rw [hp]; exact (Finset.mem_filter.mp hc).2.2.1)
          have hr10 := hlog_raise 10 23 (by norm_num)
          calc
            ((U j).card : ℝ) ≤ C0 * H ^ OAI.Ostmann.Vy σ * (Real.log H) ^ 10 := hh
            _ ≤ C0 * (8 * T ^ ((12 / 5 : ℝ) * (1 - σ))) * (2 * Real.log T) ^ 10 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hHpow_Vy hC0.le)
                  (pow_le_pow_left₀ hLH0 hL_H 10) (by positivity) (by positivity)
            _ = (8 * 2 ^ 10 * C0) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 10 := by ring
            _ ≤ (8 * 2 ^ 10 * C0) * T ^ ((12 / 5 : ℝ) * (1 - σ)) *
                  ((Real.log 2)⁻¹ ^ 13 * (Real.log T) ^ 23) :=
                mul_le_mul_of_nonneg_left hr10 (by positivity)
            _ ≤ E_ing * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 23 := by
                have hCnear_nn : 0 ≤ Cnear := by dsimp [Cnear]; positivity
                dsimp [E_ing]
                nlinarith [mul_nonneg hpow_nn (pow_nonneg hL0 23)]
            _ ≤ Eshell * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 23 := by
                have hle : E_ing ≤ Eshell := le_max_left _ _
                gcongr
        · have hnearH : σ ≤ 1 / 2 + 1 / Real.log H := by linarith [not_le.mp hgapH]
          have hcount := Vam.Vdt H (by linarith) (U j)
            (fun c hc => hσ.trans (hr c (Finset.mem_filter.mp hc).1))
            (fun c hc => (Finset.mem_filter.mp hc).2.2.2)
          have hH_le := OAI.Ostmann.V1g7 H σ (by linarith) hσ hσ1 hnearH
          have hr1 := hlog_raise 1 23 (by norm_num)
          rw [pow_one] at hr1
          calc
            ((U j).card : ℝ) ≤ (39 / Real.log (14 / 13)) * H * Real.log H := hcount
            _ ≤ (39 / Real.log (14 / 13)) * (Real.exp 2 * (8 * T ^ ((12 / 5 : ℝ) * (1 - σ)))) *
                  (2 * Real.log T) := by
                apply mul_le_mul
                · apply mul_le_mul_of_nonneg_left _ (by positivity)
                  exact hH_le.trans (mul_le_mul_of_nonneg_left hHpow_Vy (Real.exp_pos 2).le)
                · exact hL_H
                · exact hLH0
                · positivity
            _ ≤ (39 / Real.log (14 / 13)) * (Real.exp 2 * (8 * T ^ ((12 / 5 : ℝ) * (1 - σ)))) *
                  (2 * ((Real.log 2)⁻¹ ^ 22 * (Real.log T) ^ 23)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr1 (by norm_num)) (by positivity)
            _ = Cnear * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 23 := by dsimp [Cnear]; ring
            _ ≤ E_ing * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 23 := by
                have hnn : 0 ≤ 8 * 2 ^ 10 * C0 * (Real.log 2)⁻¹ ^ 13 := by positivity
                dsimp [E_ing]; nlinarith [mul_nonneg hpow_nn (pow_nonneg hL0 23)]
            _ ≤ Eshell * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 23 := by
                have hle : E_ing ≤ Eshell := le_max_left _ _
                gcongr
    · have hu : U j = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro c hc; linarith [(Finset.mem_filter.mp hc).2.1, (Finset.mem_filter.mp hc).2.2.2]
      rw [hu, Finset.card_empty, Nat.cast_zero]
      have : 0 ≤ Eshell := (by dsimp [E_hux]; positivity : 0 ≤ E_hux).trans (le_max_right _ _)
      positivity
  have hEshell_nn : 0 ≤ Eshell := (by dsimp [E_hux]; positivity : 0 ≤ E_hux).trans (le_max_right _ _)
  have hsum : (∑ j ∈ Finset.range (J + 1), ((U j).card : ℝ)) ≤
      4 * Eshell * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 24 := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (J + 1), Eshell * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 23 :=
          Finset.sum_le_sum hblock
      _ = ((J + 1 : ℕ) : ℝ) * (Eshell * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 23) := by simp
      _ ≤ (4 * Real.log T) * (Eshell * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 23) := by
          push_cast; exact mul_le_mul_of_nonneg_right hJlog (by positivity)
      _ = 4 * Eshell * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 24 := by ring
  have h1_le : 1 ≤ (Real.log 2)⁻¹ ^ 25 * (T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 25) := by
    have hp : 1 ≤ T ^ ((12 / 5 : ℝ) * (1 - σ)) := Real.one_le_rpow (by linarith) (by linarith)
    have hl := hlog_raise 0 25 (by norm_num)
    simp only [pow_zero, Nat.sub_zero] at hl
    calc (1 : ℝ) ≤ (Real.log 2)⁻¹ ^ 25 * (Real.log T) ^ 25 := hl
      _ ≤ (Real.log 2)⁻¹ ^ 25 * (T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 25) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hp) (by positivity)
  have h24_25 : (Real.log T) ^ 24 ≤ (Real.log 2)⁻¹ * (Real.log T) ^ 25 := by
    simpa using hlog_raise 24 25 (by norm_num)
  calc
    (S.card : ℝ) ≤ Dlow + 4 * Eshell * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 24 :=
        hcard.trans (add_le_add hlow hsum)
    _ ≤ Dlow * ((Real.log 2)⁻¹ ^ 25 * (T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 25)) +
          4 * Eshell * T ^ ((12 / 5 : ℝ) * (1 - σ)) * ((Real.log 2)⁻¹ * (Real.log T) ^ 25) := by
        exact add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1_le (by dsimp [Dlow]; positivity))
          (mul_le_mul_of_nonneg_left h24_25 (by positivity))
    _ = Ctot * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 25 := by dsimp [Ctot]; ring

/-- Full Huxley 12/5 zero-density estimate for a fixed primitive character `χ` on `1/2 ≤ σ ≤ 1`, `2 ≤ T`. -/
theorem char_density_125 (χ : OAI.Ostmann.PrimitiveComplexCharacter) :
    ∃ C : ℝ, 0 < C ∧ ∀ T σ : ℝ, 2 ≤ T → 1 / 2 ≤ σ → σ ≤ 1 →
      ((OAI.Ostmann.V1 χ).count σ T : ℝ) ≤
        C * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 25 := by
  classical
  let q : ℕ := χ.modulus
  haveI : NeZero q := ⟨χ.positive.ne'⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast χ.positive
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨Cf, hCf, hV1f0⟩ := OAI.Ostmann.V1f0
  obtain ⟨CI, hCI, htypeI⟩ := huxley_typeI_34
  obtain ⟨CII, hCII, htypeII⟩ := huxley_typeII_34
  obtain ⟨C4_0, hC4_0, hV1dy⟩ := OAI.Ostmann.V1dy
  let Lq : ℝ := 1 + Real.log (q : ℝ) / Real.log 2
  have hLq_ge1 : 1 ≤ Lq := by
    have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
    dsimp [Lq]; linarith [div_nonneg this hlog2.le]
  have hlogqT (T : ℝ) (hT : 2 ≤ T) : Real.log ((q : ℝ) * T) ≤ Lq * Real.log T := by
    have hL2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    rw [Real.log_mul (by positivity) (by linarith)]
    have h1 : Real.log (q : ℝ) ≤ (Real.log (q : ℝ) / Real.log 2) * Real.log T := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left hL2 (Real.log_nonneg hq1)
    dsimp [Lq]; linarith
  -- Constant for 1/2 ≤ σ ≤ 3/4 from OAI.Ostmann.V1f0
  let C_ing : ℝ := Cf * (q : ℝ) ^ (3 : ℕ) * Lq ^ 13 * (Real.log 2)⁻¹ ^ 12
  -- Constant for 3/4 ≤ σ ≤ 1, 4096 ≤ T from Huxley Type I + Type II
  let C4 : ℝ := C4_0 * (q : ℝ) ^ 2 * Lq ^ 6
  have hC4 : 0 < C4 := by dsimp [C4]; positivity
  let Csep : ℝ := CI + CII * (C4 + 1)
  let C_hux : ℝ := (80 * Csep * Lq / Real.log (14 / 13)) * (Real.log 2)⁻¹ ^ 2
  -- Constant for 2 ≤ T < 4096 from Vn5
  let Dlow : ℝ := (32 / Real.log (14 / 13)) * (q : ℝ) ^ 2 * 4097 * Real.log ((q : ℝ) * 4098) * (Real.log 2)⁻¹ ^ 25
  have hDlow_nn : 0 ≤ Dlow := by
    have : 0 ≤ Real.log ((q : ℝ) * 4098) := Real.log_nonneg (by nlinarith)
    dsimp [Dlow]; positivity
  refine ⟨C_ing + C_hux + Dlow + 1, by dsimp [C_ing, C_hux]; positivity, ?_⟩
  intro T σ hT hσ hσ1
  have hL2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hL0 : 0 ≤ Real.log T := hlog2.le.trans hL2
  have hpow_nn : 0 ≤ T ^ ((12 / 5 : ℝ) * (1 - σ)) := by positivity
  have hlog_raise (a b : ℕ) (hab : a ≤ b) :
      (Real.log T) ^ a ≤ (Real.log 2)⁻¹ ^ (b - a) * (Real.log T) ^ b := by
    have hp := pow_le_pow_left₀ hlog2.le hL2 (b - a)
    calc (Real.log T) ^ a
        = (Real.log 2)⁻¹ ^ (b - a) * ((Real.log 2) ^ (b - a) * (Real.log T) ^ a) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hlog2.ne', one_pow, one_mul]
      _ ≤ (Real.log 2)⁻¹ ^ (b - a) * ((Real.log T) ^ (b - a) * (Real.log T) ^ a) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity)
      _ = (Real.log 2)⁻¹ ^ (b - a) * (Real.log T) ^ b := by
          rw [← pow_add, Nat.sub_add_cancel hab]
  by_cases hσ34 : σ ≤ 3 / 4
  · -- Range 1/2 ≤ σ ≤ 3/4: Ingham bound Vy σ ≤ (12/5)*(1 - σ)
    have hVy_le : OAI.Ostmann.Vy σ ≤ (12 / 5 : ℝ) * (1 - σ) := by
      unfold OAI.Ostmann.Vy
      rw [div_le_iff₀ (by linarith : 0 < 2 - σ)]
      nlinarith
    have hd := hV1f0 q χ.positive T σ hT hσ hσ1 {χ} (by simp [q])
    rw [Finset.sum_singleton] at hd
    have hqT_pow : ((q : ℝ) ^ 2 * T) ^ OAI.Ostmann.Vy σ ≤
        (q : ℝ) ^ (3 : ℕ) * T ^ ((12 / 5 : ℝ) * (1 - σ)) := by
      have hqpow : ((q : ℝ) ^ 2) ^ ((12 / 5 : ℝ) * (1 - σ)) ≤ (q : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast (q : ℝ) 2, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (q : ℝ) 3]
        exact Real.rpow_le_rpow_of_exponent_le hq1 (by push_cast; linarith)
      calc
        ((q : ℝ) ^ 2 * T) ^ OAI.Ostmann.Vy σ
            ≤ ((q : ℝ) ^ 2 * T) ^ ((12 / 5 : ℝ) * (1 - σ)) :=
              Real.rpow_le_rpow_of_exponent_le (by nlinarith) hVy_le
        _ = ((q : ℝ) ^ 2) ^ ((12 / 5 : ℝ) * (1 - σ)) * T ^ ((12 / 5 : ℝ) * (1 - σ)) :=
              Real.mul_rpow (by positivity) (by linarith)
        _ ≤ (q : ℝ) ^ (3 : ℕ) * T ^ ((12 / 5 : ℝ) * (1 - σ)) :=
              mul_le_mul_of_nonneg_right hqpow hpow_nn
    have hlog13 : (Real.log ((q : ℝ) * T)) ^ 13 ≤ Lq ^ 13 * ((Real.log 2)⁻¹ ^ 12 * (Real.log T) ^ 25) := by
      have h1 := pow_le_pow_left₀ (Real.log_nonneg (by nlinarith)) (hlogqT T hT) 13
      rw [mul_pow] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hlog_raise 13 25 (by norm_num)) (by positivity))
    calc
      ((OAI.Ostmann.V1 χ).count σ T : ℝ)
          ≤ Cf * ((q : ℝ) ^ 2 * T) ^ OAI.Ostmann.Vy σ * (Real.log ((q : ℝ) * T)) ^ 13 := hd
      _ ≤ Cf * ((q : ℝ) ^ (3 : ℕ) * T ^ ((12 / 5 : ℝ) * (1 - σ))) *
            (Lq ^ 13 * ((Real.log 2)⁻¹ ^ 12 * (Real.log T) ^ 25)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hqT_pow hCf.le) hlog13
            (pow_nonneg (Real.log_nonneg (by nlinarith)) 13) (by positivity)
      _ = C_ing * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 25 := by dsimp [C_ing]; ring
      _ ≤ (C_ing + C_hux + Dlow + 1) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 25 := by
          have h1 : 0 ≤ C_hux := by dsimp [C_hux]; positivity
          gcongr; linarith
  · have hσ34' : 3 / 4 ≤ σ := le_of_not_ge hσ34
    by_cases hT4096 : 4096 ≤ T
    · -- Range 3/4 ≤ σ ≤ 1, 4096 ≤ T: Huxley Type I + Type II + 10-coloring
      have hL1 : 1 ≤ Real.log T := by
        have h4096 : Real.log (4096 : ℝ) = 12 * Real.log 2 := by
          have h := Real.log_pow (2 : ℝ) 12; norm_num at h; exact h
        have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 4096) hT4096
        rw [h4096] at hle; linarith [Real.log_two_gt_d9]
      let S := OAI.Ostmann.V7x {χ} σ T
      let K := S.image OAI.Ostmann.Vkr
      let I := {k : OAI.Ostmann.Vzd // k ∈ K}
      have hex (k : I) : ∃ n : ℕ, (⟨k.val.1, n⟩ : OAI.Ostmann.Vem) ∈ S ∧
          ⌊((OAI.Ostmann.V1 k.val.1).zeros n).im⌋ = k.val.2 :=
        OAI.Ostmann.V1q7 S k.val k.property
      choose idx hidx using hex
      have hc_eq (k : I) : k.val.1 = χ := by
        have := ((OAI.Ostmann.V15p {χ} σ T ⟨k.val.1, idx k⟩).mp (hidx k).1).1
        exact Finset.mem_singleton.mp this
      let z : I → ℂ := fun k => (OAI.Ostmann.V1 χ).zeros (idx k)
      let t : I → ℝ := fun k => (z k).im / (2 * Real.pi)
      let β : I → ℝ := fun k => (z k).re
      have hdata (k : I) : |(z k).im| ≤ T ∧ σ ≤ β k ∧ ⌊(z k).im⌋ = k.val.2 := by
        have hd := (OAI.Ostmann.V15p {χ} σ T ⟨k.val.1, idx k⟩).mp (hidx k).1
        have hf := (hidx k).2
        have hce := hc_eq k
        dsimp only [z, β]
        rw [← hce]
        exact ⟨hd.2.1, hd.2.2, hf⟩
      have hz (k : I) : OAI.Ostmann.V0 (β k) (t k) = z k := by
        apply Complex.ext
        · simp [OAI.Ostmann.V0, β]
        · have him (a b : ℝ) : (OAI.Ostmann.V0 a b).im = 2 * Real.pi * b := by simp [OAI.Ostmann.V0]
          rw [him]; dsimp [t]; field_simp
      let color : I → ℤ := fun k => k.val.2 % 10
      let U : Finset I := Finset.univ
      let X : ℕ := ⌊T ^ (17 / 10 - 6 * σ / 5 : ℝ)⌋₊
      let Y : ℝ := T ^ (6 / 5 : ℝ)
      have hX_ge : 1 ≤ X := by
        dsimp [X]
        refine (Nat.le_floor_iff (by positivity)).mpr ?_
        calc (1 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
          _ ≤ T ^ (17 / 10 - 6 * σ / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hY4 : 4 ≤ Y := by
        dsimp [Y]
        calc (4 : ℝ) ≤ T ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
          _ ≤ T ^ (6 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hcount (j : ℤ) : ((U.filter fun k => color k = j).card : ℝ) ≤
          Csep * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 22 := by
        let R := U.filter fun k => color k = j
        have htR : ∀ k ∈ R, |t k| ≤ T := by
          intro k _; dsimp [t]
          rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          exact (div_le_self (abs_nonneg _) (by nlinarith [Real.pi_gt_three])).trans (hdata k).1
        have hsepR : ∀ k ∈ R, ∀ l ∈ R, k ≠ l → 1 ≤ |t k - t l| := by
          intro k hk l hl hne
          apply OAI.Ostmann.Vk9
          · rw [(hdata k).2.2, (hdata l).2.2]
            exact (Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hl).2.symm
          · rw [(hdata k).2.2, (hdata l).2.2]
            intro he; apply hne; apply Subtype.ext
            exact Sigma.ext ((hc_eq k).trans (hc_eq l).symm) (heq_of_eq he)
        let pI : I → Prop := fun k =>
          (1 / 8 : ℝ) ≤ ‖OAI.Ostmann.V3 (Finset.Icc 1 ⌊Y⌋₊)
            (OAI.Ostmann.V6 (OAI.Ostmann.V10 X Y) (β k)) χ.character (t k)‖
        let R1 := R.filter pI
        let R2 := R.filter (fun k => ¬pI k)
        have hR1 := htypeI q χ.character T σ hT4096 hσ34' hσ1 R1 t β
          (fun k hk => htR k (Finset.mem_filter.mp hk).1)
          (fun k hk l hl hij => hsepR k (Finset.mem_filter.mp hk).1 l (Finset.mem_filter.mp hl).1 hij)
          (fun k _ => ⟨(hdata k).2.1, ((OAI.Ostmann.V1 χ).in_strip (idx k)).2.le⟩)
          (fun k hk => (Finset.mem_filter.mp hk).2)
        have hR2_large (k : I) (hk : k ∈ R2) :
            (1 / 8 : ℝ) ≤ (16 * Y ^ (1 / 2 - σ) / (σ - 1 / 2)) *
              ∫ v, OAI.Ostmann.Vc (v - t k) * ‖χ.L (OAI.Ostmann.V0 (1 / 2) v)‖ *
                ‖OAI.Ostmann.V1u X χ.character (OAI.Ostmann.V0 (1 / 2) v)‖ := by
          obtain ⟨_hkR, hnotI⟩ := Finset.mem_filter.mp hk
          have hzk0 : χ.L (OAI.Ostmann.V0 (β k) (t k)) = 0 := by
            rw [hz k]; exact (OAI.Ostmann.V1 χ).actual_zero (idx k)
          have hdet := OAI.Ostmann.V1lz χ X hX_ge (OAI.Ostmann.V0 (β k) (t k))
            (by simp [OAI.Ostmann.V0]; linarith [(hdata k).2.1])
            (by simp [OAI.Ostmann.V0]; exact ((OAI.Ostmann.V1 χ).in_strip (idx k)).2.le)
            hzk0 Y hY4
          rcases hdet with hI | hII
          · rw [OAI.Ostmann.V1jd] at hI
            exact False.elim (hnotI hI)
          · rw [← OAI.Ostmann.Vh7 χ X (OAI.Ostmann.V0 (β k) (t k))
              (by simp [OAI.Ostmann.V0]; linarith [(hdata k).2.1])
              (by simp [OAI.Ostmann.V0]; exact ((OAI.Ostmann.V1 χ).in_strip (idx k)).2.le)
              hzk0 Y (by linarith)] at hII
            exact hII.trans (OAI.Ostmann.Vyp χ X σ (β k) (t k) (by linarith)
              (hdata k).2.1 ((OAI.Ostmann.V1 χ).in_strip (idx k)).2.le hzk0 Y (by linarith))
        obtain ⟨h4_int, h4_sum0⟩ := hV1dy q χ.positive T (by linarith) R2 (fun _ => χ) t
          (fun _ _ => le_rfl)
          (fun k hk => htR k (Finset.mem_filter.mp hk).1)
          (fun k hk l hl _ hij => hsepR k (Finset.mem_filter.mp hk).1 l (Finset.mem_filter.mp hl).1 hij)
        have h4_sum : (∑ k ∈ R2, ∫ v, OAI.Ostmann.Vc (v - t k) * ‖χ.L (OAI.Ostmann.V0 (1 / 2) v)‖ ^ 4) ≤
            C4 * T * (Real.log T) ^ 6 := by
          apply h4_sum0.trans
          have hlog6 := pow_le_pow_left₀ (Real.log_nonneg (by nlinarith)) (hlogqT T hT) 6
          rw [mul_pow] at hlog6
          calc C4_0 * ((q : ℝ) ^ 2 * T) * (Real.log ((q : ℝ) * T)) ^ 6
              ≤ C4_0 * ((q : ℝ) ^ 2 * T) * (Lq ^ 6 * (Real.log T) ^ 6) :=
                mul_le_mul_of_nonneg_left hlog6 (by positivity)
            _ = C4 * T * (Real.log T) ^ 6 := by dsimp [C4]; ring
        have hLcont : Continuous (fun v => ‖χ.L (OAI.Ostmann.V0 (1 / 2) v)‖) := by
          have hl : Continuous χ.L := continuous_iff_continuousAt.mpr fun z => (χ.V4s z).continuousAt
          have hV0c : Continuous (fun v : ℝ => OAI.Ostmann.V0 (1 / 2) v) := by
            unfold OAI.Ostmann.V0; exact continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
          exact (hl.comp hV0c).norm
        have hR2 := htypeII q χ.character T σ C4 hT4096 hσ34' hσ1 hC4
          (fun v => ‖χ.L (OAI.Ostmann.V0 (1 / 2) v)‖) hLcont (fun _ => norm_nonneg _)
          R2 t
          (fun k hk => htR k (Finset.mem_filter.mp hk).1)
          (fun k hk l hl hij => hsepR k (Finset.mem_filter.mp hk).1 l (Finset.mem_filter.mp hl).1 hij)
          h4_int h4_sum hR2_large
        have hR2' : (R2.card : ℝ) ≤ CII * (C4 + 1) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 22 :=
          hR2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by norm_num)) (by positivity))
        have hcard : (R.card : ℝ) = (R1.card : ℝ) + (R2.card : ℝ) := by
          exact_mod_cast (Finset.card_filter_add_card_filter_not (s := R) (p := pI)).symm
        rw [hcard]
        linarith [hR1, hR2', show CI * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 22 +
          CII * (C4 + 1) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 22 =
          Csep * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 22 by dsimp [Csep]; ring]
      have hcolors : U.card = ∑ j ∈ Finset.Ico (0 : ℤ) 10, (U.filter fun k => color k = j).card := by
        apply Finset.card_eq_sum_card_fiberwise
        intro k _
        exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
      have hK : (K.card : ℝ) ≤ 10 * (Csep * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 22) := by
        have heq : U.card = K.card := by simp [U, I]
        rw [← heq, hcolors, Nat.cast_sum]
        calc _ ≤ ∑ _j ∈ Finset.Ico (0 : ℤ) 10, Csep * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 22 :=
              Finset.sum_le_sum fun j _ => hcount j
          _ = _ := by norm_num
      have hS_eq : ((OAI.Ostmann.V1 χ).count σ T : ℝ) = (S.card : ℝ) := by
        have := OAI.Ostmann.V1q6 {χ} σ T
        rw [Finset.sum_singleton] at this
        exact this.symm
      rw [hS_eq]
      have hb := OAI.Ostmann.V1e3 q χ.positive T σ hT hσ {χ} (by simp [q])
      have hr23 := hlog_raise 23 25 (by norm_num)
      calc
        (S.card : ℝ) ≤ (K.card : ℝ) * ((8 / Real.log (14 / 13)) * Real.log ((q : ℝ) * T)) := hb
        _ ≤ (10 * (Csep * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 22)) *
              ((8 / Real.log (14 / 13)) * (Lq * Real.log T)) :=
            mul_le_mul hK (mul_le_mul_of_nonneg_left (hlogqT T hT) (by positivity))
              (mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith))) (by positivity)
        _ = (80 * Csep * Lq / Real.log (14 / 13)) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 23 := by ring
        _ ≤ (80 * Csep * Lq / Real.log (14 / 13)) * T ^ ((12 / 5 : ℝ) * (1 - σ)) *
              ((Real.log 2)⁻¹ ^ 2 * (Real.log T) ^ 25) :=
            mul_le_mul_of_nonneg_left hr23 (by positivity)
        _ = C_hux * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 25 := by dsimp [C_hux]; ring
        _ ≤ (C_ing + C_hux + Dlow + 1) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 25 := by
            have h1 : 0 ≤ C_ing := by dsimp [C_ing]; positivity
            gcongr; linarith
    · -- Range 2 ≤ T < 4096: bounded by constant Dlow
      have hTlt : T ≤ 4096 := le_of_not_ge hT4096
      have hord := OAI.Ostmann.Vn5 q χ.positive T (by linarith) σ {χ} (by simp [q])
      rw [Finset.sum_singleton] at hord
      have h1_le : 1 ≤ (Real.log 2)⁻¹ ^ 25 * (T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 25) := by
        have hp : 1 ≤ T ^ ((12 / 5 : ℝ) * (1 - σ)) := Real.one_le_rpow (by linarith) (by linarith)
        have hl := hlog_raise 0 25 (by norm_num)
        simp only [pow_zero, Nat.sub_zero] at hl
        exact hl.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hp) (by positivity))
      have hord_le : (32 / Real.log (14 / 13)) * (q : ℝ) ^ 2 * (T + 1) * Real.log ((q : ℝ) * (T + 2)) ≤
          (32 / Real.log (14 / 13)) * (q : ℝ) ^ 2 * 4097 * Real.log ((q : ℝ) * 4098) := by
        have hlog_le : Real.log ((q : ℝ) * (T + 2)) ≤ Real.log ((q : ℝ) * 4098) :=
          Real.log_le_log (by positivity) (by nlinarith)
        have hlog0 : 0 ≤ Real.log ((q : ℝ) * (T + 2)) := Real.log_nonneg (by nlinarith)
        gcongr; linarith
      calc
        ((OAI.Ostmann.V1 χ).count σ T : ℝ)
            ≤ (32 / Real.log (14 / 13)) * (q : ℝ) ^ 2 * 4097 * Real.log ((q : ℝ) * 4098) :=
              hord.trans hord_le
        _ ≤ ((32 / Real.log (14 / 13)) * (q : ℝ) ^ 2 * 4097 * Real.log ((q : ℝ) * 4098)) *
              ((Real.log 2)⁻¹ ^ 25 * (T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 25)) :=
            le_mul_of_one_le_right (mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith))) h1_le
        _ = Dlow * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 25 := by dsimp [Dlow]; ring
        _ ≤ (C_ing + C_hux + Dlow + 1) * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log T) ^ 25 := by
            have h1 : 0 ≤ C_ing := by dsimp [C_ing]; positivity
            have h2 : 0 ≤ C_hux := by dsimp [C_hux]; positivity
            gcongr; linarith

end HuxleyDensity125

/-! ### Section 3: Pointwise Short-Interval Primes in Arithmetic Progressions at Exponent `595/1000` -/

section PointwiseShortAP35

private lemma hasDerivAt_ofReal_cpow {t : ℝ} (ht : 0 < t) (ρ : ℂ) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ ρ) (ρ * (t : ℂ) ^ (ρ - 1)) t := by
  have hlog : HasDerivAt (fun x : ℝ => ((Real.log x : ℝ) : ℂ) * ρ)
      (((t⁻¹ : ℝ) : ℂ) * ρ) t :=
    ((Real.hasDerivAt_log ht.ne').ofReal_comp).mul_const ρ
  have hexp : HasDerivAt (fun x : ℝ => Complex.exp (((Real.log x : ℝ) : ℂ) * ρ))
      (Complex.exp (((Real.log t : ℝ) : ℂ) * ρ) * (((t⁻¹ : ℝ) : ℂ) * ρ)) t :=
    hlog.cexp
  have hloc : (fun x : ℝ => (x : ℂ) ^ ρ) =ᶠ[𝓝 t]
      (fun x : ℝ => Complex.exp (((Real.log x : ℝ) : ℂ) * ρ)) := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.ofReal_log hx.le]
  have hderiv_eq : Complex.exp (((Real.log t : ℝ) : ℂ) * ρ) * (((t⁻¹ : ℝ) : ℂ) * ρ) =
      ρ * (t : ℂ) ^ (ρ - 1) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
      Complex.ofReal_log ht.le, mul_sub, mul_one, Complex.exp_sub,
      Complex.exp_log (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.ofReal_inv, div_eq_mul_inv]
    ring
  rw [← hderiv_eq]
  exact hexp.congr_of_eventuallyEq hloc

private lemma continuousAt_ofReal_cpow {t : ℝ} (ht : 0 < t) (ρ : ℂ) :
    ContinuousAt (fun x : ℝ => (x : ℂ) ^ ρ) t :=
  (hasDerivAt_ofReal_cpow ht ρ).continuousAt

private lemma norm_Ve_le_mul_rpow {u h : ℝ} {ρ : ℂ}
    (hu : 0 < u) (hh : 0 ≤ h) (hρ0 : 0 < ρ.re) (hρ1 : ρ.re ≤ 1) :
    ‖V1e.Ve u h ρ‖ ≤ h * u ^ (ρ.re - 1) := by
  have hρne : ρ ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hρ0; exact lt_irrefl 0 hρ0
  have hderiv : ∀ t ∈ Set.uIcc u (u + h),
      HasDerivAt (fun x : ℝ => (x : ℂ) ^ ρ) (ρ * (t : ℂ) ^ (ρ - 1)) t := by
    intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
    exact hasDerivAt_ofReal_cpow (lt_of_lt_of_le hu ht.1) ρ
  have hcont : ContinuousOn (fun t : ℝ => ρ * (t : ℂ) ^ (ρ - 1)) (Set.uIcc u (u + h)) := by
    intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
    exact (continuousAt_const.mul
      (continuousAt_ofReal_cpow (lt_of_lt_of_le hu ht.1) (ρ - 1))).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hVe : V1e.Ve u h ρ = ∫ t in u..(u + h), (t : ℂ) ^ (ρ - 1) := by
    unfold V1e.Ve; rw [← hftc, intervalIntegral.integral_const_mul, mul_div_cancel_left₀ _ hρne]
  rw [hVe]
  have hnorm_le : ∀ t ∈ Set.uIoc u (u + h), ‖(t : ℂ) ^ (ρ - 1)‖ ≤ u ^ (ρ.re - 1) := by
    intro t ht; rw [Set.uIoc_of_le (by linarith)] at ht
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le hu ht.1.le)]
    simp only [Complex.sub_re, Complex.one_re]
    exact Real.rpow_le_rpow_of_nonpos hu ht.1.le (by linarith)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_le
  rw [add_sub_cancel_left, abs_of_nonneg hh] at hb
  exact hb.trans_eq (by ring)

private lemma norm_V3q_Ve_small {y h δ : ℝ} {ρ : ℂ}
    (hδ : 0 < δ) (hyδ : 0 < y - δ) (hh : 0 ≤ h) (hρ0 : 0 < ρ.re) (hρ1 : ρ.re ≤ 1) :
    ‖V6i.V3q (fun u => V1e.Ve u h ρ) δ y‖ ≤ h * (y - δ) ^ (ρ.re - 1) := by
  unfold V6i.V3q
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  have hle : ∀ u ∈ Set.uIoc (y - δ) y, ‖V1e.Ve u h ρ‖ ≤ h * (y - δ) ^ (ρ.re - 1) := by
    intro u hu; rw [Set.uIoc_of_le (by linarith)] at hu
    exact (norm_Ve_le_mul_rpow (lt_of_lt_of_le hyδ hu.1.le) hh hρ0 hρ1).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hyδ hu.1.le (by linarith)) hh)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
  rw [sub_sub_cancel, abs_of_pos hδ] at hint
  calc
    δ⁻¹ * ‖∫ u in (y - δ)..y, V1e.Ve u h ρ‖
        ≤ δ⁻¹ * (h * (y - δ) ^ (ρ.re - 1) * δ) :=
      mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hδ.le)
    _ = h * (y - δ) ^ (ρ.re - 1) := by field_simp

private lemma norm_V3q_Ve_medium {y h δ : ℝ} {ρ : ℂ}
    (hδ : 0 < δ) (hyδ : 0 < y - δ) (hh : 0 ≤ h) (hρ0 : 0 < ρ.re) (him : 0 < |ρ.im|) :
    ‖V6i.V3q (fun u => V1e.Ve u h ρ) δ y‖ ≤ 2 * (y + h) ^ ρ.re / |ρ.im| := by
  unfold V6i.V3q
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  have hle : ∀ u ∈ Set.uIoc (y - δ) y, ‖V1e.Ve u h ρ‖ ≤ 2 * (y + h) ^ ρ.re / |ρ.im| := by
    intro u hu; rw [Set.uIoc_of_le (by linarith)] at hu
    have hupos : 0 < u := lt_of_lt_of_le hyδ hu.1.le
    have huhpos : 0 < u + h := by linarith
    unfold V1e.Ve; rw [norm_div]
    have hnum : ‖((u + h : ℝ) : ℂ) ^ ρ - (u : ℂ) ^ ρ‖ ≤ 2 * (y + h) ^ ρ.re := by
      calc ‖((u + h : ℝ) : ℂ) ^ ρ - (u : ℂ) ^ ρ‖
          ≤ ‖((u + h : ℝ) : ℂ) ^ ρ‖ + ‖(u : ℂ) ^ ρ‖ := norm_sub_le _ _
        _ = (u + h) ^ ρ.re + u ^ ρ.re := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos huhpos, Complex.norm_cpow_eq_rpow_re_of_pos hupos]
        _ ≤ (y + h) ^ ρ.re + (y + h) ^ ρ.re := by
            exact add_le_add (Real.rpow_le_rpow huhpos.le (by linarith [hu.2]) hρ0.le)
              (Real.rpow_le_rpow hupos.le (by linarith [hu.2]) hρ0.le)
        _ = 2 * (y + h) ^ ρ.re := by ring
    have hyh0 : 0 ≤ y + h := by linarith
    exact (div_le_div_of_nonneg_right hnum (norm_nonneg ρ)).trans
      (div_le_div_of_nonneg_left (by positivity) him (Complex.abs_im_le_norm ρ))
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
  rw [sub_sub_cancel, abs_of_pos hδ] at hint
  calc
    δ⁻¹ * ‖∫ u in (y - δ)..y, V1e.Ve u h ρ‖
        ≤ δ⁻¹ * (2 * (y + h) ^ ρ.re / |ρ.im| * δ) :=
      mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hδ.le)
    _ = 2 * (y + h) ^ ρ.re / |ρ.im| := by field_simp

private lemma integral_ofReal_cpow {a b : ℝ} {ρ : ℂ}
    (ha : 0 < a) (hab : a ≤ b) (hρ0 : 0 < ρ.re) :
    (∫ u in a..b, (u : ℂ) ^ ρ) = ((b : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)) / (ρ + 1) := by
  have hne : ρ + 1 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => (x : ℂ) ^ (ρ + 1) / (ρ + 1)) ((u : ℂ) ^ ρ) u := by
    intro u hu; rw [Set.uIcc_of_le hab] at hu
    have hcomp := hasDerivAt_ofReal_cpow (lt_of_lt_of_le ha hu.1) (ρ + 1)
    rw [add_sub_cancel_right] at hcomp
    have hdiv := hcomp.div_const (ρ + 1)
    rwa [mul_div_cancel_left₀ _ hne] at hdiv
  have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) ^ ρ) (Set.uIcc a b) := by
    intro u hu; rw [Set.uIcc_of_le hab] at hu
    exact (continuousAt_ofReal_cpow (lt_of_lt_of_le ha hu.1) ρ).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable, sub_div]

private lemma norm_V3q_Ve_large {y h δ : ℝ} {ρ : ℂ}
    (hδ : 0 < δ) (hyδ : 0 < y - δ) (hh : 0 ≤ h) (hρ0 : 0 < ρ.re) (him : 0 < |ρ.im|) :
    ‖V6i.V3q (fun u => V1e.Ve u h ρ) δ y‖ ≤ 4 * (y + h) ^ (ρ.re + 1) / (δ * |ρ.im| ^ 2) := by
  have hyhδ : 0 < y - δ + h := by linarith
  have hρne : ρ ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hρ0; exact lt_irrefl 0 hρ0
  have hρ1ne : ρ + 1 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hcont1 : ContinuousOn (fun u : ℝ => ((u + h : ℝ) : ℂ) ^ ρ) (Set.uIcc (y - δ) y) := by
    intro u hu; rw [Set.uIcc_of_le (by linarith)] at hu
    exact ((continuousAt_ofReal_cpow (by linarith [hu.1]) ρ).comp
      (f := fun x : ℝ => x + h) (continuous_id.add continuous_const).continuousAt).continuousWithinAt
  have hcont2 : ContinuousOn (fun u : ℝ => (u : ℂ) ^ ρ) (Set.uIcc (y - δ) y) := by
    intro u hu; rw [Set.uIcc_of_le (by linarith)] at hu
    exact (continuousAt_ofReal_cpow (lt_of_lt_of_le hyδ hu.1) ρ).continuousWithinAt
  have hint_shift :
      (∫ u in (y - δ)..y, ((u + h : ℝ) : ℂ) ^ ρ) =
        (((y + h : ℝ) : ℂ) ^ (ρ + 1) - ((y - δ + h : ℝ) : ℂ) ^ (ρ + 1)) / (ρ + 1) := by
    rw [intervalIntegral.integral_comp_add_right (fun x : ℝ => (x : ℂ) ^ ρ) h]
    exact integral_ofReal_cpow hyhδ (by linarith) hρ0
  have hint_plain :
      (∫ u in (y - δ)..y, (u : ℂ) ^ ρ) =
        ((y : ℂ) ^ (ρ + 1) - ((y - δ : ℝ) : ℂ) ^ (ρ + 1)) / (ρ + 1) :=
    integral_ofReal_cpow hyδ (by linarith) hρ0
  have heq :
      V6i.V3q (fun u => V1e.Ve u h ρ) δ y =
        (δ : ℂ)⁻¹ *
          ((((y + h : ℝ) : ℂ) ^ (ρ + 1) - ((y - δ + h : ℝ) : ℂ) ^ (ρ + 1)) -
            ((y : ℂ) ^ (ρ + 1) - ((y - δ : ℝ) : ℂ) ^ (ρ + 1))) /
          (ρ * (ρ + 1)) := by
    unfold V6i.V3q V1e.Ve
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable,
      hint_shift, hint_plain]
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    field_simp
  rw [heq, norm_div, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  have hterm (z : ℝ) (hz0 : 0 < z) (hzle : z ≤ y + h) :
      ‖(z : ℂ) ^ (ρ + 1)‖ ≤ (y + h) ^ (ρ.re + 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hz0]
    simp only [Complex.add_re, Complex.one_re]
    exact Real.rpow_le_rpow hz0.le hzle (by linarith)
  have hnum :
      ‖(((y + h : ℝ) : ℂ) ^ (ρ + 1) - ((y - δ + h : ℝ) : ℂ) ^ (ρ + 1)) -
          ((y : ℂ) ^ (ρ + 1) - ((y - δ : ℝ) : ℂ) ^ (ρ + 1))‖ ≤
        4 * (y + h) ^ (ρ.re + 1) := by
    have h1 := norm_sub_le (((y + h : ℝ) : ℂ) ^ (ρ + 1)) (((y - δ + h : ℝ) : ℂ) ^ (ρ + 1))
    have h2 := norm_sub_le ((y : ℂ) ^ (ρ + 1)) (((y - δ : ℝ) : ℂ) ^ (ρ + 1))
    have h0 := norm_sub_le
      (((y + h : ℝ) : ℂ) ^ (ρ + 1) - ((y - δ + h : ℝ) : ℂ) ^ (ρ + 1))
      ((y : ℂ) ^ (ρ + 1) - ((y - δ : ℝ) : ℂ) ^ (ρ + 1))
    linarith [hterm (y + h) (by linarith) le_rfl, hterm (y - δ + h) hyhδ (by linarith),
      hterm y (by linarith) (by linarith), hterm (y - δ) hyδ (by linarith)]
  have hden : |ρ.im| ^ 2 ≤ ‖ρ * (ρ + 1)‖ := by
    rw [norm_mul, sq]
    have h1 : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have h2 : |ρ.im| ≤ ‖ρ + 1‖ := by
      have him1 : (ρ + 1).im = ρ.im := by simp
      simpa only [him1] using Complex.abs_im_le_norm (ρ + 1)
    exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  have hyh0 : 0 ≤ y + h := by linarith
  have hres := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hδ.le)) (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos him) hden)
  exact hres.trans_eq (by field_simp)

private lemma norm_V3q_sum_Ve_le {ι : Type*} (S : Finset ι) (ρ : ι → ℂ)
    {y h δ : ℝ} (hδ : 0 < δ) (hyδ : 0 < y - δ) (hh : 0 ≤ h) :
    ‖V6i.V3q (fun u => ∑ i ∈ S, V1e.Ve u h (ρ i)) δ y‖ ≤
      ∑ i ∈ S, ‖V6i.V3q (fun u => V1e.Ve u h (ρ i)) δ y‖ := by
  have hint (i : ι) (_hi : i ∈ S) :
      IntervalIntegrable (fun u => V1e.Ve u h (ρ i)) volume (y - δ) y := by
    have hcont : ContinuousOn (fun u => V1e.Ve u h (ρ i)) (Set.uIcc (y - δ) y) := by
      intro u hu; rw [Set.uIcc_of_le (by linarith)] at hu
      have hpos : 0 < u := lt_of_lt_of_le hyδ hu.1
      have hc1 : ContinuousAt (fun x : ℝ => ((x + h : ℝ) : ℂ) ^ (ρ i)) u :=
        (continuousAt_ofReal_cpow (by linarith) (ρ i)).comp
          (f := fun x : ℝ => x + h) (continuous_id.add continuous_const).continuousAt
      exact ((hc1.sub (continuousAt_ofReal_cpow hpos (ρ i))).div_const (ρ i)).continuousWithinAt
    exact hcont.intervalIntegrable
  unfold V6i.V3q
  rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  exact norm_sum_le _ _

private lemma eventually_polylog_le_rpow (C : ℝ) (k : ℕ) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ X : ℝ in atTop, C * (Real.log X) ^ k ≤ X ^ α := by
  have h1 : Tendsto (fun X : ℝ => (Real.log X) ^ k / X ^ α) atTop (𝓝 0) := by
    have ht := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hα).tendsto_div_nhds_zero
    exact ht.congr' (by
      filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (0 : ℝ)] with X _
      rw [Real.rpow_natCast])
  have h2 : Tendsto (fun X : ℝ => C * ((Real.log X) ^ k / X ^ α)) atTop (𝓝 0) := by
    simpa [mul_zero] using h1.const_mul C
  filter_upwards [h2.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop (0 : ℝ)]
    with X hlt hXp
  exact (div_le_one (Real.rpow_pos_of_pos hXp α)).mp (by rw [mul_div_assoc]; exact hlt.le)

/-- Strip discretization for `∑ i ∈ S, X ^ (β i - 1)` under a `(12/5)*(1-σ)` zero-density bound. -/
private lemma strip_sum_rpow_125 {ι : Type*} (S : Finset ι) (β : ι → ℝ)
    (X B_base N₀ δ : ℝ)
    (hX : Real.exp 1 ≤ X) (hB : 1 ≤ B_base) (hN₀ : 0 ≤ N₀)
    (hδ0 : 0 ≤ δ) (_hδhalf : δ ≤ 1 / 2)
    (hβ : ∀ i ∈ S, 1 / 2 ≤ β i ∧ β i ≤ 1 - δ)
    (hdens : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 1 - δ →
      ((S.filter (fun i => σ ≤ β i)).card : ℝ) ≤ N₀ * B_base ^ ((12 / 5 : ℝ) * (1 - σ))) :
    (∑ i ∈ S, X ^ (β i - 1)) ≤
      3 * (1 + Real.log X) * N₀ *
        max ((B_base ^ (12 / 5 : ℝ) / X) ^ δ) ((B_base ^ (12 / 5 : ℝ) / X) ^ (1 / 2 : ℝ)) := by
  classical
  have hXpos : 0 < X := (Real.exp_pos 1).trans_le hX
  have hL1 : 1 ≤ Real.log X := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hX
  have hLpos : 0 < Real.log X := by linarith
  let M : ℕ := ⌊Real.log X⌋₊ + 1
  have hMpos : 0 < M := Nat.succ_pos _
  have hL_lt_M : Real.log X < (M : ℝ) := by dsimp [M]; push_cast; exact Nat.lt_floor_add_one (Real.log X)
  have hM_le : (M : ℝ) ≤ 1 + Real.log X := by
    dsimp [M]; push_cast; linarith [Nat.floor_le hLpos.le]
  let σpt : ℕ → ℝ := fun j => 1 / 2 + (j : ℝ) / (2 * (M : ℝ))
  let cell : ℕ → Finset ι := fun j =>
    S.filter (fun i => σpt j ≤ β i ∧ if j + 1 = M then β i ≤ 1 else β i < σpt (j + 1))
  have hcover : S ⊆ (Finset.range M).biUnion cell := by
    intro i hi
    have hbi := hβ i hi
    let k0 : ℕ := ⌊(β i - 1 / 2) * (2 * (M : ℝ))⌋₊
    let j : ℕ := min (M - 1) k0
    have hjM : j < M := by dsimp [j]; omega
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjM, Finset.mem_filter.mpr ⟨hi, ?_, ?_⟩⟩
    · have hjle : (j : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast Nat.min_le_right (M - 1) k0
      have hk0le : (k0 : ℝ) ≤ (β i - 1 / 2) * (2 * (M : ℝ)) :=
        Nat.floor_le (mul_nonneg (by linarith [hbi.1]) (by positivity))
      dsimp [σpt]
      have hdiv : (j : ℝ) / (2 * (M : ℝ)) ≤ β i - 1 / 2 :=
        (div_le_iff₀ (by positivity)).mpr (hjle.trans hk0le)
      linarith
    · split_ifs with hlast
      · linarith [hbi.2]
      · have hjk : j = k0 := by dsimp [j] at hlast ⊢; omega
        rw [hjk]
        have hlt : (β i - 1 / 2) * (2 * (M : ℝ)) < (k0 : ℝ) + 1 := Nat.lt_floor_add_one _
        dsimp [σpt]; push_cast
        have hdiv : β i - 1 / 2 < ((k0 : ℝ) + 1) / (2 * (M : ℝ)) :=
          (lt_div_iff₀ (by positivity)).mpr hlt
        linarith
  let a : ℝ := B_base ^ (12 / 5 : ℝ) / X
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hcell_bound (j : ℕ) (_hj : j ∈ Finset.range M) :
      (∑ i ∈ cell j, X ^ (β i - 1)) ≤ 3 * N₀ * max (a ^ δ) (a ^ (1 / 2 : ℝ)) := by
    by_cases hemp : (cell j).Nonempty
    · obtain ⟨i0, hi0⟩ := hemp
      have hσlo : 1 / 2 ≤ σpt j := by dsimp [σpt]; linarith [show (0 : ℝ) ≤ (j : ℝ) / (2 * (M : ℝ)) by positivity]
      have hσhi : σpt j ≤ 1 - δ := (Finset.mem_filter.mp hi0).2.1.trans (hβ i0 (Finset.mem_filter.mp hi0).1).2
      have hXstep : X ^ (1 / (2 * (M : ℝ))) ≤ 3 := by
        calc
          X ^ (1 / (2 * (M : ℝ))) ≤ X ^ (1 / (2 * Real.log X)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Real.exp_one_gt_d9])
              (one_div_le_one_div_of_le (by positivity) (by linarith))
          _ = Real.exp (Real.log X * (1 / (2 * Real.log X))) := Real.rpow_def_of_pos hXpos _
          _ = Real.exp (1 / 2) := by congr 1; field_simp
          _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
          _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have hterm (i : ι) (hi : i ∈ cell j) : X ^ (β i - 1) ≤ 3 * X ^ (σpt j - 1) := by
        have hbi_le : β i ≤ σpt j + 1 / (2 * (M : ℝ)) := by
          have h2 := (Finset.mem_filter.mp hi).2.2
          split_ifs at h2 with hlast
          · have : σpt j + 1 / (2 * (M : ℝ)) = 1 := by
              dsimp [σpt]
              have hM_eq : (j : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hlast
              field_simp; linarith
            linarith
          · have : σpt (j + 1) = σpt j + 1 / (2 * (M : ℝ)) := by dsimp [σpt]; push_cast; ring
            linarith
        calc
          X ^ (β i - 1) ≤ X ^ ((σpt j - 1) + 1 / (2 * (M : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Real.exp_one_gt_d9]) (by linarith)
          _ = X ^ (σpt j - 1) * X ^ (1 / (2 * (M : ℝ))) := Real.rpow_add hXpos _ _
          _ ≤ X ^ (σpt j - 1) * 3 := mul_le_mul_of_nonneg_left hXstep (by positivity)
          _ = 3 * X ^ (σpt j - 1) := by ring
      have hcard_j : ((cell j).card : ℝ) ≤ N₀ * B_base ^ ((12 / 5 : ℝ) * (1 - σpt j)) := by
        have hsub : cell j ⊆ S.filter (fun i => σpt j ≤ β i) := fun i hi =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.1⟩
        exact (by exact_mod_cast Finset.card_le_card hsub : ((cell j).card : ℝ) ≤ _).trans
          (hdens (σpt j) hσlo hσhi)
      have hcomb : B_base ^ ((12 / 5 : ℝ) * (1 - σpt j)) * X ^ (σpt j - 1) = a ^ (1 - σpt j) := by
        dsimp [a]
        rw [Real.div_rpow (by positivity) hXpos.le, ← Real.rpow_mul (by positivity),
          show σpt j - 1 = -(1 - σpt j) by ring, Real.rpow_neg hXpos.le, ← div_eq_mul_inv]
      have ha_t : a ^ (1 - σpt j) ≤ max (a ^ δ) (a ^ (1 / 2 : ℝ)) := by
        by_cases ha1 : 1 ≤ a
        · exact (Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge ha_pos (le_of_not_ge ha1) (by linarith)).trans (le_max_left _ _)
      calc
        (∑ i ∈ cell j, X ^ (β i - 1)) ≤ ∑ _i ∈ cell j, (3 * X ^ (σpt j - 1)) := Finset.sum_le_sum hterm
        _ = ((cell j).card : ℝ) * (3 * X ^ (σpt j - 1)) := by simp
        _ ≤ (N₀ * B_base ^ ((12 / 5 : ℝ) * (1 - σpt j))) * (3 * X ^ (σpt j - 1)) :=
            mul_le_mul_of_nonneg_right hcard_j (by positivity)
        _ = 3 * N₀ * (B_base ^ ((12 / 5 : ℝ) * (1 - σpt j)) * X ^ (σpt j - 1)) := by ring
        _ = 3 * N₀ * a ^ (1 - σpt j) := by rw [hcomb]
        _ ≤ 3 * N₀ * max (a ^ δ) (a ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left ha_t (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty]
      have : 0 ≤ max (a ^ δ) (a ^ (1 / 2 : ℝ)) := (Real.rpow_nonneg ha_pos.le δ).trans (le_max_left _ _)
      positivity
  have hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) cell := by
    intro j1 hj1 j2 hj2 hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    have hj1' : j1 < M := Finset.mem_range.mp hj1
    have hj2' : j2 < M := Finset.mem_range.mp hj2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hne1 : j1 + 1 ≠ M := by omega
      have h1' : β i < σpt (j1 + 1) := by simpa [hne1] using h1.2
      have hle : σpt (j1 + 1) ≤ σpt j2 := by
        dsimp [σpt]
        have hcast : ((j1 + 1 : ℕ) : ℝ) ≤ (j2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        gcongr
      linarith [h2.1]
    · have hne2 : j2 + 1 ≠ M := by omega
      have h2' : β i < σpt (j2 + 1) := by simpa [hne2] using h2.2
      have hle : σpt (j2 + 1) ≤ σpt j1 := by
        dsimp [σpt]
        have hcast : ((j2 + 1 : ℕ) : ℝ) ≤ (j1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        gcongr
      linarith [h1.1]
  have hmax_nn : 0 ≤ max (a ^ δ) (a ^ (1 / 2 : ℝ)) := (Real.rpow_nonneg ha_pos.le δ).trans (le_max_left _ _)
  calc
    (∑ i ∈ S, X ^ (β i - 1))
        ≤ ∑ i ∈ (Finset.range M).biUnion cell, X ^ (β i - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
    _ = ∑ j ∈ Finset.range M, ∑ i ∈ cell j, X ^ (β i - 1) := Finset.sum_biUnion hdisj
    _ ≤ ∑ _j ∈ Finset.range M, (3 * N₀ * max (a ^ δ) (a ^ (1 / 2 : ℝ))) := Finset.sum_le_sum hcell_bound
    _ = (M : ℝ) * (3 * N₀ * max (a ^ δ) (a ^ (1 / 2 : ℝ))) := by simp
    _ ≤ (1 + Real.log X) * (3 * N₀ * max (a ^ δ) (a ^ (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right hM_le (by positivity)
    _ = 3 * (1 + Real.log X) * N₀ * max (a ^ δ) (a ^ (1 / 2 : ℝ)) := by ring

/-- Abstract smoothed zero-sum bound at exponent `595/1000` under a `(12/5)*(1-σ)` zero-density bound. -/
private lemma zero_sum_bound_125 (Q : ℝ) (hQ1 : 1 ≤ Q) (C₀ : ℕ) (K₀ K₁ : ℝ)
    (hK₀ : 0 < K₀) (hK₁ : 0 < K₁) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ X y h : ℝ, X₀ ≤ X →
      X / 4 ≤ y → y ≤ X → X ^ (595 / 1000 : ℝ) ≤ h → h ≤ X / 2 →
      ∀ {ι : Type*} (S : Finset ι) (ρ : ι → ℂ),
      (∀ i ∈ S, 0 < (ρ i).re ∧ (ρ i).re < 1) →
      (∀ i ∈ S, |(ρ i).im| ≤ X ^ (82 / 100 : ℝ)) →
      (∀ i ∈ S, (ρ i).re ≤ 1 - V1l.V2j (100 * (C₀ + 40)) X) →
      (∀ t : ℝ, 2 ≤ t →
        ((S.filter (fun i => |(ρ i).im| ≤ t)).card : ℝ) ≤
          K₀ * (t + 1) * Real.log (Q * (t + 2))) →
      (∀ t σ : ℝ, 2 ≤ t → 1 / 2 ≤ σ → σ ≤ 1 →
        ((S.filter (fun i => |(ρ i).im| ≤ t ∧ σ ≤ (ρ i).re)).card : ℝ) ≤
          K₁ * t ^ ((12 / 5 : ℝ) * (1 - σ)) * (Real.log t) ^ 25) →
      (∑ i ∈ S, ‖V6i.V3q (fun u => V1e.Ve u h (ρ i)) (X ^ (59 / 100 : ℝ)) y‖) ≤
        h / (4 * (Real.log X) ^ C₀) := by
  let A₀ : ℕ := 100 * (C₀ + 40)
  have hev_log_big := Real.tendsto_log_atTop.eventually_ge_atTop (4 : ℝ)
  have hev_vk := V1l.Vgn A₀
  have hev_δ : ∀ᶠ X : ℝ in atTop, 8 * X ^ (59 / 100 : ℝ) ≤ X := by
    filter_upwards [eventually_polylog_le_rpow 8 0 (by norm_num : (0 : ℝ) < 41 / 100),
      eventually_gt_atTop (0 : ℝ)] with X hX hXp
    simp only [pow_zero, mul_one] at hX
    calc 8 * X ^ (59 / 100 : ℝ) ≤ X ^ (41 / 100 : ℝ) * X ^ (59 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right hX (by positivity)
      _ = X := by rw [← Real.rpow_add hXp]; norm_num
  have hev_Q : ∀ᶠ X : ℝ in atTop, Q * (2 * X ^ (82 / 100 : ℝ) + 2) ≤ X ^ 2 := by
    filter_upwards [eventually_polylog_le_rpow (4 * Q) 0 (by norm_num : (0 : ℝ) < 1),
      eventually_ge_atTop (2 : ℝ)] with X hX hX2
    simp only [pow_zero, mul_one, Real.rpow_one] at hX
    have h82 : X ^ (82 / 100 : ℝ) ≤ X :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (82 / 100 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])
    nlinarith
  have hev_B1 : ∀ᶠ X : ℝ in atTop,
      16 * (24 * K₀ * Real.log (4 * Q) * (Real.log X) ^ C₀) ≤ (Real.log X) ^ (3 * (A₀ + 14)) := by
    have hlog4Q_nn : 0 ≤ Real.log (4 * Q) := Real.log_nonneg (by linarith)
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop
        (max 1 (16 * (24 * K₀ * Real.log (4 * Q) + 1)))] with X hX
    have hL1 : 1 ≤ Real.log X := (le_max_left _ _).trans hX
    have hLc : 16 * (24 * K₀ * Real.log (4 * Q) + 1) ≤ Real.log X := (le_max_right _ _).trans hX
    calc 16 * (24 * K₀ * Real.log (4 * Q) * (Real.log X) ^ C₀)
        ≤ (Real.log X) * (Real.log X) ^ C₀ := by
          have : 16 * (24 * K₀ * Real.log (4 * Q)) ≤ Real.log X := by linarith
          calc _ = (16 * (24 * K₀ * Real.log (4 * Q))) * (Real.log X) ^ C₀ := by ring
            _ ≤ (Real.log X) * (Real.log X) ^ C₀ := mul_le_mul_of_nonneg_right this (by positivity)
      _ = (Real.log X) ^ (C₀ + 1) := by rw [← pow_succ']
      _ ≤ (Real.log X) ^ (3 * (A₀ + 14)) := pow_le_pow_right₀ hL1 (by dsimp [A₀]; omega)
  have hev_B2 : ∀ᶠ X : ℝ in atTop,
      16 * (256 * K₀ * (Real.log X) ^ (C₀ + 2)) ≤ X ^ (95 / 1000 : ℝ) := by
    filter_upwards [eventually_polylog_le_rpow (16 * (256 * K₀)) (C₀ + 2) (by norm_num : (0 : ℝ) < 95 / 1000)]
      with X hX; linarith [hX]
  have hev_B3 : ∀ᶠ X : ℝ in atTop,
      16 * (256 * K₁ * (Real.log X) ^ (C₀ + 27)) ≤ (Real.log X) ^ (3 * (C₀ + 40)) := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (16 * (256 * K₁)))] with X hX
    have hL1 : 1 ≤ Real.log X := (le_max_left _ _).trans hX
    have hLc : 16 * (256 * K₁) ≤ Real.log X := (le_max_right _ _).trans hX
    calc 16 * (256 * K₁ * (Real.log X) ^ (C₀ + 27))
        = (16 * (256 * K₁)) * (Real.log X) ^ (C₀ + 27) := by ring
      _ ≤ (Real.log X) * (Real.log X) ^ (C₀ + 27) := mul_le_mul_of_nonneg_right hLc (by positivity)
      _ = (Real.log X) ^ (C₀ + 28) := by rw [← pow_succ']
      _ ≤ (Real.log X) ^ (3 * (C₀ + 40)) := pow_le_pow_right₀ hL1 (by omega)
  have hev_B4 : ∀ᶠ X : ℝ in atTop,
      16 * (1536 * 2 ^ 25 * K₁ * (Real.log X) ^ (C₀ + 27)) ≤ X ^ (5 / 1000 : ℝ) := by
    filter_upwards [eventually_polylog_le_rpow (16 * (1536 * 2 ^ 25 * K₁)) (C₀ + 27)
        (by norm_num : (0 : ℝ) < 5 / 1000)] with X hX; linarith [hX]
  have hall := ((((((hev_log_big.and hev_vk).and hev_δ).and hev_Q).and hev_B1).and hev_B2).and hev_B3).and hev_B4
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hall
  refine ⟨max X₀ (max 16 (Real.exp 4)), le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
  intro X y h hX hy_lo hy_hi hh_lo hh_hi ι S ρ hstrip hheight hvk htriv hdens
  classical
  have hXX₀ : X₀ ≤ X := (le_max_left _ _).trans hX
  have hX16 : 16 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXe4 : Real.exp 4 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hXp : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hXe1 : Real.exp 1 ≤ X := (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 4)).trans hXe4
  obtain ⟨⟨⟨⟨⟨⟨⟨hL4, ⟨_, _, hvk0, hvkhalf⟩⟩, hδ8⟩, hQ_bd⟩, hB1X⟩, hB2X⟩, hB3X⟩, hB4X⟩ := hX₀ X hXX₀
  have hLpos : 0 < Real.log X := by linarith
  let δsm : ℝ := X ^ (59 / 100 : ℝ)
  have hδpos : 0 < δsm := Real.rpow_pos_of_pos hXp _
  have hyδ_ge : X / 8 ≤ y - δsm := by dsimp [δsm]; linarith
  have hyδ_pos : 0 < y - δsm := by linarith
  have hyh_le : y + h ≤ 2 * X := by linarith
  have hhp : 0 < h := (Real.rpow_pos_of_pos hXp _).trans_le hh_lo
  have hU_ge : 2 ≤ X ^ (82 / 100 : ℝ) := by
    have h1 : (2 : ℝ) ≤ (16 : ℝ) ^ (82 / 100 : ℝ) := by
      calc (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (16 : ℝ) ^ (82 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact h1.trans (Real.rpow_le_rpow (by norm_num) hX16 (by norm_num))
  obtain ⟨J, _hJlo, hJhi, hJlog⟩ := Vio.V1vr (X ^ (82 / 100 : ℝ)) hU_ge
  have hJ_le : ((J + 1 : ℕ) : ℝ) ≤ 4 * Real.log X := by
    have hlogU : Real.log (X ^ (82 / 100 : ℝ)) = (82 / 100 : ℝ) * Real.log X := Real.log_rpow hXp _
    push_cast; linarith [hJlog, hlogU]
  let term : ι → ℝ := fun i => ‖V6i.V3q (fun u => V1e.Ve u h (ρ i)) δsm y‖
  have hterm_nn : ∀ i, 0 ≤ term i := fun _ => norm_nonneg _
  have hvk_full : X ^ (-V1l.V2j A₀ X) = ((Real.log X) ^ (3 * (A₀ + 14)))⁻¹ := by
    have h1 := V1l.V20i A₀ (show 1 < X by linarith)
    calc X ^ (-V1l.V2j A₀ X) = X ^ ((-V1l.V2j A₀ X / 3) * (3 : ℕ)) := by congr 1; push_cast; ring
      _ = (X ^ (-V1l.V2j A₀ X / 3)) ^ (3 : ℕ) := Real.rpow_mul_natCast hXp.le _ 3
      _ = (((Real.log X) ^ (A₀ + 14))⁻¹) ^ 3 := by rw [h1]
      _ = ((Real.log X) ^ (3 * (A₀ + 14)))⁻¹ := by rw [inv_pow, ← pow_mul, Nat.mul_comm (A₀ + 14) 3]
  have hvk_hun : X ^ (-V1l.V2j A₀ X / 100) ≤ ((Real.log X) ^ (3 * (C₀ + 40)))⁻¹ := by
    have hloglog_nn : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by linarith)
    have hexp_le : -V1l.V2j A₀ X / 100 ≤
        -((3 * (C₀ + 40) : ℕ) : ℝ) * Real.log (Real.log X) / Real.log X := by
      unfold V1l.V2j; dsimp [A₀]
      have hnum : ((3 * (C₀ + 40) : ℕ) : ℝ) * 100 ≤ (3 * (100 * (C₀ + 40) + 14 : ℕ) : ℝ) := by
        push_cast; linarith
      have hm := mul_le_mul_of_nonneg_right hnum hloglog_nn
      rw [neg_div, div_div, ← neg_div]
      apply (div_le_div_iff₀ (by positivity) hLpos).mpr
      nlinarith only [hm, hLpos]
    calc X ^ (-V1l.V2j A₀ X / 100)
        ≤ X ^ (-((3 * (C₀ + 40) : ℕ) : ℝ) * Real.log (Real.log X) / Real.log X) :=
          Real.rpow_le_rpow_of_exponent_le hX1 hexp_le
      _ = (Real.log X) ^ (-((3 * (C₀ + 40) : ℕ) : ℝ)) := by
          rw [Real.rpow_def_of_pos hXp, Real.rpow_def_of_pos hLpos]; congr 1; field_simp
      _ = ((Real.log X) ^ (3 * (C₀ + 40)))⁻¹ := by rw [Real.rpow_neg hLpos.le, Real.rpow_natCast]
  -- Partition S into S_low (|Im| ≤ 2), S_left (|Im| > 2, Re < 1/2), S_right (|Im| > 2, Re ≥ 1/2)
  let S_low := S.filter (fun i => |(ρ i).im| ≤ 2)
  let S_left := S.filter (fun i => 2 < |(ρ i).im| ∧ (ρ i).re < 1 / 2)
  let S_right := S.filter (fun i => 2 < |(ρ i).im| ∧ 1 / 2 ≤ (ρ i).re)
  have hpart : S ⊆ S_low ∪ (S_left ∪ S_right) := by
    intro i hi
    by_cases h1 : |(ρ i).im| ≤ 2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h1⟩)
    · by_cases h2 : (ρ i).re < 1 / 2
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, lt_of_not_ge h1, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, lt_of_not_ge h1, le_of_not_gt h2⟩))
  -- Dyadic shells on (2, U]
  let shell (F : Finset ι) (j : ℕ) : Finset ι :=
    F.filter (fun i => (2 : ℝ) ^ j < |(ρ i).im| ∧ |(ρ i).im| ≤ (2 : ℝ) ^ (j + 1))
  have hshell_cov (F : Finset ι) (hFsub : F ⊆ S) (hF2 : ∀ i ∈ F, 2 < |(ρ i).im|) :
      F ⊆ (Finset.range (J + 1)).biUnion (shell F) := by
    intro i hi
    have hgt2 := hF2 i hi
    have hleU := hheight i (hFsub hi)
    obtain ⟨j, hjlo, hjhi⟩ := exists_nat_pow_near (by linarith : (1 : ℝ) ≤ |(ρ i).im|) (by norm_num : (1 : ℝ) < 2)
    by_cases heq : (2 : ℝ) ^ j = |(ρ i).im|
    · have hj1 : 1 ≤ j := by
        by_contra h0; have : j = 0 := by omega
        subst this; simp at heq; linarith
      have hjm1 : j - 1 < J + 1 := by
        have h1 : (2 : ℝ) ^ j < (2 : ℝ) ^ (J + 1) := by linarith
        have hjlt : j < J + 1 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h1
        omega
      refine Finset.mem_biUnion.mpr ⟨j - 1, Finset.mem_range.mpr hjm1, Finset.mem_filter.mpr ⟨hi, ?_, ?_⟩⟩
      · rw [← heq]; exact pow_lt_pow_right₀ (by norm_num) (by omega)
      · rw [show j - 1 + 1 = j by omega, heq]
    · have hstrict : (2 : ℝ) ^ j < |(ρ i).im| := lt_of_le_of_ne hjlo heq
      have hjlt : j < J + 1 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (hjlo.trans hleU |>.trans_lt hJhi)
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjlt, Finset.mem_filter.mpr ⟨hi, hstrict, hjhi.le⟩⟩
  have hshell_disj (F : Finset ι) : Set.PairwiseDisjoint (Finset.range (J + 1) : Set ℕ) (shell F) := by
    intro j1 _ j2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro i h1 h2
    have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (2 : ℝ) ^ (j1 + 1) ≤ (2 : ℝ) ^ j2 := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
      linarith
    · have : (2 : ℝ) ^ (j2 + 1) ≤ (2 : ℝ) ^ j1 := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
      linarith
  -- Helper: small bound term i ≤ 8 * h * X^(β i - 1)
  have hsmall_term (i : ι) (hi : i ∈ S) : term i ≤ 8 * h * X ^ ((ρ i).re - 1) := by
    have hs := hstrip i hi
    have h1 := norm_V3q_Ve_small hδpos hyδ_pos hhp.le hs.1 hs.2.le
    have h2 : (y - δsm) ^ ((ρ i).re - 1) ≤ (X / 8) ^ ((ρ i).re - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hyδ_ge (by linarith)
    have h3 : (X / 8) ^ ((ρ i).re - 1) ≤ 8 * X ^ ((ρ i).re - 1) := by
      rw [Real.div_rpow hXp.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
      have h8 : (8 : ℝ) ^ (-((ρ i).re - 1)) ≤ 8 := by
        calc (8 : ℝ) ^ (-((ρ i).re - 1)) ≤ (8 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 8 := Real.rpow_one 8
      nlinarith [Real.rpow_nonneg hXp.le ((ρ i).re - 1)]
    calc term i ≤ h * (y - δsm) ^ ((ρ i).re - 1) := h1
      _ ≤ h * (8 * X ^ ((ρ i).re - 1)) := mul_le_mul_of_nonneg_left (h2.trans h3) hhp.le
      _ = 8 * h * X ^ ((ρ i).re - 1) := by ring
  -- Part 1: S_low
  have hS_low : (∑ i ∈ S_low, term i) ≤ h / (16 * (Real.log X) ^ C₀) := by
    have hterm_low (i : ι) (hi : i ∈ S_low) : term i ≤ 8 * h * ((Real.log X) ^ (3 * (A₀ + 14)))⁻¹ := by
      have hiS := (Finset.mem_filter.mp hi).1
      have h1 := hsmall_term i hiS
      have h2 : X ^ ((ρ i).re - 1) ≤ X ^ (-V1l.V2j A₀ X) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [hvk i hiS])
      rw [hvk_full] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hcard_low : (S_low.card : ℝ) ≤ 3 * K₀ * Real.log (4 * Q) := by
      have h := htriv 2 le_rfl
      convert h using 1; ring
    have hlog4Q_nn : 0 ≤ Real.log (4 * Q) := Real.log_nonneg (by linarith)
    calc (∑ i ∈ S_low, term i)
        ≤ ∑ _i ∈ S_low, (8 * h * ((Real.log X) ^ (3 * (A₀ + 14)))⁻¹) := Finset.sum_le_sum hterm_low
      _ = (S_low.card : ℝ) * (8 * h * ((Real.log X) ^ (3 * (A₀ + 14)))⁻¹) := by simp
      _ ≤ (3 * K₀ * Real.log (4 * Q)) * (8 * h * ((Real.log X) ^ (3 * (A₀ + 14)))⁻¹) :=
          mul_le_mul_of_nonneg_right hcard_low (by positivity)
      _ = h * (24 * K₀ * Real.log (4 * Q) / (Real.log X) ^ (3 * (A₀ + 14))) := by rw [div_eq_mul_inv]; ring
      _ ≤ h * (1 / (16 * (Real.log X) ^ C₀)) := by
          apply mul_le_mul_of_nonneg_left _ hhp.le
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [hB1X]
      _ = h / (16 * (Real.log X) ^ C₀) := by ring
  -- Part 2: S_left
  have hS_left : (∑ i ∈ S_left, term i) ≤ h / (16 * (Real.log X) ^ C₀) := by
    have hsh (j : ℕ) (hj : j ∈ Finset.range (J + 1)) :
        (∑ i ∈ shell S_left j, term i) ≤ 64 * K₀ * X ^ (1 / 2 : ℝ) * Real.log X := by
      by_cases hemp : (shell S_left j).Nonempty
      · let T := (2 : ℝ) ^ (j + 1)
        have hj_le : j ≤ J := by have := Finset.mem_range.mp hj; omega
        have hT_ge2 : 2 ≤ T := by
          dsimp [T]; calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
            _ ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hT_le2U : T ≤ 2 * X ^ (82 / 100 : ℝ) := by
          dsimp [T]; rw [pow_succ]
          have : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) hj_le
          linarith [_hJlo]
        have hterm_sh (i : ι) (hi : i ∈ shell S_left j) : term i ≤ 8 * X ^ (1 / 2 : ℝ) / T := by
          have hiL := (Finset.mem_filter.mp hi).1
          have hiS := (Finset.mem_filter.mp hiL).1
          have hre_lt := (Finset.mem_filter.mp hiL).2.2
          have him_lo := (Finset.mem_filter.mp hi).2.1
          have hT2 : T / 2 = (2 : ℝ) ^ j := by dsimp [T]; rw [pow_succ]; ring
          have him_ge : T / 2 ≤ |(ρ i).im| := by linarith
          have hmed := norm_V3q_Ve_medium hδpos hyδ_pos hhp.le (hstrip i hiS).1 (by linarith)
          have hnum : (y + h) ^ (ρ i).re ≤ 2 * X ^ (1 / 2 : ℝ) := by
            calc (y + h) ^ (ρ i).re ≤ (2 * X) ^ (ρ i).re :=
                  Real.rpow_le_rpow (by linarith) hyh_le (hstrip i hiS).1.le
              _ ≤ (2 * X) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hre_lt.le
              _ = (2 : ℝ) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hXp.le
              _ ≤ 2 * X ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right
                  ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans (by norm_num))
                  (by positivity)
          calc term i ≤ 2 * (y + h) ^ (ρ i).re / |(ρ i).im| := hmed
            _ ≤ 2 * (2 * X ^ (1 / 2 : ℝ)) / (T / 2) :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by norm_num)) (by positivity) him_ge
            _ = 8 * X ^ (1 / 2 : ℝ) / T := by field_simp; ring
        have hcard_sh : ((shell S_left j).card : ℝ) ≤ 8 * K₀ * T * Real.log X := by
          have hsub : shell S_left j ⊆ S.filter (fun i => |(ρ i).im| ≤ T) := fun i hi =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1, (Finset.mem_filter.mp hi).2.2⟩
          have h1 : ((shell S_left j).card : ℝ) ≤ K₀ * (T + 1) * Real.log (Q * (T + 2)) :=
            (by exact_mod_cast Finset.card_le_card hsub : ((shell S_left j).card : ℝ) ≤ _).trans (htriv T hT_ge2)
          have hlogQ : Real.log (Q * (T + 2)) ≤ 2 * Real.log X := by
            have hle : Q * (T + 2) ≤ X ^ 2 :=
              (mul_le_mul_of_nonneg_left (by linarith [hT_le2U] : T + 2 ≤ 2 * X ^ (82 / 100 : ℝ) + 2) (by linarith)).trans hQ_bd
            have h := Real.log_le_log (by positivity) hle
            rw [Real.log_pow X 2] at h; norm_num at h; exact h
          have hT1 : T + 1 ≤ 2 * T := by linarith
          have hlogQ_nn : 0 ≤ Real.log (Q * (T + 2)) :=
            Real.log_nonneg (one_le_mul_of_one_le_of_one_le hQ1 (by linarith [hT_ge2]))
          calc ((shell S_left j).card : ℝ) ≤ K₀ * (T + 1) * Real.log (Q * (T + 2)) := h1
            _ ≤ K₀ * (2 * T) * (2 * Real.log X) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hT1 hK₀.le) hlogQ hlogQ_nn (by positivity)
            _ ≤ 8 * K₀ * T * Real.log X := by
                have hnn : 0 ≤ K₀ * T * Real.log X := mul_nonneg (mul_nonneg hK₀.le (by linarith [hT_ge2])) hLpos.le
                linarith
        calc (∑ i ∈ shell S_left j, term i)
            ≤ ∑ _i ∈ shell S_left j, (8 * X ^ (1 / 2 : ℝ) / T) := Finset.sum_le_sum hterm_sh
          _ = ((shell S_left j).card : ℝ) * (8 * X ^ (1 / 2 : ℝ) / T) := by simp
          _ ≤ (8 * K₀ * T * Real.log X) * (8 * X ^ (1 / 2 : ℝ) / T) :=
              mul_le_mul_of_nonneg_right hcard_sh (by positivity)
          _ = 64 * K₀ * X ^ (1 / 2 : ℝ) * Real.log X := by field_simp [show T ≠ 0 by linarith]; ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty]; positivity
    have hcov := hshell_cov S_left (Finset.filter_subset _ _) (fun i hi => (Finset.mem_filter.mp hi).2.1)
    calc (∑ i ∈ S_left, term i)
        ≤ ∑ i ∈ (Finset.range (J + 1)).biUnion (shell S_left), term i :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => hterm_nn _
      _ = ∑ j ∈ Finset.range (J + 1), ∑ i ∈ shell S_left j, term i := Finset.sum_biUnion (hshell_disj S_left)
      _ ≤ ∑ _j ∈ Finset.range (J + 1), (64 * K₀ * X ^ (1 / 2 : ℝ) * Real.log X) := Finset.sum_le_sum hsh
      _ = ((J + 1 : ℕ) : ℝ) * (64 * K₀ * X ^ (1 / 2 : ℝ) * Real.log X) := by simp
      _ ≤ (4 * Real.log X) * (64 * K₀ * X ^ (1 / 2 : ℝ) * Real.log X) :=
          mul_le_mul_of_nonneg_right hJ_le (by positivity)
      _ = 256 * K₀ * (Real.log X) ^ 2 * X ^ (1 / 2 : ℝ) := by ring
      _ ≤ X ^ (595 / 1000 : ℝ) / (16 * (Real.log X) ^ C₀) := by
          rw [le_div_iff₀ (by positivity)]
          have hm := mul_le_mul_of_nonneg_right hB2X (by positivity : 0 ≤ X ^ (1 / 2 : ℝ))
          have hexp : X ^ (95 / 1000 : ℝ) * X ^ (1 / 2 : ℝ) = X ^ (595 / 1000 : ℝ) := by
            rw [← Real.rpow_add hXp]; norm_num
          rw [hexp] at hm
          convert hm using 1; rw [pow_add]; ring
      _ ≤ h / (16 * (Real.log X) ^ C₀) := div_le_div_of_nonneg_right hh_lo (by positivity)
  -- Part 3: S_right split into R1 (T ≤ X^(41/100)) and R2 (X^(41/100) < T)
  have hS_right : (∑ i ∈ S_right, term i) ≤ 2 * (h / (16 * (Real.log X) ^ C₀)) := by
    let R1 := (Finset.range (J + 1)).filter (fun j => (2 : ℝ) ^ (j + 1) ≤ X ^ (41 / 100 : ℝ))
    let R2 := (Finset.range (J + 1)).filter (fun j => X ^ (41 / 100 : ℝ) < (2 : ℝ) ^ (j + 1))
    have hRcov : Finset.range (J + 1) ⊆ R1 ∪ R2 := by
      intro j hj; by_cases h1 : (2 : ℝ) ^ (j + 1) ≤ X ^ (41 / 100 : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, lt_of_not_ge h1⟩)
    have hRdisj : Disjoint R1 R2 := by
      rw [Finset.disjoint_left]; intro j h1 h2; linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hR1 : (∑ j ∈ R1, ∑ i ∈ shell S_right j, term i) ≤ h / (16 * (Real.log X) ^ C₀) := by
      have hsh (j : ℕ) (hj : j ∈ R1) :
          (∑ i ∈ shell S_right j, term i) ≤
            64 * K₁ * h * (Real.log X) ^ 26 * ((Real.log X) ^ (3 * (C₀ + 40)))⁻¹ := by
        let T := (2 : ℝ) ^ (j + 1)
        have hT2 : 2 ≤ T := by
          dsimp [T]; calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
            _ ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hT41 : T ≤ X ^ (41 / 100 : ℝ) := (Finset.mem_filter.mp hj).2
        have hlogT : Real.log T ≤ Real.log X :=
          Real.log_le_log (by linarith) (hT41.trans ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (41 / 100 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])))
        have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith [hT2])
        have hstrip_j := strip_sum_rpow_125 (shell S_right j) (fun i => (ρ i).re)
          X T (K₁ * (Real.log T) ^ 25) (V1l.V2j A₀ X) hXe1 (by linarith)
          (mul_nonneg hK₁.le (pow_nonneg hlogT_nn 25)) hvk0 hvkhalf
          (fun i hi => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.2,
            hvk i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1⟩)
          (fun σ hσ hσδ => by
            have hsub : (shell S_right j).filter (fun i => σ ≤ (ρ i).re) ⊆
                S.filter (fun i => |(ρ i).im| ≤ T ∧ σ ≤ (ρ i).re) := fun i hi =>
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).1,
                (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.2, (Finset.mem_filter.mp hi).2⟩
            have hd := hdens T σ hT2 hσ (by linarith)
            have hcard : (((shell S_right j).filter (fun i => σ ≤ (ρ i).re)).card : ℝ) ≤
                ((S.filter (fun i => |(ρ i).im| ≤ T ∧ σ ≤ (ρ i).re)).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card hsub)
            exact hcard.trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hd))
        have ha_le : T ^ (12 / 5 : ℝ) / X ≤ X ^ (-(1 / 100 : ℝ)) := by
          calc T ^ (12 / 5 : ℝ) / X ≤ (X ^ (41 / 100 : ℝ)) ^ (12 / 5 : ℝ) / X :=
                div_le_div_of_nonneg_right (Real.rpow_le_rpow (by linarith) hT41 (by norm_num)) hXp.le
            _ = X ^ ((41 / 100 : ℝ) * (12 / 5) - 1) := by
                rw [← Real.rpow_mul hXp.le]; conv_lhs => rhs; rw [← Real.rpow_one X]
                rw [← Real.rpow_sub hXp]
            _ ≤ X ^ (-(1 / 100 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        have ha_lt1 : T ^ (12 / 5 : ℝ) / X ≤ 1 := ha_le.trans (Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num))
        have hmax_le : max ((T ^ (12 / 5 : ℝ) / X) ^ V1l.V2j A₀ X) ((T ^ (12 / 5 : ℝ) / X) ^ (1 / 2 : ℝ)) ≤
            ((Real.log X) ^ (3 * (C₀ + 40)))⁻¹ := by
          apply max_le
          · calc (T ^ (12 / 5 : ℝ) / X) ^ V1l.V2j A₀ X ≤ (X ^ (-(1 / 100 : ℝ))) ^ V1l.V2j A₀ X :=
                  Real.rpow_le_rpow (by positivity) ha_le hvk0
              _ = X ^ (-V1l.V2j A₀ X / 100) := by rw [← Real.rpow_mul hXp.le]; congr 1; ring
              _ ≤ ((Real.log X) ^ (3 * (C₀ + 40)))⁻¹ := hvk_hun
          · calc (T ^ (12 / 5 : ℝ) / X) ^ (1 / 2 : ℝ) ≤ (T ^ (12 / 5 : ℝ) / X) ^ V1l.V2j A₀ X :=
                  Real.rpow_le_rpow_of_exponent_ge (by positivity) ha_lt1 hvkhalf
              _ ≤ (X ^ (-(1 / 100 : ℝ))) ^ V1l.V2j A₀ X := Real.rpow_le_rpow (by positivity) ha_le hvk0
              _ = X ^ (-V1l.V2j A₀ X / 100) := by rw [← Real.rpow_mul hXp.le]; congr 1; ring
              _ ≤ ((Real.log X) ^ (3 * (C₀ + 40)))⁻¹ := hvk_hun
        have hlog25 : (Real.log T) ^ 25 ≤ (Real.log X) ^ 25 :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogT 25
        calc (∑ i ∈ shell S_right j, term i)
            ≤ ∑ i ∈ shell S_right j, (8 * h * X ^ ((ρ i).re - 1)) :=
              Finset.sum_le_sum fun i hi => hsmall_term i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
          _ = 8 * h * ∑ i ∈ shell S_right j, X ^ ((ρ i).re - 1) := by rw [← Finset.mul_sum]
          _ ≤ 8 * h * (3 * (1 + Real.log X) * (K₁ * (Real.log T) ^ 25) *
                max ((T ^ (12 / 5 : ℝ) / X) ^ V1l.V2j A₀ X) ((T ^ (12 / 5 : ℝ) / X) ^ (1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hstrip_j (by positivity)
          _ ≤ 8 * h * (3 * (2 * Real.log X) * (K₁ * (Real.log X) ^ 25) * ((Real.log X) ^ (3 * (C₀ + 40)))⁻¹) := by
              have h1L : 1 + Real.log X ≤ 2 * Real.log X := by linarith
              have hmax_nn : 0 ≤ max ((T ^ (12 / 5 : ℝ) / X) ^ V1l.V2j A₀ X) ((T ^ (12 / 5 : ℝ) / X) ^ (1 / 2 : ℝ)) :=
                (Real.rpow_nonneg (by positivity) _).trans (le_max_left _ _)
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul
                (mul_le_mul (mul_le_mul_of_nonneg_left h1L (by norm_num))
                  (mul_le_mul_of_nonneg_left hlog25 hK₁.le)
                  (mul_nonneg hK₁.le (pow_nonneg hlogT_nn 25)) (by positivity))
                hmax_le hmax_nn (by positivity)
          _ = 48 * K₁ * h * (Real.log X) ^ 26 * ((Real.log X) ^ (3 * (C₀ + 40)))⁻¹ := by ring
          _ ≤ 64 * K₁ * h * (Real.log X) ^ 26 * ((Real.log X) ^ (3 * (C₀ + 40)))⁻¹ := by
              have : 0 ≤ K₁ * h * (Real.log X) ^ 26 * ((Real.log X) ^ (3 * (C₀ + 40)))⁻¹ := by positivity
              linarith
      have hcard_R1 : (R1.card : ℝ) ≤ 4 * Real.log X :=
        (by exact_mod_cast ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range (J + 1))) :
          (R1.card : ℝ) ≤ ((J + 1 : ℕ) : ℝ)).trans hJ_le
      calc (∑ j ∈ R1, ∑ i ∈ shell S_right j, term i)
          ≤ ∑ _j ∈ R1, (64 * K₁ * h * (Real.log X) ^ 26 * ((Real.log X) ^ (3 * (C₀ + 40)))⁻¹) :=
            Finset.sum_le_sum hsh
        _ = (R1.card : ℝ) * (64 * K₁ * h * (Real.log X) ^ 26 * ((Real.log X) ^ (3 * (C₀ + 40)))⁻¹) := by simp
        _ ≤ (4 * Real.log X) * (64 * K₁ * h * (Real.log X) ^ 26 * ((Real.log X) ^ (3 * (C₀ + 40)))⁻¹) :=
            mul_le_mul_of_nonneg_right hcard_R1 (by positivity)
        _ = h * (256 * K₁ * (Real.log X) ^ 27 / (Real.log X) ^ (3 * (C₀ + 40))) := by rw [div_eq_mul_inv]; ring
        _ ≤ h * (1 / (16 * (Real.log X) ^ C₀)) := by
            apply mul_le_mul_of_nonneg_left _ hhp.le
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h1 : 256 * K₁ * (Real.log X) ^ 27 * (16 * (Real.log X) ^ C₀) =
                16 * (256 * K₁ * (Real.log X) ^ (C₀ + 27)) := by rw [pow_add]; ring
            linarith [hB3X, h1]
        _ = h / (16 * (Real.log X) ^ C₀) := by ring
    have hR2 : (∑ j ∈ R2, ∑ i ∈ shell S_right j, term i) ≤ h / (16 * (Real.log X) ^ C₀) := by
      have hsh (j : ℕ) (hj : j ∈ R2) :
          (∑ i ∈ shell S_right j, term i) ≤
            384 * 2 ^ 25 * K₁ * (Real.log X) ^ 26 * X ^ (59 / 100 : ℝ) := by
        let T := (2 : ℝ) ^ (j + 1)
        have hj_le : j ≤ J := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
        have hT2 : 2 ≤ T := by
          dsimp [T]; calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
            _ ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hT41 : X ^ (41 / 100 : ℝ) < T := (Finset.mem_filter.mp hj).2
        have hT_le2U : T ≤ 2 * X ^ (82 / 100 : ℝ) := by
          dsimp [T]; rw [pow_succ]
          have : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) hj_le
          linarith [_hJlo]
        have hlogT : Real.log T ≤ 2 * Real.log X := by
          have hTleX2 : T ≤ X ^ 2 := by
            have h1 : 2 * X ^ (82 / 100 : ℝ) ≤ X ^ 2 := by
              have h82 : X ^ (82 / 100 : ℝ) ≤ X :=
                (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (82 / 100 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])
              calc 2 * X ^ (82 / 100 : ℝ) ≤ 2 * X := by linarith
                _ ≤ X * X := mul_le_mul_of_nonneg_right (by linarith [hX16]) hXp.le
                _ = X ^ 2 := (sq X).symm
            exact hT_le2U.trans h1
          have h := Real.log_le_log (by linarith [hT2]) hTleX2
          rw [Real.log_pow X 2] at h; norm_num at h; exact h
        have hterm_lg (i : ι) (hi : i ∈ shell S_right j) :
            term i ≤ 64 * (X ^ (141 / 100 : ℝ) / T ^ 2) * X ^ ((ρ i).re - 1) := by
          have hiR := (Finset.mem_filter.mp hi).1
          have hiS := (Finset.mem_filter.mp hiR).1
          have hs := hstrip i hiS
          have hT2eq : T / 2 = (2 : ℝ) ^ j := by dsimp [T]; rw [pow_succ]; ring
          have him_ge : T / 2 ≤ |(ρ i).im| := by linarith [(Finset.mem_filter.mp hi).2.1]
          have hlg := norm_V3q_Ve_large hδpos hyδ_pos hhp.le hs.1 (by linarith)
          have hnum : (y + h) ^ ((ρ i).re + 1) ≤ 4 * X ^ 2 * X ^ ((ρ i).re - 1) := by
            calc (y + h) ^ ((ρ i).re + 1) ≤ (2 * X) ^ ((ρ i).re + 1) :=
                  Real.rpow_le_rpow (by linarith) hyh_le (by linarith)
              _ = (2 : ℝ) ^ ((ρ i).re + 1) * X ^ ((ρ i).re + 1) := Real.mul_rpow (by norm_num) hXp.le
              _ ≤ 4 * X ^ ((ρ i).re + 1) := mul_le_mul_of_nonneg_right
                  ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : (ρ i).re + 1 ≤ 2)).trans (by norm_num))
                  (by positivity)
              _ = 4 * X ^ 2 * X ^ ((ρ i).re - 1) := by
                  rw [← Real.rpow_natCast X 2, mul_assoc, ← Real.rpow_add hXp]; congr 2; push_cast; ring
          have hden : (T / 2) ^ 2 ≤ |(ρ i).im| ^ 2 := pow_le_pow_left₀ (by positivity) him_ge 2
          calc term i ≤ 4 * (y + h) ^ ((ρ i).re + 1) / (δsm * |(ρ i).im| ^ 2) := hlg
            _ ≤ 4 * (4 * X ^ 2 * X ^ ((ρ i).re - 1)) / (δsm * (T / 2) ^ 2) :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by norm_num))
                  (by positivity) (mul_le_mul_of_nonneg_left hden hδpos.le)
            _ = 64 * (X ^ 2 / δsm / T ^ 2) * X ^ ((ρ i).re - 1) := by ring
            _ = 64 * (X ^ (141 / 100 : ℝ) / T ^ 2) * X ^ ((ρ i).re - 1) := by
                dsimp [δsm]
                rw [← Real.rpow_natCast X 2, ← Real.rpow_sub hXp]; norm_num
        have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith [hT2])
        have hstrip_j := strip_sum_rpow_125 (shell S_right j) (fun i => (ρ i).re)
          X T (K₁ * (Real.log T) ^ 25) 0 hXe1 (by linarith)
          (mul_nonneg hK₁.le (pow_nonneg hlogT_nn 25)) le_rfl (by norm_num)
          (fun i hi => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.2,
            by linarith [(hstrip i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).2]⟩)
          (fun σ hσ hσ1 => by
            have hsub : (shell S_right j).filter (fun i => σ ≤ (ρ i).re) ⊆
                S.filter (fun i => |(ρ i).im| ≤ T ∧ σ ≤ (ρ i).re) := fun i hi =>
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).1,
                (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.2, (Finset.mem_filter.mp hi).2⟩
            have hd := hdens T σ hT2 hσ (by linarith)
            have hcard : (((shell S_right j).filter (fun i => σ ≤ (ρ i).re)).card : ℝ) ≤
                ((S.filter (fun i => |(ρ i).im| ≤ T ∧ σ ≤ (ρ i).re)).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card hsub)
            exact hcard.trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hd))
        have hmax_bd : (X ^ (141 / 100 : ℝ) / T ^ 2) *
            max ((T ^ (12 / 5 : ℝ) / X) ^ (0 : ℝ)) ((T ^ (12 / 5 : ℝ) / X) ^ (1 / 2 : ℝ)) ≤
            X ^ (59 / 100 : ℝ) := by
          rw [mul_max_of_nonneg _ _ (by positivity)]
          apply max_le
          · rw [Real.rpow_zero, mul_one]
            have hT2_ge : X ^ (82 / 100 : ℝ) ≤ T ^ 2 := by
              calc X ^ (82 / 100 : ℝ) = (X ^ (41 / 100 : ℝ)) ^ (2 : ℕ) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul hXp.le]; norm_num
                _ ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hT41.le 2
            calc X ^ (141 / 100 : ℝ) / T ^ 2 ≤ X ^ (141 / 100 : ℝ) / X ^ (82 / 100 : ℝ) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hT2_ge
              _ = X ^ (59 / 100 : ℝ) := by rw [← Real.rpow_sub hXp]; norm_num
          · rw [Real.div_rpow (by positivity) hXp.le, ← Real.rpow_mul (by linarith : 0 ≤ T)]
            have hT45 : X ^ (328 / 1000 : ℝ) ≤ T ^ (4 / 5 : ℝ) := by
              calc X ^ (328 / 1000 : ℝ) = (X ^ (41 / 100 : ℝ)) ^ (4 / 5 : ℝ) := by
                    rw [← Real.rpow_mul hXp.le]; norm_num
                _ ≤ T ^ (4 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hT41.le (by norm_num)
            have hcomb : (X ^ (141 / 100 : ℝ) / T ^ 2) * (T ^ ((12 / 5 : ℝ) * (1 / 2)) / X ^ (1 / 2 : ℝ)) =
                X ^ (91 / 100 : ℝ) / T ^ (4 / 5 : ℝ) := by
              have hXsub : X ^ (141 / 100 : ℝ) / X ^ (1 / 2 : ℝ) = X ^ (91 / 100 : ℝ) := by
                rw [← Real.rpow_sub hXp]; norm_num
              have hTsub : T ^ ((12 / 5 : ℝ) * (1 / 2)) / T ^ 2 = (T ^ (4 / 5 : ℝ))⁻¹ := by
                rw [← Real.rpow_natCast T 2, ← Real.rpow_sub (by linarith : 0 < T), ← Real.rpow_neg (by linarith : 0 ≤ T)]
                norm_num
              calc _ = (X ^ (141 / 100 : ℝ) / X ^ (1 / 2 : ℝ)) * (T ^ ((12 / 5 : ℝ) * (1 / 2)) / T ^ 2) := by ring
                _ = X ^ (91 / 100 : ℝ) * (T ^ (4 / 5 : ℝ))⁻¹ := by rw [hXsub, hTsub]
                _ = X ^ (91 / 100 : ℝ) / T ^ (4 / 5 : ℝ) := (div_eq_mul_inv _ _).symm
            rw [hcomb]
            calc X ^ (91 / 100 : ℝ) / T ^ (4 / 5 : ℝ) ≤ X ^ (91 / 100 : ℝ) / X ^ (328 / 1000 : ℝ) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hT45
              _ = X ^ (582 / 1000 : ℝ) := by rw [← Real.rpow_sub hXp]; norm_num
              _ ≤ X ^ (59 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        have hlog25 : (Real.log T) ^ 25 ≤ 2 ^ 25 * (Real.log X) ^ 25 := by
          have := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogT 25
          simpa [mul_pow] using this
        have hmax_nn : 0 ≤ max ((T ^ (12 / 5 : ℝ) / X) ^ (0 : ℝ)) ((T ^ (12 / 5 : ℝ) / X) ^ (1 / 2 : ℝ)) :=
          (Real.rpow_nonneg (by positivity) _).trans (le_max_left _ _)
        calc (∑ i ∈ shell S_right j, term i)
            ≤ ∑ i ∈ shell S_right j, (64 * (X ^ (141 / 100 : ℝ) / T ^ 2) * X ^ ((ρ i).re - 1)) :=
              Finset.sum_le_sum hterm_lg
          _ = 64 * (X ^ (141 / 100 : ℝ) / T ^ 2) * ∑ i ∈ shell S_right j, X ^ ((ρ i).re - 1) := by
              rw [← Finset.mul_sum]
          _ ≤ 64 * (X ^ (141 / 100 : ℝ) / T ^ 2) * (3 * (1 + Real.log X) * (K₁ * (Real.log T) ^ 25) *
                max ((T ^ (12 / 5 : ℝ) / X) ^ (0 : ℝ)) ((T ^ (12 / 5 : ℝ) / X) ^ (1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hstrip_j (by positivity)
          _ = 192 * (1 + Real.log X) * (K₁ * (Real.log T) ^ 25) *
                ((X ^ (141 / 100 : ℝ) / T ^ 2) *
                  max ((T ^ (12 / 5 : ℝ) / X) ^ (0 : ℝ)) ((T ^ (12 / 5 : ℝ) / X) ^ (1 / 2 : ℝ))) := by ring
          _ ≤ 192 * (2 * Real.log X) * (K₁ * (2 ^ 25 * (Real.log X) ^ 25)) * X ^ (59 / 100 : ℝ) := by
              have h1L : 1 + Real.log X ≤ 2 * Real.log X := by linarith
              exact mul_le_mul
                (mul_le_mul (mul_le_mul_of_nonneg_left h1L (by norm_num))
                  (mul_le_mul_of_nonneg_left hlog25 hK₁.le)
                  (mul_nonneg hK₁.le (pow_nonneg hlogT_nn 25)) (by positivity))
                hmax_bd (mul_nonneg (by positivity) hmax_nn) (by positivity)
          _ = 384 * 2 ^ 25 * K₁ * (Real.log X) ^ 26 * X ^ (59 / 100 : ℝ) := by ring
      have hcard_R2 : (R2.card : ℝ) ≤ 4 * Real.log X :=
        (by exact_mod_cast ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range (J + 1))) :
          (R2.card : ℝ) ≤ ((J + 1 : ℕ) : ℝ)).trans hJ_le
      calc (∑ j ∈ R2, ∑ i ∈ shell S_right j, term i)
          ≤ ∑ _j ∈ R2, (384 * 2 ^ 25 * K₁ * (Real.log X) ^ 26 * X ^ (59 / 100 : ℝ)) :=
            Finset.sum_le_sum hsh
        _ = (R2.card : ℝ) * (384 * 2 ^ 25 * K₁ * (Real.log X) ^ 26 * X ^ (59 / 100 : ℝ)) := by simp
        _ ≤ (4 * Real.log X) * (384 * 2 ^ 25 * K₁ * (Real.log X) ^ 26 * X ^ (59 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_R2 (by positivity)
        _ = 1536 * 2 ^ 25 * K₁ * (Real.log X) ^ 27 * X ^ (59 / 100 : ℝ) := by ring
        _ ≤ X ^ (595 / 1000 : ℝ) / (16 * (Real.log X) ^ C₀) := by
            rw [le_div_iff₀ (by positivity)]
            have hm := mul_le_mul_of_nonneg_right hB4X (by positivity : 0 ≤ X ^ (59 / 100 : ℝ))
            have hexp : X ^ (5 / 1000 : ℝ) * X ^ (59 / 100 : ℝ) = X ^ (595 / 1000 : ℝ) := by
              rw [← Real.rpow_add hXp]; norm_num
            rw [hexp] at hm
            convert hm using 1; rw [pow_add]; ring
        _ ≤ h / (16 * (Real.log X) ^ C₀) := div_le_div_of_nonneg_right hh_lo (by positivity)
    have hcov := hshell_cov S_right (Finset.filter_subset _ _) (fun i hi => (Finset.mem_filter.mp hi).2.1)
    calc (∑ i ∈ S_right, term i)
        ≤ ∑ i ∈ (Finset.range (J + 1)).biUnion (shell S_right), term i :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => hterm_nn _
      _ = ∑ j ∈ Finset.range (J + 1), ∑ i ∈ shell S_right j, term i := Finset.sum_biUnion (hshell_disj S_right)
      _ ≤ ∑ j ∈ R1 ∪ R2, ∑ i ∈ shell S_right j, term i :=
          Finset.sum_le_sum_of_subset_of_nonneg hRcov fun _ _ _ => Finset.sum_nonneg fun _ _ => hterm_nn _
      _ = (∑ j ∈ R1, ∑ i ∈ shell S_right j, term i) + (∑ j ∈ R2, ∑ i ∈ shell S_right j, term i) :=
          Finset.sum_union hRdisj
      _ ≤ 2 * (h / (16 * (Real.log X) ^ C₀)) := by linarith [hR1, hR2]
  -- Combine S_low, S_left, S_right
  have hSdisj_lr : Disjoint S_left S_right := by
    rw [Finset.disjoint_left]; intro i h1 h2; linarith [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2]
  have hSdisj_low : Disjoint S_low (S_left ∪ S_right) := by
    rw [Finset.disjoint_left]; intro i h1 h23
    have a1 := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h23 with h2 | h3
    · linarith [(Finset.mem_filter.mp h2).2.1]
    · linarith [(Finset.mem_filter.mp h3).2.1]
  have hsum_all : (∑ i ∈ S, term i) ≤
      (∑ i ∈ S_low, term i) + ((∑ i ∈ S_left, term i) + (∑ i ∈ S_right, term i)) := by
    have h0 := Finset.sum_le_sum_of_subset_of_nonneg (f := term) hpart fun i _ _ => hterm_nn i
    rwa [Finset.sum_union hSdisj_low, Finset.sum_union hSdisj_lr] at h0
  change (∑ i ∈ S, term i) ≤ h / (4 * (Real.log X) ^ C₀)
  have h4eq : h / (16 * (Real.log X) ^ C₀) + (h / (16 * (Real.log X) ^ C₀) +
      2 * (h / (16 * (Real.log X) ^ C₀))) = h / (4 * (Real.log X) ^ C₀) := by ring
  linarith [hsum_all, hS_low, hS_left, hS_right, h4eq]

/-- Vinogradov-Korobov zero-free region at ALL heights `≤ X^2` for a fixed primitive character `χ`. -/
private lemma char_all_heights_zero_free (χ : OAI.Ostmann.PrimitiveComplexCharacter) (A : ℕ) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ i : ℕ,
      |((OAI.Ostmann.V1 χ).zeros i).im| ≤ X ^ 2 →
      ((OAI.Ostmann.V1 χ).zeros i).re ≤ 1 - V1l.V2j A X := by
  obtain ⟨T₀, _hT₀, Xh, hhigh⟩ := Vjs.Vlz A
  have hlow_ev : ∀ᶠ X : ℝ in atTop, ∀ i ∈ (OAI.Ostmann.V1 χ).V14 T₀,
      ((OAI.Ostmann.V1 χ).zeros i).re ≤ 1 - V1l.V2j A X := by
    apply (eventually_all_finset ((OAI.Ostmann.V1 χ).V14 T₀)).2
    intro i _
    have hgap : 0 < 1 - ((OAI.Ostmann.V1 χ).zeros i).re := sub_pos.mpr ((OAI.Ostmann.V1 χ).in_strip i).2
    filter_upwards [(Vpf.V1ra A).eventually (gt_mem_nhds hgap)] with X hX
    linarith
  obtain ⟨Xl, hlow⟩ := eventually_atTop.mp hlow_ev
  have hq_ev : ∀ᶠ X : ℝ in atTop, (χ.modulus : ℝ) ≤ 2 * (Real.log X) ^ 24 := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (χ.modulus : ℝ))] with X hX
    have hL1 : 1 ≤ Real.log X := (le_max_left _ _).trans hX
    have hLq : (χ.modulus : ℝ) ≤ Real.log X := (le_max_right _ _).trans hX
    have hpow : Real.log X ≤ (Real.log X) ^ 24 := by
      simpa [pow_one] using pow_le_pow_right₀ hL1 (by norm_num : 1 ≤ 24)
    linarith
  obtain ⟨Xq, hq_bd⟩ := eventually_atTop.mp hq_ev
  refine ⟨max (max Xh Xl) Xq, ?_⟩
  intro X hX i him
  have hXh : Xh ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hXl : Xl ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXq : Xq ≤ X := (le_max_right _ _).trans hX
  by_cases hle : |((OAI.Ostmann.V1 χ).zeros i).im| ≤ T₀
  · exact hlow X hXl i (((OAI.Ostmann.V1 χ).V2r T₀ i).mpr hle)
  · haveI : NeZero χ.modulus := ⟨χ.positive.ne'⟩
    exact hhigh X hXh χ.modulus (hq_bd X hXq) χ.character ((OAI.Ostmann.V1 χ).zeros i)
      (le_of_not_ge hle) him ((OAI.Ostmann.V1 χ).in_strip i).2 ((OAI.Ostmann.V1 χ).actual_zero i)

/-- Pointwise short-interval bound for `V7e.V42 h y` at exponent `595/1000`. -/
private lemma pointwise_V42_35 (C₀ : ℕ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ y h : ℕ, X / 2 ≤ y → y ≤ X →
      (X : ℝ) ^ (595 / 1000 : ℝ) ≤ (h : ℝ) → h ≤ X / 4 →
      ‖V7e.V42 h (y : ℝ)‖ ≤ (h : ℝ) / (2 * (Real.log (X : ℝ)) ^ C₀) := by
  obtain ⟨Dp, hDp, hV10s⟩ := V86.V10s
  obtain ⟨Cz, hCz, hzdens⟩ := zeta_density_125
  let K₀ : ℝ := 78 / Real.log (14 / 13)
  have hK₀ : 0 < K₀ := div_pos (by norm_num) (Real.log_pos (by norm_num))
  obtain ⟨Xabs, _hXabs16, habs⟩ := zero_sum_bound_125 1 le_rfl C₀ K₀ Cz hK₀ hCz
  obtain ⟨Xvk, hvk⟩ := Vqx.Vwg (100 * (C₀ + 40))
  have htr : ∀ᶠ X : ℝ in atTop,
      Dp * (X ^ (59 / 100 : ℝ) * Real.log X + Real.sqrt X * Real.log X / X ^ (59 / 100 : ℝ) +
        X ^ 2 * Real.log (X ^ (82 / 100 : ℝ)) / (X ^ (59 / 100 : ℝ) * X ^ (82 / 100 : ℝ))) ≤
      X ^ (595 / 1000 : ℝ) / (4 * (Real.log X) ^ C₀) := by
    filter_upwards [eventually_polylog_le_rpow (12 * Dp) (C₀ + 1) (by norm_num : (0 : ℝ) < 5 / 1000),
      Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
      eventually_ge_atTop (16 : ℝ)] with X hpoly hL1 hX16
    have hXp : 0 < X := by linarith
    have hX1 : 1 ≤ X := by linarith
    have h2 : Real.sqrt X * Real.log X / X ^ (59 / 100 : ℝ) ≤ X ^ (59 / 100 : ℝ) * Real.log X := by
      rw [Real.sqrt_eq_rpow, mul_div_right_comm, ← Real.rpow_sub hXp]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)) (by linarith)
    have h3 : X ^ 2 * Real.log (X ^ (82 / 100 : ℝ)) / (X ^ (59 / 100 : ℝ) * X ^ (82 / 100 : ℝ)) ≤
        X ^ (59 / 100 : ℝ) * Real.log X := by
      rw [Real.log_rpow hXp, ← Real.rpow_add hXp, mul_div_right_comm,
        ← Real.rpow_natCast X 2, ← Real.rpow_sub hXp]
      simp only [Nat.cast_ofNat]
      have hexp : (2 : ℝ) - (59 / 100 + 82 / 100) = 59 / 100 := by norm_num
      rw [hexp]
      nlinarith [Real.rpow_nonneg hXp.le (59 / 100 : ℝ), hL1]
    have hsum : Dp * (X ^ (59 / 100 : ℝ) * Real.log X + Real.sqrt X * Real.log X / X ^ (59 / 100 : ℝ) +
        X ^ 2 * Real.log (X ^ (82 / 100 : ℝ)) / (X ^ (59 / 100 : ℝ) * X ^ (82 / 100 : ℝ))) ≤
        3 * Dp * X ^ (59 / 100 : ℝ) * Real.log X := by nlinarith [hDp, h2, h3]
    apply hsum.trans
    rw [le_div_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ X ^ (59 / 100 : ℝ))
    have hexp : X ^ (5 / 1000 : ℝ) * X ^ (59 / 100 : ℝ) = X ^ (595 / 1000 : ℝ) := by
      rw [← Real.rpow_add hXp]; norm_num
    rw [hexp] at hm
    convert hm using 1; rw [pow_succ]; ring
  have hδ_le : ∀ᶠ X : ℝ in atTop, 8 * X ^ (59 / 100 : ℝ) ≤ X := by
    filter_upwards [eventually_polylog_le_rpow 8 0 (by norm_num : (0 : ℝ) < 41 / 100),
      eventually_gt_atTop (0 : ℝ)] with X hX hXp
    simp only [pow_zero, mul_one] at hX
    calc 8 * X ^ (59 / 100 : ℝ) ≤ X ^ (41 / 100 : ℝ) * X ^ (59 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right hX (by positivity)
      _ = X := by rw [← Real.rpow_add hXp]; norm_num
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp (htr.and hδ_le)
  obtain ⟨N0, hN0⟩ := exists_nat_ge (max (max Xabs Xvk) (max X1 100))
  refine ⟨N0, ?_⟩
  intro X hX y h hy_lo hy_hi hh_lo hh_hi
  have hXR : max (max Xabs Xvk) (max X1 100) ≤ (X : ℝ) := hN0.trans (by exact_mod_cast hX)
  have hXabs_le : Xabs ≤ (X : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hXR)
  have hXvk_le : Xvk ≤ (X : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hXR)
  have hX1_le : X1 ≤ (X : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hXR)
  have hX100 : (100 : ℝ) ≤ (X : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hXR)
  have hX100N : 100 ≤ X := by exact_mod_cast hX100
  have hXp : (0 : ℝ) < (X : ℝ) := by linarith
  obtain ⟨htrX, hδX⟩ := hX1 (X : ℝ) hX1_le
  let δ : ℝ := (X : ℝ) ^ (59 / 100 : ℝ)
  let U : ℝ := (X : ℝ) ^ (82 / 100 : ℝ)
  have hy_ge : (X : ℝ) / 4 ≤ (y : ℝ) := by
    have : (X : ℝ) ≤ 4 * (y : ℝ) := by exact_mod_cast (show X ≤ 4 * y by omega)
    linarith
  have hy_le : (y : ℝ) ≤ (X : ℝ) := by exact_mod_cast hy_hi
  have hy4 : 4 ≤ (y : ℝ) := by linarith
  have hh_le_y : (h : ℝ) ≤ (y : ℝ) := by exact_mod_cast (show h ≤ y by omega)
  have hh_le_half : (h : ℝ) ≤ (X : ℝ) / 2 := by
    have : 2 * (h : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 2 * h ≤ X by omega)
    linarith
  have hδ1 : 1 ≤ δ := Real.one_le_rpow (by linarith) (by norm_num)
  have hδhalf_y : δ ≤ (y : ℝ) / 2 := by dsimp [δ]; linarith
  have hU2 : 2 ≤ U := by
    have h1 : (2 : ℝ) ≤ (16 : ℝ) ^ (82 / 100 : ℝ) := by
      calc (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (16 : ℝ) ^ (82 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact h1.trans (Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num))
  have hexp_err := hV10s (y : ℝ) (y : ℝ) δ U h hy4 ⟨le_rfl, by linarith⟩ hh_le_y hδ1 hδhalf_y hU2
  have hexp_le :
      Dp * (δ * Real.log (y : ℝ) + Real.sqrt (y : ℝ) * Real.log (y : ℝ) / δ +
          (y : ℝ) ^ 2 * Real.log U / (δ * U)) ≤
        (h : ℝ) / (4 * (Real.log (X : ℝ)) ^ C₀) := by
    have hlogy : Real.log (y : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log (by linarith) hy_le
    have hlogy0 : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg (by linarith)
    have hsqrty : Real.sqrt (y : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt hy_le
    have hysq : (y : ℝ) ^ 2 ≤ (X : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hy_le 2
    have hlogU0 : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
    have hmono :
        Dp * (δ * Real.log (y : ℝ) + Real.sqrt (y : ℝ) * Real.log (y : ℝ) / δ +
            (y : ℝ) ^ 2 * Real.log U / (δ * U)) ≤
          Dp * (δ * Real.log (X : ℝ) + Real.sqrt (X : ℝ) * Real.log (X : ℝ) / δ +
            (X : ℝ) ^ 2 * Real.log U / (δ * U)) := by gcongr
    exact hmono.trans (htrX.trans (div_le_div_of_nonneg_right hh_lo (by positivity)))
  have hzero_sum :
      ‖V6i.V3q (fun u => ∑ c ∈ Vx.V3b U, V1e.Ve u (h : ℝ) c.val.1) δ (y : ℝ)‖ ≤
        (h : ℝ) / (4 * (Real.log (X : ℝ)) ^ C₀) := by
    refine (norm_V3q_sum_Ve_le (Vx.V3b U) (fun c => c.val.1)
      (by linarith : 0 < δ) (by linarith : 0 < (y : ℝ) - δ) (Nat.cast_nonneg h)).trans ?_
    refine habs (X : ℝ) (y : ℝ) (h : ℝ) hXabs_le hy_ge hy_le hh_lo hh_le_half
      (Vx.V3b U) (fun c => c.val.1)
      (fun c _ => ⟨c.property.1.1, c.property.1.2.1⟩)
      (fun c hc => (Vx.V5l U c).mp hc)
      (fun c hc => hvk (X : ℝ) hXvk_le c (by
        have h1 : |c.val.1.im| ≤ U := (Vx.V5l U c).mp hc
        have h2 : U ≤ (X : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast (X : ℝ) 2]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact h1.trans h2))
      (fun t ht => by
        have hv := V5s.Vhe t ht ((Vx.V3b U).filter (fun c => |c.val.1.im| ≤ t))
          (fun c hc => (Finset.mem_filter.mp hc).2)
        have hlogt : Real.log t ≤ Real.log (1 * (t + 2)) := Real.log_le_log (by linarith) (by linarith)
        have hlog0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
        calc (((Vx.V3b U).filter (fun c => |c.val.1.im| ≤ t)).card : ℝ)
            ≤ K₀ * t * Real.log t := hv
          _ ≤ K₀ * (t + 1) * Real.log (1 * (t + 2)) := by gcongr; linarith)
      (fun t σ ht hσ hσ1 => hzdens t σ ht hσ hσ1
        ((Vx.V3b U).filter (fun c => |c.val.1.im| ≤ t ∧ σ ≤ c.val.1.re))
        (fun c hc => (Finset.mem_filter.mp hc).2.2)
        (fun c hc => (Finset.mem_filter.mp hc).2.1))
  have htri : ‖V7e.V42 h (y : ℝ)‖ ≤
      ‖V7e.V42 h (y : ℝ) + V6i.V3q (fun u => ∑ c ∈ Vx.V3b U, V1e.Ve u (h : ℝ) c.val.1) δ (y : ℝ)‖ +
      ‖V6i.V3q (fun u => ∑ c ∈ Vx.V3b U, V1e.Ve u (h : ℝ) c.val.1) δ (y : ℝ)‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le
      (V7e.V42 h (y : ℝ) + V6i.V3q (fun u => ∑ c ∈ Vx.V3b U, V1e.Ve u (h : ℝ) c.val.1) δ (y : ℝ))
      (V6i.V3q (fun u => ∑ c ∈ Vx.V3b U, V1e.Ve u (h : ℝ) c.val.1) δ (y : ℝ))
  have hhalf : (h : ℝ) / (4 * (Real.log (X : ℝ)) ^ C₀) + (h : ℝ) / (4 * (Real.log (X : ℝ)) ^ C₀) =
      (h : ℝ) / (2 * (Real.log (X : ℝ)) ^ C₀) := by ring
  linarith [htri, hexp_err, hexp_le, hzero_sum, hhalf]

/-- Pointwise short-interval bound for a fixed primitive character `χ` at exponent `595/1000`. -/
private lemma pointwise_V4q_35 (χ : OAI.Ostmann.PrimitiveComplexCharacter) (C₀ : ℕ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ y h : ℕ, X / 2 ≤ y → y ≤ X →
      (X : ℝ) ^ (595 / 1000 : ℝ) ≤ (h : ℝ) → h ≤ X / 4 →
      ‖V7e.V4q χ h (y : ℝ)‖ ≤ (h : ℝ) / (2 * (Real.log (X : ℝ)) ^ C₀) := by
  let q : ℕ := χ.modulus
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast χ.positive
  obtain ⟨Dn, hDn, hV10t⟩ := V86.V10t
  obtain ⟨Cχ, hCχ, hχdens⟩ := char_density_125 χ
  let K₀ : ℝ := 32 / Real.log (14 / 13)
  have hK₀ : 0 < K₀ := div_pos (by norm_num) (Real.log_pos (by norm_num))
  obtain ⟨Xabs, _hXabs16, habs⟩ := zero_sum_bound_125 (q : ℝ) hq1 C₀ K₀ Cχ hK₀ hCχ
  obtain ⟨Xvk, hvk⟩ := char_all_heights_zero_free χ (100 * (C₀ + 40))
  have htr : ∀ᶠ X : ℝ in atTop,
      Dn * (X ^ (59 / 100 : ℝ) * Real.log X + Real.sqrt X * Real.log X / X ^ (59 / 100 : ℝ) +
        (q : ℝ) ^ 2 * X ^ 2 * Real.log ((q : ℝ) * X ^ (82 / 100 : ℝ)) / (X ^ (59 / 100 : ℝ) * X ^ (82 / 100 : ℝ))) ≤
      X ^ (595 / 1000 : ℝ) / (4 * (Real.log X) ^ C₀) := by
    filter_upwards [
      eventually_polylog_le_rpow (12 * Dn * (q : ℝ) ^ 2) (C₀ + 1) (by norm_num : (0 : ℝ) < 5 / 1000),
      eventually_polylog_le_rpow (q : ℝ) 0 (by norm_num : (0 : ℝ) < 18 / 100),
      Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
      eventually_ge_atTop (16 : ℝ)] with X hpoly hqX hL1 hX16
    have hXp : 0 < X := by linarith
    have hX1 : 1 ≤ X := by linarith
    have hq2_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    have h1 : X ^ (59 / 100 : ℝ) * Real.log X ≤ (q : ℝ) ^ 2 * X ^ (59 / 100 : ℝ) * Real.log X := by
      nlinarith [mul_nonneg (Real.rpow_nonneg hXp.le (59 / 100 : ℝ)) (by linarith : 0 ≤ Real.log X)]
    have h2 : Real.sqrt X * Real.log X / X ^ (59 / 100 : ℝ) ≤ (q : ℝ) ^ 2 * X ^ (59 / 100 : ℝ) * Real.log X := by
      rw [Real.sqrt_eq_rpow, mul_div_right_comm, ← Real.rpow_sub hXp]
      have ha : X ^ ((1 / 2 : ℝ) - 59 / 100) * Real.log X ≤ X ^ (59 / 100 : ℝ) * Real.log X :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)) (by linarith)
      exact ha.trans h1
    have hlogqU : Real.log ((q : ℝ) * X ^ (82 / 100 : ℝ)) ≤ Real.log X := by
      apply Real.log_le_log (by positivity)
      simp only [pow_zero, mul_one] at hqX
      calc (q : ℝ) * X ^ (82 / 100 : ℝ) ≤ X ^ (18 / 100 : ℝ) * X ^ (82 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_right hqX (by positivity)
        _ = X := by rw [← Real.rpow_add hXp]; norm_num
    have h3 : (q : ℝ) ^ 2 * X ^ 2 * Real.log ((q : ℝ) * X ^ (82 / 100 : ℝ)) /
          (X ^ (59 / 100 : ℝ) * X ^ (82 / 100 : ℝ)) ≤
        (q : ℝ) ^ 2 * X ^ (59 / 100 : ℝ) * Real.log X := by
      rw [← Real.rpow_add hXp]
      have hexp : X ^ 2 / X ^ ((59 / 100 : ℝ) + 82 / 100) = X ^ (59 / 100 : ℝ) := by
        rw [← Real.rpow_natCast X 2, ← Real.rpow_sub hXp]; norm_num
      calc _ = (q : ℝ) ^ 2 * (X ^ 2 / X ^ ((59 / 100 : ℝ) + 82 / 100)) *
              Real.log ((q : ℝ) * X ^ (82 / 100 : ℝ)) := by ring
        _ = (q : ℝ) ^ 2 * X ^ (59 / 100 : ℝ) * Real.log ((q : ℝ) * X ^ (82 / 100 : ℝ)) := by rw [hexp]
        _ ≤ (q : ℝ) ^ 2 * X ^ (59 / 100 : ℝ) * Real.log X := mul_le_mul_of_nonneg_left hlogqU (by positivity)
    have hsum : Dn * (X ^ (59 / 100 : ℝ) * Real.log X + Real.sqrt X * Real.log X / X ^ (59 / 100 : ℝ) +
        (q : ℝ) ^ 2 * X ^ 2 * Real.log ((q : ℝ) * X ^ (82 / 100 : ℝ)) / (X ^ (59 / 100 : ℝ) * X ^ (82 / 100 : ℝ))) ≤
        3 * Dn * (q : ℝ) ^ 2 * X ^ (59 / 100 : ℝ) * Real.log X := by nlinarith [hDn, h1, h2, h3]
    apply hsum.trans
    rw [le_div_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ X ^ (59 / 100 : ℝ))
    have hexp : X ^ (5 / 1000 : ℝ) * X ^ (59 / 100 : ℝ) = X ^ (595 / 1000 : ℝ) := by
      rw [← Real.rpow_add hXp]; norm_num
    rw [hexp] at hm
    convert hm using 1; rw [pow_succ]; ring
  have hδ_le : ∀ᶠ X : ℝ in atTop, 8 * X ^ (59 / 100 : ℝ) ≤ X := by
    filter_upwards [eventually_polylog_le_rpow 8 0 (by norm_num : (0 : ℝ) < 41 / 100),
      eventually_gt_atTop (0 : ℝ)] with X hX hXp
    simp only [pow_zero, mul_one] at hX
    calc 8 * X ^ (59 / 100 : ℝ) ≤ X ^ (41 / 100 : ℝ) * X ^ (59 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_right hX (by positivity)
      _ = X := by rw [← Real.rpow_add hXp]; norm_num
  have hq_log24 : ∀ᶠ X : ℝ in atTop, (q : ℝ) ≤ 2 * (Real.log (X / 4)) ^ 24 := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (q : ℝ) + Real.log 4),
      eventually_ge_atTop (16 : ℝ)] with X hX hX16
    have hlog4 : Real.log (X / 4) = Real.log X - Real.log 4 := Real.log_div (by linarith) (by norm_num)
    have hL1 : 1 ≤ Real.log (X / 4) := by rw [hlog4]; linarith [le_max_left (1 : ℝ) (q : ℝ)]
    have hLq : (q : ℝ) ≤ Real.log (X / 4) := by rw [hlog4]; linarith [le_max_right (1 : ℝ) (q : ℝ)]
    have hpow : Real.log (X / 4) ≤ (Real.log (X / 4)) ^ 24 := by
      simpa [pow_one] using pow_le_pow_right₀ hL1 (by norm_num : 1 ≤ 24)
    linarith
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp ((htr.and hδ_le).and hq_log24)
  obtain ⟨N0, hN0⟩ := exists_nat_ge (max (max Xabs Xvk) (max X1 100))
  refine ⟨N0, ?_⟩
  intro X hX y h hy_lo hy_hi hh_lo hh_hi
  have hXR : max (max Xabs Xvk) (max X1 100) ≤ (X : ℝ) := hN0.trans (by exact_mod_cast hX)
  have hXabs_le : Xabs ≤ (X : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hXR)
  have hXvk_le : Xvk ≤ (X : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hXR)
  have hX1_le : X1 ≤ (X : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hXR)
  have hX100 : (100 : ℝ) ≤ (X : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hXR)
  have hX100N : 100 ≤ X := by exact_mod_cast hX100
  obtain ⟨⟨htrX, hδX⟩, hq24X⟩ := hX1 (X : ℝ) hX1_le
  let δ : ℝ := (X : ℝ) ^ (59 / 100 : ℝ)
  let U : ℝ := (X : ℝ) ^ (82 / 100 : ℝ)
  have hy_ge : (X : ℝ) / 4 ≤ (y : ℝ) := by
    have : (X : ℝ) ≤ 4 * (y : ℝ) := by exact_mod_cast (show X ≤ 4 * y by omega)
    linarith
  have hy_le : (y : ℝ) ≤ (X : ℝ) := by exact_mod_cast hy_hi
  have hy4 : 4 ≤ (y : ℝ) := by linarith
  have hh_le_y : (h : ℝ) ≤ (y : ℝ) := by exact_mod_cast (show h ≤ y by omega)
  have hh_le_half : (h : ℝ) ≤ (X : ℝ) / 2 := by
    have : 2 * (h : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 2 * h ≤ X by omega)
    linarith
  have hδ1 : 1 ≤ δ := Real.one_le_rpow (by linarith) (by norm_num)
  have hδhalf_y : δ ≤ (y : ℝ) / 2 := by dsimp [δ]; linarith
  have hU2 : 2 ≤ U := by
    have h1 : (2 : ℝ) ≤ (16 : ℝ) ^ (82 / 100 : ℝ) := by
      calc (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (16 : ℝ) ^ (82 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact h1.trans (Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num))
  have hq24y : (q : ℝ) ≤ 2 * (Real.log (y : ℝ)) ^ 24 := by
    have hlog : Real.log ((X : ℝ) / 4) ≤ Real.log (y : ℝ) := Real.log_le_log (by linarith) hy_ge
    have hlog0 : 0 ≤ Real.log ((X : ℝ) / 4) := Real.log_nonneg (by linarith)
    have hpow := pow_le_pow_left₀ hlog0 hlog 24
    linarith
  have hexp_err := hV10t q χ.positive (y : ℝ) (y : ℝ) δ U h hy4 ⟨le_rfl, by linarith⟩
    hh_le_y hδ1 hδhalf_y hU2 hq24y χ le_rfl
  have hexp_le :
      Dn * (δ * Real.log (y : ℝ) + Real.sqrt (y : ℝ) * Real.log (y : ℝ) / δ +
          (q : ℝ) ^ 2 * (y : ℝ) ^ 2 * Real.log ((q : ℝ) * U) / (δ * U)) ≤
        (h : ℝ) / (4 * (Real.log (X : ℝ)) ^ C₀) := by
    have hlogy : Real.log (y : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log (by linarith) hy_le
    have hlogy0 : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg (by linarith)
    have hsqrty : Real.sqrt (y : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt hy_le
    have hysq : (y : ℝ) ^ 2 ≤ (X : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hy_le 2
    have hlogqU0 : 0 ≤ Real.log ((q : ℝ) * U) := Real.log_nonneg (by nlinarith)
    have hmono :
        Dn * (δ * Real.log (y : ℝ) + Real.sqrt (y : ℝ) * Real.log (y : ℝ) / δ +
            (q : ℝ) ^ 2 * (y : ℝ) ^ 2 * Real.log ((q : ℝ) * U) / (δ * U)) ≤
          Dn * (δ * Real.log (X : ℝ) + Real.sqrt (X : ℝ) * Real.log (X : ℝ) / δ +
            (q : ℝ) ^ 2 * (X : ℝ) ^ 2 * Real.log ((q : ℝ) * U) / (δ * U)) := by gcongr
    exact hmono.trans (htrX.trans (div_le_div_of_nonneg_right hh_lo (by positivity)))
  have hzero_sum :
      ‖V6i.V3q (fun u => ∑ i ∈ (OAI.Ostmann.V1 χ).V14 U,
          V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 χ).zeros i)) δ (y : ℝ)‖ ≤
        (h : ℝ) / (4 * (Real.log (X : ℝ)) ^ C₀) := by
    refine (norm_V3q_sum_Ve_le ((OAI.Ostmann.V1 χ).V14 U) (OAI.Ostmann.V1 χ).zeros
      (by linarith : 0 < δ) (by linarith : 0 < (y : ℝ) - δ) (Nat.cast_nonneg h)).trans ?_
    refine habs (X : ℝ) (y : ℝ) (h : ℝ) hXabs_le hy_ge hy_le hh_lo hh_le_half
      ((OAI.Ostmann.V1 χ).V14 U) (OAI.Ostmann.V1 χ).zeros
      (fun i _ => (OAI.Ostmann.V1 χ).in_strip i)
      (fun i hi => ((OAI.Ostmann.V1 χ).V2r U i).mp hi)
      (fun i hi => hvk (X : ℝ) hXvk_le i (by
        have h1 : |((OAI.Ostmann.V1 χ).zeros i).im| ≤ U := ((OAI.Ostmann.V1 χ).V2r U i).mp hi
        have h2 : U ≤ (X : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast (X : ℝ) 2]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact h1.trans h2))
      (fun t ht => by
        have hsub : ((OAI.Ostmann.V1 χ).V14 U).filter (fun i => |((OAI.Ostmann.V1 χ).zeros i).im| ≤ t) ⊆
            ((OAI.Ostmann.V1 χ).V14 t).filter (fun i => (0 : ℝ) ≤ ((OAI.Ostmann.V1 χ).zeros i).re) := by
          intro i hi; obtain ⟨_, hit⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨((OAI.Ostmann.V1 χ).V2r t i).mpr hit, ((OAI.Ostmann.V1 χ).in_strip i).1.le⟩
        exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ ((OAI.Ostmann.V1 χ).count 0 t : ℝ)).trans
          ((OAI.Ostmann.V1 χ).Vd8 (OAI.Ostmann.V52 χ) t (by linarith)))
      (fun t σ ht hσ hσ1 => by
        have hsub : ((OAI.Ostmann.V1 χ).V14 U).filter
            (fun i => |((OAI.Ostmann.V1 χ).zeros i).im| ≤ t ∧ σ ≤ ((OAI.Ostmann.V1 χ).zeros i).re) ⊆
            ((OAI.Ostmann.V1 χ).V14 t).filter (fun i => σ ≤ ((OAI.Ostmann.V1 χ).zeros i).re) := by
          intro i hi; obtain ⟨_, hit, hiσ⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨((OAI.Ostmann.V1 χ).V2r t i).mpr hit, hiσ⟩
        exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ ((OAI.Ostmann.V1 χ).count σ t : ℝ)).trans
          (hχdens t σ ht hσ hσ1))
  have htri : ‖V7e.V4q χ h (y : ℝ)‖ ≤
      ‖V7e.V4q χ h (y : ℝ) + V6i.V3q (fun u => ∑ i ∈ (OAI.Ostmann.V1 χ).V14 U,
          V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 χ).zeros i)) δ (y : ℝ)‖ +
      ‖V6i.V3q (fun u => ∑ i ∈ (OAI.Ostmann.V1 χ).V14 U,
          V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 χ).zeros i)) δ (y : ℝ)‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le
      (V7e.V4q χ h (y : ℝ) + V6i.V3q (fun u => ∑ i ∈ (OAI.Ostmann.V1 χ).V14 U,
          V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 χ).zeros i)) δ (y : ℝ))
      (V6i.V3q (fun u => ∑ i ∈ (OAI.Ostmann.V1 χ).V14 U,
          V1e.Ve u (h : ℝ) ((OAI.Ostmann.V1 χ).zeros i)) δ (y : ℝ))
  have hhalf : (h : ℝ) / (4 * (Real.log (X : ℝ)) ^ C₀) + (h : ℝ) / (4 * (Real.log (X : ℝ)) ^ C₀) =
      (h : ℝ) / (2 * (Real.log (X : ℝ)) ^ C₀) := by ring
  linarith [htri, hexp_err, hexp_le, hzero_sum, hhalf]

/-- Pointwise short-interval prime lower bound in fixed AP `(q, b)` for `h ≥ X^(595/1000)`. -/
theorem primes_in_ap_short_lower (q b : ℕ) (hq : 0 < q) (hb : b < q) (hcop : b.Coprime q) :
    ∃ X₀ : ℕ, ∀ X y h : ℕ, X₀ ≤ X → X / 2 ≤ y → y ≤ X →
      (X : ℝ) ^ (595 / 1000 : ℝ) ≤ (h : ℝ) → h ≤ X / 4 →
      (h : ℝ) / (2 * (q.totient : ℝ) * Real.log (3 * (X : ℝ))) ≤
        (((Finset.Ico y (y + h)).filter (fun p => p.Prime ∧ p ≡ b [MOD q])).card : ℝ) := by
  classical
  haveI : NeZero q := ⟨hq.ne'⟩
  obtain ⟨X42, h42⟩ := pointwise_V42_35 2
  have hex_χ : ∀ χ : DirichletCharacter ℂ q,
      ∃ Xχ : ℕ, ∀ hne : χ ≠ 1, ∀ X y h : ℕ, Xχ ≤ X → X / 2 ≤ y → y ≤ X →
        (X : ℝ) ^ (595 / 1000 : ℝ) ≤ (h : ℝ) → h ≤ X / 4 →
        ‖V7e.V4q (V7e.Vni χ hne) h (y : ℝ)‖ ≤ (h : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) := by
    intro χ
    by_cases hχ1 : χ = 1
    · exact ⟨0, fun hne => False.elim (hne hχ1)⟩
    · obtain ⟨Xχ, hXχ⟩ := pointwise_V4q_35 (V7e.Vni χ hχ1) 2
      exact ⟨Xχ, fun _ X y h hX hy1 hy2 hh1 hh2 => hXχ X hX y h hy1 hy2 hh1 hh2⟩
  choose Xχ hXχ using hex_χ
  let X_allχ : ℕ := (Finset.univ : Finset (DirichletCharacter ℂ q)).sup Xχ
  have hpp_ev : ∀ᶠ X : ℝ in atTop,
      Real.log (q : ℝ) + 4 * Real.sqrt (2 * X) * Real.log (2 * X) ≤
        X ^ (595 / 1000 : ℝ) / (2 * (Real.log X) ^ 2) ∧
      1 / (Real.log X) ^ 2 ≤ 1 / (4 * (q.totient : ℝ)) ∧
      4 * (q.totient : ℝ) * Real.log (3 * X) ≤ X ^ (595 / 1000 : ℝ) := by
    filter_upwards [
      eventually_polylog_le_rpow (32 + 2 * Real.log (q : ℝ)) 3 (by norm_num : (0 : ℝ) < 95 / 1000),
      eventually_polylog_le_rpow (8 * (q.totient : ℝ)) 1 (by norm_num : (0 : ℝ) < 595 / 1000),
      Real.tendsto_log_atTop.eventually_ge_atTop (max 2 (4 * (q.totient : ℝ))),
      eventually_ge_atTop (16 : ℝ)] with X hpoly1 hpoly2 hL hX16
    have hXp : 0 < X := by linarith
    have hL2 : 2 ≤ Real.log X := (le_max_left _ _).trans hL
    have hL4φ : 4 * (q.totient : ℝ) ≤ Real.log X := (le_max_right _ _).trans hL
    have hφp : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
    have hlog2X : Real.log (2 * X) ≤ 2 * Real.log X := by
      rw [Real.log_mul (by norm_num) hXp.ne']
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ X)]
    have hlog3X : Real.log (3 * X) ≤ 2 * Real.log X := by
      rw [Real.log_mul (by norm_num) hXp.ne']
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by linarith : (3 : ℝ) ≤ X)]
    refine ⟨?_, ?_, ?_⟩
    · have hsqrt2 : Real.sqrt (2 * X) ≤ (3 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) hXp.le]
        have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 / 2 := by
          rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
      have h1 : 4 * Real.sqrt (2 * X) * Real.log (2 * X) ≤ 12 * X ^ (1 / 2 : ℝ) * Real.log X := by
        calc _ ≤ 4 * ((3 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) * (2 * Real.log X) := by
              have : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith); gcongr
          _ = 12 * X ^ (1 / 2 : ℝ) * Real.log X := by ring
      have hq_le : Real.log (q : ℝ) ≤ Real.log (q : ℝ) * (X ^ (1 / 2 : ℝ) * Real.log X) :=
        le_mul_of_one_le_right (Real.log_nonneg (by exact_mod_cast hq))
          (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) (by norm_num)) (by linarith))
      have hsum : Real.log (q : ℝ) + 4 * Real.sqrt (2 * X) * Real.log (2 * X) ≤
          (16 + Real.log (q : ℝ)) * X ^ (1 / 2 : ℝ) * Real.log X := by
        have : 0 ≤ X ^ (1 / 2 : ℝ) * Real.log X := by positivity
        linarith
      apply hsum.trans
      rw [le_div_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_right hpoly1 (by positivity : 0 ≤ X ^ (1 / 2 : ℝ))
      have hexp : X ^ (95 / 1000 : ℝ) * X ^ (1 / 2 : ℝ) = X ^ (595 / 1000 : ℝ) := by
        rw [← Real.rpow_add hXp]; norm_num
      rw [hexp] at hm
      linarith [show (16 + Real.log (q : ℝ)) * X ^ (1 / 2 : ℝ) * Real.log X * (2 * (Real.log X) ^ 2) =
        (32 + 2 * Real.log (q : ℝ)) * (Real.log X) ^ 3 * X ^ (1 / 2 : ℝ) by ring]
    · apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    · calc 4 * (q.totient : ℝ) * Real.log (3 * X) ≤ 4 * (q.totient : ℝ) * (2 * Real.log X) := by gcongr
        _ = 8 * (q.totient : ℝ) * (Real.log X) ^ 1 := by ring
        _ ≤ X ^ (595 / 1000 : ℝ) := hpoly2
  obtain ⟨Xpp, hXpp⟩ := eventually_atTop.mp hpp_ev
  obtain ⟨Npp, hNpp⟩ := exists_nat_ge (max Xpp 16)
  refine ⟨max (max X42 X_allχ) Npp, ?_⟩
  intro X y h hX hy_lo hy_hi hh_lo hh_hi
  have hX42 : X42 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hXallχ : X_allχ ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXNpp : Npp ≤ X := (le_max_right _ _).trans hX
  have hXR : max Xpp 16 ≤ (X : ℝ) := hNpp.trans (by exact_mod_cast hXNpp)
  have hXpp_le : Xpp ≤ (X : ℝ) := (le_max_left _ _).trans hXR
  have hX16 : (16 : ℝ) ≤ (X : ℝ) := (le_max_right _ _).trans hXR
  have hX16N : 16 ≤ X := by exact_mod_cast hX16
  obtain ⟨hpp1, hpp2, hpp3⟩ := hXpp (X : ℝ) hXpp_le
  have hLpos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  let I : Finset ℕ := Finset.Ioc y (y + h)
  have hI_eq : V2h.V9a h (y : ℝ) = I := by unfold V2h.V9a; simp [I]
  have hI_card : I.card = h := by simp [I]
  have hI_sub : I ⊆ Finset.range (2 * X + 1) := by
    intro k hk; have := Finset.mem_Ioc.mp hk; exact Finset.mem_range.mpr (by omega)
  let r : ZMod q := (b : ZMod q)
  have hr : IsUnit r := (ZMod.isUnit_iff_coprime b q).mpr hcop
  have hstep1 := V5d.V1c6 q I r
  have hstep2 : V5d.V6w q I r ≤ V5d.V8m q I :=
    Finset.le_sup' (V5d.V6w q I) (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)
  have hstep3 := Vel.V19w (q := q) I
  have hstep4 : (∑ k ∈ I, V5d.V7j k) ≤ 2 * Real.sqrt ((2 * X : ℕ) : ℝ) * Real.log ((2 * X : ℕ) : ℝ) :=
    V5d.V1cp (2 * X) (by omega) I hI_sub
  have hstep5 : (∑ k ∈ I.filter (fun k => ¬ k.Coprime q), ArithmeticFunction.vonMangoldt k) ≤
      Real.log (q : ℝ) + 2 * Real.sqrt ((2 * X : ℕ) : ℝ) * Real.log ((2 * X : ℕ) : ℝ) :=
    Vel.V1ne (q := q) (2 * X) (by omega) I hI_sub
  have hV8t : Vel.V8t q I ≤ (q.totient : ℝ) * ((h : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2)) := by
    rw [← Vel.V116 (q := q) I, ← hI_eq]
    have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
      simpa only [Nat.card_eq_fintype_card] using
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    calc
      (∑ χ : DirichletCharacter ℂ q,
          ‖Vel.V3n (V2h.V9a h (y : ℝ)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
            χ.primitiveCharacter‖)
          ≤ ∑ _χ : DirichletCharacter ℂ q, ((h : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2)) := by
            apply Finset.sum_le_sum; intro χ _
            by_cases hχ1 : χ = 1
            · subst hχ1; rw [V7e.V1jt]; exact h42 X hX42 y h hy_lo hy_hi hh_lo hh_hi
            · rw [V7e.V1ju χ hχ1]
              have hle : Xχ χ ≤ X := (Finset.le_sup (f := Xχ) (Finset.mem_univ χ)).trans hXallχ
              exact hXχ χ hχ1 X y h hle hy_lo hy_hi hh_lo hh_hi
      _ = (q.totient : ℝ) * ((h : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hdiv : Vel.V8t q I / (q.totient : ℝ) ≤ (h : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) := by
    rw [div_le_iff₀ hφpos]; linarith [hV8t]
  have hpp := hpp1.trans (div_le_div_of_nonneg_right hh_lo (by positivity))
  have hcast2X : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
  rw [hcast2X] at hstep4 hstep5
  have hV6t : V7d.V6t q I r ≤ (h : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have hhalf : (h : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) + (h : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) =
        (h : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
    linarith [hstep1, hstep2, hstep3, hstep4, hstep5, hdiv, hpp, hhalf]
  -- Extract lower bound on ∑_{p ∈ I, p prime, p ≡ b [MOD q]} log p
  have htheta_ge : (3 / 4 : ℝ) * (h : ℝ) / (q.totient : ℝ) ≤
      ∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r), if Nat.Prime k then Real.log (k : ℝ) else 0 := by
    have hre : ((h : ℝ) / (q.totient : ℝ)) -
        (∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r), if Nat.Prime k then Real.log (k : ℝ) else 0) ≤
        V7d.V6t q I r := by
      have hdiff_eq : (((∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r), if Nat.Prime k then Real.log (k : ℝ) else 0) -
          (h : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) =
          (∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r), V54.V76 k) - (I.card : ℂ) / (q.totient : ℂ) := by
        rw [hI_card, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_sum]
        simp [V54.V76]
      have hnorm_eq : V7d.V6t q I r =
          |(∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r), if Nat.Prime k then Real.log (k : ℝ) else 0) -
            (h : ℝ) / (q.totient : ℝ)| := by
        change ‖(∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r), V54.V76 k) - (I.card : ℂ) / (q.totient : ℂ)‖ = _
        rw [← hdiff_eq, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm_eq]
      have h' := neg_le_abs ((∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r), if Nat.Prime k then Real.log (k : ℝ) else 0) -
        (h : ℝ) / (q.totient : ℝ))
      linarith
    have herr_le : (h : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤ (h : ℝ) / (4 * (q.totient : ℝ)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hpp2) (Nat.cast_nonneg h)
    have hqeq : (h : ℝ) / (q.totient : ℝ) - (h : ℝ) / (4 * (q.totient : ℝ)) =
        (3 / 4 : ℝ) * (h : ℝ) / (q.totient : ℝ) := by ring
    linarith
  have hlog3X_pos : 0 < Real.log (3 * (X : ℝ)) := Real.log_pos (by linarith)
  have htheta_le : (∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r), if Nat.Prime k then Real.log (k : ℝ) else 0) ≤
      Real.log (3 * (X : ℝ)) * ((I.filter (fun p => p.Prime ∧ p ≡ b [MOD q])).card : ℝ) := by
    have hfilt : (∑ k ∈ I.filter (fun k : ℕ => (k : ZMod q) = r), if Nat.Prime k then Real.log (k : ℝ) else 0) =
        ∑ p ∈ I.filter (fun p => p.Prime ∧ p ≡ b [MOD q]), Real.log (p : ℝ) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext k; simp only [Finset.mem_filter, r, ZMod.natCast_eq_natCast_iff]
      tauto
    rw [hfilt]
    calc (∑ p ∈ I.filter (fun p => p.Prime ∧ p ≡ b [MOD q]), Real.log (p : ℝ))
        ≤ ∑ _p ∈ I.filter (fun p => p.Prime ∧ p ≡ b [MOD q]), Real.log (3 * (X : ℝ)) := by
          apply Finset.sum_le_sum; intro p hp
          have hpI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
          have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.1.pos
          exact Real.log_le_log (by exact_mod_cast hp_pos) (by exact_mod_cast (show p ≤ 3 * X by omega))
      _ = _ := by simp [mul_comm]
  have hIoc_le_Ico : ((I.filter (fun p => p.Prime ∧ p ≡ b [MOD q])).card : ℝ) ≤
      (((Finset.Ico y (y + h)).filter (fun p => p.Prime ∧ p ≡ b [MOD q])).card : ℝ) + 1 := by
    have hsub : I.filter (fun p => p.Prime ∧ p ≡ b [MOD q]) ⊆
        insert (y + h) ((Finset.Ico y (y + h)).filter (fun p => p.Prime ∧ p ≡ b [MOD q])) := by
      intro p hp
      obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
      have hp1 := (Finset.mem_Ioc.mp hpI).1
      have hp2 := (Finset.mem_Ioc.mp hpI).2
      by_cases heq : p = y + h
      · exact Finset.mem_insert.mpr (Or.inl heq)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hpP⟩))
    have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    exact_mod_cast hc
  have hcard_Ioc : (3 / 4 : ℝ) * (h : ℝ) / ((q.totient : ℝ) * Real.log (3 * (X : ℝ))) ≤
      ((I.filter (fun p => p.Prime ∧ p ≡ b [MOD q])).card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := htheta_ge.trans htheta_le
    have h2 := mul_le_mul_of_nonneg_right h1 hφpos.le
    have hlhs : (3 / 4 : ℝ) * (h : ℝ) / (q.totient : ℝ) * (q.totient : ℝ) = (3 / 4 : ℝ) * (h : ℝ) := by
      field_simp [hφpos.ne']
    linarith [hlhs, h2]
  have h1_le : (1 : ℝ) ≤ (1 / 4 : ℝ) * (h : ℝ) / ((q.totient : ℝ) * Real.log (3 * (X : ℝ))) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [hpp3, hh_lo]
  have hsub_eq : (3 / 4 : ℝ) * (h : ℝ) / ((q.totient : ℝ) * Real.log (3 * (X : ℝ))) -
      (1 / 4 : ℝ) * (h : ℝ) / ((q.totient : ℝ) * Real.log (3 * (X : ℝ))) =
      (h : ℝ) / (2 * (q.totient : ℝ) * Real.log (3 * (X : ℝ))) := by ring
  linarith [hcard_Ioc, hIoc_le_Ico, h1_le, hsub_eq]

end PointwiseShortAP35

/-! ### Section 4: Covering-Congruence Romanov Unique Representations on `[X, X + H)` for `H ≥ X^(3/5)` -/

section RomanovUnique35

open Task0ca92a344cd3bff02389c0efAux

private lemma first_moment_lower_35 (T M a b X_ap X H : ℕ)
    (hT_pos : 0 < T) (hM_pos : 0 < M)
    (hshift : ∀ n j : ℕ, n ≡ a [MOD M] → 1 ≤ j → 2 ^ (T * j) ≤ n → n - 2 ^ (T * j) ≡ b [MOD M])
    (hX_ap : ∀ X' y h : ℕ, X_ap ≤ X' → X' / 2 ≤ y → y ≤ X' →
      (X' : ℝ) ^ (595 / 1000 : ℝ) ≤ (h : ℝ) → h ≤ X' / 4 →
      (h : ℝ) / (2 * (M.totient : ℝ) * Real.log (3 * (X' : ℝ))) ≤
        (((Finset.Ico y (y + h)).filter (fun p => p.Prime ∧ p ≡ b [MOD M])).card : ℝ))
    (hX_ge : X_ap ≤ X)
    (hX_big : 10000 ≤ X)
    (hJ1_ge : Real.log (3 * (X : ℝ)) ≤ (T : ℝ) * ((Nat.log 2 (X / 2) / T : ℕ) : ℝ))
    (hHX : H ≤ X) (hH_595 : (X : ℝ) ^ (595 / 1000 : ℝ) ≤ ((H / 4 : ℕ) : ℝ)) (hH_50 : 50 ≤ H) :
    (H : ℝ) / (10 * (T : ℝ) * (M.totient : ℝ)) ≤
      ((∑ n ∈ (Finset.Ico X (X + H / 4)).filter (fun n => n ≡ a [MOD M]),
        ((Finset.Icc 1 (Nat.log 2 n / T)).filter (fun j => Nat.Prime (n - 2 ^ (T * j)))).card : ℕ) : ℝ) := by
  classical
  have hT_posR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  have hφ_pos : (0 : ℝ) < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM_pos
  let Ia := (Finset.Ico X (X + H / 4)).filter (fun n => n ≡ a [MOD M])
  let rT (n : ℕ) : ℕ :=
    ((Finset.Icc 1 (Nat.log 2 n / T)).filter (fun j => Nat.Prime (n - 2 ^ (T * j)))).card
  let J₁ := Nat.log 2 (X / 2) / T
  have hpow_le_half (j : ℕ) (hj : j ≤ J₁) : 2 ^ (T * j) ≤ X / 2 := by
    have h1 : T * j ≤ Nat.log 2 (X / 2) := (Nat.mul_le_mul_left T hj).trans (Nat.mul_div_le _ _)
    exact (Nat.pow_le_pow_right (by decide) h1).trans (Nat.pow_log_le_self 2 (by omega))
  have hlow_sum : (∑ j ∈ Finset.Icc 1 J₁, (Ia.filter (fun n => Nat.Prime (n - 2 ^ (T * j)))).card) ≤
      ∑ n ∈ Ia, rT n := by
    calc (∑ j ∈ Finset.Icc 1 J₁, (Ia.filter (fun n => Nat.Prime (n - 2 ^ (T * j)))).card)
        = ∑ j ∈ Finset.Icc 1 J₁, ∑ n ∈ Ia, if Nat.Prime (n - 2 ^ (T * j)) then 1 else 0 := by
            apply Finset.sum_congr rfl; intro j _; rw [Finset.card_filter]
      _ = ∑ n ∈ Ia, ∑ j ∈ Finset.Icc 1 J₁, if Nat.Prime (n - 2 ^ (T * j)) then 1 else 0 := Finset.sum_comm
      _ = ∑ n ∈ Ia, ((Finset.Icc 1 J₁).filter (fun j => Nat.Prime (n - 2 ^ (T * j)))).card := by
            apply Finset.sum_congr rfl; intro n _; rw [Finset.card_filter]
      _ ≤ ∑ n ∈ Ia, rT n := by
            apply Finset.sum_le_sum; intro n hn
            have hnX : X ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
            apply Finset.card_le_card; intro j hj
            obtain ⟨hjm, hjp⟩ := Finset.mem_filter.mp hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hjm).1,
              (Finset.mem_Icc.mp hjm).2.trans (Nat.div_le_div_right (Nat.log_mono_right (by omega)))⟩, hjp⟩
  have hb_add_mod (j : ℕ) (hj : 1 ≤ j) : b + 2 ^ (T * j) ≡ a [MOD M] := by
    let n₀ := a + M * (2 ^ (T * j) + 1)
    have hn₀_mod : n₀ ≡ a [MOD M] := by
      dsimp only [n₀]; rw [Nat.ModEq, Nat.add_mul_mod_self_left]
    have hpow_le : 2 ^ (T * j) ≤ n₀ := by
      dsimp only [n₀]
      calc 2 ^ (T * j) ≤ 1 * (2 ^ (T * j) + 1) := by omega
        _ ≤ M * (2 ^ (T * j) + 1) := Nat.mul_le_mul_right _ hM_pos
        _ ≤ a + M * (2 ^ (T * j) + 1) := Nat.le_add_left _ _
    have h1 := hshift n₀ j hn₀_mod hj hpow_le
    have h2 := h1.symm.add_right (2 ^ (T * j))
    rw [Nat.sub_add_cancel hpow_le] at h2
    exact h2.trans hn₀_mod
  have hterm_ge (j : ℕ) (hj : j ∈ Finset.Icc 1 J₁) :
      ((H / 4 : ℕ) : ℝ) / (2 * (M.totient : ℝ) * Real.log (3 * (X : ℝ))) ≤
        ((Ia.filter (fun n => Nat.Prime (n - 2 ^ (T * j)))).card : ℝ) := by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj2 : j ≤ J₁ := (Finset.mem_Icc.mp hj).2
    have hpow : 2 ^ (T * j) ≤ X / 2 := hpow_le_half j hj2
    let y := X - 2 ^ (T * j)
    have hy_lo : X / 2 ≤ y := by dsimp [y]; omega
    have hy_hi : y ≤ X := Nat.sub_le X (2 ^ (T * j))
    have hh_hi : H / 4 ≤ X / 4 := by omega
    have hap := hX_ap X y (H / 4) hX_ge hy_lo hy_hi hH_595 hh_hi
    have hinj : ((Finset.Ico y (y + H / 4)).filter (fun p => p.Prime ∧ p ≡ b [MOD M])).card ≤
        (Ia.filter (fun n => Nat.Prime (n - 2 ^ (T * j)))).card := by
      apply Finset.card_le_card_of_injOn (fun p => p + 2 ^ (T * j))
      · intro p hp
        obtain ⟨hpI, hpP, hpb⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_Ico.mp hpI
        dsimp only [y] at hp1 hp2
        dsimp only
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
        · exact (hpb.add_right (2 ^ (T * j))).trans (hb_add_mod j hj1)
        · simpa only [Nat.add_sub_cancel] using hpP
      · intro p₁ _ p₂ _ heq; exact Nat.add_right_cancel heq
    exact hap.trans (by exact_mod_cast hinj)
  have hsum_ge : (J₁ : ℝ) * (((H / 4 : ℕ) : ℝ) / (2 * (M.totient : ℝ) * Real.log (3 * (X : ℝ)))) ≤
      ((∑ n ∈ Ia, rT n : ℕ) : ℝ) := by
    have h1 : (J₁ : ℝ) * (((H / 4 : ℕ) : ℝ) / (2 * (M.totient : ℝ) * Real.log (3 * (X : ℝ)))) ≤
        ∑ j ∈ Finset.Icc 1 J₁, ((Ia.filter (fun n => Nat.Prime (n - 2 ^ (T * j)))).card : ℝ) := by
      calc _ = ∑ _j ∈ Finset.Icc 1 J₁, (((H / 4 : ℕ) : ℝ) / (2 * (M.totient : ℝ) * Real.log (3 * (X : ℝ)))) := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hterm_ge
    exact h1.trans (by exact_mod_cast hlow_sum)
  have hH4_ge : (1 / 5 : ℝ) * (H : ℝ) ≤ ((H / 4 : ℕ) : ℝ) := by
    have hdm := Nat.div_add_mod H 4
    have hmlt := Nat.mod_lt H (by decide : 0 < 4)
    have hcast : (4 : ℝ) * ((H / 4 : ℕ) : ℝ) + ((H % 4 : ℕ) : ℝ) = (H : ℝ) := by exact_mod_cast hdm
    have hmltR : ((H % 4 : ℕ) : ℝ) < 4 := by exact_mod_cast hmlt
    have h50R : (50 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_50
    linarith
  have hlog3X_pos : 0 < Real.log (3 * (X : ℝ)) := by
    apply Real.log_pos
    have : (10000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_big
    linarith
  have hJ1_div : Real.log (3 * (X : ℝ)) / (T : ℝ) ≤ (J₁ : ℝ) :=
    (div_le_iff₀ hT_posR).mpr (by linarith [hJ1_ge])
  calc (H : ℝ) / (10 * (T : ℝ) * (M.totient : ℝ))
      = (Real.log (3 * (X : ℝ)) / (T : ℝ)) *
          (((1 / 5 : ℝ) * (H : ℝ)) / (2 * (M.totient : ℝ) * Real.log (3 * (X : ℝ)))) := by
        field_simp [hT_posR.ne', hφ_pos.ne', hlog3X_pos.ne']; ring
    _ ≤ (J₁ : ℝ) * (((H / 4 : ℕ) : ℝ) / (2 * (M.totient : ℝ) * Real.log (3 * (X : ℝ)))) :=
        mul_le_mul hJ1_div (div_le_div_of_nonneg_right hH4_ge (by positivity)) (by positivity) (Nat.cast_nonneg J₁)
    _ ≤ ((∑ n ∈ Ia, rT n : ℕ) : ℝ) := hsum_ge

private lemma second_moment_upper_35 (T M a b N_sieve X H : ℕ) (C_ord : ℝ)
    (hC_ord : 0 < C_ord) (hT_ge : 24 ≤ T) (hM_pos : 0 < M) (hb_lt : b < M)
    (hR_lvl : 1600000 * C_ord * Real.log (2 * (T : ℝ)) ≤ (T : ℝ))
    (hStep : ∀ T' J : ℕ, 2 ≤ T' →
      (∑ h ∈ Finset.Icc 1 J, Goldbach.ShortShift.A (T' * h)) ≤ C_ord * Real.log (2 * (T' : ℝ)) * (J : ℝ))
    (hdvd_diff : ∀ j₁ j₂ : ℕ, 1 ≤ j₁ → j₁ < j₂ → M ∣ 2 ^ (T * j₂) - 2 ^ (T * j₁))
    (hshift : ∀ n j : ℕ, n ≡ a [MOD M] → 1 ≤ j → 2 ^ (T * j) ≤ n → n - 2 ^ (T * j) ≡ b [MOD M])
    (hN_sieve : ∀ L ≥ N_sieve, ∀ Δ u₀ : ℕ, 0 < Δ →
      (((Finset.Ico u₀ (u₀ + L)).filter (fun u =>
          Nat.Prime (M * u + b) ∧ Nat.Prime (M * (u + Δ) + b))).card : ℝ) * (Real.log L) ^ 2 ≤
        4114 * (L : ℝ) * ((M : ℝ) / (M.totient : ℝ)) * Conjectures.Goldbach.ShiftPairSieve.Foundation.CentralSelberg.singular (M * Δ))
    (hX_big : 10000 ≤ X) (hHX : H ≤ X)
    (hH_sieve : N_sieve ≤ H / (4 * M) + 2)
    (hH_8M : 8 * M ≤ H)
    (hH_sq : 3 * (X : ℝ) ≤ (((H / (4 * M) + 2 : ℕ) : ℝ)) ^ 2) :
    ((∑ n ∈ (Finset.Ico X (X + H / 4)).filter (fun n => n ≡ a [MOD M]),
        let r := ((Finset.Icc 1 (Nat.log 2 n / T)).filter (fun j => Nat.Prime (n - 2 ^ (T * j)))).card
        r * (r - 1) : ℕ) : ℝ) ≤
      (H : ℝ) / (20 * (T : ℝ) * (M.totient : ℝ)) := by
  classical
  have hT_pos : 0 < T := by omega
  have hT_posR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hφ_pos : (0 : ℝ) < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM_pos
  let Ia := (Finset.Ico X (X + H / 4)).filter (fun n => n ≡ a [MOD M])
  let rT (n : ℕ) : ℕ :=
    ((Finset.Icc 1 (Nat.log 2 n / T)).filter (fun j => Nat.Prime (n - 2 ^ (T * j)))).card
  let J₂ := Nat.log 2 (2 * X) / T
  let Lu := H / (4 * M) + 2
  have hLu_le : (Lu : ℝ) ≤ (H : ℝ) / (2 * (M : ℝ)) := by
    have hdiv_le : ((H / (4 * M) : ℕ) : ℝ) ≤ (H : ℝ) / (4 * (M : ℝ)) := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using Nat.cast_div_le (m := H) (n := 4 * M) (α := ℝ)
    have h8MR : (8 : ℝ) * (M : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_8M
    have h2le : (2 : ℝ) ≤ (H : ℝ) / (4 * (M : ℝ)) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hLu_cast : (Lu : ℝ) = ((H / (4 * M) : ℕ) : ℝ) + 2 := by dsimp [Lu]; push_cast; rfl
    linarith [show (H : ℝ) / (4 * (M : ℝ)) + (H : ℝ) / (4 * (M : ℝ)) = (H : ℝ) / (2 * (M : ℝ)) by ring]
  have hlog_Lu_ge : Real.log (3 * (X : ℝ)) ≤ 2 * Real.log (Lu : ℝ) := by
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 3 * (X : ℝ)) hH_sq
    rwa [Real.log_pow, Nat.cast_ofNat] at hlog
  have hlog_Lu_pos : 0 < Real.log (Lu : ℝ) := by
    have h3 : 0 < Real.log (3 * (X : ℝ)) := by
      apply Real.log_pos
      have : (10000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_big
      linarith
    linarith
  have hpair_bound (j₁ j₂ : ℕ) (hj1 : 1 ≤ j₁) (hj12 : j₁ < j₂) :
      ((Ia.filter (fun n => Nat.Prime (n - 2 ^ (T * j₁)) ∧ Nat.Prime (n - 2 ^ (T * j₂)))).card : ℝ) *
          (Real.log (Lu : ℝ)) ^ 2 ≤
        4114 * (Lu : ℝ) * ((M : ℝ) / (M.totient : ℝ)) * Goldbach.ShortShift.A (T * (j₂ - j₁)) := by
    let Δ := (2 ^ (T * j₂) - 2 ^ (T * j₁)) / M
    have hdvdM : M ∣ 2 ^ (T * j₂) - 2 ^ (T * j₁) := hdvd_diff j₁ j₂ hj1 hj12
    have hMD : M * Δ = 2 ^ (T * j₂) - 2 ^ (T * j₁) := Nat.mul_div_cancel' hdvdM
    have hΔ_pos : 0 < Δ := by
      have hlt : 2 ^ (T * j₁) < 2 ^ (T * j₂) :=
        Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left hj12 hT_pos)
      have hpos : 0 < 2 ^ (T * j₂) - 2 ^ (T * j₁) := Nat.sub_pos_of_lt hlt
      rw [← hMD] at hpos
      rcases Nat.eq_zero_or_pos Δ with h0 | h0
      · rw [h0, mul_zero] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
      · exact h0
    let s := max X (2 ^ (T * j₂))
    let u₀ := (s - 2 ^ (T * j₂)) / M
    have hinj : (Ia.filter (fun n => Nat.Prime (n - 2 ^ (T * j₁)) ∧ Nat.Prime (n - 2 ^ (T * j₂)))).card ≤
        ((Finset.Ico u₀ (u₀ + Lu)).filter (fun u => Nat.Prime (M * u + b) ∧ Nat.Prime (M * (u + Δ) + b))).card := by
      apply Finset.card_le_card_of_injOn (fun n => (n - 2 ^ (T * j₂)) / M)
      · intro n hn
        obtain ⟨hnIa, hp1, hp2⟩ := Finset.mem_filter.mp hn
        obtain ⟨hnI, hna⟩ := Finset.mem_filter.mp hnIa
        obtain ⟨hnX, hnXH⟩ := Finset.mem_Ico.mp hnI
        have hpow_le : 2 ^ (T * j₂) ≤ n := by
          by_contra hgt; push Not at hgt
          rw [Nat.sub_eq_zero_of_le hgt.le] at hp2; exact Nat.not_prime_zero hp2
        have hmod_b : n - 2 ^ (T * j₂) ≡ b [MOD M] := hshift n j₂ hna (by omega) hpow_le
        rw [Nat.ModEq, Nat.mod_eq_of_lt hb_lt] at hmod_b
        have hdecomp : M * ((n - 2 ^ (T * j₂)) / M) + b = n - 2 ^ (T * j₂) := by
          rw [← hmod_b]; exact Nat.div_add_mod (n - 2 ^ (T * j₂)) M
        have hdecomp1 : M * (((n - 2 ^ (T * j₂)) / M) + Δ) + b = n - 2 ^ (T * j₁) := by
          have hpow12 : 2 ^ (T * j₁) ≤ 2 ^ (T * j₂) :=
            Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left T hj12.le)
          calc M * (((n - 2 ^ (T * j₂)) / M) + Δ) + b
              = (M * ((n - 2 ^ (T * j₂)) / M) + b) + M * Δ := by ring
            _ = (n - 2 ^ (T * j₂)) + (2 ^ (T * j₂) - 2 ^ (T * j₁)) := by rw [hdecomp, hMD]
            _ = n - 2 ^ (T * j₁) := by omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, by rw [hdecomp]; exact hp2, by rw [hdecomp1]; exact hp1⟩
        · exact Nat.div_le_div_right (by have : s ≤ n := max_le hnX hpow_le; omega)
        · have hs_ge : X ≤ s := le_max_left _ _
          have hsub_lt : n - 2 ^ (T * j₂) < (s - 2 ^ (T * j₂)) + H / 4 := by omega
          have hq_le : (n - 2 ^ (T * j₂)) / M ≤ (s - 2 ^ (T * j₂)) / M + (H / 4) / M + 1 := by
            have h1 := Nat.div_add_mod (s - 2 ^ (T * j₂)) M
            have h2 := Nat.div_add_mod (H / 4) M
            have h3 := Nat.mod_lt (s - 2 ^ (T * j₂)) hM_pos
            have h4 := Nat.mod_lt (H / 4) hM_pos
            have h5 : n - 2 ^ (T * j₂) < M * ((s - 2 ^ (T * j₂)) / M + (H / 4) / M + 2) := by nlinarith
            have h6 := (Nat.div_lt_iff_lt_mul hM_pos).mpr (by simpa [mul_comm] using h5)
            omega
          have hdiv4M : (H / 4) / M = H / (4 * M) := by rw [Nat.div_div_eq_div_mul]
          dsimp only [u₀, Lu]; omega
      · intro n₁ hn₁ n₂ hn₂ heq
        obtain ⟨hnIa1, _, hp2_1⟩ := Finset.mem_filter.mp hn₁
        obtain ⟨hnIa2, _, hp2_2⟩ := Finset.mem_filter.mp hn₂
        have hpow1 : 2 ^ (T * j₂) ≤ n₁ := by
          by_contra hgt; push Not at hgt
          rw [Nat.sub_eq_zero_of_le hgt.le] at hp2_1; exact Nat.not_prime_zero hp2_1
        have hpow2 : 2 ^ (T * j₂) ≤ n₂ := by
          by_contra hgt; push Not at hgt
          rw [Nat.sub_eq_zero_of_le hgt.le] at hp2_2; exact Nat.not_prime_zero hp2_2
        have hm1 : n₁ - 2 ^ (T * j₂) ≡ b [MOD M] := hshift n₁ j₂ (Finset.mem_filter.mp hnIa1).2 (by omega) hpow1
        have hm2 : n₂ - 2 ^ (T * j₂) ≡ b [MOD M] := hshift n₂ j₂ (Finset.mem_filter.mp hnIa2).2 (by omega) hpow2
        rw [Nat.ModEq, Nat.mod_eq_of_lt hb_lt] at hm1 hm2
        have hd1 : M * ((n₁ - 2 ^ (T * j₂)) / M) + b = n₁ - 2 ^ (T * j₂) := by rw [← hm1]; exact Nat.div_add_mod _ M
        have hd2 : M * ((n₂ - 2 ^ (T * j₂)) / M) + b = n₂ - 2 ^ (T * j₂) := by rw [← hm2]; exact Nat.div_add_mod _ M
        change (n₁ - 2 ^ (T * j₂)) / M = (n₂ - 2 ^ (T * j₂)) / M at heq
        have hmul : n₁ - 2 ^ (T * j₂) = n₂ - 2 ^ (T * j₂) := by
          simpa [hd1, hd2] using congrArg (fun z => M * z + b) heq
        omega
    have hgap : Conjectures.Goldbach.ShiftPairSieve.Foundation.CentralSelberg.singular (M * Δ) = Goldbach.ShortShift.A (T * (j₂ - j₁)) := by
      rw [hMD, Goldbach.ShortShift.gap (T * j₁) (T * j₂) (by nlinarith)
        (Nat.mul_lt_mul_of_pos_left hj12 hT_pos), ← Nat.mul_sub_left_distrib]
    have hsieve := hN_sieve Lu hH_sieve Δ u₀ hΔ_pos
    rw [hgap] at hsieve
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hinj) (sq_nonneg _)).trans hsieve
  let pairsSet := Goldbach.ShortComb.increasing (Finset.Icc 1 J₂)
  have hcomb : (∑ n ∈ Ia, rT n * (rT n - 1)) ≤
      2 * ∑ u ∈ pairsSet,
        (Ia.filter (fun n => Nat.Prime (n - 2 ^ (T * u.1)) ∧ Nat.Prime (n - 2 ^ (T * u.2)))).card := by
    have hpoint (n : ℕ) (hn : n ∈ Ia) :
        rT n * (rT n - 1) ≤
          2 * ∑ u ∈ pairsSet, if Nat.Prime (n - 2 ^ (T * u.1)) ∧ Nat.Prime (n - 2 ^ (T * u.2)) then 1 else 0 := by
      let Sn := (Finset.Icc 1 (Nat.log 2 n / T)).filter (fun j => Nat.Prime (n - 2 ^ (T * j)))
      have hn_lt : n < 2 * X := by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2; omega
      have hSn_sub : Sn ⊆ Finset.Icc 1 J₂ := fun j hj =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1,
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2.trans (Nat.div_le_div_right (Nat.log_mono_right hn_lt.le))⟩
      have hprod_split : Sn.card * (Sn.card - 1) = ((Sn ×ˢ Sn).filter (fun u => u.1 ≠ u.2)).card := by
        have htot : (Sn ×ˢ Sn).card = Sn.card * Sn.card := Finset.card_product Sn Sn
        have hdiag : ((Sn ×ˢ Sn).filter (fun u => u.1 = u.2)).card = Sn.card := by
          apply Finset.card_bij (fun u _ => u.1)
          · intro u hu; exact (Finset.mem_product.mp (Finset.mem_filter.mp hu).1).1
          · intro u₁ hu₁ u₂ hu₂ heq
            exact Prod.ext heq ((Finset.mem_filter.mp hu₁).2.symm.trans (heq.trans (Finset.mem_filter.mp hu₂).2))
          · intro j hj; exact ⟨(j, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, hj⟩, rfl⟩, rfl⟩
        have hadd := Finset.card_filter_add_card_filter_not (fun u : ℕ × ℕ => u.1 = u.2) (s := Sn ×ˢ Sn)
        rw [htot, hdiag] at hadd
        have hmul : Sn.card * (Sn.card - 1) + Sn.card = Sn.card * Sn.card := by
          rcases h : Sn.card with _ | k
          · simp
          · simp [Nat.mul_succ, Nat.add_comm]
        have heq : ((Sn ×ˢ Sn).filter (fun u => u.1 ≠ u.2)).card + Sn.card =
            Sn.card * (Sn.card - 1) + Sn.card := by
          calc ((Sn ×ˢ Sn).filter (fun u => u.1 ≠ u.2)).card + Sn.card
              = Sn.card + ((Sn ×ˢ Sn).filter (fun u => ¬ u.1 = u.2)).card := by rw [add_comm]
            _ = Sn.card * Sn.card := hadd
            _ = Sn.card * (Sn.card - 1) + Sn.card := hmul.symm
        exact (Nat.add_right_cancel heq).symm
      have hneq_eq : ((Sn ×ˢ Sn).filter (fun u => u.1 ≠ u.2)).card =
          2 * ((Sn ×ˢ Sn).filter (fun u => u.1 < u.2)).card := by
        have hdisj : Disjoint ((Sn ×ˢ Sn).filter (fun u => u.1 < u.2))
            ((Sn ×ˢ Sn).filter (fun u => u.2 < u.1)) := by
          rw [Finset.disjoint_left]; intro u h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hunion : (Sn ×ˢ Sn).filter (fun u => u.1 ≠ u.2) =
            (Sn ×ˢ Sn).filter (fun u => u.1 < u.2) ∪ (Sn ×ˢ Sn).filter (fun u => u.2 < u.1) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hm, hne⟩; exact (lt_or_gt_of_ne hne).elim (fun h => Or.inl ⟨hm, h⟩) (fun h => Or.inr ⟨hm, h⟩)
          · rintro (⟨hm, h⟩ | ⟨hm, h⟩) <;> exact ⟨hm, by omega⟩
        have hsym : ((Sn ×ˢ Sn).filter (fun u => u.2 < u.1)).card =
            ((Sn ×ˢ Sn).filter (fun u => u.1 < u.2)).card := by
          apply Finset.card_bij (fun u _ => (u.2, u.1))
          · intro u hu; obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp hu; obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
          · intro u₁ _ u₂ _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
          · intro u hu; obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp hu; obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
            exact ⟨(u.2, u.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩
        rw [hunion, Finset.card_union_of_disjoint hdisj, hsym, two_mul]
      change Sn.card * (Sn.card - 1) ≤ _
      rw [hprod_split, hneq_eq]
      apply Nat.mul_le_mul_left 2
      rw [← Finset.card_filter]
      apply Finset.card_le_card; intro u hu
      obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp hu; obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hSn_sub h1, hSn_sub h2⟩, hlt⟩,
        (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    calc ∑ n ∈ Ia, rT n * (rT n - 1)
        ≤ ∑ n ∈ Ia, 2 * ∑ u ∈ pairsSet,
            if Nat.Prime (n - 2 ^ (T * u.1)) ∧ Nat.Prime (n - 2 ^ (T * u.2)) then 1 else 0 :=
          Finset.sum_le_sum hpoint
      _ = 2 * ∑ n ∈ Ia, ∑ u ∈ pairsSet,
            if Nat.Prime (n - 2 ^ (T * u.1)) ∧ Nat.Prime (n - 2 ^ (T * u.2)) then 1 else 0 := by rw [← Finset.mul_sum]
      _ = 2 * ∑ u ∈ pairsSet, ∑ n ∈ Ia,
            if Nat.Prime (n - 2 ^ (T * u.1)) ∧ Nat.Prime (n - 2 ^ (T * u.2)) then 1 else 0 := by rw [Finset.sum_comm]
      _ = _ := by congr 1; apply Finset.sum_congr rfl; intro u _; rw [Finset.card_filter]
  have hA_nn : ∀ h : ℕ, 0 ≤ Goldbach.ShortShift.A (T * h) := fun h => by
    unfold Goldbach.ShortShift.A; apply Finset.prod_nonneg; intro p hp
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    positivity
  have hsum_A : (∑ u ∈ pairsSet, Goldbach.ShortShift.A (T * (u.2 - u.1))) ≤
      C_ord * Real.log (2 * (T : ℝ)) * (J₂ : ℝ) ^ 2 := by
    calc _ ≤ (J₂ : ℝ) * ∑ h ∈ Finset.Icc 1 J₂, Goldbach.ShortShift.A (T * h) :=
            Goldbach.ShortComb.gap_mass J₂ (fun h => Goldbach.ShortShift.A (T * h)) hA_nn
      _ ≤ (J₂ : ℝ) * (C_ord * Real.log (2 * (T : ℝ)) * (J₂ : ℝ)) :=
            mul_le_mul_of_nonneg_left (hStep T J₂ (by omega)) (Nat.cast_nonneg J₂)
      _ = C_ord * Real.log (2 * (T : ℝ)) * (J₂ : ℝ) ^ 2 := by ring
  have hsum_pairs_mul :
      ((∑ u ∈ pairsSet,
          (Ia.filter (fun n => Nat.Prime (n - 2 ^ (T * u.1)) ∧ Nat.Prime (n - 2 ^ (T * u.2)))).card : ℕ) : ℝ) *
        (Real.log (Lu : ℝ)) ^ 2 ≤
      4114 * (Lu : ℝ) * ((M : ℝ) / (M.totient : ℝ)) * (C_ord * Real.log (2 * (T : ℝ)) * (J₂ : ℝ) ^ 2) := by
    push_cast; rw [Finset.sum_mul]
    calc _ ≤ ∑ u ∈ pairsSet, 4114 * (Lu : ℝ) * ((M : ℝ) / (M.totient : ℝ)) * Goldbach.ShortShift.A (T * (u.2 - u.1)) := by
            apply Finset.sum_le_sum; intro u hu
            obtain ⟨hup, hlt⟩ := Finset.mem_filter.mp hu
            exact hpair_bound u.1 u.2 (Finset.mem_Icc.mp (Finset.mem_product.mp hup).1).1 hlt
      _ = 4114 * (Lu : ℝ) * ((M : ℝ) / (M.totient : ℝ)) *
            ∑ u ∈ pairsSet, Goldbach.ShortShift.A (T * (u.2 - u.1)) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_A (by positivity)
  have hJ2_le : (J₂ : ℝ) ≤ 2 * Real.log (3 * (X : ℝ)) / (T : ℝ) := by
    have h1 : T * J₂ ≤ Nat.log 2 (2 * X) := Nat.mul_div_le _ _
    have h2 : (2 : ℝ) ^ (T * J₂) ≤ (3 * X : ℕ) := by
      exact_mod_cast ((Nat.pow_le_pow_right (by decide) h1).trans (Nat.pow_log_le_self 2 (by omega))).trans (by omega : 2 * X ≤ 3 * X)
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at h3
    rw [le_div_iff₀ hT_posR]
    nlinarith [h3, Real.log_two_gt_d9, mul_nonneg hT_posR.le (Nat.cast_nonneg J₂)]
  have hJ2_div_log : (J₂ : ℝ) ^ 2 / (Real.log (Lu : ℝ)) ^ 2 ≤ 16 / (T : ℝ) ^ 2 := by
    have h1 : (J₂ : ℝ) ≤ 4 * Real.log (Lu : ℝ) / (T : ℝ) :=
      hJ2_le.trans (by rw [div_le_div_iff_of_pos_right hT_posR]; linarith)
    rw [div_le_iff₀ (sq_pos_of_pos hlog_Lu_pos)]
    calc (J₂ : ℝ) ^ 2 ≤ (4 * Real.log (Lu : ℝ) / (T : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg J₂) h1 2
      _ = 16 / (T : ℝ) ^ 2 * (Real.log (Lu : ℝ)) ^ 2 := by ring
  have hLu_euler : (Lu : ℝ) * ((M : ℝ) / (M.totient : ℝ)) ≤ (H : ℝ) / (2 * (M.totient : ℝ)) := by
    calc (Lu : ℝ) * ((M : ℝ) / (M.totient : ℝ))
        ≤ ((H : ℝ) / (2 * (M : ℝ))) * ((M : ℝ) / (M.totient : ℝ)) := mul_le_mul_of_nonneg_right hLu_le (by positivity)
      _ = (H : ℝ) / (2 * (M.totient : ℝ)) := by field_simp [hMposR.ne', hφ_pos.ne']
  have hlogT_nn : 0 ≤ Real.log (2 * (T : ℝ)) :=
    Real.log_nonneg (by linarith [show (24 : ℝ) ≤ T by exact_mod_cast hT_ge])
  have hdiv_pairs :
      ((∑ u ∈ pairsSet,
          (Ia.filter (fun n => Nat.Prime (n - 2 ^ (T * u.1)) ∧ Nat.Prime (n - 2 ^ (T * u.2)))).card : ℕ) : ℝ) ≤
      4114 * ((H : ℝ) / (2 * (M.totient : ℝ))) * (C_ord * Real.log (2 * (T : ℝ))) * (16 / (T : ℝ) ^ 2) := by
    have h1 := (le_div_iff₀ (sq_pos_of_pos hlog_Lu_pos)).mpr hsum_pairs_mul
    calc _ ≤ 4114 * ((Lu : ℝ) * ((M : ℝ) / (M.totient : ℝ))) * (C_ord * Real.log (2 * (T : ℝ))) *
            ((J₂ : ℝ) ^ 2 / (Real.log (Lu : ℝ)) ^ 2) := h1.trans_eq (by ring)
      _ ≤ 4114 * ((H : ℝ) / (2 * (M.totient : ℝ))) * (C_ord * Real.log (2 * (T : ℝ))) * (16 / (T : ℝ) ^ 2) := by
          gcongr
  have hcoeff : 4114 * 16 * C_ord * Real.log (2 * (T : ℝ)) ≤ (T : ℝ) / 20 := by nlinarith
  have hcombR : ((∑ n ∈ Ia, rT n * (rT n - 1) : ℕ) : ℝ) ≤
      2 * ((∑ u ∈ pairsSet,
          (Ia.filter (fun n => Nat.Prime (n - 2 ^ (T * u.1)) ∧ Nat.Prime (n - 2 ^ (T * u.2)))).card : ℕ) : ℝ) := by
    exact_mod_cast hcomb
  calc ((∑ n ∈ Ia, rT n * (rT n - 1) : ℕ) : ℝ)
      ≤ 2 * (4114 * ((H : ℝ) / (2 * (M.totient : ℝ))) * (C_ord * Real.log (2 * (T : ℝ))) * (16 / (T : ℝ) ^ 2)) :=
        hcombR.trans (mul_le_mul_of_nonneg_left hdiv_pairs (by norm_num))
    _ = (4114 * 16 * C_ord * Real.log (2 * (T : ℝ))) * ((H : ℝ) / ((T : ℝ) ^ 2 * (M.totient : ℝ))) := by ring
    _ ≤ ((T : ℝ) / 20) * ((H : ℝ) / ((T : ℝ) ^ 2 * (M.totient : ℝ))) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = (H : ℝ) / (20 * (T : ℝ) * (M.totient : ℝ)) := by field_simp [hT_posR.ne', hφ_pos.ne']

/-- Main theorem for `H ≥ X^(3/5)`. -/
theorem main_result_35 :
    ∃ (c : ℝ), (0 : ℝ) < c ∧ ∃ (T₀ : ℕ), ∀ (X H : ℕ),
      T₀ ≤ X → X ^ (3 : ℕ) ≤ H ^ (5 : ℕ) → H ≤ X →
      have B : Finset ℕ := Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) (X + H));
      have U : Finset ℕ := Finset.filter Odd (Finset.Ico X (X + H));
      c * (↑H : ℝ) ≤ (↑{n ∈ U | {j ∈ B | Nat.Prime (n - (2 : ℕ) ^ j)}.card = (1 : ℕ)}.card : ℝ) := by
  classical
  obtain ⟨C_ord, hC_ord, hStep⟩ := romanov_step_sum
  obtain ⟨R, hR_lvl⟩ := choose_tower_level C_ord hC_ord
  set T := coverPeriod R
  set M := coverMod R
  have hT_ge : 24 ≤ T := by
    change 24 ≤ coverPeriod R; unfold coverPeriod
    have : 1 ≤ 2 ^ R := Nat.one_le_two_pow; omega
  have hT_pos : 0 < T := by omega
  have hM_pos : 0 < M := coverMod_pos R
  have hM_even : 2 ∣ M := two_dvd_coverMod R
  have hM_sq : Squarefree M := coverMod_squarefree R
  have hφ_pos : (0 : ℝ) < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM_pos
  have hT_posR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  obtain ⟨a, b, _ha_lt, hb_lt, hb_cop, ha_odd, hcov, hshift⟩ := exists_cover_residues R
  obtain ⟨X_ap, hX_ap⟩ := primes_in_ap_short_lower M b hM_pos hb_lt hb_cop
  obtain ⟨N_sieve, hN_sieve⟩ := ap_pairs_bound M b hM_pos hM_even hM_sq
  -- Asymptotic threshold X₀ so all side conditions hold for X ≥ X₀ and H ≥ X^(3/5)
  have hev_thresh : ∀ᶠ X : ℝ in atTop,
      (X ^ (595 / 1000 : ℝ) + 1) * 4 ≤ X ^ (3 / 5 : ℝ) ∧
      (4 * (M : ℝ)) * (N_sieve : ℝ) ≤ X ^ (3 / 5 : ℝ) ∧
      8 * (M : ℝ) + 50 ≤ X ^ (3 / 5 : ℝ) ∧
      3 * X ≤ (X ^ (3 / 5 : ℝ) / (4 * (M : ℝ))) ^ 2 ∧
      Real.log (3 * X) ≤ (Real.log (X / 2) / Real.log 2 - (T : ℝ) - 1) ∧
      ((oddPrimes R).card : ℝ) * (Real.log (2 * X) / Real.log 2 + 2) ≤
        X ^ (3 / 5 : ℝ) / (40 * (T : ℝ) * (M.totient : ℝ)) := by
    filter_upwards [
      eventually_polylog_le_rpow 8 0 (by norm_num : (0 : ℝ) < 5 / 1000),
      eventually_polylog_le_rpow ((4 * (M : ℝ)) * (N_sieve : ℝ) + 8 * (M : ℝ) + 50) 0 (by norm_num : (0 : ℝ) < 3 / 5),
      eventually_polylog_le_rpow (48 * (M : ℝ) ^ 2) 0 (by norm_num : (0 : ℝ) < 1 / 5),
      eventually_polylog_le_rpow (40 * (T : ℝ) * (M.totient : ℝ) * ((oddPrimes R).card + 1 : ℝ) * 8) 1
        (by norm_num : (0 : ℝ) < 3 / 5),
      Real.tendsto_log_atTop.eventually_ge_atTop (4 * ((T : ℝ) + 10)),
      eventually_ge_atTop (10000 : ℝ)] with X h1 h2 h3 h4 hL hX10k
    have hXp : 0 < X := by linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [pow_zero, mul_one] at h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h595 : 1 ≤ X ^ (595 / 1000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      calc (X ^ (595 / 1000 : ℝ) + 1) * 4 ≤ 8 * X ^ (595 / 1000 : ℝ) := by linarith
        _ ≤ X ^ (5 / 1000 : ℝ) * X ^ (595 / 1000 : ℝ) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = X ^ (3 / 5 : ℝ) := by rw [← Real.rpow_add hXp]; norm_num
    · have : 0 ≤ 8 * (M : ℝ) + 50 := by positivity
      linarith
    · have : 0 ≤ (4 * (M : ℝ)) * (N_sieve : ℝ) := by positivity
      linarith
    · rw [div_pow, ← Real.rpow_natCast (X ^ (3 / 5 : ℝ)) 2, ← Real.rpow_mul hXp.le,
        le_div_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_right h3 hXp.le
      have hexp : X ^ (1 / 5 : ℝ) * X = X ^ ((3 / 5 : ℝ) * (2 : ℕ)) := by
        conv_lhs => rhs; rw [← Real.rpow_one X]
        rw [← Real.rpow_add hXp]; norm_num
      rw [hexp] at hm
      linarith [show 3 * X * (4 * (M : ℝ)) ^ 2 = 48 * (M : ℝ) ^ 2 * X by ring]
    · have hlog3X : Real.log (3 * X) = Real.log 3 + Real.log X := Real.log_mul (by norm_num) hXp.ne'
      have hlogX2 : Real.log (X / 2) = Real.log X - Real.log 2 := Real.log_div hXp.ne' (by norm_num)
      have hlog2_lt : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
      have hlog3_lt : Real.log 3 ≤ 2 := by
        calc Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
          _ = 2 * Real.log 2 := by rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
          _ ≤ 2 := by linarith [Real.log_two_lt_d9]
      rw [hlog3X, hlogX2]
      have hdiv : (10 / 7 : ℝ) * (Real.log X - Real.log 2) ≤ (Real.log X - Real.log 2) / Real.log 2 := by
        rw [le_div_iff₀ hlog2_pos]
        have : 0 ≤ Real.log X - Real.log 2 := by linarith
        nlinarith
      linarith
    · have hlog2X : Real.log (2 * X) ≤ 2 * Real.log X := by
        rw [Real.log_mul (by norm_num) hXp.ne']
        linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ X)]
      have hdiv2 : Real.log (2 * X) / Real.log 2 ≤ 4 * Real.log X := by
        rw [div_le_iff₀ hlog2_pos]
        nlinarith [Real.log_two_gt_d9, hlog2X]
      have hbr : Real.log (2 * X) / Real.log 2 + 2 ≤ 8 * Real.log X := by linarith
      rw [le_div_iff₀ (by positivity)]
      simp only [pow_one] at h4
      have hcard_le : ((oddPrimes R).card : ℝ) ≤ ((oddPrimes R).card + 1 : ℝ) := by linarith
      have hlog2X_nn : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
      calc ((oddPrimes R).card : ℝ) * (Real.log (2 * X) / Real.log 2 + 2) * (40 * (T : ℝ) * (M.totient : ℝ))
          ≤ ((oddPrimes R).card + 1 : ℝ) * (8 * Real.log X) * (40 * (T : ℝ) * (M.totient : ℝ)) := by gcongr
        _ = 40 * (T : ℝ) * (M.totient : ℝ) * ((oddPrimes R).card + 1 : ℝ) * 8 * Real.log X := by ring
        _ ≤ X ^ (3 / 5 : ℝ) := h4
  obtain ⟨Xev, hXev⟩ := eventually_atTop.mp hev_thresh
  obtain ⟨Nev, hNev⟩ := exists_nat_ge (max Xev 10000)
  let X₀ : ℕ := max (max X_ap Nev) 10000
  refine ⟨1 / (40 * (T : ℝ) * (M.totient : ℝ)), by positivity, X₀, ?_⟩
  intro X H hX hXH35 hHX
  have hX_ap_ge : X_ap ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX_Nev : Nev ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX_10k : 10000 ≤ X := (le_max_right _ _).trans hX
  have hXR : max Xev 10000 ≤ (X : ℝ) := hNev.trans (by exact_mod_cast hX_Nev)
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := hXev (X : ℝ) ((le_max_left _ _).trans hXR)
  -- Derive X^(3/5) ≤ H from X^3 ≤ H^5
  have hH_ge_35 : (X : ℝ) ^ (3 / 5 : ℝ) ≤ (H : ℝ) := by
    have hpow : ((X : ℝ) ^ (3 / 5 : ℝ)) ^ (5 : ℕ) ≤ (H : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((X : ℝ) ^ (3 / 5 : ℝ)) 5, ← Real.rpow_mul (Nat.cast_nonneg X),
        show (3 / 5 : ℝ) * (5 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      exact_mod_cast hXH35
    exact le_of_pow_le_pow_left₀ (by norm_num : (5 : ℕ) ≠ 0) (Nat.cast_nonneg H) hpow
  have hH_595 : (X : ℝ) ^ (595 / 1000 : ℝ) ≤ ((H / 4 : ℕ) : ℝ) := by
    have hdm := Nat.div_add_mod H 4
    have hmlt := Nat.mod_lt H (by decide : 0 < 4)
    have hcast : (4 : ℝ) * ((H / 4 : ℕ) : ℝ) + ((H % 4 : ℕ) : ℝ) = (H : ℝ) := by exact_mod_cast hdm
    have hmltR : ((H % 4 : ℕ) : ℝ) < 4 := by exact_mod_cast hmlt
    linarith
  have hH_50 : 50 ≤ H := by
    have : (50 : ℝ) ≤ (H : ℝ) := by linarith [hc3, hH_ge_35, show (0 : ℝ) ≤ 8 * (M : ℝ) by positivity]
    exact_mod_cast this
  have hH_8M : 8 * M ≤ H := by
    have : (8 * M : ℝ) ≤ (H : ℝ) := by linarith [hc3, hH_ge_35]
    exact_mod_cast this
  have hH_sieve : N_sieve ≤ H / (4 * M) + 2 := by
    have h1 : 4 * M * N_sieve ≤ H := by
      have : (4 * M * N_sieve : ℝ) ≤ (H : ℝ) := by
        calc (4 * M * N_sieve : ℝ) = (4 * (M : ℝ)) * (N_sieve : ℝ) := by push_cast; ring
          _ ≤ X ^ (3 / 5 : ℝ) := hc2
          _ ≤ (H : ℝ) := hH_ge_35
      exact_mod_cast this
    have h2 : N_sieve ≤ H / (4 * M) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
    omega
  have hH_sq : 3 * (X : ℝ) ≤ (((H / (4 * M) + 2 : ℕ) : ℝ)) ^ 2 := by
    have hdm := Nat.div_add_mod H (4 * M)
    have hmlt := Nat.mod_lt H (by positivity : 0 < 4 * M)
    have hcast : (4 * (M : ℝ)) * ((H / (4 * M) : ℕ) : ℝ) + ((H % (4 * M) : ℕ) : ℝ) = (H : ℝ) := by
      exact_mod_cast hdm
    have hmltR : ((H % (4 * M) : ℕ) : ℝ) < 4 * (M : ℝ) := by exact_mod_cast hmlt
    have hdiv_ge : (X : ℝ) ^ (3 / 5 : ℝ) / (4 * (M : ℝ)) ≤ ((H / (4 * M) + 2 : ℕ) : ℝ) := by
      push_cast
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact hc4.trans (pow_le_pow_left₀ (by positivity) hdiv_ge 2)
  have hJ1_ge : Real.log (3 * (X : ℝ)) ≤ (T : ℝ) * ((Nat.log 2 (X / 2) / T : ℕ) : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hX2_ge : (X : ℝ) / 2 - 1 ≤ ((X / 2 : ℕ) : ℝ) := by
      have hdm := Nat.div_add_mod X 2
      have hmlt := Nat.mod_lt X (by decide : 0 < 2)
      have hcast : (2 : ℝ) * ((X / 2 : ℕ) : ℝ) + ((X % 2 : ℕ) : ℝ) = (X : ℝ) := by exact_mod_cast hdm
      have hmltR : ((X % 2 : ℕ) : ℝ) < 2 := by exact_mod_cast hmlt
      linarith
    have hX2_lt : (X : ℝ) / 2 ≤ (2 : ℝ) ^ (Nat.log 2 (X / 2) + 1) := by
      have hnat : X / 2 + 1 ≤ 2 ^ (Nat.log 2 (X / 2) + 1) :=
        Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X / 2))
      have hR : ((X / 2 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (Nat.log 2 (X / 2) + 1) := by exact_mod_cast hnat
      linarith
    have hlg := Real.log_le_log (by positivity) hX2_lt
    rw [Real.log_pow] at hlg; push_cast at hlg
    have hnl_ge : Real.log ((X : ℝ) / 2) / Real.log 2 - 1 ≤ (Nat.log 2 (X / 2) : ℝ) := by
      have h1 := (div_le_iff₀ hlog2_pos).mpr hlg
      linarith
    have hdm := Nat.div_add_mod (Nat.log 2 (X / 2)) T
    have hmlt := Nat.mod_lt (Nat.log 2 (X / 2)) hT_pos
    have hcast : (T : ℝ) * ((Nat.log 2 (X / 2) / T : ℕ) : ℝ) + ((Nat.log 2 (X / 2) % T : ℕ) : ℝ) =
        (Nat.log 2 (X / 2) : ℝ) := by exact_mod_cast hdm
    have hmltR : ((Nat.log 2 (X / 2) % T : ℕ) : ℝ) < (T : ℝ) := by exact_mod_cast hmlt
    linarith [hc5, hnl_ge, hcast, hmltR]
  -- Now run the covering-system Bonferroni assembly on I = Ico X (X + H / 4)
  let I := Finset.Ico X (X + H / 4)
  let Ia := I.filter (fun n => n ≡ a [MOD M])
  let rFull (n : ℕ) : ℕ := ((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n - 2 ^ e))).card
  let rT (n : ℕ) : ℕ :=
    ((Finset.Icc 1 (Nat.log 2 n / T)).filter (fun j => Nat.Prime (n - 2 ^ (T * j)))).card
  let Ebad := Ia.filter (fun n => ∃ e ∈ Finset.Icc 1 (Nat.log 2 n), ¬ T ∣ e ∧ Nat.Prime (n - 2 ^ e))
  have hEbad_card : (Ebad.card : ℝ) ≤ ((oddPrimes R).card : ℝ) * (Real.log (2 * (X : ℝ)) / Real.log 2 + 2) := by
    let P_set := (oddPrimes R) ×ˢ (Finset.Icc 1 (Nat.log 2 (2 * X)))
    have hsub : Ebad ⊆ P_set.image (fun x => x.1 + 2 ^ x.2) := by
      intro n hn
      obtain ⟨hnIa, e, he_mem, hndvd, hprime⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnI, hna⟩ := Finset.mem_filter.mp hnIa
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he_mem).1
      have he_le : e ≤ Nat.log 2 n := (Finset.mem_Icc.mp he_mem).2
      have hn_lt : n < 2 * X := by have := (Finset.mem_Ico.mp hnI).2; omega
      have he_le2X : e ≤ Nat.log 2 (2 * X) := he_le.trans (Nat.log_mono_right hn_lt.le)
      have hpow_lt : 2 ^ e < n := by
        have hle : 2 ^ e ≤ n := (Nat.pow_le_pow_right (by decide) he_le).trans
          (Nat.pow_log_le_self 2 (by have := (Finset.mem_Ico.mp hnI).1; omega))
        have hpos : 2 ≤ n - 2 ^ e := hprime.two_le
        omega
      obtain ⟨p, hp_mem, hp_dvd⟩ := hcov n e hna he1 hpow_lt hndvd
      have hp_prime := (oddPrimes_prime hp_mem).1
      have hpeq : n - 2 ^ e = p := (hprime.eq_one_or_self_of_dvd p hp_dvd).resolve_left hp_prime.ne_one |>.symm
      refine Finset.mem_image.mpr ⟨(p, e), Finset.mem_product.mpr ⟨hp_mem, Finset.mem_Icc.mpr ⟨he1, he_le2X⟩⟩, ?_⟩
      show p + 2 ^ e = n; rw [← hpeq, Nat.sub_add_cancel hpow_lt.le]
    have hle_card : Ebad.card ≤ P_set.card := (Finset.card_le_card hsub).trans Finset.card_image_le
    have hPcard : P_set.card = (oddPrimes R).card * (Nat.log 2 (2 * X)) := by simp [P_set, Nat.card_Icc]
    have hcast : (Ebad.card : ℝ) ≤ ((oddPrimes R).card : ℝ) * (Nat.log 2 (2 * X) : ℝ) := by
      exact_mod_cast hPcard ▸ hle_card
    have hlog2X_le : (Nat.log 2 (2 * X) : ℝ) ≤ Real.log (2 * (X : ℝ)) / Real.log 2 := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 (2 * X)) ≤ 2 * (X : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlg := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlg
      exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlg
    have hnn : (0 : ℝ) ≤ ((oddPrimes R).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hr_eq (n : ℕ) (hnIa : n ∈ Ia) (hnotbad : n ∉ Ebad) : rFull n = rT n := by
    unfold rFull rT
    apply Finset.card_bij (fun e _ => e / T)
    · intro e he; obtain ⟨he_mem, hprime⟩ := Finset.mem_filter.mp he
      have hdvd : T ∣ e := by by_contra hndvd; exact hnotbad (Finset.mem_filter.mpr ⟨hnIa, e, he_mem, hndvd, hprime⟩)
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he_mem).1
      have he2 : e ≤ Nat.log 2 n := (Finset.mem_Icc.mp he_mem).2
      have hmul : T * (e / T) = e := Nat.mul_div_cancel' hdvd
      have hkpos : 1 ≤ e / T := by
        rcases Nat.eq_zero_or_pos (e / T) with h | h
        · rw [h, mul_zero] at hmul; omega
        · exact Nat.succ_le_of_lt h
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkpos, Nat.div_le_div_right he2⟩, by rwa [hmul]⟩
    · intro e₁ he₁ e₂ he₂ heq
      obtain ⟨h1m, h1p⟩ := Finset.mem_filter.mp he₁; obtain ⟨h2m, h2p⟩ := Finset.mem_filter.mp he₂
      have hd1 : T ∣ e₁ := by by_contra hnd; exact hnotbad (Finset.mem_filter.mpr ⟨hnIa, e₁, h1m, hnd, h1p⟩)
      have hd2 : T ∣ e₂ := by by_contra hnd; exact hnotbad (Finset.mem_filter.mpr ⟨hnIa, e₂, h2m, hnd, h2p⟩)
      calc e₁ = T * (e₁ / T) := (Nat.mul_div_cancel' hd1).symm
        _ = T * (e₂ / T) := by rw [heq]
        _ = e₂ := Nat.mul_div_cancel' hd2
    · intro j hj; obtain ⟨hj_mem, hprime⟩ := Finset.mem_filter.mp hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_mem).1
      have hj2 : j ≤ Nat.log 2 n / T := (Finset.mem_Icc.mp hj_mem).2
      refine ⟨T * j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, hprime⟩,
        Nat.mul_div_cancel_left j hT_pos⟩
      exact (Nat.mul_le_mul_left T hj2).trans (Nat.mul_div_le _ _)
  -- Connect I.filter (Odd ∧ rFull = 1) to target U.filter (B-card = 1)
  dsimp only
  let B : Finset ℕ := Finset.Icc 1 (Nat.log 2 (X + H))
  let U : Finset ℕ := (Finset.Ico X (X + H)).filter Odd
  have htarget_ge : ((Ia.filter (fun n => rT n = 1)).card : ℝ) - (Ebad.card : ℝ) ≤
      ((U.filter (fun n => (B.filter (fun j => Nat.Prime (n - 2 ^ j))).card = 1)).card : ℝ) := by
    have hsub : (Ia.filter (fun n => rT n = 1)) \ Ebad ⊆
        U.filter (fun n => (B.filter (fun j => Nat.Prime (n - 2 ^ j))).card = 1) := by
      intro n hn
      obtain ⟨hn1, hnb⟩ := Finset.mem_sdiff.mp hn
      obtain ⟨hnIa, hrT1⟩ := Finset.mem_filter.mp hn1
      obtain ⟨hnI, hna⟩ := Finset.mem_filter.mp hnIa
      obtain ⟨hnX, hnXH4⟩ := Finset.mem_Ico.mp hnI
      have hodd_n : Odd n := by
        have h2 : n ≡ a [MOD 2] := hna.of_dvd hM_even
        rw [Nat.ModEq, Nat.odd_iff.mp ha_odd] at h2
        exact Nat.odd_iff.mpr h2
      have hB_eq : B.filter (fun j => Nat.Prime (n - 2 ^ j)) =
          (Finset.Icc 1 (Nat.log 2 n)).filter (fun j => Nat.Prime (n - 2 ^ j)) := by
        ext j; simp only [B, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hj1, _⟩, hp⟩
          have hpow_le : 2 ^ j ≤ n := by
            by_contra hgt; push Not at hgt
            rw [Nat.sub_eq_zero_of_le hgt.le] at hp; exact Nat.not_prime_zero hp
          exact ⟨⟨hj1, Nat.le_log_of_pow_le (by decide) hpow_le⟩, hp⟩
        · rintro ⟨⟨hj1, hj2⟩, hp⟩
          exact ⟨⟨hj1, hj2.trans (Nat.log_mono_right (by omega))⟩, hp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hnX, by omega⟩, hodd_n⟩, ?_⟩
      rw [hB_eq]
      change rFull n = 1
      rw [hr_eq n hnIa hnb, hrT1]
    have h1 : (Ia.filter (fun n => rT n = 1)).card ≤
        ((Ia.filter (fun n => rT n = 1)) \ Ebad).card + Ebad.card := by
      have := Finset.card_sdiff_add_card_inter (Ia.filter (fun n => rT n = 1)) Ebad
      have hle : ((Ia.filter (fun n => rT n = 1)) ∩ Ebad).card ≤ Ebad.card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    have h2 : ((Ia.filter (fun n => rT n = 1)) \ Ebad).card ≤
        (U.filter (fun n => (B.filter (fun j => Nat.Prime (n - 2 ^ j))).card = 1)).card :=
      Finset.card_le_card hsub
    have hcast : ((Ia.filter (fun n => rT n = 1)).card : ℝ) ≤
        ((U.filter (fun n => (B.filter (fun j => Nat.Prime (n - 2 ^ j))).card = 1)).card : ℝ) + (Ebad.card : ℝ) := by
      exact_mod_cast (by omega : (Ia.filter (fun n => rT n = 1)).card ≤
        (U.filter (fun n => (B.filter (fun j => Nat.Prime (n - 2 ^ j))).card = 1)).card + Ebad.card)
    linarith
  have hfirst_moment : (H : ℝ) / (10 * (T : ℝ) * (M.totient : ℝ)) ≤ ((∑ n ∈ Ia, rT n : ℕ) : ℝ) :=
    first_moment_lower_35 T M a b X_ap X H hT_pos hM_pos hshift hX_ap hX_ap_ge hX_10k hJ1_ge hHX hH_595 hH_50
  have hsecond_moment : ((∑ n ∈ Ia, rT n * (rT n - 1) : ℕ) : ℝ) ≤
      (H : ℝ) / (20 * (T : ℝ) * (M.totient : ℝ)) :=
    second_moment_upper_35 T M a b N_sieve X H C_ord hC_ord hT_ge hM_pos hb_lt
      hR_lvl hStep (fun j₁ j₂ h1 h12 => coverMod_dvd_pow_diff h1 h12)
      hshift hN_sieve hX_10k hHX hH_sieve hH_8M hH_sq
  have hmomR : ((∑ n ∈ Ia, rT n : ℕ) : ℝ) ≤
      ((Ia.filter (fun n => rT n = 1)).card : ℝ) + ((∑ n ∈ Ia, rT n * (rT n - 1) : ℕ) : ℝ) := by
    exact_mod_cast unique_from_moments Ia rT
  have hEbad_H : (Ebad.card : ℝ) ≤ (H : ℝ) / (40 * (T : ℝ) * (M.totient : ℝ)) := by
    calc (Ebad.card : ℝ) ≤ ((oddPrimes R).card : ℝ) * (Real.log (2 * (X : ℝ)) / Real.log 2 + 2) := hEbad_card
      _ ≤ (X : ℝ) ^ (3 / 5 : ℝ) / (40 * (T : ℝ) * (M.totient : ℝ)) := hc6
      _ ≤ (H : ℝ) / (40 * (T : ℝ) * (M.totient : ℝ)) := div_le_div_of_nonneg_right hH_ge_35 (by positivity)
  have h1 : (1 / (40 * (T : ℝ) * (M.totient : ℝ))) * (H : ℝ) = (H : ℝ) / (40 * (T : ℝ) * (M.totient : ℝ)) := by ring
  have h2 : (H : ℝ) / (10 * (T : ℝ) * (M.totient : ℝ)) -
      (H : ℝ) / (20 * (T : ℝ) * (M.totient : ℝ)) -
      (H : ℝ) / (40 * (T : ℝ) * (M.totient : ℝ)) =
      (H : ℝ) / (40 * (T : ℝ) * (M.totient : ℝ)) := by ring
  linarith [htarget_ge, hmomR, hfirst_moment, hsecond_moment, hEbad_H, h1, h2]

end RomanovUnique35

end Conjectures.Cuts.Task219e6612ca4119f0bda0353c_aux
end

theorem Conjectures.Cuts.Task219e6612ca4119f0bda0353c :
    ∃ (c : ℝ), (0 : ℝ) < c ∧ ∃ (T : ℕ), ∀ (X H : ℕ),
      T ≤ X → X ^ (3 : ℕ) ≤ H ^ (5 : ℕ) → H ≤ X →
      have B : Finset ℕ := Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) (X + H));
      have U : Finset ℕ := Finset.filter Odd (Finset.Ico X (X + H));
      c * (↑H : ℝ) ≤ (↑{n ∈ U | {j ∈ B | Nat.Prime (n - (2 : ℕ) ^ j)}.card = (1 : ℕ)}.card : ℝ) :=
  Conjectures.Cuts.Task219e6612ca4119f0bda0353c_aux.main_result_35
