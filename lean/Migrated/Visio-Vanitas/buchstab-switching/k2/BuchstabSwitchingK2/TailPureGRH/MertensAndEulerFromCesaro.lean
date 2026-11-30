import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import BuchstabSwitchingK2.External.SmoothExplicitFormula.BochnerWeilExplicitFormula
import BuchstabSwitchingK2.External.SmoothExplicitFormula.CesaroExplicitFormula
import BuchstabSwitching.Sieve.LinearSieveInduction.MertensCond
import BuchstabSwitching.Sieve.SelbergAsymptoticBridge.CouplingAndJOdd

/-!
# Mertens Prime-Reciprocal & Euler-Product Enclosures from the Cesàro Explicit Formula (`1 + 2`)

Proves 100% premise-free Mertens and Euler-product bounds from `CitedPremises.UpstreamGRHPremise`:
1. `norm_digamma_le_sqrt_of_one_le_re` and `hadamard_zero_sum_bound_zeta` (`≤ 3 / 10`);
2. `abs_cesaroPsi1_sub_half_sq_sharp`:
   `|cesaroPsi1 x - (1 / 2) * x ^ 2| ≤ (3 / 10) * x ^ (3 / 2 : ℝ) + 22 * x + 21 * Real.sqrt x`
   for all `1 ≤ x`;
3. `mertens_prime_inv_pred2_sum_le`, `allLevelsMertensCond_from_151` (`K = 1 + 1 / 75`), and
   `allLevelsMertensCondFrom_ten_pow_11` (`u = 10 ^ 11`, `K = 1 + 1 / 500`);
4. `prime_inv_sum_Ico_bounds_of_large` (`10 ^ 20 ≤ a ≤ b`), `VN_two_mul_H0_mul_log_ge`
   (`1110 / 1000 ≤ External.VN 2 y * H_0 * Real.log (y : ℝ)`), and `VN_even_mul_log_ge`.
-/

namespace BuchstabSwitchingK2.TailPureGRH

open Complex Set Filter Topology Metric MeasureTheory ArithmeticFunction
open scoped BigOperators

noncomputable section

/-! ### Section 1: Elementary Log Bounds, `√‖z‖` Digamma Bound & Pole-Free `xi` -/

lemma log_rat_ge_of_pow {p q : ℕ} (hq : 0 < q) {a : ℝ} (_ha : 0 < a)
    (hpow : (2718282 / 1000000 : ℝ) ^ p ≤ a ^ q) :
    (p : ℝ) / (q : ℝ) ≤ Real.log a := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have he1 : Real.exp 1 ≤ 2718282 / 1000000 := by linarith [Real.exp_one_lt_d9]
  have hexp : Real.exp (p : ℝ) ≤ a ^ q := by
    have h1 : Real.exp (p : ℝ) = (Real.exp 1) ^ p := by rw [← Real.exp_nat_mul]; simp
    rw [h1]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le he1 p).trans hpow
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rw [Real.log_exp, Real.log_pow] at hlog
  exact (div_le_iff₀ hqR).mpr (by linarith)

lemma log_rat_le_of_pow {p q : ℕ} (hq : 0 < q) {a : ℝ} (ha : 0 < a)
    (hpow : a ^ q ≤ (2718281 / 1000000 : ℝ) ^ p) :
    Real.log a ≤ (p : ℝ) / (q : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have he1 : (2718281 / 1000000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp : a ^ q ≤ Real.exp (p : ℝ) := by
    have h1 : (Real.exp 1) ^ p = Real.exp (p : ℝ) := by rw [← Real.exp_nat_mul]; simp
    exact hpow.trans ((pow_le_pow_left₀ (by norm_num) he1 p).trans_eq h1)
  have hlog := Real.log_le_log (pow_pos ha q) hexp
  rw [Real.log_pow, Real.log_exp] at hlog
  exact (le_div_iff₀ hqR).mpr (by linarith)

private lemma log_ge_nat_of_pow {k : ℕ} {a : ℝ} (ha : 0 < a)
    (hpow : (2718282 / 1000000 : ℝ) ^ k ≤ a) :
    (k : ℝ) ≤ Real.log a := by
  simpa using log_rat_ge_of_pow (p := k) (q := 1) (a := a) zero_lt_one ha (by simpa using hpow)

private lemma log_ge_nat_add_small {k : ℕ} {r a : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (_ha : 0 < a)
    (hpow : (2718282 / 1000000 : ℝ) ^ k *
        (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 * (6 / 600)) ≤ a) :
    (k : ℝ) + r ≤ Real.log a := by
  have he1 : Real.exp 1 ≤ 2718282 / 1000000 := by linarith [Real.exp_one_lt_d9]
  have hk : Real.exp (k : ℝ) ≤ (2718282 / 1000000 : ℝ) ^ k := by
    rw [show Real.exp (k : ℝ) = (Real.exp 1) ^ k by rw [← Real.exp_nat_mul]; simp]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le he1 k
  have hr : Real.exp r ≤ 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 * (6 / 600) := by
    have hb := Real.exp_bound (x := r) (by rw [abs_of_nonneg hr0]; exact hr1) (n := 5) (by norm_num)
    rw [abs_of_nonneg hr0] at hb
    have h1 := (abs_le.mp hb).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h1
    linarith
  have hmul : Real.exp ((k : ℝ) + r) ≤ a := by
    rw [Real.exp_add]
    exact (mul_le_mul hk hr (Real.exp_pos r).le (by positivity)).trans hpow
  have hlog := Real.log_le_log (Real.exp_pos _) hmul
  rwa [Real.log_exp] at hlog

private lemma pi_gt_3141_div_1000' : (3141 / 1000 : ℝ) < Real.pi := by
  linarith [Real.pi_gt_d4]

private lemma one_div_pi_le' : 1 / Real.pi ≤ 1000 / 3141 := by
  rw [div_le_iff₀ Real.pi_pos]; linarith [pi_gt_3141_div_1000']

private lemma one_div_two_pi_le' : 1 / (2 * Real.pi) ≤ 1000 / 6282 := by
  rw [div_le_iff₀ (by positivity)]; linarith [pi_gt_3141_div_1000']

private lemma log_two_le_7_10 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]

private lemma log_four_le_7_5 : Real.log 4 ≤ 7 / 5 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.log_pow]; norm_num; linarith [log_two_le_7_10]

private lemma log_pi_le_7_5 : Real.log Real.pi ≤ 7 / 5 :=
  (Real.log_le_log Real.pi_pos Real.pi_le_four).trans log_four_le_7_5

private lemma log_pi_ge_8_7 : (8 / 7 : ℝ) ≤ Real.log Real.pi := by
  have h1 : (8 / 7 : ℝ) ≤ Real.log (3141 / 1000 : ℝ) :=
    log_rat_ge_of_pow (p := 8) (q := 7) (by norm_num) (by norm_num) (by norm_num)
  exact h1.trans (Real.log_le_log (by norm_num) pi_gt_3141_div_1000'.le)

private lemma not_neg_nat_of_re_gt_neg_one {z : ℂ} (hz : -1 < z.re) (hz0 : z ≠ 0) :
    ∀ m : ℕ, z ≠ -(m : ℂ) := by
  intro m hm
  rcases eq_or_ne m 0 with rfl | hm0
  · simp at hm; exact hz0 hm
  · have hre := congrArg Complex.re hm
    simp at hre
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
    linarith

private lemma digamma_halving_bound :
    ∀ (k : ℕ) {z : ℂ}, 1 ≤ z.re →
      ‖Complex.digamma z‖ ≤ (7 / 2 : ℝ) * (k : ℝ) + 8 / 3 + ‖z‖ / (2 : ℝ) ^ k
  | 0, z, hz => by
    have h1 := SmoothExplicitFormula.norm_digamma_le_of_half_le_re (by linarith : 1 / 2 ≤ z.re)
    have h2 : ‖z - 1‖ ≤ ‖z‖ + 1 := by simpa using norm_sub_le z (1 : ℂ)
    simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, div_one]
    linarith
  | k + 1, z, hz => by
    set s : ℂ := z / 2
    have hs_re : 1 / 2 ≤ s.re := by simp [s]; linarith
    have h2s : 2 * s = z := by dsimp [s]; ring
    have h2s_ne : ∀ m : ℕ, 2 * s ≠ -(m : ℂ) := by
      rw [h2s]
      exact not_neg_nat_of_re_gt_neg_one (by linarith) (Complex.ne_zero_of_re_pos (by linarith))
    have hs_ne : ∀ m : ℕ, s ≠ -(m : ℂ) :=
      not_neg_nat_of_re_gt_neg_one (by linarith) (Complex.ne_zero_of_re_pos (by linarith))
    have hsh_ne : ∀ m : ℕ, s + 1 / 2 ≠ -(m : ℂ) :=
      not_neg_nat_of_re_gt_neg_one (by simp; linarith) (Complex.ne_zero_of_re_pos (by simp; linarith))
    have hdup := Complex.digamma_two_mul h2s_ne
    rw [h2s] at hdup
    have hsh1 := Complex.digamma_apply_add_one s hs_ne
    have hsh2 := Complex.digamma_apply_add_one (s + 1 / 2) hsh_ne
    set w₁ : ℂ := s + 1
    set w₂ : ℂ := s + 1 / 2 + 1
    have hw1_re : 1 ≤ w₁.re := by dsimp [w₁]; simp; linarith
    have hw2_re : 1 ≤ w₂.re := by dsimp [w₂]; simp; linarith
    have ih1 := digamma_halving_bound k hw1_re
    have ih2 := digamma_halving_bound k hw2_re
    have hs_inv : ‖s⁻¹‖ ≤ 2 := by
      rw [norm_inv]
      have hge : 1 / 2 ≤ ‖s‖ := hs_re.trans (Complex.re_le_norm s)
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hge
    have hsh_inv : ‖(s + 1 / 2)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      have hge : 1 ≤ ‖s + 1 / 2‖ :=
        (show (1 : ℝ) ≤ (s + 1 / 2).re by simp; linarith).trans (Complex.re_le_norm _)
      simpa using inv_anti₀ zero_lt_one hge
    have hlog2 : ‖Complex.log 2‖ ≤ 7 / 10 := by
      have hc : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [hc, ← Complex.ofReal_log zero_le_two, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_nonneg (by norm_num))]
      exact log_two_le_7_10
    have hw1_norm : ‖w₁‖ ≤ ‖z‖ / 2 + 1 := by
      have h1 : ‖w₁‖ ≤ ‖s‖ + 1 := by simpa [w₁] using norm_add_le s (1 : ℂ)
      have h2 : ‖s‖ = ‖z‖ / 2 := by dsimp [s]; rw [norm_div, Complex.norm_ofNat]
      linarith
    have hw2_norm : ‖w₂‖ ≤ ‖z‖ / 2 + 3 / 2 := by
      have hw2_eq : w₂ = s + (3 / 2 : ℂ) := by dsimp [w₂]; ring
      have h1 : ‖w₂‖ ≤ ‖s‖ + ‖(3 / 2 : ℂ)‖ := by rw [hw2_eq]; exact norm_add_le _ _
      have h2 : ‖s‖ = ‖z‖ / 2 := by dsimp [s]; rw [norm_div, Complex.norm_ofNat]
      have h3 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
      linarith
    have heq_d1 : s.digamma = w₁.digamma - s⁻¹ := by dsimp [w₁]; linear_combination -hsh1
    have heq_d2 : (s + 1 / 2).digamma = w₂.digamma - (s + 1 / 2)⁻¹ := by
      dsimp [w₂]; linear_combination -hsh2
    rw [hdup, heq_d1, heq_d2]
    have htri_top := norm_add_le
      ((1 / 2 : ℂ) * ((w₁.digamma - s⁻¹) + (w₂.digamma - (s + 1 / 2)⁻¹))) (Complex.log 2)
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at htri_top
    have htri_mid := norm_add_le (w₁.digamma - s⁻¹) (w₂.digamma - (s + 1 / 2)⁻¹)
    have htri_a := norm_sub_le w₁.digamma s⁻¹
    have htri_b := norm_sub_le w₂.digamma (s + 1 / 2)⁻¹
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hdiv_sum : ‖w₁‖ / (2 : ℝ) ^ k + ‖w₂‖ / (2 : ℝ) ^ k ≤
        ‖z‖ / (2 : ℝ) ^ k + (5 / 2 : ℝ) / (2 : ℝ) ^ k := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hpow_pos.le
    have hdiv_const : (5 / 2 : ℝ) / (2 : ℝ) ^ k ≤ 5 / 2 :=
      div_le_self (by norm_num) hpow_ge1
    have hdiv_z : (1 / 2 : ℝ) * (‖z‖ / (2 : ℝ) ^ k) = ‖z‖ / (2 : ℝ) ^ (k + 1) := by
      rw [pow_succ]; ring
    push_cast
    linarith

/-- **Sublinear `O(√‖z‖)` Digamma Norm Bound on `1 ≤ Re(z)`**. -/
theorem norm_digamma_le_sqrt_of_one_le_re {z : ℂ} (hz : 1 ≤ z.re) :
    ‖Complex.digamma z‖ ≤ 7 + (9 / 2 : ℝ) * Real.sqrt ‖z‖ := by
  let k : ℕ := Nat.floor (Real.sqrt ‖z‖) + 1
  have hbase := digamma_halving_bound k hz
  have hk_le : (k : ℝ) ≤ Real.sqrt ‖z‖ + 1 := by
    dsimp [k]; push_cast
    linarith [Nat.floor_le (Real.sqrt_nonneg ‖z‖)]
  have hsqrt_lt_k : Real.sqrt ‖z‖ < (k : ℝ) := by
    dsimp [k]; push_cast; exact Nat.lt_floor_add_one _
  have hk_lt_pow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have hpow_gt : Real.sqrt ‖z‖ < (2 : ℝ) ^ k := lt_trans hsqrt_lt_k hk_lt_pow
  have hdiv_le : ‖z‖ / (2 : ℝ) ^ k ≤ Real.sqrt ‖z‖ := by
    rw [div_le_iff₀ (pow_pos zero_lt_two k)]
    calc ‖z‖ = Real.sqrt ‖z‖ * Real.sqrt ‖z‖ := (Real.mul_self_sqrt (norm_nonneg z)).symm
      _ ≤ Real.sqrt ‖z‖ * (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hpow_gt.le (Real.sqrt_nonneg _)
  linarith

private lemma analyticAt_riemannZeta {s : ℂ} (hs1 : s ≠ 1) : AnalyticAt ℂ riemannZeta s :=
  (DifferentiableOn.analyticOnNhd
    (fun _ hz => (differentiableAt_riemannZeta hz).differentiableWithinAt)
    isOpen_compl_singleton) s hs1

private def xi (s : ℂ) : ℂ :=
  s * (s - 1) * completedRiemannZeta₀ s + 1

private lemma differentiable_xi : Differentiable ℂ xi :=
  ((differentiable_id.mul (differentiable_id.sub_const 1)).mul
    differentiable_completedZeta₀).add_const 1

private lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi; rw [completedRiemannZeta₀_one_sub]; ring

private lemma xi_zero : xi 0 = 1 := by unfold xi; simp
private lemma xi_one : xi 1 = 1 := by unfold xi; simp

private lemma Gammaℝ_ne_zero_of_re_gt_neg_two {s : ℂ} (hs : -2 < s.re) (hs0 : s ≠ 0) :
    Gammaℝ s ≠ 0 := by
  rw [Gammaℝ_def]
  have hpi : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => Complex.ofReal_ne_zero.mpr Real.pi_ne_zero h.1
  have hs2_ne0 : s / 2 ≠ 0 := div_ne_zero hs0 two_ne_zero
  have hg : Complex.Gamma (s / 2) ≠ 0 :=
    Complex.Gamma_ne_zero (not_neg_nat_of_re_gt_neg_one (by rw [div_ofNat_re]; linarith) hs2_ne0)
  exact mul_ne_zero hpi hg

private lemma differentiableAt_Gammaℝ_of_re_gt_neg_two {s : ℂ} (hs : -2 < s.re) (hs0 : s ≠ 0) :
    DifferentiableAt ℂ Gammaℝ s := by
  have hs2_ne0 : s / 2 ≠ 0 := div_ne_zero hs0 two_ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show Gammaℝ = fun z => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) from funext Gammaℝ_def]
  exact (((differentiableAt_id.neg).div_const 2).const_cpow (Or.inl hpi)).mul
    ((Complex.differentiableAt_Gamma (s / 2)
      (not_neg_nat_of_re_gt_neg_one (by rw [div_ofNat_re]; linarith) hs2_ne0)).comp s
      (differentiableAt_id.div_const 2))

private lemma logDeriv_Gammaℝ_of_re_gt_neg_two {s : ℂ} (hs : -2 < s.re) (hs0 : s ≠ 0) :
    deriv Gammaℝ s / Gammaℝ s =
      -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (s / 2) := by
  have hs2_ne0 : s / 2 ≠ 0 := div_ne_zero hs0 two_ne_zero
  have hm := not_neg_nat_of_re_gt_neg_one (by rw [div_ofNat_re]; linarith) hs2_ne0
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd_pow : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      ((Real.pi : ℂ) ^ (-s / 2) * (-(Real.log Real.pi : ℂ) / 2)) s := by
    have hlin : HasDerivAt (fun z : ℂ => -z / 2) (-(1 / 2 : ℂ)) s := by
      simpa [neg_div] using ((hasDerivAt_id s).neg).div_const (2 : ℂ)
    refine (hlin.const_cpow (Or.inl hpi_ne)).congr_deriv ?_
    rw [Complex.ofReal_log Real.pi_pos.le]; ring
  have hp_ne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hpi_ne h.1
  have hg_ne : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero hm
  change logDeriv Gammaℝ s = _
  rw [show Gammaℝ = fun z => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) from funext Gammaℝ_def]
  have hd_gam : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s :=
    (Complex.differentiableAt_Gamma (s / 2) hm).comp s (differentiableAt_id.div_const 2)
  rw [logDeriv_fun_mul (f := fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
    (g := fun z : ℂ => Complex.Gamma (z / 2)) s hp_ne hg_ne hd_pow.differentiableAt hd_gam]
  have h1 : logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s = -(Real.log Real.pi : ℂ) / 2 := by
    rw [logDeriv_apply, hd_pow.deriv, mul_div_cancel_left₀ _ hp_ne]
  have h2 : logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s =
      (1 / 2 : ℂ) * Complex.digamma (s / 2) :=
    ((hasDerivAt_id s).div_const (2 : ℂ) |>.congr_deriv (by ring)).logDeriv_Gamma hm
  rw [h1, h2]

private lemma xi_eq_mul_riemannZeta_of_re_gt_neg_two {s : ℂ}
    (hs : -2 < s.re) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = riemannZeta s * (s * (s - 1) * Gammaℝ s) := by
  have h1s_ne0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hg_ne := Gammaℝ_ne_zero_of_re_gt_neg_two hs hs0
  have hmul : riemannZeta s * Gammaℝ s = completedRiemannZeta s := by
    rw [riemannZeta_def_of_ne_zero hs0, div_mul_cancel₀ _ hg_ne]
  calc xi s = s * (s - 1) * completedRiemannZeta s := by
        unfold xi; rw [completedRiemannZeta_eq s]; field_simp [hs0, h1s_ne0]; ring
    _ = s * (s - 1) * (riemannZeta s * Gammaℝ s) := by rw [hmul]
    _ = riemannZeta s * (s * (s - 1) * Gammaℝ s) := by ring

private lemma xi_eq_zero_iff_crit (hRH : CitedPremises.RiemannZetaZerosOnLine) (s : ℂ) :
    xi s = 0 ↔ (s.re = 1 / 2 ∧ s ≠ 1 ∧ riemannZeta s = 0) := by
  have hnot_triv : ∀ z : ℂ, 0 < z.re → ¬∃ n : ℕ, z = -2 * ((n : ℂ) + 1) := by
    intro z hz ⟨n, hn⟩
    have hre := congrArg Complex.re hn; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  constructor
  · intro hxi0
    rcases lt_or_ge 0 s.re with hs_pos | hs_np
    · have hs1 : s ≠ 1 := fun h1 => by rw [h1, xi_one] at hxi0; exact one_ne_zero hxi0
      have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs_pos
      rw [xi_eq_mul_riemannZeta_of_re_gt_neg_two (by linarith) hs0 hs1, mul_eq_zero] at hxi0
      have hz : riemannZeta s = 0 := hxi0.resolve_right
        (mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
          (Gammaℝ_ne_zero_of_re_gt_neg_two (by linarith) hs0))
      exact ⟨hRH s hz (hnot_triv s hs_pos) hs1, hs1, hz⟩
    · exfalso
      have hs0 : s ≠ 0 := fun h0 => by rw [h0, xi_zero] at hxi0; exact one_ne_zero hxi0
      have h1s_pos : 0 < (1 - s).re := by simp; linarith
      have h1s_ne1 : 1 - s ≠ 1 := fun h => hs0 (sub_eq_self.mp h)
      have h1s_ne0 : 1 - s ≠ 0 := Complex.ne_zero_of_re_pos h1s_pos
      have hxi1 := (xi_one_sub s).trans hxi0
      rw [xi_eq_mul_riemannZeta_of_re_gt_neg_two (by linarith) h1s_ne0 h1s_ne1, mul_eq_zero] at hxi1
      have hz1 : riemannZeta (1 - s) = 0 := hxi1.resolve_right
        (mul_ne_zero (mul_ne_zero h1s_ne0 (sub_ne_zero.mpr h1s_ne1))
          (Gammaℝ_ne_zero_of_re_gt_neg_two (by linarith) h1s_ne0))
      have hhalf1 := hRH (1 - s) hz1 (hnot_triv (1 - s) h1s_pos) h1s_ne1
      simp at hhalf1; linarith
  · rintro ⟨hhalf, hs1, hz⟩
    rw [xi_eq_mul_riemannZeta_of_re_gt_neg_two (by linarith)
      (Complex.ne_zero_of_re_pos (by linarith)) hs1, hz, zero_mul]

private lemma xi_logDeriv_eq_of_re_gt_neg_two {s : ℂ}
    (hs : -2 < s.re) (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hz_ne : riemannZeta s ≠ 0) :
    deriv xi s / xi s =
      deriv riemannZeta s / riemannZeta s + 1 / s + 1 / (s - 1) +
        deriv Gammaℝ s / Gammaℝ s := by
  have hopen : IsOpen (({w : ℂ | -2 < w.re} \ {(0 : ℂ)}) \ {(1 : ℂ)}) :=
    ((isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton).sdiff
      isClosed_singleton
  have hev : xi =ᶠ[𝓝 s] fun w => riemannZeta w * ((w * (w - 1)) * Gammaℝ w) := by
    filter_upwards [hopen.mem_nhds ⟨⟨hs, hs0⟩, hs1⟩] with w hw
    simpa [mul_assoc] using xi_eq_mul_riemannZeta_of_re_gt_neg_two hw.1.1 hw.1.2 hw.2
  have hd_GR := differentiableAt_Gammaℝ_of_re_gt_neg_two hs hs0
  have hd_z : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hd_p : DifferentiableAt ℂ (fun w : ℂ => w * (w - 1)) s :=
    differentiableAt_id.mul (differentiableAt_id.sub_const 1)
  have hg_ne := Gammaℝ_ne_zero_of_re_gt_neg_two hs hs0
  have hp_ne : s * (s - 1) ≠ 0 := mul_ne_zero hs0 (sub_ne_zero.mpr hs1)
  change logDeriv xi s = _
  have hld : logDeriv xi s = logDeriv (fun w => riemannZeta w * ((w * (w - 1)) * Gammaℝ w)) s := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hpg_ne : s * (s - 1) * Gammaℝ s ≠ 0 := mul_ne_zero hp_ne hg_ne
  rw [hld,
    logDeriv_fun_mul (f := riemannZeta) (g := fun w => w * (w - 1) * Gammaℝ w) s
      hz_ne hpg_ne hd_z (hd_p.fun_mul hd_GR),
    logDeriv_fun_mul (f := fun w => w * (w - 1)) (g := Gammaℝ) s hp_ne hg_ne hd_p hd_GR,
    logDeriv_fun_mul (f := fun w => w) (g := fun w => w - 1) s hs0 (sub_ne_zero.mpr hs1)
      differentiableAt_id (differentiableAt_id.sub_const 1)]
  have h1 : logDeriv (fun w : ℂ => w) s = 1 / s := by simp [logDeriv_apply]
  have h2 : logDeriv (fun w : ℂ => w - 1) s = 1 / (s - 1) := by
    have hd : HasDerivAt (fun w : ℂ => w - 1) 1 s :=
      ((hasDerivAt_id s).fun_sub (hasDerivAt_const s 1)).congr_deriv (sub_zero 1)
    rw [logDeriv_apply, hd.deriv]
  rw [h1, h2, logDeriv_apply, logDeriv_apply]; ring

private lemma xi_neg_logDeriv_eq_one_sub {w : ℂ} :
    -(deriv xi w / xi w) = deriv xi (1 - w) / xi (1 - w) := by
  set z : ℂ := 1 - w
  have h1z : 1 - z = w := by dsimp [z]; ring
  have hcomp := logDeriv_comp (f := xi) (g := fun u : ℂ => 1 - u) (x := z)
    (differentiable_xi (1 - z)) ((differentiableAt_const 1).sub differentiableAt_id)
  have hd_sub : deriv (fun u : ℂ => (1 : ℂ) - u) z = -1 :=
    (((hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)).congr_deriv (zero_sub 1)).deriv
  have hfun : (xi ∘ fun u : ℂ => 1 - u) = xi := funext xi_one_sub
  rw [hfun, hd_sub, h1z, logDeriv_apply, logDeriv_apply] at hcomp
  linear_combination -hcomp

private lemma zeta_neg_logDeriv_reflect {w : ℂ}
    (hw_lo : -2 < w.re) (hw_hi : w.re < 1) (hw0 : w ≠ 0)
    (h1w_ne0 : riemannZeta (1 - w) ≠ 0) :
    riemannZeta w ≠ 0 ∧
      -(deriv riemannZeta w / riemannZeta w) =
        deriv riemannZeta (1 - w) / riemannZeta (1 - w) +
          deriv Gammaℝ (1 - w) / Gammaℝ (1 - w) +
          deriv Gammaℝ w / Gammaℝ w := by
  have hw1 : w ≠ 1 := fun h1 => by rw [h1, one_re] at hw_hi; exact lt_irrefl _ hw_hi
  have h1w_re : -2 < (1 - w).re := by simp; linarith
  have h1w0 : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have h1w1 : 1 - w ≠ 1 := fun h => hw0 (sub_eq_self.mp h)
  have hxi_1w : xi (1 - w) ≠ 0 := by
    rw [xi_eq_mul_riemannZeta_of_re_gt_neg_two h1w_re h1w0 h1w1]
    exact mul_ne_zero h1w_ne0 (mul_ne_zero (mul_ne_zero h1w0 (sub_ne_zero.mpr h1w1))
      (Gammaℝ_ne_zero_of_re_gt_neg_two h1w_re h1w0))
  have hxi_w : xi w ≠ 0 := by rwa [xi_one_sub] at hxi_1w
  have hz_w : riemannZeta w ≠ 0 := by
    intro hz0
    rw [xi_eq_mul_riemannZeta_of_re_gt_neg_two hw_lo hw0 hw1, hz0, zero_mul] at hxi_w
    exact hxi_w rfl
  refine ⟨hz_w, ?_⟩
  have hfe := xi_neg_logDeriv_eq_one_sub (w := w)
  rw [xi_logDeriv_eq_of_re_gt_neg_two hw_lo hw0 hw1 hz_w,
    xi_logDeriv_eq_of_re_gt_neg_two h1w_re h1w0 h1w1 h1w_ne0] at hfe
  have hrat : (1 : ℂ) / (1 - w) + 1 / ((1 - w) - 1) + 1 / w + 1 / (w - 1) = 0 := by
    have hw_sub : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
    have h1w_sub : (1 - w) - 1 ≠ 0 := by simpa using hw0
    field_simp [hw0, hw_sub, h1w0, h1w_sub]; ring
  linear_combination hfe + hrat

private lemma tsum_vonMangoldt_div_three_halves_le_four :
    (∑' n : ℕ, Λ n / (n : ℝ) ^ (3 / 2 : ℝ)) ≤ 4 := by
  have hsum_v := (ArithmeticFunction.LSeriesSummable_vonMangoldt
    (show (1 : ℝ) < (3 / 2 : ℂ).re by norm_num)).norm
  have hterm : (fun n : ℕ => ‖LSeries.term (fun n : ℕ => (Λ n : ℂ)) (3 / 2 : ℂ) n‖) =
      fun n : ℕ => Λ n / (n : ℝ) ^ (3 / 2 : ℝ) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; norm_num
  have hsum : Summable (fun n : ℕ => Λ n / (n : ℝ) ^ (3 / 2 : ℝ)) := hterm ▸ hsum_v
  let g : ℝ → ℝ := fun t => Real.log t * t ^ (-(3 / 2 : ℝ))
  let G : ℝ → ℝ := fun t => -(2 * Real.log t + 4) * t ^ (-(1 / 2 : ℝ))
  have hG_deriv : ∀ t : ℝ, 0 < t → HasDerivAt G (g t) t := by
    intro t ht
    have hd1 : HasDerivAt (fun u => -(2 * Real.log u + 4)) (-(2 * t⁻¹)) t :=
      (((Real.hasDerivAt_log ht.ne').const_mul 2).add_const 4).neg
    have hd2 : HasDerivAt (fun u : ℝ => u ^ (-(1 / 2 : ℝ)))
        (-(1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ) - 1)) t := by
      simpa using Real.hasDerivAt_rpow_const (x := t) (p := -(1 / 2 : ℝ)) (Or.inl ht.ne')
    refine (hd1.mul hd2).congr_deriv ?_
    have hr1 : t⁻¹ * t ^ (-(1 / 2 : ℝ)) = t ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; congr 1; norm_num
    have hr2 : t ^ (-(1 / 2 : ℝ) - 1) = t ^ (-(3 / 2 : ℝ)) := by congr 1; norm_num
    dsimp [g]; rw [hr2]
    calc -(2 * t⁻¹) * t ^ (-(1 / 2 : ℝ)) + -(2 * Real.log t + 4) * (-(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)))
        = -2 * (t⁻¹ * t ^ (-(1 / 2 : ℝ))) + (Real.log t + 2) * t ^ (-(3 / 2 : ℝ)) := by ring
      _ = -2 * t ^ (-(3 / 2 : ℝ)) + (Real.log t + 2) * t ^ (-(3 / 2 : ℝ)) := by rw [hr1]
      _ = Real.log t * t ^ (-(3 / 2 : ℝ)) := by ring
  have hg_anti : AntitoneOn g (Set.Ici 4) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun u : ℝ => u⁻¹ * u ^ (-(3 / 2 : ℝ)) + Real.log u * (-(3 / 2 : ℝ) * u ^ (-(3 / 2 : ℝ) - 1)))
      (convex_Ici 4)
      (ContinuousOn.mul (Real.continuousOn_log.mono fun u hu => (by linarith [Set.mem_Ici.mp hu] : (0 : ℝ) < u).ne')
        (continuousOn_id.rpow_const fun u hu => Or.inl (by linarith [Set.mem_Ici.mp hu] : (0 : ℝ) < u).ne'))
      (fun u hu => ?_) (fun u hu => ?_)
    · have hu4 : 4 < u := by rw [interior_Ici] at hu; exact hu
      have hu0 : 0 < u := by linarith
      exact ((Real.hasDerivAt_log hu0.ne').mul
        (Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hu0.ne'))).hasDerivWithinAt
    · have hu4 : 4 < u := by rw [interior_Ici] at hu; exact hu
      have hu0 : 0 < u := by linarith
      have hl4 : 1 ≤ Real.log u := by
        have he : Real.exp 1 ≤ u := le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith)
        simpa using Real.log_le_log (Real.exp_pos 1) he
      have hr1 : u⁻¹ * u ^ (-(3 / 2 : ℝ)) = u ^ (-(5 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hu0]; congr 1; norm_num
      have hr2 : u ^ (-(3 / 2 : ℝ) - 1) = u ^ (-(5 / 2 : ℝ)) := by congr 1; norm_num
      rw [hr1, hr2]
      nlinarith [Real.rpow_pos_of_pos hu0 (-(5 / 2 : ℝ))]
  have hc_g_int : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable g volume a b := by
    intro a b ha hab
    exact (ContinuousOn.mul
      (Real.continuousOn_log.mono fun u hu => by rw [Set.uIcc_of_le hab] at hu; exact (by linarith [hu.1] : (0 : ℝ) < u).ne')
      (continuousOn_id.rpow_const fun u hu => Or.inl (by rw [Set.uIcc_of_le hab] at hu; exact (by linarith [hu.1] : (0 : ℝ) < u).ne'))).intervalIntegrable
  have hhead : ∑ n ∈ Finset.range 5, Λ n / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 3 / 5 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have h4 : Λ 4 = Real.log 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
        ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]; norm_num
    rw [ArithmeticFunction.map_zero, ArithmeticFunction.vonMangoldt_apply_one,
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two,
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three, h4]
    have hl3 : Real.log 3 ≤ 11 / 10 :=
      log_rat_le_of_pow (p := 11) (q := 10) (by norm_num) (by norm_num) (by norm_num)
    have hr2 : (14 / 5 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
      have hs2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hp2 : (2 : ℝ) * Real.sqrt 2 = (2 : ℝ) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' zero_le_two (by norm_num)]; norm_num
      linarith
    have hr3 : (5 : ℝ) ≤ (3 : ℝ) ^ (3 / 2 : ℝ) := by
      have hsq : (25 : ℝ) ≤ ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (3 / 2 : ℝ)]
    have hr4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul zero_le_two]; norm_num
    have d2 := div_le_div₀ (by norm_num) log_two_le_7_10 (by norm_num) hr2
    have d3 := div_le_div₀ (by norm_num) hl3 (by norm_num) hr3
    push_cast; rw [hr4]; norm_num at d2 d3 ⊢; linarith [log_two_le_7_10]
  have hrange_le : ∀ N : ℕ, 5 ≤ N → ∑ n ∈ Finset.range N, Λ n / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    intro N hN5
    rw [← Finset.sum_range_add_sum_Ico _ hN5]
    have hstep : ∀ n ∈ Finset.Ico 5 N,
        Λ n / (n : ℝ) ^ (3 / 2 : ℝ) ≤ ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), g t := by
      intro n hn
      have hn5 : 5 ≤ n := (Finset.mem_Ico.mp hn).1
      have h1 : Λ n / (n : ℝ) ^ (3 / 2 : ℝ) ≤ g (n : ℝ) := by
        dsimp [g]
        rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (by positivity)
      have hm := intervalIntegral.integral_mono_on
        (by exact_mod_cast (Nat.sub_le n 1) : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ))
        intervalIntegrable_const
        (hc_g_int _ _ (by exact_mod_cast (show 0 < n - 1 by lia)) (by exact_mod_cast Nat.sub_le n 1))
        fun t ht => hg_anti (Set.mem_Ici.mpr (le_trans (by exact_mod_cast (show 4 ≤ n - 1 by lia)) ht.1))
          (Set.mem_Ici.mpr (by exact_mod_cast (by lia : 4 ≤ n))) ht.2
      have hlen1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by lia : 1 ≤ n), Nat.cast_one]; ring
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen1, one_mul] at hm
      exact h1.trans hm
    have hsum_int : ∑ n ∈ Finset.Ico 5 N, (∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), g t) =
        ∫ t in (4 : ℝ)..((N - 1 : ℕ) : ℝ), g t := by
      clear hstep
      obtain ⟨K, rfl⟩ : ∃ K, N = 5 + K := ⟨N - 5, by lia⟩
      induction K with
      | zero => simp
      | succ k ih =>
        rw [show 5 + (k + 1) = (5 + k) + 1 by ring, Finset.sum_Ico_succ_top (by lia), ih (by lia)]
        have hi1 := hc_g_int 4 ((5 + k - 1 : ℕ) : ℝ) (by norm_num)
          (by exact_mod_cast (show 4 ≤ 5 + k - 1 by lia))
        have hi2 := hc_g_int ((5 + k - 1 : ℕ) : ℝ) ((5 + k : ℕ) : ℝ)
          (by exact_mod_cast (show 0 < 5 + k - 1 by lia)) (by exact_mod_cast Nat.sub_le _ _)
        rw [show (5 + k + 1 - 1 : ℕ) = 5 + k by lia,
          intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hftc : ∫ t in (4 : ℝ)..((N - 1 : ℕ) : ℝ), g t = G ((N - 1 : ℕ) : ℝ) - G 4 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => by
          rw [Set.uIcc_of_le (by exact_mod_cast (show 4 ≤ N - 1 by lia))] at ht
          exact hG_deriv t (lt_of_lt_of_le (by norm_num) ht.1))
        (hc_g_int _ _ (by norm_num) (by exact_mod_cast (show 4 ≤ N - 1 by lia)))
    have hGN_neg : G ((N - 1 : ℕ) : ℝ) ≤ 0 := by
      dsimp [G]
      have hge4 : (4 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ N - 1 by lia)
      nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ)),
        Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ)) (-(1 / 2 : ℝ))]
    have hG4 : -G 4 ≤ 17 / 5 := by
      dsimp [G]
      have hr4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ),
          ← Real.rpow_mul zero_le_two]; norm_num
      rw [hr4]; linarith [log_four_le_7_5]
    have hIco := (Finset.sum_le_sum hstep).trans_eq (hsum_int.trans hftc)
    linarith
  refine hsum.tsum_le_of_sum_range_le fun N => ?_
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left N 5))
    fun _ _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)).trans
    (hrange_le (max N 5) (le_max_right N 5))

private lemma norm_logDeriv_zeta_of_three_halves_le {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖deriv riemannZeta s / riemannZeta s‖ ≤ 4 := by
  have hre : 1 < s.re := by linarith
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
  have heq : deriv riemannZeta s / riemannZeta s = -LSeries (fun n : ℕ => (Λ n : ℂ)) s := by rw [hL, neg_div, neg_neg]
  rw [heq, norm_neg]
  have hsum := (ArithmeticFunction.LSeriesSummable_vonMangoldt hre).norm
  have hsum_rhs : Summable (fun n : ℕ => Λ n / (n : ℝ) ^ (3 / 2 : ℝ)) := by
    have hv := (ArithmeticFunction.LSeriesSummable_vonMangoldt
      (show (1 : ℝ) < (3 / 2 : ℂ).re by norm_num)).norm
    refine hv.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; norm_num
  have hle_t : ∀ n : ℕ, ‖LSeries.term (fun n : ℕ => (Λ n : ℂ)) s n‖ ≤ Λ n / (n : ℝ) ^ (3 / 2 : ℝ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
        (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_le_rpow_of_exponent_le hn1 hs)
  exact (norm_tsum_le_tsum_norm hsum).trans
    ((Summable.tsum_le_tsum hle_t hsum hsum_rhs).trans tsum_vonMangoldt_div_three_halves_le_four)

private lemma intervalIntegral_even_split_at' {g : ℝ → ℝ} {T' a C_mid C_tail p : ℝ}
    (ha : 0 < a) (hT : a ≤ T') (hp : p < -1) (hg_cont : Continuous g) (hC_tail_nn : 0 ≤ C_tail)
    (hmid : ∀ y : ℝ, |y| ≤ a → g y ≤ C_mid)
    (htail : ∀ y : ℝ, a ≤ |y| → |y| ≤ T' → g y ≤ C_tail * |y| ^ p) :
    ∫ y : ℝ in -T'..T', g y ≤ 2 * a * C_mid + 2 * C_tail * (a ^ (p + 1) / (-p - 1)) := by
  have hint : ∀ u v : ℝ, IntervalIntegrable g volume u v := fun u v => hg_cont.intervalIntegrable u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-T') (-a)) (hint (-a) T'),
    ← intervalIntegral.integral_add_adjacent_intervals (hint (-a) a) (hint a T')]
  have hb_mid : ∫ y : ℝ in -a..a, g y ≤ 2 * a * C_mid := by
    have hm := intervalIntegral.integral_mono_on (by linarith)
      (hint (-a) a) intervalIntegrable_const fun y hy => hmid y (abs_le.mpr hy)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm; linarith
  have htail_int : IntervalIntegrable (fun y : ℝ => C_tail * y ^ p) volume a T' := by
    refine ((continuousOn_id.rpow_const fun y hy => Or.inl ?_).const_mul C_tail).intervalIntegrable
    rw [Set.uIcc_of_le hT] at hy; exact (lt_of_lt_of_le ha hy.1).ne'
  have hrpow_bd : C_tail * (∫ y : ℝ in a..T', y ^ p) ≤ C_tail * (a ^ (p + 1) / (-p - 1)) := by
    have h0 : (0 : ℝ) ∉ Set.uIcc a T' := Set.notMem_uIcc_of_lt ha (lt_of_lt_of_le ha hT)
    rw [integral_rpow (Or.inr ⟨by linarith, h0⟩)]
    refine mul_le_mul_of_nonneg_left ?_ hC_tail_nn
    have hp1 : p + 1 < 0 := by linarith
    have hneg_den : 0 < -p - 1 := by linarith
    have hT_nn : 0 ≤ T' ^ (p + 1) := Real.rpow_nonneg (lt_of_lt_of_le ha hT).le _
    have heq_div : (T' ^ (p + 1) - a ^ (p + 1)) / (p + 1) =
        (a ^ (p + 1) - T' ^ (p + 1)) / (-p - 1) := by
      field_simp [hp1.ne, hneg_den.ne']; ring
    rw [heq_div]; exact div_le_div_of_nonneg_right (by linarith) hneg_den.le
  have hb_pos : ∫ y : ℝ in a..T', g y ≤ C_tail * (a ^ (p + 1) / (-p - 1)) := by
    have hm := intervalIntegral.integral_mono_on hT (hint a T') htail_int fun y hy => by
      have habs : |y| = y := abs_of_pos (lt_of_lt_of_le ha hy.1)
      simpa [habs] using htail y (by rw [habs]; exact hy.1) (by rw [habs]; exact hy.2)
    rw [intervalIntegral.integral_const_mul] at hm; exact hm.trans hrpow_bd
  have hb_neg : ∫ y : ℝ in -T'..-a, g y ≤ C_tail * (a ^ (p + 1) / (-p - 1)) := by
    rw [show (∫ y : ℝ in -T'..-a, g y) = ∫ y : ℝ in a..T', g (-y) by simp]
    have hm := intervalIntegral.integral_mono_on hT
      ((hg_cont.comp continuous_neg).intervalIntegrable a T') htail_int fun y hy => by
        have habs : |-y| = y := by rw [abs_neg, abs_of_pos (lt_of_lt_of_le ha hy.1)]
        simpa [habs] using htail (-y) (by rw [habs]; exact hy.1) (by rw [habs]; exact hy.2)
    rw [intervalIntegral.integral_const_mul] at hm; exact hm.trans hrpow_bd
  linarith

/-! ### Section 2: Hadamard Critical-Line Zeta Zero Sum (`≤ 3 / 10`) & Sharp `cesaroPsi1` -/

private lemma xi_logDeriv_two_re_le :
    (deriv xi 2 / xi 2).re ≤ 1395 / 10000 := by
  have h2_re : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hz2_ne : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h2_re
  rw [xi_logDeriv_eq_of_re_gt_neg_two (by norm_num) two_ne_zero (by norm_num) hz2_ne,
    logDeriv_Gammaℝ_of_re_gt_neg_two (by norm_num) two_ne_zero,
    show (2 : ℂ) / 2 = 1 by norm_num, Complex.digamma_one]
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h2_re
  have hz_eq : deriv riemannZeta 2 / riemannZeta 2 = -LSeries (fun n : ℕ => (Λ n : ℂ)) 2 := by
    rw [hL, neg_div, neg_neg]
  rw [hz_eq]
  have hsum := ArithmeticFunction.LSeriesSummable_vonMangoldt h2_re
  have hterm_re : ∀ n : ℕ, (LSeries.term (fun n : ℕ => (Λ n : ℂ)) 2 n).re = Λ n / (n : ℝ) ^ 2 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [LSeries.term_of_ne_zero hn0]
      have hc : (n : ℂ) ^ (2 : ℂ) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]; push_cast; ring
      rw [hc, ← Complex.ofReal_div, Complex.ofReal_re]
  have hsum_r : Summable (fun n : ℕ => Λ n / (n : ℝ) ^ 2) := by
    simpa only [Complex.reCLM_apply, hterm_re] using Complex.reCLM.summable hsum
  have hL_re : (LSeries (fun n : ℕ => (Λ n : ℂ)) 2).re = ∑' n : ℕ, Λ n / (n : ℝ) ^ 2 := by
    change (Complex.reCLM (∑' n : ℕ, LSeries.term (fun n : ℕ => (Λ n : ℂ)) 2 n)) = _
    rw [Complex.reCLM.map_tsum hsum]; simp_rw [Complex.reCLM_apply, hterm_re]
  let S17 : Finset ℕ := {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31}
  have hS17_le : ∑ n ∈ S17, Λ n / (n : ℝ) ^ 2 ≤ ∑' n : ℕ, Λ n / (n : ℝ) ^ 2 :=
    hsum_r.sum_le_tsum S17 fun _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)
  have hl2 : (9 / 13 : ℝ) ≤ Real.log 2 := log_rat_ge_of_pow (by norm_num) (by norm_num) (by norm_num)
  have hl3 : (23 / 21 : ℝ) ≤ Real.log 3 := log_rat_ge_of_pow (by norm_num) (by norm_num) (by norm_num)
  have hl5 : (37 / 23 : ℝ) ≤ Real.log 5 := log_rat_ge_of_pow (by norm_num) (by norm_num) (by norm_num)
  have hl7 : (35 / 18 : ℝ) ≤ Real.log 7 := log_rat_ge_of_pow (by norm_num) (by norm_num) (by norm_num)
  have hl11 : (55 / 23 : ℝ) ≤ Real.log 11 := log_rat_ge_of_pow (by norm_num) (by norm_num) (by norm_num)
  have hl13 : (41 / 16 : ℝ) ≤ Real.log 13 := log_rat_ge_of_pow (by norm_num) (by norm_num) (by norm_num)
  have hl17 : (65 / 23 : ℝ) ≤ Real.log 17 := log_rat_ge_of_pow (by norm_num) (by norm_num) (by norm_num)
  have hl19 : (50 / 17 : ℝ) ≤ Real.log 19 := log_rat_ge_of_pow (by norm_num) (by norm_num) (by norm_num)
  have hl23 : (47 / 15 : ℝ) ≤ Real.log 23 := log_rat_ge_of_pow (by norm_num) (by norm_num) (by norm_num)
  have hl29 : (37 / 11 : ℝ) ≤ Real.log 29 := log_rat_ge_of_pow (by norm_num) (by norm_num) (by norm_num)
  have hl31 : (24 / 7 : ℝ) ≤ Real.log 31 := log_rat_ge_of_pow (by norm_num) (by norm_num) (by norm_num)
  have hvp : ∀ (p k : ℕ), p.Prime → k ≠ 0 → Λ (p ^ k) = Real.log (p : ℝ) := fun p k hp hk => by
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk, ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hS17_val : (5395 / 10000 : ℝ) ≤ ∑ n ∈ S17, Λ n / (n : ℝ) ^ 2 := by
    dsimp [S17]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    rw [ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 2),
      ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 3),
      show (4 : ℕ) = 2 ^ 2 from rfl, hvp 2 2 (by decide) (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 5),
      ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 7),
      show (8 : ℕ) = 2 ^ 3 from rfl, hvp 2 3 (by decide) (by decide),
      show (9 : ℕ) = 3 ^ 2 from rfl, hvp 3 2 (by decide) (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 11),
      ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 13),
      show (16 : ℕ) = 2 ^ 4 from rfl, hvp 2 4 (by decide) (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 17),
      ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 19),
      ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 23),
      show (25 : ℕ) = 5 ^ 2 from rfl, hvp 5 2 (by decide) (by decide),
      show (27 : ℕ) = 3 ^ 3 from rfl, hvp 3 3 (by decide) (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 29),
      ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 31)]
    push_cast; linarith
  have hgam : (1 / 2 : ℝ) < Real.eulerMascheroniConstant :=
    Real.one_half_lt_eulerMascheroniConstant
  have hre_calc : (-LSeries (fun n : ℕ => (Λ n : ℂ)) 2 + 1 / (2 : ℂ) + 1 / ((2 : ℂ) - 1) +
      (-(Real.log Real.pi : ℂ) / 2 + 1 / 2 * -(Real.eulerMascheroniConstant : ℂ))).re =
      -(LSeries (fun n : ℕ => (Λ n : ℂ)) 2).re + 3 / 2 - Real.log Real.pi / 2 - Real.eulerMascheroniConstant / 2 := by
    rw [show (2 : ℂ) - 1 = 1 by norm_num, div_one]
    simp [sub_eq_add_neg]; ring
  rw [hre_calc, hL_re]
  linarith [log_pi_ge_8_7]

private lemma log_1440_sq_le_361_mul {M : ℕ} (hM : 2 ≤ M) :
    Real.log (1440 * ((M : ℝ) + 3) ^ 2) ^ 2 ≤ 361 * (M : ℝ) := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by lia : 1 ≤ M)
  have h1440 : Real.log 1440 ≤ 10 := by
    simpa using log_rat_le_of_pow (p := 10) (q := 1) (a := 1440) (by norm_num) (by norm_num) (by norm_num)
  have hM3_pos : (0 : ℝ) < (M : ℝ) + 3 := by positivity
  have hl_q : Real.log ((M : ℝ) + 3) ≤ 4 * ((M : ℝ) + 3) ^ (1 / 4 : ℝ) - 4 := by
    have hq_pos : 0 < ((M : ℝ) + 3) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hM3_pos _
    have hpow4 : (((M : ℝ) + 3) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (M : ℝ) + 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM3_pos.le]; norm_num
    have h1 := Real.log_le_sub_one_of_pos hq_pos
    have h2 : Real.log ((M : ℝ) + 3) = 4 * Real.log (((M : ℝ) + 3) ^ (1 / 4 : ℝ)) := by
      conv_lhs => rw [← hpow4, Real.log_pow]; norm_num
    linarith
  have hrp : ((M : ℝ) + 3) ^ (1 / 4 : ℝ) ≤ 2 * (M : ℝ) ^ (1 / 4 : ℝ) := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hle16 : (M : ℝ) + 3 ≤ 16 * (M : ℝ) := by linarith
    have h16 : (16 * (M : ℝ)) ^ (1 / 4 : ℝ) = 2 * (M : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity),
        show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
    exact (Real.rpow_le_rpow hM3_pos.le hle16 (by norm_num)).trans_eq h16
  have hMq1 : 1 ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by
    simpa using Real.rpow_le_rpow zero_le_one hM1 (by norm_num)
  have hL_le : Real.log (1440 * ((M : ℝ) + 3) ^ 2) ≤ 19 * (M : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num at *; linarith
  have hL_nn : 0 ≤ Real.log (1440 * ((M : ℝ) + 3) ^ 2) := Real.log_nonneg (by nlinarith)
  have hsq1 := pow_le_pow_left₀ hL_nn hL_le 2
  have hsq2 : (19 * (M : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 361 * (M : ℝ) ^ (1 / 2 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul (by positivity)]; norm_num
  have hhalf_le : (M : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
  linarith

private def R_had_hi : ℝ := 20000001 / 2
private def R_had_lo : ℝ := -19999999 / 2

private lemma exists_good_shift_height_xi_wide (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {M : ℕ} (hM : 4 ≤ M) :
    ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ (x y : ℝ), R_had_lo ≤ x → x ≤ R_had_hi → (y = T' ∨ y = -T') →
        xi ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
          ‖deriv xi ((x : ℂ) + (y : ℂ) * I) / xi ((x : ℂ) + (y : ℂ) * I)‖ ≤
            8000000 * (M : ℝ) ∧
          ((x : ℂ) + (y : ℂ) * I ≠ 0 ∧ (x : ℂ) + (y : ℂ) * I ≠ 1 ∧
            riemannZeta ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
            (-1 / 2 ≤ x → x ≤ 3 / 2 →
              ‖deriv riemannZeta ((x : ℂ) + (y : ℂ) * I) /
                  riemannZeta ((x : ℂ) + (y : ℂ) * I)‖ ≤ 1100000 * (M : ℝ))) := by
  obtain ⟨T', hT1, hT2, hgood⟩ := SmoothExplicitFormula.exists_good_shift_height_zeta hRH
    (show (2 : ℝ) ≤ (M : ℝ) by exact_mod_cast (by lia : 2 ≤ M))
  refine ⟨T', hT1, hT2, fun x y hx1 hx2 hy => ?_⟩
  have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hy_abs : |y| = T' := by
    rcases hy with rfl | rfl
    · exact abs_of_pos (lt_of_lt_of_le (by positivity) hT1)
    · rw [abs_neg, abs_of_pos (lt_of_lt_of_le (by positivity) hT1)]
  set s : ℂ := (x : ℂ) + (y : ℂ) * I
  have hs_ne0_pt : s ≠ 0 := fun h0 => by
    have him := congrArg Complex.im h0; simp [s] at him; rw [him, abs_zero] at hy_abs; linarith
  have hs_ne1_pt : s ≠ 1 := fun h1 => by
    have him := congrArg Complex.im h1; simp [s] at him; rw [him, abs_zero] at hy_abs; linarith
  have hs_xi_ne0 : xi s ≠ 0 := by
    intro hxi0
    rcases (xi_eq_zero_iff_crit hRH s).mp hxi0 with ⟨hhalf, _, hz⟩
    exact (hgood x y (by simp [s] at hhalf; linarith) (by simp [s] at hhalf; linarith) hy).1 hz
  have hright_xi : ∀ (u v : ℝ), 1 / 2 ≤ u → u ≤ R_had_hi → (v = T' ∨ v = -T') →
      ‖deriv xi ((u : ℂ) + (v : ℂ) * I) / xi ((u : ℂ) + (v : ℂ) * I)‖ ≤ 8000000 * (M : ℝ) := by
    intro u v hu1 hu2 hv
    set w : ℂ := (u : ℂ) + (v : ℂ) * I
    have hv_abs : |v| = T' := by
      rcases hv with rfl | rfl
      · exact abs_of_pos (lt_of_lt_of_le (by positivity) hT1)
      · rw [abs_neg, abs_of_pos (lt_of_lt_of_le (by positivity) hT1)]
    have hw_ne0 : w ≠ 0 := Complex.ne_zero_of_re_pos (by simp [w]; linarith)
    have hw_ne1 : w ≠ 1 := fun h1 => by
      have him := congrArg Complex.im h1; simp [w] at him; rw [him, abs_zero] at hv_abs; linarith
    have hz_pair : riemannZeta w ≠ 0 ∧ ‖deriv riemannZeta w / riemannZeta w‖ ≤ 1083000 * (M : ℝ) := by
      rcases le_or_gt u (3 / 2) with hu32 | hu32
      · obtain ⟨hz_ne, hz_bd⟩ := hgood u v (by linarith) hu32 hv
        have hsq := log_1440_sq_le_361_mul (by lia : 2 ≤ M)
        exact ⟨hz_ne, hz_bd.trans (by linarith)⟩
      · exact ⟨riemannZeta_ne_zero_of_one_lt_re (by simp [w]; linarith),
          (norm_logDeriv_zeta_of_three_halves_le (by simp [w]; linarith)).trans (by linarith)⟩
    rw [xi_logDeriv_eq_of_re_gt_neg_two (by simp [w]; linarith) hw_ne0 hw_ne1 hz_pair.1,
      logDeriv_Gammaℝ_of_re_gt_neg_two (by simp [w]; linarith) hw_ne0]
    have hp1 : ‖(1 : ℂ) / w‖ ≤ 1 := by
      rw [norm_div, norm_one]
      have h1 : (1 : ℝ) ≤ ‖w‖ := by have him := Complex.abs_im_le_norm w; simp [w] at him; linarith
      exact (div_le_one (by linarith)).mpr h1
    have hp2 : ‖(1 : ℂ) / (w - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one]
      have h1 : (1 : ℝ) ≤ ‖w - 1‖ := by
        have him := Complex.abs_im_le_norm (w - 1); simp [w] at him; linarith
      exact (div_le_one (by linarith)).mpr h1
    have hw2_ne : ∀ m : ℕ, w / 2 ≠ -(m : ℂ) :=
      not_neg_nat_of_re_gt_neg_one (by rw [div_ofNat_re]; simp [w]; linarith)
        (div_ne_zero hw_ne0 two_ne_zero)
    have hsh := Complex.digamma_apply_add_one (w / 2) hw2_ne
    have hdig_eq : (w / 2).digamma = (w / 2 + 1).digamma - (w / 2)⁻¹ := by
      linear_combination -hsh
    have hw2_inv : ‖(w / 2)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      have h1 : (1 : ℝ) ≤ ‖w / 2‖ := by
        have him := Complex.abs_im_le_norm (w / 2)
        have hwi : (w / 2).im = v / 2 := by simp [w]
        rw [hwi, abs_div, abs_two, hv_abs] at him
        linarith
      exact (inv_le_one₀ (by linarith)).mpr h1
    have hw2p1_re : 1 ≤ (w / 2 + 1).re := by simp [w]; linarith
    have hw2p1_norm : ‖w / 2 + 1‖ ≤ (2500002 * (M : ℝ)) ^ 2 := by
      have hn1 : ‖w / 2 + 1‖ ≤ |u| / 2 + |v| / 2 + 1 := by
        have a1 := norm_add_le (w / 2) (1 : ℂ)
        have a2 : ‖w / 2‖ = ‖w‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
        have a3 : ‖w‖ ≤ |u| + |v| := by
          dsimp [w]; exact (norm_add_le _ _).trans_eq (by simp [Complex.norm_real])
        simp only [norm_one] at a1; linarith
      have hu_abs : |u| ≤ 20000001 / 2 := abs_le.mpr ⟨by dsimp [R_had_hi] at hu2; linarith, hu2⟩
      dsimp [R_had_hi] at hu2; nlinarith
    have hsqrt_le : Real.sqrt ‖w / 2 + 1‖ ≤ 2500002 * (M : ℝ) :=
      (Real.sqrt_le_sqrt hw2p1_norm).trans_eq (Real.sqrt_sq (by positivity))
    have hdig_bd := norm_digamma_le_sqrt_of_one_le_re hw2p1_re
    have hG_bd : ‖-(Real.log Real.pi : ℂ) / 2 + 1 / 2 * (w / 2).digamma‖ ≤ 6000000 * (M : ℝ) := by
      rw [hdig_eq]
      have t1 := norm_add_le (-(Real.log Real.pi : ℂ) / 2) (1 / 2 * ((w / 2 + 1).digamma - (w / 2)⁻¹))
      have t2 := norm_sub_le (w / 2 + 1).digamma (w / 2)⁻¹
      rw [norm_div, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_d4])),
        Complex.norm_ofNat, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at t1
      linarith [log_pi_le_7_5]
    have t_top1 := norm_add_le (deriv riemannZeta w / riemannZeta w + 1 / w + 1 / (w - 1))
      (-(Real.log Real.pi : ℂ) / 2 + 1 / 2 * (w / 2).digamma)
    have t_top2 := norm_add_le (deriv riemannZeta w / riemannZeta w + 1 / w) (1 / (w - 1))
    have t_top3 := norm_add_le (deriv riemannZeta w / riemannZeta w) (1 / w)
    linarith
  have hs_xi_bd : ‖deriv xi s / xi s‖ ≤ 8000000 * (M : ℝ) := by
    rcases le_or_gt (1 / 2 : ℝ) x with hxhalf | hxhalf
    · exact hright_xi x y hxhalf hx2 hy
    · have hny : -y = T' ∨ -y = -T' := by
        rcases hy with rfl | rfl
        · exact Or.inr rfl
        · rw [neg_neg]; exact Or.inl rfl
      have h1s_eq : 1 - s = ((1 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by dsimp [s]; push_cast; ring
      have hfe := xi_neg_logDeriv_eq_one_sub (w := s)
      have heq : deriv xi s / xi s = -(deriv xi (1 - s) / xi (1 - s)) := by linear_combination -hfe
      rw [heq, norm_neg, h1s_eq]
      exact hright_xi (1 - x) (-y) (by linarith)
        (by dsimp [R_had_lo, R_had_hi] at hx1 ⊢; linarith) hny
  have hs_zeta_ne0 : riemannZeta s ≠ 0 := by
    intro hz0
    rcases lt_or_ge 0 x with hxp | hxnp
    · have hhalf := hRH s hz0 (fun ⟨n, hn⟩ => by
        have hre := congrArg Complex.re hn; simp [s] at hre; linarith [Nat.cast_nonneg (α := ℝ) n]) hs_ne1_pt
      exact hs_xi_ne0 ((xi_eq_zero_iff_crit hRH s).mpr ⟨hhalf, hs_ne1_pt, hz0⟩)
    · rcases lt_or_eq_of_le hxnp with hxneg | hxeq0
      · -- Wait: for x < 0, s could only vanish at negative even integers -2(n+1), which have im = 0 ≠ y!
        have hs_triv : -2 < s.re ∨ True := Or.inr trivial
        -- Even cleaner: completedRiemannZeta s = riemannZeta s * Gammaℝ s? No, Gammaℝ has poles at -2n, so completedRiemannZeta ≠ 0 while ζ = 0 ONLY when im = 0!
        -- Actually, if y ≠ 0, s is NOT a real negative integer, so Gammaℝ s ≠ 0!
        have hg_ne_y : Gammaℝ s ≠ 0 := by
          rw [Gammaℝ_def]
          refine mul_ne_zero (by rw [Ne, cpow_eq_zero_iff]; exact fun h =>
            Complex.ofReal_ne_zero.mpr Real.pi_ne_zero h.1)
            (Complex.Gamma_ne_zero fun m hm => ?_)
          have him := congrArg Complex.im hm; simp [s] at him
          rw [him, abs_zero] at hy_abs; linarith
        have h1s_ne0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs_ne1_pt.symm
        have hxi_calc : xi s = 0 := by
          unfold xi
          have hmul : completedRiemannZeta s = 0 := by
            have hd := riemannZeta_def_of_ne_zero hs_ne0_pt
            rw [hz0, eq_comm, div_eq_zero_iff] at hd
            exact hd.resolve_right hg_ne_y
          have h0_eq : s * (s - 1) * completedRiemannZeta₀ s + 1 =
              s * (s - 1) * completedRiemannZeta s := by
            rw [completedRiemannZeta_eq s]; field_simp [hs_ne0_pt, h1s_ne0]; ring
          rw [h0_eq, hmul, mul_zero]
        exact hs_xi_ne0 hxi_calc
      · subst hxeq0
        have hg_ne_y : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_gt_neg_two (by simp [s]) hs_ne0_pt
        have hxi_calc : xi s = 0 := by
          rw [xi_eq_mul_riemannZeta_of_re_gt_neg_two (by simp [s]) hs_ne0_pt hs_ne1_pt, hz0, zero_mul]
        exact hs_xi_ne0 hxi_calc
  refine ⟨hs_xi_ne0, hs_xi_bd, hs_ne0_pt, hs_ne1_pt, hs_zeta_ne0, fun hx_lo hx_hi => ?_⟩
  rcases le_or_gt (1 / 4 : ℝ) x with hx14 | hx14
  · have hsq := log_1440_sq_le_361_mul (by lia : 2 ≤ M)
    exact ((hgood x y hx14 hx_hi hy).2).trans (by linarith)
  · have hny : -y = T' ∨ -y = -T' := by
      rcases hy with rfl | rfl
      · exact Or.inr rfl
      · rw [neg_neg]; exact Or.inl rfl
    have h1s_eq : 1 - s = ((1 - x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by dsimp [s]; push_cast; ring
    obtain ⟨hz1_ne, hz1_bd⟩ := hgood (1 - x) (-y) (by linarith) (by linarith) hny
    rw [← h1s_eq] at hz1_ne hz1_bd
    have href := (zeta_neg_logDeriv_reflect (by simp [s]; linarith) (by simp [s]; linarith)
      hs_ne0_pt hz1_ne).2
    have heq_ld : deriv riemannZeta s / riemannZeta s =
        -(deriv riemannZeta (1 - s) / riemannZeta (1 - s) +
          deriv Gammaℝ (1 - s) / Gammaℝ (1 - s) + deriv Gammaℝ s / Gammaℝ s) := by
      linear_combination -href
    rw [heq_ld, norm_neg]
    have hsq := log_1440_sq_le_361_mul (by lia : 2 ≤ M)
    have hz1_M : ‖deriv riemannZeta (1 - s) / riemannZeta (1 - s)‖ ≤ 1083000 * (M : ℝ) :=
      hz1_bd.trans (by linarith)
    have h1s_ne0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs_ne1_pt.symm
    have hg1 : ‖deriv Gammaℝ (1 - s) / Gammaℝ (1 - s)‖ ≤ 100 * (M : ℝ) := by
      rw [logDeriv_Gammaℝ_of_re_gt_neg_two (by simp [s]; linarith) h1s_ne0]
      have hne_m : ∀ m : ℕ, (1 - s) / 2 ≠ -(m : ℂ) :=
        not_neg_nat_of_re_gt_neg_one (by rw [div_ofNat_re]; simp [s]; linarith)
          (div_ne_zero h1s_ne0 two_ne_zero)
      have hsh := Complex.digamma_apply_add_one ((1 - s) / 2) hne_m
      have hdeq : ((1 - s) / 2).digamma = ((1 - s) / 2 + 1).digamma - ((1 - s) / 2)⁻¹ := by
        linear_combination -hsh
      rw [hdeq]
      have hinv : ‖((1 - s) / 2)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        have h1 : (1 : ℝ) ≤ ‖(1 - s) / 2‖ := by
          have him := Complex.abs_im_le_norm ((1 - s) / 2)
          have hwi : ((1 - s) / 2).im = -y / 2 := by simp [s]
          rw [hwi, abs_div, abs_neg, abs_two, hy_abs] at him
          linarith
        exact (inv_le_one₀ (by linarith)).mpr h1
      have hre1 : 1 ≤ ((1 - s) / 2 + 1).re := by simp [s]; linarith
      have hn_sq : ‖(1 - s) / 2 + 1‖ ≤ (2 * (M : ℝ)) ^ 2 := by
        have a1 := norm_add_le ((1 - s) / 2) (1 : ℂ)
        have a2 : ‖(1 - s) / 2‖ ≤ (|1 - x| + |y|) / 2 := by
          rw [h1s_eq, norm_div, Complex.norm_ofNat]
          have a3 : ‖(((1 - x : ℝ) : ℂ)) + (((-y : ℝ) : ℂ) * I)‖ ≤ |1 - x| + |y| := by
            calc ‖(((1 - x : ℝ) : ℂ)) + (((-y : ℝ) : ℂ) * I)‖
                ≤ ‖(((1 - x : ℝ) : ℂ))‖ + ‖(((-y : ℝ) : ℂ) * I)‖ := norm_add_le _ _
              _ = |1 - x| + |y| := by
                rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
                  Real.norm_eq_abs, abs_neg, Complex.norm_I, mul_one]
          linarith
        have habs_x : |1 - x| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        simp only [norm_one] at a1; nlinarith
      have hdig : ‖((1 - s) / 2 + 1).digamma‖ ≤ 7 + (9 / 2 : ℝ) * (2 * (M : ℝ)) :=
        (norm_digamma_le_sqrt_of_one_le_re hre1).trans
          (by linarith [(Real.sqrt_le_sqrt hn_sq).trans_eq (Real.sqrt_sq (by positivity))])
      have t1 := norm_add_le (-(Real.log Real.pi : ℂ) / 2)
        (1 / 2 * (((1 - s) / 2 + 1).digamma - ((1 - s) / 2)⁻¹))
      have t2 := norm_sub_le ((1 - s) / 2 + 1).digamma ((1 - s) / 2)⁻¹
      rw [norm_div, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_d4])),
        Complex.norm_ofNat, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at t1
      linarith [log_pi_le_7_5]
    have hg2 : ‖deriv Gammaℝ s / Gammaℝ s‖ ≤ 100 * (M : ℝ) := by
      rw [logDeriv_Gammaℝ_of_re_gt_neg_two (by simp [s]; linarith) hs_ne0_pt]
      have hne_m1 : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) :=
        not_neg_nat_of_re_gt_neg_one (by rw [div_ofNat_re]; simp [s]; linarith)
          (div_ne_zero hs_ne0_pt two_ne_zero)
      have hne_m2 : ∀ m : ℕ, s / 2 + 1 ≠ -(m : ℂ) :=
        not_neg_nat_of_re_gt_neg_one (by simp [s]; linarith)
          (Complex.ne_zero_of_re_pos (by simp [s]; linarith))
      have hsh1 := Complex.digamma_apply_add_one (s / 2) hne_m1
      have hsh2 := Complex.digamma_apply_add_one (s / 2 + 1) hne_m2
      have hdeq : (s / 2).digamma = (s / 2 + 2).digamma - (s / 2 + 1)⁻¹ - (s / 2)⁻¹ := by
        rw [show s / 2 + (2 : ℂ) = (s / 2 + 1) + 1 by ring]; linear_combination -hsh1 - hsh2
      rw [hdeq]
      have hinv1 : ‖(s / 2)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        have h1 : (1 : ℝ) ≤ ‖s / 2‖ := by
          have him := Complex.abs_im_le_norm (s / 2)
          have hwi : (s / 2).im = y / 2 := by simp [s]
          rw [hwi, abs_div, abs_two, hy_abs] at him
          linarith
        exact (inv_le_one₀ (by linarith)).mpr h1
      have hinv2 : ‖(s / 2 + 1)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        have h1 : (1 : ℝ) ≤ ‖s / 2 + 1‖ := by
          have him := Complex.abs_im_le_norm (s / 2 + 1)
          have hwi : (s / 2 + 1).im = y / 2 := by simp [s]
          rw [hwi, abs_div, abs_two, hy_abs] at him
          linarith
        exact (inv_le_one₀ (by linarith)).mpr h1
      have hre2 : 1 ≤ (s / 2 + 2).re := by simp [s]; linarith
      have hn_sq : ‖s / 2 + 2‖ ≤ (2 * (M : ℝ)) ^ 2 := by
        have a1 := norm_add_le (s / 2) (2 : ℂ)
        have a2 : ‖s / 2‖ ≤ (|x| + |y|) / 2 := by
          dsimp [s]; rw [norm_div, Complex.norm_ofNat]
          have a3 : ‖(x : ℂ) + (y : ℂ) * I‖ ≤ |x| + |y| :=
            (norm_add_le (x : ℂ) ((y : ℂ) * I)).trans_eq (by simp [Complex.norm_real])
          linarith
        have habs_x : |x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [Complex.norm_ofNat] at a1; nlinarith
      have hdig : ‖(s / 2 + 2).digamma‖ ≤ 7 + (9 / 2 : ℝ) * (2 * (M : ℝ)) :=
        (norm_digamma_le_sqrt_of_one_le_re hre2).trans
          (by linarith [(Real.sqrt_le_sqrt hn_sq).trans_eq (Real.sqrt_sq (by positivity))])
      have t1 := norm_add_le (-(Real.log Real.pi : ℂ) / 2)
        (1 / 2 * ((s / 2 + 2).digamma - (s / 2 + 1)⁻¹ - (s / 2)⁻¹))
      have t2 := norm_sub_le ((s / 2 + 2).digamma - (s / 2 + 1)⁻¹) (s / 2)⁻¹
      have t3 := norm_sub_le (s / 2 + 2).digamma (s / 2 + 1)⁻¹
      rw [norm_div, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_d4])),
        Complex.norm_ofNat, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at t1
      linarith [log_pi_le_7_5]
    have tt1 := norm_add_le
      (deriv riemannZeta (1 - s) / riemannZeta (1 - s) + deriv Gammaℝ (1 - s) / Gammaℝ (1 - s))
      (deriv Gammaℝ s / Gammaℝ s)
    have tt2 := norm_add_le (deriv riemannZeta (1 - s) / riemannZeta (1 - s))
      (deriv Gammaℝ (1 - s) / Gammaℝ (1 - s))
    linarith

private def F_had (w : ℂ) : ℂ :=
  (-(deriv xi w / xi w)) * (1 / ((2 - w) * (w + 1)))

private lemma vert_diff_F_had_le {T' : ℝ} (hT' : 10000000 ≤ T') :
    ‖(1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F_had ((R_had_lo : ℂ) + (y : ℂ) * I)) -
        (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F_had ((R_had_hi : ℂ) + (y : ℂ) * I))‖ ≤
      6 / 1000 := by
  have hleft_eq :
      ∫ y : ℝ in -T'..T', F_had ((R_had_lo : ℂ) + (y : ℂ) * I) =
        -∫ y : ℝ in -T'..T', F_had ((R_had_hi : ℂ) + (y : ℂ) * I) := by
    have hcomp := (intervalIntegral.integral_comp_neg
      (fun y : ℝ => F_had ((R_had_lo : ℂ) + (y : ℂ) * I)) (a := -T') (b := T')).symm
    rw [neg_neg] at hcomp
    rw [hcomp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ => ?_
    set w : ℂ := (R_had_lo : ℂ) + ((-y : ℝ) : ℂ) * I
    have h1w : 1 - w = (R_had_hi : ℂ) + (y : ℂ) * I := by
      dsimp [w, R_had_lo, R_had_hi]; push_cast; ring
    have hden : (2 - w) * (w + 1) = (2 - (1 - w)) * ((1 - w) + 1) := by ring
    dsimp [F_had]
    rw [xi_neg_logDeriv_eq_one_sub (w := w), hden, h1w]; ring
  let g_norm : ℝ → ℝ := fun y => ‖F_had ((R_had_hi : ℂ) + (y : ℂ) * I)‖
  have hg_cont : Continuous g_norm := by
    refine Continuous.norm (continuous_iff_continuousAt.mpr fun y => ?_)
    let line : ℝ → ℂ := fun t => (R_had_hi : ℂ) + (t : ℂ) * I
    have hline : Continuous line :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    set s : ℂ := line y
    have hs_re : s.re = 20000001 / 2 := by simp [s, line, R_had_hi]
    have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
    have hs1 : s ≠ 1 := fun h1 => by have hr := congrArg Complex.re h1; rw [hs_re, one_re] at hr; norm_num at hr
    have hxi_ne : xi s ≠ 0 := by
      rw [xi_eq_mul_riemannZeta_of_re_gt_neg_two (by linarith) hs0 hs1]
      exact mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re (by linarith))
        (mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
          (Gammaℝ_ne_zero_of_re_gt_neg_two (by linarith) hs0))
    have hden_ne : (2 - s) * (s + 1) ≠ 0 := by
      refine mul_ne_zero (fun h0 => ?_) (fun h0 => ?_)
      · have hr := congrArg Complex.re h0; simp [hs_re] at hr; norm_num at hr
      · have hr := congrArg Complex.re h0; simp [hs_re] at hr; norm_num at hr
    have hanX : AnalyticAt ℂ xi (line y) :=
      differentiable_xi.differentiableOn.analyticOnNhd isOpen_univ (line y) (Set.mem_univ _)
    have hc_xi : ContinuousAt (fun t : ℝ => xi (line t)) y :=
      ContinuousAt.comp (g := xi) (f := line) hanX.differentiableAt.continuousAt hline.continuousAt
    have hc_dxi : ContinuousAt (fun t : ℝ => deriv xi (line t)) y :=
      ContinuousAt.comp (g := deriv xi) (f := line) hanX.deriv.differentiableAt.continuousAt hline.continuousAt
    have hc_den : ContinuousAt (fun t : ℝ => (2 - line t) * (line t + 1)) y :=
      (((continuous_const (y := (2 : ℂ))).sub hline).mul (hline.add (continuous_const (y := (1 : ℂ))))).continuousAt
    have hxi_ne' : xi (line y) ≠ 0 := hxi_ne
    have hden_ne' : (2 - line y) * (line y + 1) ≠ 0 := hden_ne
    change ContinuousAt (fun t : ℝ =>
      (-(deriv xi (line t) / xi (line t))) * (1 / ((2 - line t) * (line t + 1)))) y
    exact ((hc_dxi.div hc_xi hxi_ne').neg).mul
      ((continuousAt_const (y := (1 : ℂ))).div hc_den hden_ne')
  have hden_ge : ∀ y : ℝ, (9999998 : ℝ) ^ 2 + y ^ 2 ≤
      ‖(2 - ((R_had_hi : ℂ) + (y : ℂ) * I)) * (((R_had_hi : ℂ) + (y : ℂ) * I) + 1)‖ := by
    intro y
    set s : ℂ := (R_had_hi : ℂ) + (y : ℂ) * I
    rw [norm_mul]
    have h1 : (9999998 : ℝ) ^ 2 + y ^ 2 ≤ ‖2 - s‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (2 - s).re = -19999997 / 2 := by simp [s, R_had_hi]; norm_num
      have him : (2 - s).im = -y := by simp [s]
      rw [hre, him]; nlinarith
    have h2 : (9999998 : ℝ) ^ 2 + y ^ 2 ≤ ‖s + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (s + 1).re = 20000003 / 2 := by simp [s, R_had_hi]; norm_num
      have him : (s + 1).im = y := by simp [s]
      rw [hre, him]; nlinarith
    have hr1 : Real.sqrt ((9999998 : ℝ) ^ 2 + y ^ 2) ≤ ‖2 - s‖ :=
      (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (norm_nonneg _))
    have hr2 : Real.sqrt ((9999998 : ℝ) ^ 2 + y ^ 2) ≤ ‖s + 1‖ :=
      (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (norm_nonneg _))
    calc (9999998 : ℝ) ^ 2 + y ^ 2
        = Real.sqrt ((9999998 : ℝ) ^ 2 + y ^ 2) * Real.sqrt ((9999998 : ℝ) ^ 2 + y ^ 2) :=
          (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ ‖2 - s‖ * ‖s + 1‖ := mul_le_mul hr1 hr2 (Real.sqrt_nonneg _) (norm_nonneg _)
  have hnum_bd : ∀ y : ℝ,
      ‖deriv xi ((R_had_hi : ℂ) + (y : ℂ) * I) / xi ((R_had_hi : ℂ) + (y : ℂ) * I)‖ ≤
        11 + (9 / 4 : ℝ) * Real.sqrt (5000001 + |y|) := by
    intro y
    set s : ℂ := (R_had_hi : ℂ) + (y : ℂ) * I
    have hs_re : s.re = 20000001 / 2 := by simp [s, R_had_hi]
    have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
    have hs1 : s ≠ 1 := fun h1 => by have hr := congrArg Complex.re h1; rw [hs_re, one_re] at hr; norm_num at hr
    have hz_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
    rw [xi_logDeriv_eq_of_re_gt_neg_two (by linarith) hs0 hs1 hz_ne,
      logDeriv_Gammaℝ_of_re_gt_neg_two (by linarith) hs0]
    have hz4 := norm_logDeriv_zeta_of_three_halves_le (s := s) (by simp [s, R_had_hi]; norm_num)
    have hp1 : ‖(1 : ℂ) / s‖ ≤ 1 := by
      rw [norm_div, norm_one]
      exact (div_le_one (by linarith [ (show (1 : ℝ) ≤ s.re by simp [s, R_had_hi]; norm_num).trans (Complex.re_le_norm s) ])).mpr
        ((show (1 : ℝ) ≤ s.re by simp [s, R_had_hi]; norm_num).trans (Complex.re_le_norm s))
    have hp2 : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one]
      have hge : (1 : ℝ) ≤ ‖s - 1‖ :=
        (show (1 : ℝ) ≤ (s - 1).re by simp [s, R_had_hi]; norm_num).trans (Complex.re_le_norm _)
      exact (div_le_one (by linarith)).mpr hge
    have hs2_re : 1 ≤ (s / 2).re := by simp [s, R_had_hi]; norm_num
    have hs2_norm : ‖s / 2‖ ≤ 5000001 + |y| := by
      rw [norm_div, Complex.norm_ofNat]
      have h1 : ‖s‖ ≤ R_had_hi + |y| := by
        dsimp [s]; exact (norm_add_le _ _).trans_eq (by simp [Complex.norm_real, R_had_hi])
      dsimp [R_had_hi] at h1; linarith [abs_nonneg y]
    have hdig : ‖(s / 2).digamma‖ ≤ 7 + (9 / 2 : ℝ) * Real.sqrt (5000001 + |y|) :=
      (norm_digamma_le_sqrt_of_one_le_re hs2_re).trans
        (by linarith [Real.sqrt_le_sqrt hs2_norm])
    have t1 := norm_add_le (deriv riemannZeta s / riemannZeta s + 1 / s + 1 / (s - 1))
      (-(Real.log Real.pi : ℂ) / 2 + 1 / 2 * (s / 2).digamma)
    have t2 := norm_add_le (deriv riemannZeta s / riemannZeta s + 1 / s) (1 / (s - 1))
    have t3 := norm_add_le (deriv riemannZeta s / riemannZeta s) (1 / s)
    have t4 := norm_add_le (-(Real.log Real.pi : ℂ) / 2) (1 / 2 * (s / 2).digamma)
    rw [norm_div, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_d4])),
      Complex.norm_ofNat, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at t4
    linarith [log_pi_le_7_5]
  have hint_bd := intervalIntegral_even_split_at' (a := 9999998) (T' := T')
    (C_mid := 9000 / (9999998 : ℝ) ^ 2) (C_tail := 12) (p := -3 / 2)
    (by norm_num) (by linarith) (by norm_num) hg_cont (by norm_num)
    (fun y hy => by
      dsimp [g_norm, F_had]
      rw [norm_mul, norm_neg,
        show ‖(1 : ℂ) / ((2 - ((R_had_hi : ℂ) + (y : ℂ) * I)) * (((R_had_hi : ℂ) + (y : ℂ) * I) + 1))‖ =
          1 / ‖(2 - ((R_had_hi : ℂ) + (y : ℂ) * I)) * (((R_had_hi : ℂ) + (y : ℂ) * I) + 1)‖ by
            rw [norm_div, norm_one],
        ← div_eq_mul_one_div]
      have hsq : Real.sqrt (5000001 + |y|) ≤ 3873 := by
        refine (Real.sqrt_le_sqrt (show 5000001 + |y| ≤ (3873 : ℝ) ^ 2 by linarith)).trans_eq ?_
        exact Real.sqrt_sq (by norm_num)
      have hn : ‖deriv xi ((R_had_hi : ℂ) + (y : ℂ) * I) / xi ((R_had_hi : ℂ) + (y : ℂ) * I)‖ ≤ 9000 :=
        (hnum_bd y).trans (by linarith)
      have hd : (9999998 : ℝ) ^ 2 ≤
          ‖(2 - ((R_had_hi : ℂ) + (y : ℂ) * I)) * (((R_had_hi : ℂ) + (y : ℂ) * I) + 1)‖ :=
        (by nlinarith : (9999998 : ℝ) ^ 2 ≤ (9999998 : ℝ) ^ 2 + y ^ 2).trans (hden_ge y)
      exact div_le_div₀ (by norm_num) hn (by positivity) hd)
    (fun y hy _ => by
      have hy_pos : 0 < |y| := lt_of_lt_of_le (by norm_num) hy
      dsimp [g_norm, F_had]
      rw [norm_mul, norm_neg,
        show ‖(1 : ℂ) / ((2 - ((R_had_hi : ℂ) + (y : ℂ) * I)) * (((R_had_hi : ℂ) + (y : ℂ) * I) + 1))‖ =
          1 / ‖(2 - ((R_had_hi : ℂ) + (y : ℂ) * I)) * (((R_had_hi : ℂ) + (y : ℂ) * I) + 1)‖ by
            rw [norm_div, norm_one],
        ← div_eq_mul_one_div]
      have hsq : Real.sqrt (5000001 + |y|) ≤ 2 * |y| ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        have hle : 5000001 + |y| ≤ 4 * |y| := by linarith
        calc Real.sqrt (5000001 + |y|) ≤ Real.sqrt (4 * |y|) := Real.sqrt_le_sqrt hle
          _ = 2 * Real.sqrt |y| := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      have hy_half_ge : (3000 : ℝ) ≤ |y| ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hy_pos.le]; linarith
      have hn : ‖deriv xi ((R_had_hi : ℂ) + (y : ℂ) * I) / xi ((R_had_hi : ℂ) + (y : ℂ) * I)‖ ≤
          12 * |y| ^ (1 / 2 : ℝ) := (hnum_bd y).trans (by linarith)
      have hd : |y| ^ 2 ≤
          ‖(2 - ((R_had_hi : ℂ) + (y : ℂ) * I)) * (((R_had_hi : ℂ) + (y : ℂ) * I) + 1)‖ := by
        rw [sq_abs]
        exact (by nlinarith : y ^ 2 ≤ (9999998 : ℝ) ^ 2 + y ^ 2).trans (hden_ge y)
      have hdiv := div_le_div₀ (by positivity) hn (pow_pos hy_pos 2) hd
      have hrp : (12 * |y| ^ (1 / 2 : ℝ)) / |y| ^ 2 = 12 * |y| ^ (-3 / 2 : ℝ) := by
        rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_natCast |y|, ← Real.rpow_neg hy_pos.le,
          ← Real.rpow_add hy_pos]; congr 2; norm_num
      exact hdiv.trans_eq hrp)
  have ha_inv : (9999998 : ℝ) ^ ((-3 / 2 : ℝ) + 1) ≤ 1 / 3000 := by
    rw [show (-3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow]
    have hs : (3000 : ℝ) ≤ Real.sqrt 9999998 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 3000) hs
  have hint_num : ∫ y : ℝ in -T'..T', g_norm y ≤ 18 / 1000 := by
    have h1 : 2 * 9999998 * (9000 / (9999998 : ℝ) ^ 2) ≤ 2 / 1000 := by norm_num
    have h2 : 2 * 12 * ((9999998 : ℝ) ^ ((-3 / 2 : ℝ) + 1) / (-(-3 / 2 : ℝ) - 1)) ≤ 16 / 1000 := by
      rw [show -(-3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
      linarith
    linarith
  have hn_int := (intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun y : ℝ => F_had ((R_had_hi : ℂ) + (y : ℂ) * I)) (by linarith : -T' ≤ T')).trans hint_num
  rw [hleft_eq]
  have hcomb : (1 / (2 * (Real.pi : ℂ))) * (-∫ y : ℝ in -T'..T', F_had ((R_had_hi : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F_had ((R_had_hi : ℂ) + (y : ℂ) * I)) =
      -(1 / (Real.pi : ℂ)) * ∫ y : ℝ in -T'..T', F_had ((R_had_hi : ℂ) + (y : ℂ) * I) := by
    generalize ∫ y : ℝ in -T'..T', F_had ((R_had_hi : ℂ) + (y : ℂ) * I) = J
    ring
  rw [hcomb, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hm := mul_le_mul one_div_pi_le' hn_int (norm_nonneg _) (by norm_num)
  linarith

/-- **Hadamard Critical-Line Zeta Zero Sum (`≤ 3 / 10`)**:
under `RiemannZetaZerosOnLine`, every finite set `S` of nontrivial zeros of `riemannZeta`
satisfies `∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ * (ρ + 1)‖ ≤ 3 / 10`. -/
theorem hadamard_zero_sum_bound_zeta (hRH : CitedPremises.RiemannZetaZerosOnLine)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ ρ ≠ 1 ∧ riemannZeta ρ = 0) :
    ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ * (ρ + 1)‖ ≤ 3 / 10 := by
  classical
  suffices h94 : ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) / (9 / 4 + ρ.im ^ 2) ≤ 1 / 10 by
    have hpt : ∀ ρ ∈ S,
        (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ * (ρ + 1)‖ ≤
          3 * ((analyticOrderNatAt riemannZeta ρ : ℝ) / (9 / 4 + ρ.im ^ 2)) := by
      intro ρ hρ
      have hre := (hS ρ hρ).1
      have hsq : (9 / 4 + ρ.im ^ 2) ^ 2 ≤ (3 * ‖ρ * (ρ + 1)‖) ^ 2 := by
        rw [mul_pow, norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [add_re, one_re, add_im, one_im, add_zero, hre]
        nlinarith [sq_nonneg ρ.im]
      have hnorm_pos : 0 < ‖ρ * (ρ + 1)‖ := by
        refine norm_pos_iff.mpr (mul_ne_zero ?_ ?_)
        · exact Complex.ne_zero_of_re_pos (by linarith)
        · exact Complex.ne_zero_of_re_pos (by simp; linarith)
      have hle : 9 / 4 + ρ.im ^ 2 ≤ 3 * ‖ρ * (ρ + 1)‖ := by
        nlinarith [sq_nonneg (9 / 4 + ρ.im ^ 2 - 3 * ‖ρ * (ρ + 1)‖)]
      rw [← mul_div_assoc, div_le_div_iff₀ hnorm_pos (by positivity)]
      have hm_nn : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ * (ρ + 1)‖
        ≤ ∑ ρ ∈ S, 3 * ((analyticOrderNatAt riemannZeta ρ : ℝ) / (9 / 4 + ρ.im ^ 2)) :=
          Finset.sum_le_sum hpt
      _ = 3 * ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) / (9 / 4 + ρ.im ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * (1 / 10) := mul_le_mul_of_nonneg_left h94 (by norm_num)
      _ = 3 / 10 := by norm_num
  have hgood := fun (M : ℕ) (hM : 4 ≤ M) => exists_good_shift_height_xi_wide hRH hM
  let Tseq : ℕ → ℝ := fun M => if hM : 4 ≤ M then Classical.choose (hgood M hM) else (M : ℝ)
  set W_width : ℝ := R_had_hi - R_had_lo
  let seqR : ℕ → ℝ := fun M => 1 / 10 + ((W_width * 8000000) / Real.pi) / (M : ℝ)
  have htend_seqR : Tendsto seqR atTop (𝓝 (1 / 10 : ℝ)) := by
    have h0 : Tendsto (fun M : ℕ => ((W_width * 8000000) / Real.pi) / (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [seqR] using tendsto_const_nhds.add h0
  refine ge_of_tendsto htend_seqR ?_
  have hS_in : ∀ᶠ M : ℕ in atTop, ∀ ρ ∈ S, |ρ.im| < (M : ℝ) := by
    by_cases hSne : S.Nonempty
    · let B_im : ℕ := Nat.floor (S.sup' hSne fun ρ => |ρ.im|) + 1
      filter_upwards [Filter.eventually_ge_atTop B_im] with M hM ρ hρ
      have h1 : |ρ.im| ≤ S.sup' hSne fun z => |z.im| := Finset.le_sup' (fun z => |z.im|) hρ
      have h2 : S.sup' hSne (fun z => |z.im|) < (B_im : ℝ) := by
        dsimp [B_im]; push_cast; exact Nat.lt_floor_add_one _
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (by exact_mod_cast hM))
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne; subst hSne; simp
  filter_upwards [Filter.eventually_ge_atTop (10000000 : ℕ), hS_in] with M hM hS_M
  have hM4 : 4 ≤ M := by lia
  have hspec : (M : ℝ) ≤ Tseq M ∧ Tseq M ≤ (M : ℝ) + 1 ∧
      ∀ (x y : ℝ), R_had_lo ≤ x → x ≤ R_had_hi → (y = Tseq M ∨ y = -Tseq M) →
        xi ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
          ‖deriv xi ((x : ℂ) + (y : ℂ) * I) / xi ((x : ℂ) + (y : ℂ) * I)‖ ≤
            8000000 * (M : ℝ) ∧
          ((x : ℂ) + (y : ℂ) * I ≠ 0 ∧ (x : ℂ) + (y : ℂ) * I ≠ 1 ∧
            riemannZeta ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
            (-1 / 2 ≤ x → x ≤ 3 / 2 →
              ‖deriv riemannZeta ((x : ℂ) + (y : ℂ) * I) /
                  riemannZeta ((x : ℂ) + (y : ℂ) * I)‖ ≤ 1100000 * (M : ℝ))) := by
    dsimp [Tseq]; simp only [hM4, ↓reduceDIte]; exact Classical.choose_spec (hgood M hM4)
  rcases hspec with ⟨hTM1, hTM2, hTM_hor⟩
  set T' : ℝ := Tseq M
  have hT'_big : (10000000 : ℝ) ≤ T' := le_trans (by exact_mod_cast hM) hTM1
  let stripSpec := fun n : ℤ => SmoothExplicitFormula.local_expansion_zeta_at_height ((n : ℝ) + 1 / 2)
  let Z_strip : ℤ → Finset ℂ := fun n =>
    (Classical.choose (stripSpec n)).filter
      (fun ρ => ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8))
  have hZ_strip_mem : ∀ (n : ℤ) (ρ : ℂ),
      ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) →
      ρ ≠ 1 → riemannZeta ρ = 0 → ρ ∈ Z_strip n := by
    intro n ρ hb hne1 hz
    refine Finset.mem_filter.mpr ⟨?_, hb⟩
    exact ((Classical.choose_spec (stripSpec n)).1 ρ).mpr
      ⟨closedBall_subset_closedBall (by norm_num) hb, hne1, hz⟩
  let S_zeros : Finset ℂ :=
    ((Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).biUnion Z_strip).filter
      (fun ρ => R_had_lo < ρ.re ∧ ρ.re < R_had_hi ∧ -T' < ρ.im ∧ ρ.im < T' ∧ xi ρ = 0)
  have hS_iff : ∀ ρ : ℂ, ρ ∈ S_zeros ↔
      (R_had_lo < ρ.re ∧ ρ.re < R_had_hi ∧ -T' < ρ.im ∧ ρ.im < T' ∧ xi ρ = 0) := by
    intro ρ
    simp only [S_zeros, Finset.mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases h with ⟨_, _, him1, him2, hxi0⟩
    rcases (xi_eq_zero_iff_crit hRH ρ).mp hxi0 with ⟨hhalf, hne1, hz⟩
    have hfl_mem : Int.floor ρ.im ∈ Finset.Icc (-(M : ℤ) - 1) (M : ℤ) := by
      rw [Finset.mem_Icc]
      constructor
      · exact Int.le_floor.mpr (by push_cast; linarith)
      · exact Int.floor_le_iff.mpr (by push_cast; linarith)
    have hball : ρ ∈ closedBall ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsq : ‖ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)‖ ^ 2 ≤ (13 / 8 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre_d : (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).re = -3 / 2 := by
          simp [hhalf]; norm_num
        have him_d : |(ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im| ≤ 1 / 2 := by
          simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, show (2 : ℂ).im = 0 by norm_num, zero_add]
          exact abs_le.mpr ⟨by linarith [Int.floor_le ρ.im], by linarith [Int.lt_floor_add_one ρ.im]⟩
        have him_sq : (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im]
        rw [hre_d]; nlinarith
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num)))
    exact Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, hfl_mem, hZ_strip_mem _ ρ hball hne1 hz⟩
  have hS_sub : S ⊆ S_zeros := by
    intro ρ hρ
    rcases hS ρ hρ with ⟨hhalf, hne1, hz⟩
    have him := abs_lt.mp (lt_of_lt_of_le (hS_M ρ hρ) hTM1)
    exact (hS_iff ρ).mpr ⟨by dsimp [R_had_lo]; linarith, by dsimp [R_had_hi]; linarith,
      him.1, him.2, (xi_eq_zero_iff_crit hRH ρ).mpr ⟨hhalf, hne1, hz⟩⟩
  have h2_not_Z : (2 : ℂ) ∉ S_zeros := fun h => by
    have hhalf := ((xi_eq_zero_iff_crit hRH 2).mp ((hS_iff 2).mp h).2.2.2.2).1
    norm_num at hhalf
  have hm1_not_Z : (-1 : ℂ) ∉ S_zeros := fun h => by
    have hhalf := ((xi_eq_zero_iff_crit hRH (-1)).mp ((hS_iff (-1)).mp h).2.2.2.2).1
    norm_num at hhalf
  have h2_ne_m1 : (2 : ℂ) ≠ (-1 : ℂ) := by norm_num
  let S_poles : Finset ℂ := insert (2 : ℂ) (insert (-1 : ℂ) S_zeros)
  let res : ℂ → ℂ := fun p =>
    if p = 2 then (1 / 3 : ℂ) * (deriv xi 2 / xi 2)
    else if p = -1 then (1 / 3 : ℂ) * (deriv xi 2 / xi 2)
    else -((analyticOrderNatAt riemannZeta p : ℂ) * (1 / ((2 - p) * (p + 1))))
  have hrect_reg : ∀ s ∈ (Set.Icc R_had_lo R_had_hi ×ℂ Set.Icc (-T') T') \ (S_poles : Set ℂ),
      xi s ≠ 0 ∧ (2 - s) * (s + 1) ≠ 0 := by
    rintro s ⟨hsR, hsP⟩
    have hs2 : s ≠ 2 := fun h => hsP (by rw [h]; exact Finset.mem_insert_self _ _)
    have hsm1 : s ≠ -1 := fun h => hsP (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hsZ : s ∉ S_zeros := fun h => hsP (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    refine ⟨fun hxi0 => ?_, mul_ne_zero (sub_ne_zero.mpr hs2.symm)
      (fun h => hsm1 (eq_neg_of_add_eq_zero_left h))⟩
    rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hsR
    rcases hsR with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    rcases (xi_eq_zero_iff_crit hRH s).mp hxi0 with ⟨hhalf, _, _⟩
    rcases eq_or_lt_of_le hy1 with hyeq1 | hylt1
    · have hh := (hTM_hor s.re (-T') hx1 hx2 (Or.inr rfl)).1
      rw [show ((s.re : ℂ) + ((-T' : ℝ) : ℂ) * I) = s by apply Complex.ext <;> simp [← hyeq1]] at hh
      exact hh hxi0
    · rcases eq_or_lt_of_le hy2 with hyeq2 | hylt2
      · have hh := (hTM_hor s.re T' hx1 hx2 (Or.inl rfl)).1
        rw [show ((s.re : ℂ) + (T' : ℂ) * I) = s by apply Complex.ext <;> simp [hyeq2]] at hh
        exact hh hxi0
      · exact hsZ ((hS_iff s).mpr ⟨by dsimp [R_had_lo]; linarith, by dsimp [R_had_hi]; linarith,
          hylt1, hylt2, hxi0⟩)
  have hF_diff : DifferentiableOn ℂ F_had
      ((Set.Icc R_had_lo R_had_hi ×ℂ Set.Icc (-T') T') \ (S_poles : Set ℂ)) := by
    intro s hs
    rcases hrect_reg s hs with ⟨hxi_ne, hden_ne⟩
    have hanX : AnalyticAt ℂ xi s :=
      differentiable_xi.differentiableOn.analyticOnNhd isOpen_univ s (Set.mem_univ s)
    exact (((hanX.deriv.differentiableAt.fun_div hanX.differentiableAt hxi_ne).fun_neg).fun_mul
      ((differentiableAt_const (1 : ℂ)).div
        (((differentiableAt_const 2).sub differentiableAt_id).mul
          (differentiableAt_id.add_const 1)) hden_ne)).differentiableWithinAt
  have hpoles : ∀ p ∈ S_poles, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ s in 𝓝[≠] p, F_had s = res p / (s - p) + g s := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · let W2 : ℂ → ℂ := fun s => (-(deriv xi s / xi s)) * (-(1 / (s + 1)))
      have hxi2_ne : xi 2 ≠ 0 := fun h0 => by
        have hh := ((xi_eq_zero_iff_crit hRH 2).mp h0).1; norm_num at hh
      have hanX2 : AnalyticAt ℂ xi 2 :=
        differentiable_xi.differentiableOn.analyticOnNhd isOpen_univ 2 (Set.mem_univ 2)
      have hanW2 : AnalyticAt ℂ W2 2 :=
        ((hanX2.deriv.fun_div hanX2 hxi2_ne).fun_neg).fun_mul
          ((analyticAt_const.fun_div (analyticAt_id.fun_add analyticAt_const) (by norm_num)).fun_neg)
      obtain ⟨G, hG, hev⟩ := SmoothExplicitFormula.pos_mul_eq_residue_div_add_analytic
        (φ := fun s => 1 / (s - 2)) (g := fun _ => 0) (W := W2) (p := 2) (k := 1)
        analyticAt_const hanW2 (Eventually.of_forall fun s => by simp)
      refine ⟨G, hG, ?_⟩
      filter_upwards [hev, nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (2 : ℂ) ≠ -1)), self_mem_nhdsWithin] with s hs hs_m1 hs_ne2
      have h2s : 2 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs_ne2)
      have hs1 : s + 1 ≠ 0 := fun h => hs_m1 (eq_neg_of_add_eq_zero_left h)
      have hLHS : (1 / (s - 2)) * W2 s = F_had s := by
        dsimp [W2, F_had]; field_simp [sub_ne_zero.mpr hs_ne2, h2s, hs1]; ring
      have hRHS : (1 * W2 2) / (s - 2) = res 2 / (s - 2) := by
        congr 1; dsimp [W2, res]; simp only [↓reduceIte]; norm_num; ring
      rw [← hLHS, hs, hRHS]
    · rcases Finset.mem_insert.mp hp' with rfl | hpZ
      · let Wm1 : ℂ → ℂ := fun s => (-(deriv xi s / xi s)) * (1 / (2 - s))
        have hxim1_ne : xi (-1) ≠ 0 := fun h0 => by
          have hh := ((xi_eq_zero_iff_crit hRH (-1)).mp h0).1; norm_num at hh
        have hanXm1 : AnalyticAt ℂ xi (-1) :=
          differentiable_xi.differentiableOn.analyticOnNhd isOpen_univ (-1) (Set.mem_univ (-1))
        have hanWm1 : AnalyticAt ℂ Wm1 (-1) :=
          ((hanXm1.deriv.fun_div hanXm1 hxim1_ne).fun_neg).fun_mul
            (analyticAt_const.fun_div (analyticAt_const.fun_sub analyticAt_id) (by norm_num))
        obtain ⟨G, hG, hev⟩ := SmoothExplicitFormula.pos_mul_eq_residue_div_add_analytic
          (φ := fun s => 1 / (s - (-1))) (g := fun _ => 0) (W := Wm1) (p := -1) (k := 1)
          analyticAt_const hanWm1 (Eventually.of_forall fun s => by simp)
        refine ⟨G, hG, ?_⟩
        filter_upwards [hev, nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (-1 : ℂ) ≠ 2)), self_mem_nhdsWithin] with s hs hs_2 hs_nem1
        have h2s : 2 - s ≠ 0 := sub_ne_zero.mpr hs_2.symm
        have hs1 : s + 1 ≠ 0 := by simpa [sub_neg_eq_add] using sub_ne_zero.mpr hs_nem1
        have hLHS : (1 / (s - (-1))) * Wm1 s = F_had s := by
          dsimp [Wm1, F_had]; field_simp [sub_ne_zero.mpr hs_nem1, h2s, hs1]; ring
        have hRHS : (1 * Wm1 (-1)) / (s - (-1)) = res (-1) / (s - (-1)) := by
          congr 1; dsimp [Wm1, res]
          simp only [show (-1 : ℂ) ≠ 2 by norm_num, ↓reduceIte]
          have hfe := xi_neg_logDeriv_eq_one_sub (w := -1)
          rw [show (1 : ℂ) - (-1) = 2 by norm_num] at hfe
          rw [hfe]; norm_num; ring
        rw [← hLHS, hs, hRHS]
      · rcases (xi_eq_zero_iff_crit hRH p).mp ((hS_iff p).mp hpZ).2.2.2.2 with ⟨hhalf, hp_ne1, _⟩
        have hp_re : 0 < p.re := by linarith
        have hnot_zero : ¬ ∀ᶠ z in 𝓝 p, riemannZeta z = 0 := by
          intro hev
          have hev1 : riemannZeta₁ =ᶠ[𝓝 p] 0 := by
            filter_upwards [hev, isOpen_ne.mem_nhds hp_ne1] with z hz hz1
            have h1 := riemannZeta_eq_inv_sub_mul hz1
            rw [hz, eq_comm, mul_eq_zero] at h1
            exact h1.resolve_left (inv_ne_zero (sub_ne_zero.mpr hz1))
          have han1 : AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
            differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
          have h01 := han1.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            convex_univ.isPreconnected (Set.mem_univ p) hev1 (Set.mem_univ (1 : ℂ))
          rw [riemannZeta₁_one, Pi.zero_apply] at h01
          exact one_ne_zero h01
        obtain ⟨g₀, hg₀, hld⟩ := SmoothExplicitFormula.logDeriv_eq_order_div_add_analytic _ p
          (analyticAt_riemannZeta hp_ne1) hnot_zero
        have hopen_pos : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
        have han_extra : AnalyticAt ℂ (fun z : ℂ => 1 / z + 1 / (z - 1) + deriv Gammaℝ z / Gammaℝ z) p := by
          have hG_diff : DifferentiableOn ℂ Gammaℝ {z : ℂ | 0 < z.re} := fun z hz =>
            (differentiableAt_Gammaℝ_of_re_gt_neg_two (by linarith [Set.mem_ofPred.mp hz])
              (Complex.ne_zero_of_re_pos (Set.mem_ofPred.mp hz))).differentiableWithinAt
          have hanG : AnalyticAt ℂ Gammaℝ p := hG_diff.analyticOnNhd hopen_pos p hp_re
          exact ((analyticAt_const.fun_div analyticAt_id (Complex.ne_zero_of_re_pos hp_re)).fun_add
            (analyticAt_const.fun_div (analyticAt_id.fun_sub analyticAt_const) (sub_ne_zero.mpr hp_ne1))).fun_add
            (hanG.deriv.fun_div hanG (Gammaℝ_ne_zero_of_re_gt_neg_two (by linarith) (Complex.ne_zero_of_re_pos hp_re)))
        have hxi_ld : ∀ᶠ s in 𝓝[≠] p,
            deriv xi s / xi s = (analyticOrderNatAt riemannZeta p : ℂ) / (s - p) +
              (g₀ s + (1 / s + 1 / (s - 1) + deriv Gammaℝ s / Gammaℝ s)) := by
          filter_upwards [hld, nhdsWithin_le_nhds (hopen_pos.mem_nhds hp_re),
            nhdsWithin_le_nhds (isOpen_ne.mem_nhds hp_ne1)] with s hs hs_pos hs_ne1
          rw [xi_logDeriv_eq_of_re_gt_neg_two (by linarith [Set.mem_ofPred.mp hs_pos])
            (Complex.ne_zero_of_re_pos hs_pos) hs_ne1 hs.1, hs.2]; ring
        have han_rat : AnalyticAt ℂ (fun s : ℂ => 1 / ((2 - s) * (s + 1))) p :=
          analyticAt_const.fun_div
            (((analyticAt_const.fun_sub analyticAt_id)).fun_mul (analyticAt_id.fun_add analyticAt_const))
            (mul_ne_zero (fun h => by have hr := congrArg Complex.re h; simp [hhalf] at hr; norm_num at hr)
              (fun h => by have hr := congrArg Complex.re h; simp [hhalf] at hr; norm_num at hr))
        obtain ⟨G, hG, hev⟩ := SmoothExplicitFormula.neg_mul_eq_residue_div_add_analytic
          (hg₀.fun_add han_extra) han_rat hxi_ld
        refine ⟨G, hG, hev.mono fun s hs => ?_⟩
        have hp_ne2 : p ≠ 2 := fun h => by rw [h] at hhalf; norm_num at hhalf
        have hp_nem1 : p ≠ -1 := fun h => by rw [h] at hhalf; norm_num at hhalf
        dsimp [F_had, res]; simp only [hp_ne2, hp_nem1, ↓reduceIte]; exact hs
  have hres_eq := SmoothExplicitFormula.residue_rectangle_simple_poles F_had R_had_lo R_had_hi (-T') T'
    S_poles res (by dsimp [R_had_lo, R_had_hi]; norm_num) (by linarith)
    (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · refine ⟨by dsimp [R_had_lo]; norm_num, by dsimp [R_had_hi]; norm_num, by simp; linarith, by simp; linarith⟩
      · rcases Finset.mem_insert.mp hp' with rfl | hpZ
        · refine ⟨by dsimp [R_had_lo]; norm_num, by dsimp [R_had_hi]; norm_num, by simp; linarith, by simp; linarith⟩
        · rcases (hS_iff p).mp hpZ with ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩)
    hF_diff hpoles
  have hshift := SmoothExplicitFormula.contour_vertical_shift_identity R_had_lo R_had_hi (-T') T'
    F_had (∑ p ∈ S_poles, res p) hres_eq
  have hres_split : ∑ p ∈ S_poles, res p =
      (2 / 3 : ℂ) * (deriv xi 2 / xi 2) -
        ∑ p ∈ S_zeros, (((analyticOrderNatAt riemannZeta p : ℝ) / (9 / 4 + p.im ^ 2) : ℝ) : ℂ) := by
    dsimp [S_poles]
    rw [Finset.sum_insert (by simp [h2_ne_m1, h2_not_Z]),
      Finset.sum_insert hm1_not_Z]
    have h2 : res 2 = (1 / 3 : ℂ) * (deriv xi 2 / xi 2) := by simp [res]
    have hm1 : res (-1) = (1 / 3 : ℂ) * (deriv xi 2 / xi 2) := by
      dsimp [res]; simp [show (-1 : ℂ) ≠ 2 by norm_num]
    have hZ_sum : ∑ p ∈ S_zeros, res p =
        -∑ p ∈ S_zeros, (((analyticOrderNatAt riemannZeta p : ℝ) / (9 / 4 + p.im ^ 2) : ℝ) : ℂ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hhalf := ((xi_eq_zero_iff_crit hRH p).mp ((hS_iff p).mp hp).2.2.2.2).1
      have hp_ne2 : p ≠ 2 := fun h => by rw [h] at hhalf; norm_num at hhalf
      have hp_nem1 : p ≠ -1 := fun h => by rw [h] at hhalf; norm_num at hhalf
      dsimp [res]; simp only [hp_ne2, hp_nem1, ↓reduceIte]
      have hp_eq : p = (1 / 2 : ℂ) + (p.im : ℂ) * I := by
        apply Complex.ext <;> simp [hhalf]
      have hden_eq : (2 - p) * (p + 1) = ((9 / 4 + p.im ^ 2 : ℝ) : ℂ) := by
        conv_lhs => rw [hp_eq]
        push_cast
        rw [show (2 - (1 / 2 + (p.im : ℂ) * I)) * (1 / 2 + (p.im : ℂ) * I + 1) =
          9 / 4 - (p.im : ℂ) ^ 2 * (I * I) by ring, I_mul_I]
        ring
      rw [hden_eq, Complex.ofReal_div, Complex.ofReal_natCast, mul_one_div]
    rw [h2, hm1, hZ_sum]; ring
  have hhor_bd : ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ x : ℝ in R_had_lo..R_had_hi, F_had ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in R_had_lo..R_had_hi, F_had ((x : ℂ) + (T' : ℂ) * I)))‖ ≤
      ((W_width * 8000000) / Real.pi) / (M : ℝ) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by lia)
    have hside : ∀ yr : ℝ, (yr = T' ∨ yr = -T') →
        ‖∫ x : ℝ in R_had_lo..R_had_hi, F_had ((x : ℂ) + (yr : ℂ) * I)‖ ≤
          W_width * (8000000 / (M : ℝ)) := by
      intro yr hyr
      have hyr_abs : |yr| = T' := by
        rcases hyr with rfl | rfl
        · exact abs_of_pos (lt_of_lt_of_le (by positivity) hTM1)
        · rw [abs_neg, abs_of_pos (lt_of_lt_of_le (by positivity) hTM1)]
      have hpt : ∀ x ∈ Set.uIoc R_had_lo R_had_hi,
          ‖F_had ((x : ℂ) + (yr : ℂ) * I)‖ ≤ 8000000 / (M : ℝ) := by
        intro x hx
        rw [Set.uIoc_of_le (by dsimp [R_had_lo, R_had_hi]; norm_num)] at hx
        have hld := (hTM_hor x yr hx.1.le hx.2 hyr).2.1
        set w : ℂ := (x : ℂ) + (yr : ℂ) * I
        have hd1 : (M : ℝ) ≤ ‖2 - w‖ := by
          have him := Complex.abs_im_le_norm (2 - w); simp [w] at him; linarith
        have hd2 : (M : ℝ) ≤ ‖w + 1‖ := by
          have him := Complex.abs_im_le_norm (w + 1); simp [w] at him; linarith
        have hden : (M : ℝ) ^ 2 ≤ ‖(2 - w) * (w + 1)‖ := by
          rw [sq, norm_mul]; exact mul_le_mul hd1 hd2 hM_pos.le (norm_nonneg _)
        dsimp [F_had]; rw [norm_mul, norm_neg, show ‖(1 : ℂ) / ((2 - w) * (w + 1))‖ = 1 / ‖(2 - w) * (w + 1)‖ by rw [norm_div, norm_one], ← div_eq_mul_one_div]
        exact (div_le_div₀ (by positivity) hld (pow_pos hM_pos 2) hden).trans_eq
          (by field_simp [hM_pos.ne'])
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [abs_of_pos (show 0 < R_had_hi - R_had_lo by dsimp [R_had_lo, R_had_hi]; norm_num)] at h1
      simpa [W_width, mul_comm] using h1
    rw [norm_mul, show ‖I / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) by
      rw [norm_div, norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]]
    have hsub := (norm_sub_le _ _).trans
      (add_le_add (hside (-T') (Or.inr rfl)) (hside T' (Or.inl rfl)))
    calc (1 / (2 * Real.pi)) * ‖(∫ x : ℝ in R_had_lo..R_had_hi, F_had ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
            (∫ x : ℝ in R_had_lo..R_had_hi, F_had ((x : ℂ) + (T' : ℂ) * I))‖
        ≤ (1 / (2 * Real.pi)) * (W_width * (8000000 / (M : ℝ)) + W_width * (8000000 / (M : ℝ))) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = ((W_width * 8000000) / Real.pi) / (M : ℝ) := by field_simp [Real.pi_pos.ne']; ring
  have hvert_bd := vert_diff_F_had_le hT'_big
  have hre_id : ∑ p ∈ S_zeros, (analyticOrderNatAt riemannZeta p : ℝ) / (9 / 4 + p.im ^ 2) =
      ((2 / 3 : ℂ) * (deriv xi 2 / xi 2)).re +
        ((1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F_had ((R_had_lo : ℂ) + (y : ℂ) * I)) -
          (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F_had ((R_had_hi : ℂ) + (y : ℂ) * I))).re +
        ((I / (2 * (Real.pi : ℂ))) *
          ((∫ x : ℝ in R_had_lo..R_had_hi, F_had ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
            (∫ x : ℝ in R_had_lo..R_had_hi, F_had ((x : ℂ) + (T' : ℂ) * I)))).re := by
    have h1 : (∑ p ∈ S_zeros, (((analyticOrderNatAt riemannZeta p : ℝ) / (9 / 4 + p.im ^ 2) : ℝ) : ℂ)) =
        (2 / 3 : ℂ) * (deriv xi 2 / xi 2) +
          ((1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F_had ((R_had_lo : ℂ) + (y : ℂ) * I)) -
            (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F_had ((R_had_hi : ℂ) + (y : ℂ) * I))) +
          (I / (2 * (Real.pi : ℂ))) *
            ((∫ x : ℝ in R_had_lo..R_had_hi, F_had ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
              (∫ x : ℝ in R_had_lo..R_had_hi, F_had ((x : ℂ) + (T' : ℂ) * I))) := by
      linear_combination hshift + hres_split
    have hre := congrArg Complex.re h1
    rw [Complex.re_sum] at hre
    simp only [Complex.ofReal_re, Complex.add_re] at hre
    exact hre
  have hsub_sum : ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) / (9 / 4 + ρ.im ^ 2) ≤
      ∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℝ) / (9 / 4 + ρ.im ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => by positivity
  have h23_re : ((2 / 3 : ℂ) * (deriv xi 2 / xi 2)).re ≤ 93 / 1000 := by
    have hre_mul : ((2 / 3 : ℂ) * (deriv xi 2 / xi 2)).re = (2 / 3 : ℝ) * (deriv xi 2 / xi 2).re := by
      rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    rw [hre_mul]; linarith [xi_logDeriv_two_re_le]
  have hv_re := (Complex.re_le_norm _).trans hvert_bd
  have hh_re := (Complex.re_le_norm _).trans hhor_bd
  dsimp [seqR]; linarith


private def weightCesaro' (x : ℝ) (s : ℂ) : ℂ :=
  SmoothExplicitFormula.mellinCesaro s * (x : ℂ) ^ s

private lemma norm_weightCesaro' {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖weightCesaro' x s‖ = ‖SmoothExplicitFormula.mellinCesaro s‖ * x ^ s.re := by
  rw [weightCesaro', norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]

private lemma left_edge_bound_neg_half_cesaro {x T' : ℝ} (hx : 0 < x) (hT : 4 ≤ T') :
    ‖(1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ in -T'..T',
          (-(deriv riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * I) /
              riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * I))) *
            weightCesaro' x ((-1 / 2 : ℂ) + (y : ℂ) * I)‖ ≤
      24 * x ^ (-(1 / 2 : ℝ)) := by
  let F_line : ℝ → ℂ := fun y =>
    (-(deriv riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * I) /
        riemannZeta ((-1 / 2 : ℂ) + (y : ℂ) * I))) *
      weightCesaro' x ((-1 / 2 : ℂ) + (y : ℂ) * I)
  have h_pt : ∀ y : ℝ,
      let s : ℂ := (-1 / 2 : ℂ) + (y : ℂ) * I
      riemannZeta s ≠ 0 ∧
        ‖s * (s + 1)‖ = 1 / 4 + y ^ 2 ∧
        (|y| ≤ 4 → ‖deriv riemannZeta s / riemannZeta s‖ ≤ 15) ∧
        (4 ≤ |y| → ‖deriv riemannZeta s / riemannZeta s‖ ≤ (25 / 2 : ℝ) * |y| ^ (1 / 2 : ℝ)) := by
    intro y s
    have hs0 : s ≠ 0 := fun h0 => by have hr := congrArg Complex.re h0; simp [s] at hr
    have h1s_re : (1 : ℝ) < (1 - s).re := by simp [s]; norm_num
    have hz1_ne : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h1s_re
    obtain ⟨hz_ne, href⟩ := zeta_neg_logDeriv_reflect (by simp [s]; norm_num)
      (by simp [s]; norm_num) hs0 hz1_ne
    have hden_eq : ‖s * (s + 1)‖ = 1 / 4 + y ^ 2 := by
      have hprod : s * (s + 1) = ((-(1 / 4 + y ^ 2) : ℝ) : ℂ) := by
        dsimp [s]; push_cast
        have hI : ((y : ℂ) * I) * ((y : ℂ) * I) = -(y : ℂ) ^ 2 := by
          calc ((y : ℂ) * I) * ((y : ℂ) * I) = (y : ℂ) ^ 2 * (I * I) := by ring
            _ = -(y : ℂ) ^ 2 := by rw [I_mul_I]; ring
        linear_combination hI
      rw [hprod, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    have h1s_ne0 : 1 - s ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
    have hld_eq : deriv riemannZeta s / riemannZeta s =
        -(deriv riemannZeta (1 - s) / riemannZeta (1 - s) +
          deriv Gammaℝ (1 - s) / Gammaℝ (1 - s) + deriv Gammaℝ s / Gammaℝ s) := by
      linear_combination -href
    have hz_1s_bd : ‖deriv riemannZeta (1 - s) / riemannZeta (1 - s)‖ ≤ 4 :=
      norm_logDeriv_zeta_of_three_halves_le (by simp [s]; norm_num)
    have hne_1s : ∀ m : ℕ, (1 - s) / 2 ≠ -(m : ℂ) :=
      not_neg_nat_of_re_gt_neg_one (by rw [div_ofNat_re]; simp [s]; norm_num)
        (div_ne_zero h1s_ne0 two_ne_zero)
    have hne_s1 : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) :=
      not_neg_nat_of_re_gt_neg_one (by rw [div_ofNat_re]; simp [s]; norm_num)
        (div_ne_zero hs0 two_ne_zero)
    have hne_s2 : ∀ m : ℕ, s / 2 + 1 ≠ -(m : ℂ) :=
      not_neg_nat_of_re_gt_neg_one (by simp [s]; norm_num)
        (Complex.ne_zero_of_re_pos (by simp [s]; norm_num))
    have hsh_1s := Complex.digamma_apply_add_one ((1 - s) / 2) hne_1s
    have hsh_s1 := Complex.digamma_apply_add_one (s / 2) hne_s1
    have hsh_s2 := Complex.digamma_apply_add_one (s / 2 + 1) hne_s2
    have hinv_1s : ‖((1 - s) / 2)⁻¹‖ ≤ 4 / 3 := by
      rw [norm_inv]
      have hge : (3 / 4 : ℝ) ≤ ‖(1 - s) / 2‖ :=
        (show (3 / 4 : ℝ) ≤ ((1 - s) / 2).re by simp [s]; norm_num).trans (Complex.re_le_norm _)
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) hge
    have hinv_s1 : ‖(s / 2)⁻¹‖ ≤ 4 := by
      rw [norm_inv]
      have hge : (1 / 4 : ℝ) ≤ ‖s / 2‖ := by
        have hre_neg : -(s / 2).re = 1 / 4 := by simp [s]; norm_num
        have h1 := Complex.re_le_norm (-(s / 2))
        rw [neg_re, hre_neg, norm_neg] at h1; exact h1
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hge
    have hinv_s2 : ‖(s / 2 + 1)⁻¹‖ ≤ 4 / 3 := by
      rw [norm_inv]
      have hge : (3 / 4 : ℝ) ≤ ‖s / 2 + 1‖ :=
        (show (3 / 4 : ℝ) ≤ (s / 2 + 1).re by simp [s]; norm_num).trans (Complex.re_le_norm _)
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) hge
    set w₁ : ℂ := (1 - s) / 2 + 1
    set w₂ : ℂ := s / 2 + 2
    have hw1_re : 1 ≤ w₁.re := by dsimp [w₁]; simp [s]; norm_num
    have hw2_re : 1 ≤ w₂.re := by dsimp [w₂]; simp [s]; norm_num
    have hw1_norm : ‖w₁‖ ≤ 7 / 4 + |y| / 2 := by
      have hw1_eq : w₁ = (7 / 4 : ℂ) + ((-y / 2 : ℝ) : ℂ) * I := by dsimp [w₁, s]; push_cast; ring
      rw [hw1_eq]
      exact (norm_add_le _ _).trans_eq (by simp [Complex.norm_real])
    have hw2_norm : ‖w₂‖ ≤ 7 / 4 + |y| / 2 := by
      have hw2_eq : w₂ = (7 / 4 : ℂ) + ((y / 2 : ℝ) : ℂ) * I := by dsimp [w₂, s]; push_cast; ring
      rw [hw2_eq]
      exact (norm_add_le _ _).trans_eq (by simp [Complex.norm_real])
    have hsum_G : deriv Gammaℝ (1 - s) / Gammaℝ (1 - s) + deriv Gammaℝ s / Gammaℝ s =
        -(Real.log Real.pi : ℂ) + (1 / 2 : ℂ) *
          ((w₁.digamma - ((1 - s) / 2)⁻¹) + (w₂.digamma - (s / 2 + 1)⁻¹ - (s / 2)⁻¹)) := by
      rw [logDeriv_Gammaℝ_of_re_gt_neg_two (by simp [s]; norm_num) h1s_ne0,
        logDeriv_Gammaℝ_of_re_gt_neg_two (by simp [s]; norm_num) hs0]
      have d1 : ((1 - s) / 2).digamma = w₁.digamma - ((1 - s) / 2)⁻¹ := by
        dsimp [w₁]; linear_combination -hsh_1s
      have d2 : (s / 2).digamma = w₂.digamma - (s / 2 + 1)⁻¹ - (s / 2)⁻¹ := by
        dsimp [w₂]; rw [show s / 2 + (2 : ℂ) = (s / 2 + 1) + 1 by ring]
        linear_combination -hsh_s1 - hsh_s2
      rw [d1, d2]; ring
    refine ⟨hz_ne, hden_eq, fun hy4 => ?_, fun hy4 => ?_⟩
    · have hd1 := SmoothExplicitFormula.norm_digamma_le_of_half_le_re (z := w₁) (by linarith)
      have hd2 := SmoothExplicitFormula.norm_digamma_le_of_half_le_re (z := w₂) (by linarith)
      have hn1 : ‖w₁ - 1‖ ≤ 3 / 4 + |y| / 2 := by
        have hw1_sub : w₁ - 1 = (3 / 4 : ℂ) + ((-y / 2 : ℝ) : ℂ) * I := by dsimp [w₁, s]; push_cast; ring
        rw [hw1_sub]
        exact (norm_add_le _ _).trans_eq (by simp [Complex.norm_real])
      have hn2 : ‖w₂ - 1‖ ≤ 3 / 4 + |y| / 2 := by
        have hw2_sub : w₂ - 1 = (3 / 4 : ℂ) + ((y / 2 : ℝ) : ℂ) * I := by dsimp [w₂, s]; push_cast; ring
        rw [hw2_sub]
        exact (norm_add_le _ _).trans_eq (by simp [Complex.norm_real])
      rw [hld_eq, norm_neg, add_assoc, hsum_G]
      have t1 := norm_add_le (deriv riemannZeta (1 - s) / riemannZeta (1 - s))
        (-(Real.log Real.pi : ℂ) + (1 / 2 : ℂ) *
          ((w₁.digamma - ((1 - s) / 2)⁻¹) + (w₂.digamma - (s / 2 + 1)⁻¹ - (s / 2)⁻¹)))
      have t2 := norm_add_le (-(Real.log Real.pi : ℂ))
        ((1 / 2 : ℂ) * ((w₁.digamma - ((1 - s) / 2)⁻¹) + (w₂.digamma - (s / 2 + 1)⁻¹ - (s / 2)⁻¹)))
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_d4])),
        norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at t2
      have t3 := norm_add_le (w₁.digamma - ((1 - s) / 2)⁻¹) (w₂.digamma - (s / 2 + 1)⁻¹ - (s / 2)⁻¹)
      have t4 := norm_sub_le w₁.digamma ((1 - s) / 2)⁻¹
      have t5 := norm_sub_le (w₂.digamma - (s / 2 + 1)⁻¹) (s / 2)⁻¹
      have t6 := norm_sub_le w₂.digamma (s / 2 + 1)⁻¹
      linarith [log_pi_le_7_5]
    · have hw1_y : ‖w₁‖ ≤ |y| := by linarith
      have hw2_y : ‖w₂‖ ≤ |y| := by linarith
      have hd1 : ‖w₁.digamma‖ ≤ 7 + (9 / 2 : ℝ) * |y| ^ (1 / 2 : ℝ) :=
        (norm_digamma_le_sqrt_of_one_le_re hw1_re).trans
          (by linarith [Real.sqrt_le_sqrt hw1_y, Real.sqrt_eq_rpow |y|])
      have hd2 : ‖w₂.digamma‖ ≤ 7 + (9 / 2 : ℝ) * |y| ^ (1 / 2 : ℝ) :=
        (norm_digamma_le_sqrt_of_one_le_re hw2_re).trans
          (by linarith [Real.sqrt_le_sqrt hw2_y, Real.sqrt_eq_rpow |y|])
      have hy_sqrt2 : (2 : ℝ) ≤ |y| ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.le_sqrt zero_le_two (by linarith)]; linarith
      rw [hld_eq, norm_neg, add_assoc, hsum_G]
      have t1 := norm_add_le (deriv riemannZeta (1 - s) / riemannZeta (1 - s))
        (-(Real.log Real.pi : ℂ) + (1 / 2 : ℂ) *
          ((w₁.digamma - ((1 - s) / 2)⁻¹) + (w₂.digamma - (s / 2 + 1)⁻¹ - (s / 2)⁻¹)))
      have t2 := norm_add_le (-(Real.log Real.pi : ℂ))
        ((1 / 2 : ℂ) * ((w₁.digamma - ((1 - s) / 2)⁻¹) + (w₂.digamma - (s / 2 + 1)⁻¹ - (s / 2)⁻¹)))
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_d4])),
        norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at t2
      have t3 := norm_add_le (w₁.digamma - ((1 - s) / 2)⁻¹) (w₂.digamma - (s / 2 + 1)⁻¹ - (s / 2)⁻¹)
      have t4 := norm_sub_le w₁.digamma ((1 - s) / 2)⁻¹
      have t5 := norm_sub_le (w₂.digamma - (s / 2 + 1)⁻¹) (s / 2)⁻¹
      have t6 := norm_sub_le w₂.digamma (s / 2 + 1)⁻¹
      linarith [log_pi_le_7_5]
  have hg_cont : Continuous (fun y : ℝ => ‖F_line y‖) := by
    refine Continuous.norm (continuous_iff_continuousAt.mpr fun y => ?_)
    let line : ℝ → ℂ := fun t => (-1 / 2 : ℂ) + (t : ℂ) * I
    have hline : Continuous line :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    set s : ℂ := line y
    have hz_ne := (h_pt y).1
    have hs1 : s ≠ 1 := fun h1 => by have hr := congrArg Complex.re h1; simp [s, line] at hr; norm_num at hr
    have hanz : AnalyticAt ℂ riemannZeta (line y) := analyticAt_riemannZeta hs1
    have hden_ne : s * (s + 1) ≠ 0 := by
      rw [← norm_ne_zero_iff, (h_pt y).2.1]; positivity
    have hc_z : ContinuousAt (fun t : ℝ => riemannZeta (line t)) y :=
      ContinuousAt.comp (g := riemannZeta) (f := line) hanz.differentiableAt.continuousAt hline.continuousAt
    have hc_dz : ContinuousAt (fun t : ℝ => deriv riemannZeta (line t)) y :=
      ContinuousAt.comp (g := deriv riemannZeta) (f := line) hanz.deriv.differentiableAt.continuousAt hline.continuousAt
    have hc_den : ContinuousAt (fun t : ℝ => line t * (line t + 1)) y :=
      (hline.mul (hline.add continuous_const)).continuousAt
    have hc_cpow : ContinuousAt (fun t : ℝ => (x : ℂ) ^ line t) y :=
      (hline.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).continuousAt
    change ContinuousAt (fun t : ℝ =>
      (-(deriv riemannZeta (line t) / riemannZeta (line t))) *
        ((1 / (line t * (line t + 1))) * (x : ℂ) ^ line t)) y
    exact ((hc_dz.div hc_z hz_ne).neg).mul ((continuousAt_const.div hc_den hden_ne).mul hc_cpow)
  have hint_mid4 : ∫ y : ℝ in (-4 : ℝ)..4, ‖F_line y‖ ≤ 120 * x ^ (-(1 / 2 : ℝ)) := by
    have hb := intervalIntegral_even_split_at' (g := fun y => ‖F_line y‖)
      (a := 1 / 2) (T' := 4) (C_mid := 60 * x ^ (-(1 / 2 : ℝ)))
      (C_tail := 15 * x ^ (-(1 / 2 : ℝ))) (p := -2)
      (by norm_num) (by norm_num) (by norm_num) hg_cont (by positivity)
      (fun y hy => by
        set s : ℂ := (-1 / 2 : ℂ) + (y : ℂ) * I
        obtain ⟨_, hden, h15, _⟩ := h_pt y
        have hld := h15 (by linarith)
        dsimp [F_line, weightCesaro', SmoothExplicitFormula.mellinCesaro]
        rw [norm_mul, norm_neg, norm_mul, show ‖(1 : ℂ) / (s * (s + 1))‖ = 1 / ‖s * (s + 1)‖ by rw [norm_div, norm_one], hden,
          Complex.norm_cpow_eq_rpow_re_of_pos hx, show s.re = -(1 / 2 : ℝ) by simp [s]; norm_num]
        have hd : (1 / 4 : ℝ) ≤ 1 / 4 + y ^ 2 := le_add_of_nonneg_right (sq_nonneg y)
        have hm := div_le_div₀ (by norm_num) hld (by norm_num) hd
        calc ‖deriv riemannZeta s / riemannZeta s‖ * (1 / (1 / 4 + y ^ 2) * x ^ (-(1 / 2 : ℝ)))
            = (‖deriv riemannZeta s / riemannZeta s‖ / (1 / 4 + y ^ 2)) * x ^ (-(1 / 2 : ℝ)) := by ring
          _ ≤ (15 / (1 / 4)) * x ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hx.le _)
          _ = 60 * x ^ (-(1 / 2 : ℝ)) := by norm_num)
      (fun y hy hy4 => by
        have hy_pos : 0 < |y| := lt_of_lt_of_le (by norm_num) hy
        set s : ℂ := (-1 / 2 : ℂ) + (y : ℂ) * I
        obtain ⟨_, hden, h15, _⟩ := h_pt y
        have hld := h15 hy4
        dsimp [F_line, weightCesaro', SmoothExplicitFormula.mellinCesaro]
        rw [norm_mul, norm_neg, norm_mul, show ‖(1 : ℂ) / (s * (s + 1))‖ = 1 / ‖s * (s + 1)‖ by rw [norm_div, norm_one], hden,
          Complex.norm_cpow_eq_rpow_re_of_pos hx, show s.re = -(1 / 2 : ℝ) by simp [s]; norm_num]
        have hd : |y| ^ 2 ≤ 1 / 4 + y ^ 2 := by rw [sq_abs]; linarith
        have hm := div_le_div₀ (by norm_num) hld (pow_pos hy_pos 2) hd
        have hrp : 15 / |y| ^ 2 = 15 * |y| ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hy_pos.le, Real.rpow_two]; ring
        calc ‖deriv riemannZeta s / riemannZeta s‖ * (1 / (1 / 4 + y ^ 2) * x ^ (-(1 / 2 : ℝ)))
            = (‖deriv riemannZeta s / riemannZeta s‖ / (1 / 4 + y ^ 2)) * x ^ (-(1 / 2 : ℝ)) := by ring
          _ ≤ (15 * |y| ^ (-2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (hm.trans_eq hrp) (Real.rpow_nonneg hx.le _)
          _ = (15 * x ^ (-(1 / 2 : ℝ))) * |y| ^ (-2 : ℝ) := by ring)
    have hpow2 : (1 / 2 : ℝ) ^ ((-2 : ℝ) + 1) / (-(-2 : ℝ) - 1) = 2 := by
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; norm_num
    rw [hpow2] at hb; linarith
  have htail4 : ∀ y : ℝ, 4 ≤ |y| →
      ‖F_line y‖ ≤ ((25 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ))) * |y| ^ (-3 / 2 : ℝ) := by
    intro y hy4
    have hy_pos : 0 < |y| := lt_of_lt_of_le (by norm_num) hy4
    set s : ℂ := (-1 / 2 : ℂ) + (y : ℂ) * I
    obtain ⟨_, hden, _, hld_fn⟩ := h_pt y
    have hld := hld_fn hy4
    dsimp [F_line, weightCesaro', SmoothExplicitFormula.mellinCesaro]
    rw [norm_mul, norm_neg, norm_mul, show ‖(1 : ℂ) / (s * (s + 1))‖ = 1 / ‖s * (s + 1)‖ by rw [norm_div, norm_one], hden,
      Complex.norm_cpow_eq_rpow_re_of_pos hx, show s.re = -(1 / 2 : ℝ) by simp [s]; norm_num]
    have hd : |y| ^ 2 ≤ 1 / 4 + y ^ 2 := by rw [sq_abs]; linarith
    have hm := div_le_div₀ (by positivity) hld (pow_pos hy_pos 2) hd
    have hrp : ((25 / 2 : ℝ) * |y| ^ (1 / 2 : ℝ)) / |y| ^ 2 = (25 / 2 : ℝ) * |y| ^ (-3 / 2 : ℝ) := by
      rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_natCast |y|, ← Real.rpow_neg hy_pos.le,
        ← Real.rpow_add hy_pos]; congr 2; norm_num
    calc ‖deriv riemannZeta s / riemannZeta s‖ * (1 / (1 / 4 + y ^ 2) * x ^ (-(1 / 2 : ℝ)))
        = (‖deriv riemannZeta s / riemannZeta s‖ / (1 / 4 + y ^ 2)) * x ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ ((25 / 2 : ℝ) * |y| ^ (-3 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (hm.trans_eq hrp) (Real.rpow_nonneg hx.le _)
      _ = ((25 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ))) * |y| ^ (-3 / 2 : ℝ) := by ring
  have hint_all : ∀ u v : ℝ, IntervalIntegrable (fun y : ℝ => ‖F_line y‖) volume u v :=
    fun u v => hg_cont.intervalIntegrable u v
  have hsplit_T : ∫ y : ℝ in -T'..T', ‖F_line y‖ =
      (∫ y : ℝ in -T'..(-4 : ℝ), ‖F_line y‖) + (∫ y : ℝ in (-4 : ℝ)..4, ‖F_line y‖) +
        (∫ y : ℝ in (4 : ℝ)..T', ‖F_line y‖) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all (-T') (-4)) (hint_all (-4) T'),
      ← intervalIntegral.integral_add_adjacent_intervals (hint_all (-4) 4) (hint_all 4 T'), add_assoc]
  have hrpow_int : IntervalIntegrable (fun y : ℝ => y ^ (-3 / 2 : ℝ)) volume 4 T' := by
    refine (continuousOn_id.rpow_const fun y hy => Or.inl ?_).intervalIntegrable
    rw [Set.uIcc_of_le hT] at hy; exact (by linarith [hy.1] : (0 : ℝ) < y).ne'
  have hrpow_val : ∫ y : ℝ in (4 : ℝ)..T', y ^ (-3 / 2 : ℝ) ≤ 1 := by
    have h0 : (0 : ℝ) ∉ Set.uIcc 4 T' := Set.notMem_uIcc_of_lt (by norm_num) (by linarith)
    rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩)]
    have h4 : (4 : ℝ) ^ ((-3 / 2 : ℝ) + 1) = 1 / 2 := by
      rw [show (-3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num,
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ),
        ← Real.rpow_mul zero_le_two]; norm_num
    have hT_nn : 0 ≤ T' ^ ((-3 / 2 : ℝ) + 1) := Real.rpow_nonneg (by linarith) _
    rw [h4, show (-3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num]; linarith
  have hpos4 : ∫ y : ℝ in (4 : ℝ)..T', ‖F_line y‖ ≤ (25 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
    have hm := intervalIntegral.integral_mono_on hT (hint_all 4 T')
      (hrpow_int.const_mul ((25 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)))) fun y hy => by
        have habs : |y| = y := abs_of_pos (by linarith [hy.1])
        simpa [habs] using htail4 y (by rw [habs]; exact hy.1)
    rw [intervalIntegral.integral_const_mul] at hm
    exact hm.trans (mul_le_of_le_one_right (by positivity) hrpow_val)
  have hneg4 : ∫ y : ℝ in -T'..(-4 : ℝ), ‖F_line y‖ ≤ (25 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
    rw [show (∫ y : ℝ in -T'..(-4 : ℝ), ‖F_line y‖) = ∫ y : ℝ in (4 : ℝ)..T', ‖F_line (-y)‖ by exact (intervalIntegral.integral_comp_neg (fun y => ‖F_line y‖) (a := (4 : ℝ)) (b := T')).symm]
    have hm := intervalIntegral.integral_mono_on hT
      ((hg_cont.comp continuous_neg).intervalIntegrable 4 T')
      (hrpow_int.const_mul ((25 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)))) fun y hy => by
        have habs : |-y| = y := by rw [abs_neg, abs_of_pos (by linarith [hy.1])]
        simpa [habs] using htail4 (-y) (by rw [habs]; exact hy.1)
    rw [intervalIntegral.integral_const_mul] at hm
    exact hm.trans (mul_le_of_le_one_right (by positivity) hrpow_val)
  have htot_int : ∫ y : ℝ in -T'..T', ‖F_line y‖ ≤ 145 * x ^ (-(1 / 2 : ℝ)) := by
    rw [hsplit_T]; linarith
  have hn_int := (intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := F_line) (by linarith : -T' ≤ T')).trans htot_int
  rw [norm_mul, show ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]]
  have hm := mul_le_mul one_div_two_pi_le' hn_int (norm_nonneg _) (by norm_num)
  have h145 : (1000 / 6282 : ℝ) * 145 ≤ 24 := by norm_num
  exact hm.trans (by nlinarith [Real.rpow_nonneg hx.le (-(1 / 2 : ℝ))])

private def res0Zeta : ℂ := -(deriv riemannZeta 0 / riemannZeta 0)

private lemma integrable_FZ_cesaro_three_halves {x : ℝ} (hx : 0 < x) :
    Integrable (fun y : ℝ =>
      (-(deriv riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I) /
          riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I))) *
        weightCesaro' x ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
  let sLine : ℝ → ℂ := fun y => (3 / 2 : ℂ) + (y : ℂ) * I
  have hs_cont : Continuous sLine :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hsum := ArithmeticFunction.LSeriesSummable_vonMangoldt (show (1 : ℝ) < (3 / 2 : ℂ).re by norm_num)
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term (fun n : ℕ => (Λ n : ℂ)) (3 / 2 : ℂ) n‖) := hsum.norm
  have hterm_norm : ∀ (n : ℕ) (y : ℝ),
      ‖LSeries.term (fun n : ℕ => (Λ n : ℂ)) (sLine y) n‖ = ‖LSeries.term (fun n : ℕ => (Λ n : ℂ)) (3 / 2 : ℂ) n‖ := by
    intro n y
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [LSeries.term_of_ne_zero hn0, norm_div]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp [sLine]
  have hL_cont : Continuous (fun y : ℝ => LSeries (fun n : ℕ => (Λ n : ℂ)) (sLine y)) := by
    refine continuous_tsum (fun n => ?_) hsum_norm (fun n y => (hterm_norm n y).le)
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term_zero]; exact continuous_const
    · simp only [LSeries.term_of_ne_zero hn0]
      refine continuous_const.div (hs_cont.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn0))) fun y => ?_
      rw [Ne, cpow_eq_zero_iff, not_and_or, Nat.cast_eq_zero]; exact Or.inl hn0
  have hden_ne_all : ∀ y : ℝ, sLine y * (sLine y + 1) ≠ 0 := fun y =>
    mul_ne_zero
      (Complex.ne_zero_of_re_pos (by rw [show (sLine y).re = 3 / 2 by simp [sLine]]; norm_num))
      (Complex.ne_zero_of_re_pos (by rw [show (sLine y + 1).re = 5 / 2 by simp [sLine]; norm_num]; norm_num))
  have hcont_m_val : Continuous (fun y : ℝ => SmoothExplicitFormula.mellinCesaro (sLine y)) := by
    change Continuous (fun y : ℝ => (1 : ℂ) / (sLine y * (sLine y + 1)))
    exact (continuous_const (y := (1 : ℂ))).div (hs_cont.mul (hs_cont.add (continuous_const (y := (1 : ℂ))))) hden_ne_all
  have hw_cont : Continuous (fun y : ℝ => weightCesaro' x (sLine y)) := by
    change Continuous (fun y : ℝ => SmoothExplicitFormula.mellinCesaro (sLine y) * (x : ℂ) ^ sLine y)
    exact hcont_m_val.mul (hs_cont.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne')))
  have hvi : Integrable (fun y : ℝ => ‖SmoothExplicitFormula.mellinCesaro (sLine y)‖) := by
    have hcont_m : Continuous (fun y : ℝ => ‖SmoothExplicitFormula.mellinCesaro (sLine y)‖) :=
      hcont_m_val.norm
    have hdom : Integrable (fun y : ℝ => (1 + y ^ 2)⁻¹) := integrable_inv_one_add_sq
    refine hdom.mono' hcont_m.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    dsimp [SmoothExplicitFormula.mellinCesaro]
    rw [norm_div, norm_one, norm_mul, one_div]
    refine inv_anti₀ (by positivity) ?_
    have h1 : 9 / 4 + y ^ 2 ≤ ‖sLine y‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sLine]; nlinarith
    have h2 : 9 / 4 + y ^ 2 ≤ ‖sLine y + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sLine]; nlinarith
    have hr1 : Real.sqrt (1 + y ^ 2) ≤ ‖sLine y‖ :=
      (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq (norm_nonneg _))
    have hr2 : Real.sqrt (1 + y ^ 2) ≤ ‖sLine y + 1‖ :=
      (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq (norm_nonneg _))
    calc 1 + y ^ 2 = Real.sqrt (1 + y ^ 2) * Real.sqrt (1 + y ^ 2) :=
          (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ ‖sLine y‖ * ‖sLine y + 1‖ := mul_le_mul hr1 hr2 (Real.sqrt_nonneg _) (norm_nonneg _)
  have h_eq : (fun y : ℝ =>
      (-(deriv riemannZeta (sLine y) / riemannZeta (sLine y))) * weightCesaro' x (sLine y)) =
      fun y : ℝ => LSeries (fun n : ℕ => (Λ n : ℂ)) (sLine y) * weightCesaro' x (sLine y) := by
    ext y
    have hre : 1 < (sLine y).re := by rw [show (sLine y).re = 3 / 2 by simp [sLine]]; norm_num
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
    rw [hL, neg_div]
  change Integrable (fun y : ℝ =>
    (-(deriv riemannZeta (sLine y) / riemannZeta (sLine y))) * weightCesaro' x (sLine y))
  rw [h_eq]
  refine Integrable.mono' (hvi.const_mul (4 * x ^ (3 / 2 : ℝ)))
    (hL_cont.mul hw_cont).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have hL4 : ‖LSeries (fun n : ℕ => (Λ n : ℂ)) (sLine y)‖ ≤ 4 := by
    have hre : 1 < (sLine y).re := by rw [show (sLine y).re = 3 / 2 by simp [sLine]]; norm_num
    have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
    have heq : LSeries (fun n : ℕ => (Λ n : ℂ)) (sLine y) = -(deriv riemannZeta (sLine y) / riemannZeta (sLine y)) := by
      rw [hL, neg_div]
    rw [heq, norm_neg]
    exact norm_logDeriv_zeta_of_three_halves_le (by rw [show (sLine y).re = 3 / 2 by simp [sLine]])
  rw [norm_mul, norm_weightCesaro' hx, show (sLine y).re = 3 / 2 by simp [sLine]]
  calc ‖LSeries (fun n : ℕ => (Λ n : ℂ)) (sLine y)‖ * (‖SmoothExplicitFormula.mellinCesaro (sLine y)‖ * x ^ (3 / 2 : ℝ))
      ≤ 4 * (‖SmoothExplicitFormula.mellinCesaro (sLine y)‖ * x ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hL4 (by positivity)
    _ = (4 * x ^ (3 / 2 : ℝ)) * ‖SmoothExplicitFormula.mellinCesaro (sLine y)‖ := by ring

private lemma cesaro_hor_bound {x T' : ℝ} {M : ℕ} (hx : 0 < x) (hM : 4 ≤ M) (hTM1 : (M : ℝ) ≤ T')
    (hhor : ∀ (xr yr : ℝ), -1 / 2 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
      ‖deriv riemannZeta ((xr : ℂ) + (yr : ℂ) * I) / riemannZeta ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
        1100000 * (M : ℝ)) :
    ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (-1 / 2 : ℝ)..(3 / 2),
          (-(deriv riemannZeta ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I) /
              riemannZeta ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I))) *
            weightCesaro' x ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
        (∫ xr : ℝ in (-1 / 2 : ℝ)..(3 / 2),
          (-(deriv riemannZeta ((xr : ℂ) + (T' : ℂ) * I) /
              riemannZeta ((xr : ℂ) + (T' : ℂ) * I))) *
            weightCesaro' x ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤
      ((2 * 1100000 * max (x ^ (-(1 / 2 : ℝ))) (x ^ (3 / 2 : ℝ))) / Real.pi) / (M : ℝ) := by
  let FZ : ℂ → ℂ := fun s => (-(deriv riemannZeta s / riemannZeta s)) * weightCesaro' x s
  set X_max : ℝ := max (x ^ (-(1 / 2 : ℝ))) (x ^ (3 / 2 : ℝ))
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by lia)
  have hside : ∀ yr : ℝ, (yr = T' ∨ yr = -T') →
      ‖∫ xr : ℝ in (-1 / 2 : ℝ)..(3 / 2), FZ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
        2 * ((1100000 * X_max) / (M : ℝ)) := by
    intro yr hyr
    have hyr_abs : |yr| = T' := by
      rcases hyr with rfl | rfl
      · exact abs_of_pos (lt_of_lt_of_le hM_pos hTM1)
      · rw [abs_neg, abs_of_pos (lt_of_lt_of_le hM_pos hTM1)]
    have hpt : ∀ xr ∈ Set.uIoc (-1 / 2 : ℝ) (3 / 2),
        ‖FZ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤ (1100000 * X_max) / (M : ℝ) := by
      intro xr hxr
      rw [Set.uIoc_of_le (by norm_num)] at hxr
      set w : ℂ := (xr : ℂ) + (yr : ℂ) * I
      have hld := hhor xr yr hxr.1.le hxr.2 hyr
      have hd1 : (M : ℝ) ≤ ‖w‖ := by
        have him := Complex.abs_im_le_norm w; simp [w] at him; linarith
      have hd2 : (M : ℝ) ≤ ‖w + 1‖ := by
        have him := Complex.abs_im_le_norm (w + 1); simp [w] at him; linarith
      have hm2 : ‖SmoothExplicitFormula.mellinCesaro w‖ ≤ 1 / (M : ℝ) ^ 2 := by
        dsimp [SmoothExplicitFormula.mellinCesaro]; rw [norm_div, norm_one, norm_mul, sq]
        exact one_div_le_one_div_of_le (mul_pos hM_pos hM_pos)
          (mul_le_mul hd1 hd2 hM_pos.le (norm_nonneg _))
      have hxr_pow : x ^ xr ≤ X_max := by
        rcases le_or_gt 1 x with hx1 | hx1
        · exact (Real.rpow_le_rpow_of_exponent_le hx1 hxr.2).trans (le_max_right _ _)
        · have hle : -(1 / 2 : ℝ) ≤ xr := by linarith [hxr.1]
          exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le hle).trans (le_max_left _ _)
      dsimp [FZ]; rw [norm_mul, norm_neg, norm_weightCesaro' hx, show w.re = xr by simp [w]]
      have hX_nn : 0 ≤ X_max := le_trans (Real.rpow_nonneg hx.le _) (le_max_left _ _)
      calc ‖deriv riemannZeta w / riemannZeta w‖ * (‖SmoothExplicitFormula.mellinCesaro w‖ * x ^ xr)
          ≤ (1100000 * (M : ℝ)) * ((1 / (M : ℝ) ^ 2) * X_max) :=
            mul_le_mul hld (mul_le_mul hm2 hxr_pow (Real.rpow_nonneg hx.le _) (by positivity))
              (by positivity) (by positivity)
        _ = (1100000 * X_max) * ((M : ℝ) / ((M : ℝ) * (M : ℝ))) := by rw [sq]; ring
        _ = (1100000 * X_max) / (M : ℝ) := by
            rw [div_mul_eq_div_div, div_self hM_pos.ne', one_div, div_eq_mul_inv]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [show |(3 / 2 : ℝ) - (-1 / 2)| = 2 by norm_num] at h1
    simpa [mul_comm] using h1
  rw [norm_mul, show ‖I / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) by
    rw [norm_div, norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]]
  have hsub := (norm_sub_le _ _).trans
    (add_le_add (hside (-T') (Or.inr rfl)) (hside T' (Or.inl rfl)))
  calc (1 / (2 * Real.pi)) * ‖(∫ xr : ℝ in (-1 / 2 : ℝ)..(3 / 2), FZ ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
          (∫ xr : ℝ in (-1 / 2 : ℝ)..(3 / 2), FZ ((xr : ℂ) + (T' : ℂ) * I))‖
      ≤ (1 / (2 * Real.pi)) * (2 * ((1100000 * X_max) / (M : ℝ)) + 2 * ((1100000 * X_max) / (M : ℝ))) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = ((2 * 1100000 * X_max) / Real.pi) / (M : ℝ) := by ring

private lemma norm_smoothedPsiAll_cesaro_sub_res0_le
    (hRH : CitedPremises.RiemannZetaZerosOnLine) {x : ℝ} (hx : 0 < x) :
    ‖((SmoothExplicitFormula.smoothedPsiAll SmoothExplicitFormula.cesaroKernel x -
          (1 / 2) * x : ℝ) : ℂ) - res0Zeta‖ ≤
      (3 / 10 : ℝ) * Real.sqrt x + 24 * x ^ (-(1 / 2 : ℝ)) := by
  classical
  let FZ : ℂ → ℂ := fun s => (-(deriv riemannZeta s / riemannZeta s)) * weightCesaro' x s
  have hgood := fun (M : ℕ) (hM : 4 ≤ M) => exists_good_shift_height_xi_wide hRH hM
  let Tseq : ℕ → ℝ := fun M => if hM : 4 ≤ M then Classical.choose (hgood M hM) else (M : ℝ)
  have hTseq_ge : ∀ M : ℕ, (M : ℝ) ≤ Tseq M := fun M => by
    dsimp [Tseq]; split_ifs with hM
    · exact (Classical.choose_spec (hgood M hM)).1
    · exact le_rfl
  have hTseq_top : Tendsto Tseq atTop atTop :=
    tendsto_atTop_mono hTseq_ge tendsto_natCast_atTop_atTop
  have hTseq_bot : Tendsto (fun M : ℕ => -Tseq M) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hTseq_top
  have hFZ_int : Integrable (fun y : ℝ => FZ ((3 / 2 : ℂ) + (y : ℂ) * I)) :=
    integrable_FZ_cesaro_three_halves hx
  have htend_V1 : Tendsto (fun M : ℕ =>
      ‖(1 / (2 * (Real.pi : ℂ))) *
          (∫ y : ℝ in -Tseq M..Tseq M, FZ ((3 / 2 : ℂ) + (y : ℂ) * I)) -
        (((1 / 2) * x : ℝ) : ℂ) - res0Zeta‖)
      atTop (𝓝 ‖((SmoothExplicitFormula.smoothedPsiAll SmoothExplicitFormula.cesaroKernel x -
          (1 / 2) * x : ℝ) : ℂ) - res0Zeta‖) := by
    have hv := SmoothExplicitFormula.smoothedPsiAll_cesaro_eq_vertical_integral hx
    have heq_int : ∫ y : ℝ, FZ ((3 / 2 : ℂ) + (y : ℂ) * I) =
        ∫ y : ℝ, (-(deriv riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I) /
            riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I))) *
          SmoothExplicitFormula.mellinCesaro ((3 / 2 : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ ((3 / 2 : ℂ) + (y : ℂ) * I) :=
      integral_congr_ae (Eventually.of_forall fun y => by dsimp [FZ, weightCesaro']; ring)
    have ht := ((((intervalIntegral_tendsto_integral hFZ_int hTseq_bot hTseq_top).const_mul
      (1 / (2 * (Real.pi : ℂ)))).sub_const (((1 / 2) * x : ℝ) : ℂ)).sub_const res0Zeta).norm
    rw [heq_int, ← hv, ← Complex.ofReal_sub] at ht
    exact ht
  set X_max : ℝ := max (x ^ (-(1 / 2 : ℝ))) (x ^ (3 / 2 : ℝ))
  let errSeq : ℕ → ℝ := fun M => ((2 * 1100000 * X_max) / Real.pi) / (M : ℝ)
  have htend_rhs : Tendsto (fun M : ℕ =>
      ((3 / 10 : ℝ) * Real.sqrt x + 24 * x ^ (-(1 / 2 : ℝ))) + errSeq M) atTop
      (𝓝 ((3 / 10 : ℝ) * Real.sqrt x + 24 * x ^ (-(1 / 2 : ℝ)))) := by
    have h0 : Tendsto errSeq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add h0
  refine le_of_tendsto_of_tendsto htend_V1 htend_rhs ?_
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with M hM
  have hspec : (M : ℝ) ≤ Tseq M ∧ Tseq M ≤ (M : ℝ) + 1 ∧
      ∀ (xr yr : ℝ), R_had_lo ≤ xr → xr ≤ R_had_hi → (yr = Tseq M ∨ yr = -Tseq M) →
        xi ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
          ‖deriv xi ((xr : ℂ) + (yr : ℂ) * I) / xi ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
            8000000 * (M : ℝ) ∧
          ((xr : ℂ) + (yr : ℂ) * I ≠ 0 ∧ (xr : ℂ) + (yr : ℂ) * I ≠ 1 ∧
            riemannZeta ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
            (-1 / 2 ≤ xr → xr ≤ 3 / 2 →
              ‖deriv riemannZeta ((xr : ℂ) + (yr : ℂ) * I) /
                  riemannZeta ((xr : ℂ) + (yr : ℂ) * I)‖ ≤ 1100000 * (M : ℝ))) := by
    dsimp [Tseq]; simp only [hM, ↓reduceDIte]; exact Classical.choose_spec (hgood M hM)
  rcases hspec with ⟨hTM1, hTM2, hTM_hor⟩
  set T' : ℝ := Tseq M
  have hT'_ge4 : 4 ≤ T' := le_trans (by exact_mod_cast hM) hTM1
  have hnot_triv : ∀ z : ℂ, 0 < z.re → ¬∃ n : ℕ, z = -2 * ((n : ℂ) + 1) := by
    intro z hz ⟨n, hn⟩
    have hre := congrArg Complex.re hn; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  let stripSpec := fun n : ℤ => SmoothExplicitFormula.local_expansion_zeta_at_height ((n : ℝ) + 1 / 2)
  let Z_strip : ℤ → Finset ℂ := fun n =>
    (Classical.choose (stripSpec n)).filter
      (fun ρ => ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8))
  have hZ_strip_mem : ∀ (n : ℤ) (ρ : ℂ),
      ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) →
      ρ ≠ 1 → riemannZeta ρ = 0 → ρ ∈ Z_strip n := by
    intro n ρ hb hne1 hz
    refine Finset.mem_filter.mpr ⟨?_, hb⟩
    exact ((Classical.choose_spec (stripSpec n)).1 ρ).mpr
      ⟨closedBall_subset_closedBall (by norm_num) hb, hne1, hz⟩
  let S_zeros : Finset ℂ :=
    ((Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).biUnion Z_strip).filter
      (fun ρ => ρ.re = 1 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ ρ ≠ 1 ∧ riemannZeta ρ = 0)
  have hS_iff : ∀ ρ : ℂ, ρ ∈ S_zeros ↔
      (ρ.re = 1 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ ρ ≠ 1 ∧ riemannZeta ρ = 0) := by
    intro ρ
    simp only [S_zeros, Finset.mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases h with ⟨hhalf, him1, him2, hne1, hz⟩
    have hfl_mem : Int.floor ρ.im ∈ Finset.Icc (-(M : ℤ) - 1) (M : ℤ) := by
      rw [Finset.mem_Icc]
      exact ⟨Int.le_floor.mpr (by push_cast; linarith), Int.floor_le_iff.mpr (by push_cast; linarith)⟩
    have hball : ρ ∈ closedBall ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsq : ‖ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)‖ ^ 2 ≤ (13 / 8 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre_d : (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).re = -3 / 2 := by
          simp [hhalf]; norm_num
        have him_d : |(ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im| ≤ 1 / 2 := by
          simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, show (2 : ℂ).im = 0 by norm_num, zero_add]
          exact abs_le.mpr ⟨by linarith [Int.floor_le ρ.im], by linarith [Int.lt_floor_add_one ρ.im]⟩
        have him_sq : (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im]
        rw [hre_d]; nlinarith
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num)))
    exact Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, hfl_mem, hZ_strip_mem _ ρ hball hne1 hz⟩
  have h1_notMem : (1 : ℂ) ∉ S_zeros := fun h => ((hS_iff 1).mp h).2.2.2.1 rfl
  have h0_notMem : (0 : ℂ) ∉ S_zeros := fun h => by
    have hr := ((hS_iff 0).mp h).1; simp at hr
  let S_poles : Finset ℂ := insert (1 : ℂ) (insert (0 : ℂ) S_zeros)
  let res : ℂ → ℂ := fun p =>
    if p = 1 then (((1 / 2) * x : ℝ) : ℂ)
    else if p = 0 then res0Zeta
    else -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaro' x p)
  have hz0_ne : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
  have hrect_regular : ∀ s ∈ (Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_poles : Set ℂ),
      s ≠ 0 ∧ s ≠ 1 ∧ s + 1 ≠ 0 ∧ riemannZeta s ≠ 0 := by
    rintro s ⟨hsR, hsP⟩
    have hs1 : s ≠ 1 := fun h => hsP (by rw [h]; exact Finset.mem_insert_self _ _)
    have hs0 : s ≠ 0 := fun h => hsP (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hsZ : s ∉ S_zeros := fun h => hsP (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hsR
    rcases hsR with ⟨⟨hx1', hx2'⟩, ⟨hy1, hy2⟩⟩
    have hsp1 : s + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
    refine ⟨hs0, hs1, hsp1, fun hz0 => ?_⟩
    rcases eq_or_lt_of_le hy1 with hyeq1 | hylt1
    · have hh := (hTM_hor s.re (-T') (by dsimp [R_had_lo]; linarith) (by dsimp [R_had_hi]; linarith)
        (Or.inr rfl)).2.2.2.2.1
      rw [show ((s.re : ℂ) + ((-T' : ℝ) : ℂ) * I) = s by apply Complex.ext <;> simp [← hyeq1]] at hh
      exact hh hz0
    · rcases eq_or_lt_of_le hy2 with hyeq2 | hylt2
      · have hh := (hTM_hor s.re T' (by dsimp [R_had_lo]; linarith) (by dsimp [R_had_hi]; linarith)
          (Or.inl rfl)).2.2.2.2.1
        rw [show ((s.re : ℂ) + (T' : ℂ) * I) = s by apply Complex.ext <;> simp [hyeq2]] at hh
        exact hh hz0
      · rcases lt_or_ge 0 s.re with hs_pos | hs_np
        · have hhalf := hRH s hz0 (hnot_triv s hs_pos) hs1
          exact hsZ ((hS_iff s).mpr ⟨hhalf, hylt1, hylt2, hs1, hz0⟩)
        · have h1s_pos : 0 < (1 - s).re := by simp; linarith
          have h1s_ne1 : 1 - s ≠ 1 := fun h => hs0 (sub_eq_self.mp h)
          have hz1_ne : riemannZeta (1 - s) ≠ 0 := fun hz1 => by
            have hhalf1 := hRH (1 - s) hz1 (hnot_triv (1 - s) h1s_pos) h1s_ne1
            simp at hhalf1; linarith
          exact (zeta_neg_logDeriv_reflect (by linarith) (by linarith) hs0 hz1_ne).1 hz0
  have hFZ_diff : DifferentiableOn ℂ FZ
      ((Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_poles : Set ℂ)) := by
    intro s hs
    rcases hrect_regular s hs with ⟨hs0, hs1, hsp1, hne0⟩
    have hanz := analyticAt_riemannZeta hs1
    have hdw : DifferentiableAt ℂ (weightCesaro' x) s :=
      ((differentiableAt_const (1 : ℂ)).fun_div
        (differentiableAt_id.fun_mul (differentiableAt_id.fun_add (differentiableAt_const (1 : ℂ))))
        (mul_ne_zero hs0 hsp1)).fun_mul
        (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne')))
    exact (((hanz.deriv.differentiableAt.fun_div hanz.differentiableAt hne0).fun_neg).fun_mul
      hdw).differentiableWithinAt
  have h_an_w : ∀ p : ℂ, 0 < p.re → AnalyticAt ℂ (weightCesaro' x) p := by
    intro p hp
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hd : DifferentiableOn ℂ (weightCesaro' x) {z : ℂ | 0 < z.re} := fun z hz =>
      (((differentiableAt_const (1 : ℂ)).fun_div
        (differentiableAt_id.fun_mul (differentiableAt_id.fun_add (differentiableAt_const (1 : ℂ))))
        (mul_ne_zero (Complex.ne_zero_of_re_pos hz) (Complex.ne_zero_of_re_pos (by simp; linarith [Set.mem_ofPred.mp hz])))).fun_mul
        (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne')))).differentiableWithinAt
    exact (hd.analyticOnNhd hopen) p hp
  have hpoles : ∀ p ∈ S_poles, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ s in 𝓝[≠] p, FZ s = res p / (s - p) + g s := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · obtain ⟨g₁, hg₁, hpole1⟩ := SmoothExplicitFormula.neg_logDeriv_riemannZeta_near_one
      obtain ⟨G, hG, hev⟩ := SmoothExplicitFormula.pos_mul_eq_residue_div_add_analytic hg₁
        (h_an_w 1 (by simp)) hpole1
      refine ⟨G, hG, hev.mono fun s hs => ?_⟩
      dsimp [FZ, res]; simp only [↓reduceIte]
      have hw1 : weightCesaro' x 1 = (((1 / 2) * x : ℝ) : ℂ) := by
        unfold weightCesaro' SmoothExplicitFormula.mellinCesaro
        rw [cpow_one]; push_cast; ring
      rw [one_mul, hw1] at hs; exact hs
    · rcases Finset.mem_insert.mp hp' with rfl | hpZ
      · let W0 : ℂ → ℂ := fun s =>
          (-(deriv riemannZeta s / riemannZeta s)) * ((1 / (s + 1)) * (x : ℂ) ^ s)
        have hanZ0 := analyticAt_riemannZeta zero_ne_one
        have han_cpow : AnalyticAt ℂ (fun s : ℂ => (x : ℂ) ^ s) 0 := by
          have hd : DifferentiableOn ℂ (fun s : ℂ => (x : ℂ) ^ s) Set.univ := fun z _ =>
            (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).differentiableWithinAt
          exact (hd.analyticOnNhd isOpen_univ) 0 (Set.mem_univ 0)
        have hanW0 : AnalyticAt ℂ W0 0 :=
          ((hanZ0.deriv.fun_div hanZ0 hz0_ne).fun_neg).fun_mul
            ((analyticAt_const.fun_div (analyticAt_id.fun_add analyticAt_const) (by norm_num)).fun_mul han_cpow)
        obtain ⟨G, hG, hev⟩ := SmoothExplicitFormula.pos_mul_eq_residue_div_add_analytic
          (φ := fun s => 1 / (s - 0)) (g := fun _ => 0) (W := W0) (p := 0) (k := 1)
          analyticAt_const hanW0 (Eventually.of_forall fun s => by simp)
        refine ⟨G, hG, ?_⟩
        filter_upwards [hev, nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ -1)), self_mem_nhdsWithin] with s hs hsm1 hs0
        have hs1 : s + 1 ≠ 0 := fun h => hsm1 (eq_neg_of_add_eq_zero_left h)
        have hLHS : (1 / (s - 0)) * W0 s = FZ s := by
          dsimp [W0, FZ, weightCesaro', SmoothExplicitFormula.mellinCesaro]
          field_simp [hs0, hs1]; ring
        have hRHS : (1 * W0 0) / (s - 0) = res 0 / (s - 0) := by
          congr 1; dsimp [W0, res, res0Zeta]
          simp only [zero_ne_one, ↓reduceIte]; simp
        rw [← hLHS, hs, hRHS]
      · rcases (hS_iff p).mp hpZ with ⟨hhalf, _, _, hp_ne1, _⟩
        have hp_ne0 : p ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
        have hnot_zero : ¬ ∀ᶠ z in 𝓝 p, riemannZeta z = 0 := by
          intro hev
          have hev1 : riemannZeta₁ =ᶠ[𝓝 p] 0 := by
            filter_upwards [hev, isOpen_ne.mem_nhds hp_ne1] with z hz hz1
            have h1 := riemannZeta_eq_inv_sub_mul hz1
            rw [hz, eq_comm, mul_eq_zero] at h1
            exact h1.resolve_left (inv_ne_zero (sub_ne_zero.mpr hz1))
          have han1 : AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
            differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
          have h01 := han1.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            convex_univ.isPreconnected (Set.mem_univ p) hev1 (Set.mem_univ (1 : ℂ))
          rw [riemannZeta₁_one, Pi.zero_apply] at h01
          exact one_ne_zero h01
        obtain ⟨g₀, hg₀, hld⟩ := SmoothExplicitFormula.logDeriv_eq_order_div_add_analytic _ p
          (analyticAt_riemannZeta hp_ne1) hnot_zero
        obtain ⟨G, hG, hev⟩ := SmoothExplicitFormula.neg_mul_eq_residue_div_add_analytic hg₀
          (h_an_w p (by linarith)) (hld.mono fun _ hs => hs.2)
        refine ⟨G, hG, hev.mono fun s hs => ?_⟩
        dsimp [FZ, res]; simp only [hp_ne1, hp_ne0, ↓reduceIte]; exact hs
  have hres_eq := SmoothExplicitFormula.residue_rectangle_simple_poles FZ (-1 / 2) (3 / 2) (-T') T'
    S_poles res (by norm_num) (by linarith)
    (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · refine ⟨by norm_num, by norm_num, by simp; linarith, by simp; linarith⟩
      · rcases Finset.mem_insert.mp hp' with rfl | hpZ
        · refine ⟨by norm_num, by norm_num, by simp; linarith, by simp; linarith⟩
        · rcases (hS_iff p).mp hpZ with ⟨hhalf, h1, h2, _, _⟩
          rw [hhalf]; refine ⟨by norm_num, by norm_num, h1, h2⟩)
    hFZ_diff hpoles
  have hshift := SmoothExplicitFormula.contour_vertical_shift_identity (-1 / 2) (3 / 2) (-T') T' FZ
    (∑ p ∈ S_poles, res p) hres_eq
  have hres_split : ∑ p ∈ S_poles, res p =
      (((1 / 2) * x : ℝ) : ℂ) + res0Zeta +
        ∑ p ∈ S_zeros, -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaro' x p) := by
    dsimp [S_poles]
    rw [Finset.sum_insert (by simp [one_ne_zero, h1_notMem]),
      Finset.sum_insert h0_notMem]
    have h1 : res 1 = (((1 / 2) * x : ℝ) : ℂ) := by simp [res]
    have h0 : res 0 = res0Zeta := by simp [res, zero_ne_one]
    have hZ : ∑ p ∈ S_zeros, res p =
        ∑ p ∈ S_zeros, -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaro' x p) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rcases (hS_iff p).mp hp with ⟨hhalf, _, _, hp_ne1, _⟩
      have hp_ne0 : p ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
      simp [res, hp_ne1, hp_ne0]
    rw [h1, h0, hZ]; ring
  have hR_bound :
      ‖∑ p ∈ S_zeros, -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaro' x p)‖ ≤
        (3 / 10 : ℝ) * Real.sqrt x := by
    have hhad := hadamard_zero_sum_bound_zeta hRH S_zeros fun p hp => by
      rcases (hS_iff p).mp hp with ⟨hhalf, _, _, hne1, hz⟩; exact ⟨hhalf, hne1, hz⟩
    calc ‖∑ p ∈ S_zeros, -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaro' x p)‖
        ≤ ∑ p ∈ S_zeros, ‖-((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaro' x p)‖ :=
          norm_sum_le _ _
      _ = (∑ p ∈ S_zeros, (analyticOrderNatAt riemannZeta p : ℝ) / ‖p * (p + 1)‖) * Real.sqrt x := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hhalf := ((hS_iff p).mp hp).1
          rw [norm_neg, norm_mul, Complex.norm_natCast, norm_weightCesaro' hx, hhalf,
            ← Real.sqrt_eq_rpow]
          dsimp [SmoothExplicitFormula.mellinCesaro]; rw [norm_div, norm_one]; ring
      _ ≤ (3 / 10 : ℝ) * Real.sqrt x :=
          mul_le_mul_of_nonneg_right hhad (Real.sqrt_nonneg x)
  have hV0_bound := left_edge_bound_neg_half_cesaro hx hT'_ge4
  have hH_tot : ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (-1 / 2 : ℝ)..(3 / 2), FZ ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
        (∫ xr : ℝ in (-1 / 2 : ℝ)..(3 / 2), FZ ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤ errSeq M :=
    cesaro_hor_bound hx hM hTM1 fun xr yr hx1 hx2 hyr =>
      (hTM_hor xr yr (by dsimp [R_had_lo]; linarith) (by dsimp [R_had_hi]; linarith) hyr).2.2.2.2.2 hx1 hx2
  have hc1 : (((-1 / 2 : ℝ) : ℂ)) = (-1 / 2 : ℂ) := by norm_num
  have hc2 : (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) := by norm_num
  rw [hc1, hc2] at hshift
  have hshift_sub :
      (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', FZ ((3 / 2 : ℂ) + (y : ℂ) * I)) -
          (((1 / 2) * x : ℝ) : ℂ) - res0Zeta =
        (∑ p ∈ S_zeros, -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaro' x p)) +
          (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', FZ ((-1 / 2 : ℂ) + (y : ℂ) * I)) +
          (I / (2 * (Real.pi : ℂ))) *
            ((∫ xr : ℝ in (-1 / 2 : ℝ)..(3 / 2), FZ ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
              (∫ xr : ℝ in (-1 / 2 : ℝ)..(3 / 2), FZ ((xr : ℂ) + (T' : ℂ) * I))) := by
    rw [hshift, hres_split]; ring
  rw [hshift_sub]
  have t1 := norm_add_le
    ((∑ p ∈ S_zeros, -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaro' x p)) +
      (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FZ ((-1 / 2 : ℂ) + (y : ℂ) * I))
    ((I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (-1 / 2 : ℝ)..(3 / 2), FZ ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
        (∫ xr : ℝ in (-1 / 2 : ℝ)..(3 / 2), FZ ((xr : ℂ) + (T' : ℂ) * I))))
  have t2 := norm_add_le
    (∑ p ∈ S_zeros, -((analyticOrderNatAt riemannZeta p : ℂ) * weightCesaro' x p))
    ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FZ ((-1 / 2 : ℂ) + (y : ℂ) * I))
  dsimp [FZ] at hV0_bound ⊢
  linarith

/-- **Sharp All-`x > 0` Cesàro Chebyshev Explicit Bound (`RiemannZetaZerosOnLine`)**:
`|cesaroPsi1 x - (1 / 2) * x ^ 2| ≤ (3 / 10) * x ^ (3 / 2 : ℝ) + 25 * x + 24 * Real.sqrt x`
for every `x > 0`. -/
theorem abs_cesaroPsi1_sub_half_sq_sharp
    (hRH : CitedPremises.RiemannZetaZerosOnLine) {x : ℝ} (hx : 0 < x) :
    |SmoothExplicitFormula.cesaroPsi1 x - (1 / 2) * x ^ 2| ≤
      (3 / 10 : ℝ) * x ^ (3 / 2 : ℝ) + 25 * x + 24 * Real.sqrt x := by
  have h_one := norm_smoothedPsiAll_cesaro_sub_res0_le hRH zero_lt_one
  have hpsi1_zero : SmoothExplicitFormula.smoothedPsiAll SmoothExplicitFormula.cesaroKernel 1 = 0 := by
    unfold SmoothExplicitFormula.smoothedPsiAll
    rw [Nat.floor_one, Finset.Icc_self, Finset.sum_singleton, ArithmeticFunction.vonMangoldt_apply_one, zero_mul]
  rw [hpsi1_zero, Real.sqrt_one, Real.one_rpow] at h_one
  have hres0_norm : ‖res0Zeta‖ ≤ 25 := by
    have htri := norm_sub_le (((0 - (1 / 2) * 1 : ℝ) : ℂ)) (((0 - (1 / 2) * 1 : ℝ) : ℂ) - res0Zeta)
    rw [sub_sub_cancel] at htri
    have hc : ‖((0 - (1 / 2) * 1 : ℝ) : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  have h_x := norm_smoothedPsiAll_cesaro_sub_res0_le hRH hx
  have hsm_bd : |SmoothExplicitFormula.smoothedPsiAll SmoothExplicitFormula.cesaroKernel x - (1 / 2) * x| ≤
      (3 / 10 : ℝ) * Real.sqrt x + 25 + 24 * x ^ (-(1 / 2 : ℝ)) := by
    set Δ : ℝ := SmoothExplicitFormula.smoothedPsiAll SmoothExplicitFormula.cesaroKernel x - (1 / 2) * x
    have htri := norm_add_le ((Δ : ℂ) - res0Zeta) res0Zeta
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at htri
    linarith
  have heq : SmoothExplicitFormula.cesaroPsi1 x - (1 / 2) * x ^ 2 =
      x * (SmoothExplicitFormula.smoothedPsiAll SmoothExplicitFormula.cesaroKernel x - (1 / 2) * x) := by
    rw [SmoothExplicitFormula.cesaroPsi1_eq_mul_smoothedPsiAll hx]; ring
  rw [heq, abs_mul, abs_of_pos hx]
  have hm := mul_le_mul_of_nonneg_left hsm_bd hx.le
  have hr1 : x * Real.sqrt x = x ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx.le (by norm_num)]; norm_num
  have hr2 : x * x ^ (-(1 / 2 : ℝ)) = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx.le (by norm_num)]; norm_num
  linarith

/-- **Sharp All-`x > 0` Cesàro Chebyshev Explicit Bound (`UpstreamGRHPremise`)**. -/
theorem abs_cesaroPsi1_sub_half_sq_sharp_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) {x : ℝ} (hx : 0 < x) :
    |SmoothExplicitFormula.cesaroPsi1 x - (1 / 2) * x ^ 2| ≤
      (3 / 10 : ℝ) * x ^ (3 / 2 : ℝ) + 25 * x + 24 * Real.sqrt x :=
  abs_cesaroPsi1_sub_half_sq_sharp (CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH) hx

/-! ### Section 3: Discrete Wronskian Analytic Mertens Tail & Certified Excursion (`p_star = 29, 151`) -/

private def R_psi1 (m : ℕ) : ℝ :=
  SmoothExplicitFormula.cesaroPsi1 (m : ℝ) - (1 / 2 : ℝ) * (m : ℝ) ^ 2

private lemma cesaroPsi1_nat_succ_sub (k : ℕ) :
    SmoothExplicitFormula.cesaroPsi1 ((k + 1 : ℕ) : ℝ) - SmoothExplicitFormula.cesaroPsi1 (k : ℝ) =
      ∑ n ∈ Finset.Icc 1 k, Λ n := by
  unfold SmoothExplicitFormula.cesaroPsi1
  rw [Nat.floor_natCast, Nat.floor_natCast, Finset.sum_Icc_succ_top (by lia : 1 ≤ k + 1)]
  have htop : Λ (k + 1) * (((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) = 0 := by ring
  rw [htop, add_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  push_cast; ring

private lemma R_psi1_second_diff {m : ℕ} (hm : 1 ≤ m) :
    R_psi1 (m + 1) - 2 * R_psi1 m + R_psi1 (m - 1) = Λ m - 1 := by
  have hd1 := cesaroPsi1_nat_succ_sub m
  have hd2 := cesaroPsi1_nat_succ_sub (m - 1)
  rw [show m - 1 + 1 = m by lia] at hd2
  have hpsi : SmoothExplicitFormula.cesaroPsi1 ((m + 1 : ℕ) : ℝ) -
      2 * SmoothExplicitFormula.cesaroPsi1 (m : ℝ) +
      SmoothExplicitFormula.cesaroPsi1 ((m - 1 : ℕ) : ℝ) = Λ m := by
    have hdiff : (∑ n ∈ Finset.Icc 1 m, Λ n) - (∑ n ∈ Finset.Icc 1 (m - 1), Λ n) = Λ m := by
      have hm_eq : m = (m - 1) + 1 := by lia
      conv_lhs => arg 1; rw [hm_eq, Finset.sum_Icc_succ_top (by lia)]
      rw [← hm_eq, add_sub_cancel_left]
    linarith
  dsimp [R_psi1]
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  have hquad : (1 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 - 2 * ((1 / 2 : ℝ) * (m : ℝ) ^ 2) +
      (1 / 2 : ℝ) * ((m - 1 : ℕ) : ℝ) ^ 2 = 1 := by rw [hcast]; push_cast; ring
  linarith

private lemma discrete_wronskian_sum {A₀ B₁ : ℕ} (hA₀ : 1 ≤ A₀) (hAB : A₀ ≤ B₁)
    (ϕ : ℕ → ℝ) (h0_prev : ϕ (A₀ - 1) = 0) (h0_lo : ϕ A₀ = 0)
    (h0_hi : ϕ B₁ = 0) (h0_next : ϕ (B₁ + 1) = 0) :
    ∑ m ∈ Finset.Icc A₀ B₁, ϕ m * Λ m =
      ∑ m ∈ Finset.Icc A₀ B₁, ϕ m +
        ∑ m ∈ Finset.Icc A₀ B₁, R_psi1 m * (ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1)) := by
  let W : ℕ → ℝ := fun k => ϕ k * R_psi1 (k + 1) - ϕ (k + 1) * R_psi1 k
  have hstep : ∀ m ∈ Finset.Icc A₀ B₁,
      W m - W (m - 1) =
        ϕ m * (R_psi1 (m + 1) - 2 * R_psi1 m + R_psi1 (m - 1)) -
          R_psi1 m * (ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1)) := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans hA₀ (Finset.mem_Icc.mp hm).1
    dsimp [W]
    rw [show m - 1 + 1 = m by lia]; ring
  have htel : ∑ m ∈ Finset.Icc A₀ B₁, (W m - W (m - 1)) = W B₁ - W (A₀ - 1) := by
    have hbij : ∑ m ∈ Finset.Icc A₀ B₁, (W m - W (m - 1)) =
        ∑ k ∈ Finset.Ico (A₀ - 1) B₁, (W (k + 1) - W k) := by
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_Ico]; lia
      · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Icc] at hm₁ hm₂; lia
      · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨k + 1, Finset.mem_Icc.mpr (by lia), by lia⟩
      · intro m hm; rw [Finset.mem_Icc] at hm; rw [show m - 1 + 1 = m by lia]
    rw [hbij, Finset.sum_Ico_eq_sub _ (by lia), Finset.sum_range_sub, Finset.sum_range_sub]; ring
  have hWB : W B₁ = 0 := by dsimp [W]; rw [h0_hi, h0_next]; ring
  have hWA : W (A₀ - 1) = 0 := by dsimp [W]; rw [h0_prev, show A₀ - 1 + 1 = A₀ by lia, h0_lo]; ring
  have hzero : ∑ m ∈ Finset.Icc A₀ B₁,
      (ϕ m * (Λ m - 1) - R_psi1 m * (ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1))) = 0 := by
    calc ∑ m ∈ Finset.Icc A₀ B₁, (ϕ m * (Λ m - 1) - R_psi1 m * (ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1)))
        = ∑ m ∈ Finset.Icc A₀ B₁, (W m - W (m - 1)) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [hstep m hm, R_psi1_second_diff (le_trans hA₀ (Finset.mem_Icc.mp hm).1)]
      _ = 0 := by rw [htel, hWB, hWA, sub_zero]
  rw [Finset.sum_sub_distrib] at hzero
  have hsub : ∑ m ∈ Finset.Icc A₀ B₁, ϕ m * (Λ m - 1) =
      (∑ m ∈ Finset.Icc A₀ B₁, ϕ m * Λ m) - ∑ m ∈ Finset.Icc A₀ B₁, ϕ m := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

private def invNLog (t : ℝ) : ℝ := 1 / (t * Real.log t)

private lemma hasDerivAt_invNLog {t : ℝ} (ht : 1 < t) :
    HasDerivAt invNLog (-(Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) t := by
  have ht0 : 0 < t := by linarith
  have hlt : 0 < Real.log t := Real.log_pos ht
  have hd : HasDerivAt (fun u : ℝ => u * Real.log u) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')
  unfold invNLog
  refine (hd.inv (mul_ne_zero ht0.ne' hlt.ne') |>.congr_of_eventuallyEq
    (Eventually.of_forall fun u => one_div _)).congr_deriv ?_
  field_simp [ht0.ne', hlt.ne']

private lemma invNLog_antitoneOn : AntitoneOn invNLog (Set.Ioi 1) := by
  intro x hx y hy hxy
  have hx1 : 1 < x := hx
  have hy1 : 1 < y := hy
  unfold invNLog
  exact one_div_le_one_div_of_le (mul_pos (by linarith) (Real.log_pos hx1))
    (mul_le_mul hxy (Real.log_le_log (by linarith) hxy) (Real.log_pos hx1).le (by linarith))

private lemma invNLog_sub_le {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    invNLog a - invNLog b ≤ (2 * (b - a)) / (a * b * Real.log a) := by
  have ha1 : 1 < a := lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9]) ha
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hb1 : 1 < b := lt_of_lt_of_le ha1 hab
  have hla1 : 1 ≤ Real.log a := by simpa using Real.log_le_log (Real.exp_pos 1) ha
  have hlb1 : 1 ≤ Real.log b := hla1.trans (Real.log_le_log ha0 hab)
  have hl_diff : Real.log b - Real.log a ≤ (b - a) / a := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [Real.log_div hb0.ne' ha0.ne'] at h1
    have h2 : b / a - 1 = (b - a) / a := by field_simp [ha0.ne']
    linarith
  unfold invNLog
  rw [div_sub_div _ _ (mul_ne_zero ha0.ne' (by linarith)) (mul_ne_zero hb0.ne' (by linarith)),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hnum : 1 * (b * Real.log b) - a * Real.log a * 1 =
      (b - a) * Real.log b + a * (Real.log b - Real.log a) := by ring
  have hal : a * (Real.log b - Real.log a) ≤ b - a := by
    have hm := mul_le_mul_of_nonneg_left hl_diff ha0.le
    rwa [mul_div_cancel₀ _ ha0.ne'] at hm
  rw [hnum]
  have hstep : (b - a) * Real.log b + a * (Real.log b - Real.log a) ≤ 2 * (b - a) * Real.log b := by
    nlinarith
  have hpos : 0 < a * b * Real.log a := mul_pos (mul_pos ha0 hb0) (by linarith)
  nlinarith

private lemma invNLog_second_diff_bounds {m : ℕ} (hm : Real.exp 11 ≤ ((m - 1 : ℕ) : ℝ)) :
    0 ≤ invNLog ((m + 1 : ℕ) : ℝ) - 2 * invNLog (m : ℝ) + invNLog ((m - 1 : ℕ) : ℝ) ∧
      invNLog ((m + 1 : ℕ) : ℝ) - 2 * invNLog (m : ℝ) + invNLog ((m - 1 : ℕ) : ℝ) ≤
        (12 / 5 : ℝ) / (((m - 1 : ℕ) : ℝ) ^ 3 * Real.log ((m - 1 : ℕ) : ℝ)) := by
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have h0 : ((m - 1 : ℕ) : ℝ) = 0 := by exact_mod_cast (show m - 1 = 0 by lia)
    rw [h0] at hm; linarith [Real.exp_pos 11]
  set a : ℝ := ((m - 1 : ℕ) : ℝ)
  have ha_eq : a = (m : ℝ) - 1 := by dsimp [a]; rw [Nat.cast_sub (by lia : 1 ≤ m), Nat.cast_one]
  have ha_gt1 : 1 < a := lt_of_lt_of_le (by
    calc (1 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      _ ≤ Real.exp 11 := Real.exp_le_exp.mpr (by norm_num)) hm
  have hla11 : 11 ≤ Real.log a := by simpa using Real.log_le_log (Real.exp_pos 11) hm
  let g1 : ℝ → ℝ := fun t => -(Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)
  let g2 : ℝ → ℝ := fun t => (2 * (Real.log t) ^ 2 + 3 * Real.log t + 2) / (t ^ 3 * (Real.log t) ^ 3)
  have hg1_deriv : ∀ t : ℝ, a ≤ t → HasDerivAt g1 (g2 t) t := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le ha_gt1 ht
    have ht0 : 0 < t := by linarith
    have hlt : 0 < Real.log t := Real.log_pos ht1
    have hnum : HasDerivAt (fun v : ℝ => -(Real.log v + 1)) (-t⁻¹) t :=
      ((Real.hasDerivAt_log ht0.ne').add_const 1).neg
    have hden : HasDerivAt (fun v : ℝ => v ^ 2 * (Real.log v) ^ 2)
        ((2 * t ^ (2 - 1)) * (Real.log t) ^ 2 + t ^ 2 * (2 * (Real.log t) ^ (2 - 1) * t⁻¹)) t :=
      (hasDerivAt_pow 2 t).mul ((hasDerivAt_pow 2 (Real.log t)).comp t (Real.hasDerivAt_log ht0.ne'))
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    dsimp [g2]; field_simp [ht0.ne', hlt.ne']; ring
  set M₂ : ℝ := (12 / 5 : ℝ) / (a ^ 3 * Real.log a)
  have hg2_bounds : ∀ t : ℝ, a ≤ t → 0 ≤ g2 t ∧ g2 t ≤ M₂ := by
    intro t ht
    have hlt11 : 11 ≤ Real.log t := hla11.trans (Real.log_le_log (by linarith) ht)
    have ht0 : 0 < t := by linarith
    refine ⟨by dsimp [g2]; positivity, ?_⟩
    dsimp [g2, M₂]
    have htop : 2 * (Real.log t) ^ 2 + 3 * Real.log t + 2 ≤ (12 / 5 : ℝ) * (Real.log t) ^ 2 := by
      nlinarith
    have hstep1 : (2 * (Real.log t) ^ 2 + 3 * Real.log t + 2) / (t ^ 3 * (Real.log t) ^ 3) ≤
        (12 / 5 : ℝ) / (t ^ 3 * Real.log t) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos : 0 < t ^ 3 * Real.log t := by positivity
      nlinarith
    exact hstep1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul (pow_le_pow_left₀ (by linarith) ht 3)
        (Real.log_le_log (by linarith) ht) (by linarith) (by positivity)))
  have hg2_cont : ContinuousOn g2 (Set.Ici a) := by
    have hlog_c : ContinuousOn Real.log (Set.Ici a) :=
      Real.continuousOn_log.mono fun t ht => (by linarith [Set.mem_Ici.mp ht] : (0 : ℝ) < t).ne'
    refine ContinuousOn.div ?_ ?_ (fun t ht => by
      have ht1 : 1 < t := lt_of_lt_of_le ha_gt1 ht
      have ht0 : 0 < t := by linarith
      have hlt : 0 < Real.log t := Real.log_pos ht1
      exact mul_ne_zero (pow_ne_zero 3 ht0.ne') (pow_ne_zero 3 hlt.ne'))
    · exact (((hlog_c.pow 2).const_mul 2).add (hlog_c.const_mul 3)).add continuousOn_const
    · exact (continuousOn_id.pow 3).mul (hlog_c.pow 3)
  let d1 : ℝ → ℝ := fun u => g1 ((m : ℝ) + u) - g1 ((m : ℝ) - u)
  have hd1_bounds : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ d1 u ∧ d1 u ≤ (2 * u) * M₂ := by
    intro u hu
    have hlo_ge : a ≤ (m : ℝ) - u := by linarith [hu.2, ha_eq]
    have hle_iv : (m : ℝ) - u ≤ (m : ℝ) + u := by linarith [hu.1]
    have hint : IntervalIntegrable g2 volume ((m : ℝ) - u) ((m : ℝ) + u) :=
      (hg2_cont.mono fun v hv => by
        rw [Set.uIcc_of_le hle_iv] at hv; exact hlo_ge.trans hv.1).intervalIntegrable
    have hftc : ∫ v : ℝ in ((m : ℝ) - u)..((m : ℝ) + u), g2 v = d1 u :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun v hv => by
          rw [Set.uIcc_of_le hle_iv] at hv; exact hg1_deriv v (hlo_ge.trans hv.1)) hint
    rw [← hftc]
    refine ⟨intervalIntegral.integral_nonneg hle_iv fun v hv => (hg2_bounds v (hlo_ge.trans hv.1)).1, ?_⟩
    have hm := intervalIntegral.integral_mono_on hle_iv hint intervalIntegrable_const
      fun v hv => (hg2_bounds v (hlo_ge.trans hv.1)).2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  let h : ℝ → ℝ := fun u => invNLog ((m : ℝ) + u) + invNLog ((m : ℝ) - u)
  have hh_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt h (d1 u) u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hd_p : HasDerivAt (fun v : ℝ => invNLog ((m : ℝ) + v)) (g1 ((m : ℝ) + u)) u := by
      have hc := (hasDerivAt_invNLog (t := (m : ℝ) + u) (by linarith [ha_gt1, ha_eq, hu.1])).comp u
        ((hasDerivAt_const u (m : ℝ)).fun_add (hasDerivAt_id u))
      refine hc.congr_deriv ?_
      dsimp [g1]; ring
    have hd_m : HasDerivAt (fun v : ℝ => invNLog ((m : ℝ) - v)) (-g1 ((m : ℝ) - u)) u := by
      have hc := (hasDerivAt_invNLog (t := (m : ℝ) - u) (by linarith [ha_gt1, ha_eq, hu.2])).comp u
        ((hasDerivAt_const u (m : ℝ)).fun_sub (hasDerivAt_id u))
      refine hc.congr_deriv ?_
      dsimp [g1]; ring
    simpa [h, d1, sub_eq_add_neg] using hd_p.fun_add hd_m
  have hd1_int : IntervalIntegrable d1 volume 0 1 := by
    have hlog_p : ContinuousOn (fun u : ℝ => Real.log ((m : ℝ) + u)) (Set.uIcc 0 1) :=
      Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
        fun u hu => by
          rw [Set.uIcc_of_le zero_le_one] at hu
          exact (by linarith [ha_gt1, ha_eq, hu.1] : (0 : ℝ) < (m : ℝ) + u).ne'
    have hlog_m : ContinuousOn (fun u : ℝ => Real.log ((m : ℝ) - u)) (Set.uIcc 0 1) :=
      Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
        fun u hu => by
          rw [Set.uIcc_of_le zero_le_one] at hu
          exact (by linarith [ha_gt1, ha_eq, hu.2] : (0 : ℝ) < (m : ℝ) - u).ne'
    refine (ContinuousOn.sub ?_ ?_).intervalIntegrable
    · refine ContinuousOn.div ((hlog_p.add continuousOn_const).neg)
        (((continuousOn_const.add continuousOn_id).pow 2).mul (hlog_p.pow 2)) (fun u hu => ?_)
      rw [Set.uIcc_of_le zero_le_one] at hu
      have h1 : 1 < (m : ℝ) + u := by linarith [ha_gt1, ha_eq, hu.1]
      exact mul_ne_zero (pow_ne_zero 2 (by linarith : (0 : ℝ) < (m : ℝ) + u).ne')
        (pow_ne_zero 2 (Real.log_pos h1).ne')
    · refine ContinuousOn.div ((hlog_m.add continuousOn_const).neg)
        (((continuousOn_const.sub continuousOn_id).pow 2).mul (hlog_m.pow 2)) (fun u hu => ?_)
      rw [Set.uIcc_of_le zero_le_one] at hu
      have h1 : 1 < (m : ℝ) - u := by linarith [ha_gt1, ha_eq, hu.2]
      exact mul_ne_zero (pow_ne_zero 2 (by linarith : (0 : ℝ) < (m : ℝ) - u).ne')
        (pow_ne_zero 2 (Real.log_pos h1).ne')
  have hftc2 : ∫ u : ℝ in (0 : ℝ)..1, d1 u = h 1 - h 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hh_deriv hd1_int
  have hh_eq : h 1 - h 0 =
      invNLog ((m + 1 : ℕ) : ℝ) - 2 * invNLog (m : ℝ) + invNLog ((m - 1 : ℕ) : ℝ) := by
    dsimp [h]; rw [Nat.cast_sub (by lia : 1 ≤ m), Nat.cast_one]; push_cast
    simp only [add_zero, sub_zero]; ring
  rw [← hh_eq, ← hftc2]
  refine ⟨intervalIntegral.integral_nonneg zero_le_one fun u hu => (hd1_bounds u hu).1, ?_⟩
  have hlin_int : IntervalIntegrable (fun u : ℝ => (2 * u) * M₂) volume 0 1 :=
    ((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable 0 1
  have hm_int := intervalIntegral.integral_mono_on zero_le_one hd1_int hlin_int
    fun u hu => (hd1_bounds u hu).2
  have hlin_val : ∫ u : ℝ in (0 : ℝ)..1, (2 * u) * M₂ = M₂ := by
    have hd_u : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun v : ℝ => v ^ 2 * M₂) ((2 * u) * M₂) u :=
      fun u _ => by simpa using (hasDerivAt_pow 2 u).mul_const M₂
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_u hlin_int]; ring
  rwa [hlin_val] at hm_int

private def tentWeight (A₀ A B B₁ m : ℕ) : ℝ :=
  if m ≤ A₀ then 0
  else if m < A then ((m - A₀ : ℕ) : ℝ) / ((A - A₀ : ℕ) : ℝ)
  else if m ≤ B then 1
  else if m < B₁ then ((B₁ - m : ℕ) : ℝ) / ((B₁ - B : ℕ) : ℝ)
  else 0

private lemma tentWeight_bounds {A₀ A B B₁ : ℕ} (h1 : A₀ < A) (_h2 : A ≤ B) (h3 : B < B₁) (m : ℕ) :
    0 ≤ tentWeight A₀ A B B₁ m ∧ tentWeight A₀ A B B₁ m ≤ 1 := by
  unfold tentWeight
  split_ifs with c1 c2 c3 c4
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨by positivity, (div_le_one (by exact_mod_cast (show 0 < A - A₀ by lia))).mpr ?_⟩
    exact_mod_cast (show m - A₀ ≤ A - A₀ by lia)
  · exact ⟨zero_le_one, le_rfl⟩
  · refine ⟨by positivity, (div_le_one (by exact_mod_cast (show 0 < B₁ - B by lia))).mpr ?_⟩
    exact_mod_cast (show B₁ - m ≤ B₁ - B by lia)
  · exact ⟨le_rfl, zero_le_one⟩

private lemma tentWeight_succ_sub {A₀ A B B₁ : ℕ} (h1 : A₀ < A) (h2 : A ≤ B) (h3 : B < B₁) (m : ℕ) :
    tentWeight A₀ A B B₁ (m + 1) - tentWeight A₀ A B B₁ m =
      (if A₀ ≤ m ∧ m < A then 1 / ((A - A₀ : ℕ) : ℝ) else 0) -
        (if B ≤ m ∧ m < B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0) := by
  have hH1 : ((A - A₀ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  have hH2 : ((B₁ - B : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  unfold tentWeight
  by_cases hmA0 : m < A₀
  · have c1 : m + 1 ≤ A₀ := by lia
    have c2 : m ≤ A₀ := by lia
    have c3 : ¬(A₀ ≤ m ∧ m < A) := by lia
    have c4 : ¬(B ≤ m ∧ m < B₁) := by lia
    simp [c1, c2, c3, c4]
  · by_cases hmA : m < A
    · have c_lo : A₀ ≤ m ∧ m < A := by lia
      have c_hi : ¬(B ≤ m ∧ m < B₁) := by lia
      simp only [c_lo, c_hi, ↓reduceIte, sub_zero, show ¬(m + 1 ≤ A₀) by lia]
      by_cases hm0 : m = A₀
      · subst hm0; simp only [le_rfl, ↓reduceIte, sub_zero]
        by_cases hA1 : m + 1 < A
        · simp [hA1]
        · have heq : A - m = 1 := by lia
          simp [hA1, show m + 1 ≤ B by lia, heq]
      · have hnot0 : ¬(m ≤ A₀) := by lia
        simp only [hnot0, and_self, ↓reduceIte]
        by_cases hA1 : m + 1 < A
        · simp only [hA1, ↓reduceIte]
          have hsub : ((m + 1 - A₀ : ℕ) : ℝ) = ((m - A₀ : ℕ) : ℝ) + 1 := by exact_mod_cast (by lia)
          rw [hsub]; field_simp [hH1]; ring
        · simp only [hA1, show m + 1 ≤ B by lia, ↓reduceIte]
          have hsub : ((A - A₀ : ℕ) : ℝ) = ((m - A₀ : ℕ) : ℝ) + 1 := by exact_mod_cast (by lia)
          field_simp [hH1]; linarith
    · by_cases hmB : m < B
      · have c1 : ¬(m + 1 ≤ A₀) := by lia
        have c2 : ¬(m + 1 < A) := by lia
        have c3 : m + 1 ≤ B := by lia
        have c4 : ¬(m ≤ A₀) := by lia
        have c5 : m ≤ B := by lia
        have c7 : ¬(B ≤ m ∧ m < B₁) := by lia
        simp [c1, c2, c3, c4, hmA, c5, c7]
      · by_cases hmB1 : m < B₁
        · have c_hi : B ≤ m ∧ m < B₁ := by lia
          simp only [c_hi, ↓reduceIte, show ¬(m + 1 ≤ A₀) by lia,
            show ¬(m + 1 < A) by lia, show ¬(m + 1 ≤ B) by lia, show ¬(m ≤ A₀) by lia, hmA,
            and_false, zero_sub]
          by_cases hmBeq : m = B
          · subst hmBeq; simp only [le_rfl, and_self, ↓reduceIte]
            by_cases hB1 : m + 1 < B₁
            · simp only [hB1, ↓reduceIte]
              have hsub : ((B₁ - m : ℕ) : ℝ) = ((B₁ - (m + 1) : ℕ) : ℝ) + 1 := by exact_mod_cast (by lia)
              field_simp [hH2]; linarith
            · have heq : B₁ - m = 1 := by lia
              simp [hB1, heq]
          · have hnotB : ¬(m ≤ B) := by lia
            simp only [hnotB, and_self, ↓reduceIte]
            by_cases hB1 : m + 1 < B₁
            · simp only [hB1, ↓reduceIte]
              have hsub : ((B₁ - m : ℕ) : ℝ) = ((B₁ - (m + 1) : ℕ) : ℝ) + 1 := by exact_mod_cast (by lia)
              field_simp [hH2]; linarith
            · have heq : B₁ - m = 1 := by lia
              simp [hB1, heq]
        · have c1 : ¬(m + 1 ≤ A₀) := by lia
          have c2 : ¬(m + 1 < A) := by lia
          have c3 : ¬(m + 1 ≤ B) := by lia
          have c4 : ¬(m + 1 < B₁) := by lia
          have c5 : ¬(m ≤ A₀) := by lia
          have c6 : ¬(m ≤ B) := by lia
          simp [c1, c2, c3, c4, c5, hmA, c6, hmB1]

private lemma step_indicator_diff {L U m : ℕ} (hL : 1 ≤ L) (hLU : L < U) (hm : 1 ≤ m) :
    (if L ≤ m ∧ m < U then (1 : ℝ) else 0) - (if L ≤ m - 1 ∧ m - 1 < U then (1 : ℝ) else 0) =
      (if m = L then 1 else 0) - (if m = U then 1 else 0) := by
  by_cases h1 : m < L
  · simp [show ¬(L ≤ m) by lia, show ¬(L ≤ m - 1) by lia, show m ≠ L by lia, show m ≠ U by lia]
  · by_cases h2 : m = L
    · subst h2; simp [show m < U by lia, show ¬(m ≤ m - 1) by lia, show m ≠ U by lia]
    · by_cases h3 : m < U
      · simp [show L ≤ m by lia, h3, show L ≤ m - 1 by lia, show m - 1 < U by lia,
          show m ≠ L by lia, show m ≠ U by lia]
      · by_cases h4 : m = U
        · subst h4; simp [show L ≤ m - 1 by lia, show m - 1 < m by lia,
            show m ≠ L by lia]
        · simp [show ¬(m < U) by lia, show ¬(m - 1 < U) by lia, show m ≠ L by lia, show m ≠ U by lia]

private lemma sum_range_cast_le_half_sq (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]; push_cast; nlinarith

private def E_rel_psi1 (t : ℝ) : ℝ :=
  (3 / 10 : ℝ) * t ^ (-(1 / 2 : ℝ)) + 25 * t ^ (-1 : ℝ) + 24 * t ^ (-(3 / 2 : ℝ))

private lemma abs_R_psi1_le_E_rel (hRH : CitedPremises.RiemannZetaZerosOnLine) {m : ℕ} (hm : 1 ≤ m) :
    |R_psi1 m| ≤ E_rel_psi1 (m : ℝ) * (m : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hb := abs_cesaroPsi1_sub_half_sq_sharp hRH hm_pos
  dsimp [R_psi1, E_rel_psi1]
  have r1 : (m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ 2 = (m : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_add hm_pos]; congr 1; norm_num
  have r2 : (m : ℝ) ^ (-1 : ℝ) * (m : ℝ) ^ 2 = (m : ℝ) := by
    rw [Real.rpow_neg_one]; field_simp [hm_pos.ne']
  have r3 : (m : ℝ) ^ (-(3 / 2 : ℝ)) * (m : ℝ) ^ 2 = Real.sqrt (m : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_add hm_pos]; congr 1; norm_num
  linarith

private lemma E_rel_psi1_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    E_rel_psi1 y ≤ E_rel_psi1 x := by
  unfold E_rel_psi1
  have h1 : y ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hx.le, Real.rpow_neg (lt_of_lt_of_le hx hxy).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_le_rpow hx.le hxy (by norm_num))
  have h2 : y ^ (-1 : ℝ) ≤ x ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, Real.rpow_neg_one]; exact inv_anti₀ hx hxy
  have h3 : y ^ (-(3 / 2 : ℝ)) ≤ x ^ (-(3 / 2 : ℝ)) := by
    rw [Real.rpow_neg hx.le, Real.rpow_neg (lt_of_lt_of_le hx hxy).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_le_rpow hx.le hxy (by norm_num))
  linarith

private lemma sum_prime_inv_Icc_tent_curv_le (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {A B H₁ H₂ : ℕ} (hH1 : 1 ≤ H₁) (hH1A : H₁ < A) (hAB : A ≤ B) (hH2 : 1 ≤ H₂)
    (hexp11 : Real.exp 11 ≤ ((A - H₁ - 1 : ℕ) : ℝ)) :
    ∑ m ∈ Finset.Icc (A - H₁) (B + H₂), R_psi1 m *
      (tentWeight (A - H₁) A B (B + H₂) m *
        (invNLog ((m + 1 : ℕ) : ℝ) - 2 * invNLog (m : ℝ) + invNLog ((m - 1 : ℕ) : ℝ))) ≤
      (6 * ((3 / 10 : ℝ) + 25 / Real.sqrt ((A - H₁ : ℕ) : ℝ) + 24 / ((A - H₁ : ℕ) : ℝ))) /
        (Real.sqrt ((A - H₁ - 2 : ℕ) : ℝ) * Real.log ((A - H₁ - 1 : ℕ) : ℝ)) := by
  set A₀ : ℕ := A - H₁
  set B₁ : ℕ := B + H₂
  have hA0_ge10 : 10 ≤ A₀ := by
    have he11 : (10 : ℝ) ≤ Real.exp 11 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) (le_of_lt Real.exp_one_gt_d9)
      calc (10 : ℝ) ≤ (2 : ℝ) ^ 11 := by norm_num
        _ ≤ (Real.exp 1) ^ 11 := pow_le_pow_left₀ zero_le_two h1 11
        _ = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
    have h9 : (10 : ℝ) ≤ ((A₀ - 1 : ℕ) : ℝ) := he11.trans hexp11
    have h9n : 10 ≤ A₀ - 1 := by exact_mod_cast h9
    lia
  have hA0_lt_A : A₀ < A := by dsimp [A₀]; lia
  have hB_lt_B1 : B < B₁ := by dsimp [B₁]; lia
  set L₀ : ℝ := Real.log ((A₀ - 1 : ℕ) : ℝ)
  have hL0_ge11 : 11 ≤ L₀ := by
    have h := Real.log_le_log (Real.exp_pos 11) hexp11
    rwa [Real.log_exp] at h
  have hL0_pos : 0 < L₀ := by linarith
  have hA0_pos : (0 : ℝ) < (A₀ : ℝ) := Nat.cast_pos.mpr (by lia)
  set τ : ℕ → ℝ := tentWeight A₀ A B B₁
  set C_coef : ℝ := (3 / 10 : ℝ) + 25 / Real.sqrt (A₀ : ℝ) + 24 / (A₀ : ℝ)
  have hC_nn : 0 ≤ C_coef := by dsimp [C_coef]; positivity
  have hratio_32 : (10 / 9 : ℝ) ^ (3 / 2 : ℝ) ≤ 6 / 5 := by
    have hsq : ((10 / 9 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) ≤ (6 / 5 : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 10 / 9) (3 / 2 : ℝ)]
  have hpt_c : ∀ m ∈ Finset.Icc A₀ B₁,
      R_psi1 m * (τ m * (invNLog ((m + 1 : ℕ) : ℝ) - 2 * invNLog (m : ℝ) + invNLog ((m - 1 : ℕ) : ℝ))) ≤
        ((3 * C_coef) / L₀) * ((m - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro m hm; rw [Finset.mem_Icc] at hm
    have hm_ge : Real.exp 11 ≤ ((m - 1 : ℕ) : ℝ) :=
      hexp11.trans (by exact_mod_cast (show A₀ - 1 ≤ m - 1 by lia))
    rcases invNLog_second_diff_bounds hm_ge with ⟨hd2_nn, hd2_ub⟩
    rcases tentWeight_bounds hA0_lt_A hAB hB_lt_B1 m with ⟨hτ0, hτ1⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by lia)
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
    have hR_m : |R_psi1 m| ≤ C_coef * (m : ℝ) ^ (3 / 2 : ℝ) := by
      have hb := abs_cesaroPsi1_sub_half_sq_sharp hRH hm_pos
      have hr_m : (m : ℝ) = ((m : ℝ) ^ (-(1 / 2 : ℝ))) * (m : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add hm_pos]; norm_num
      have hr_s : Real.sqrt (m : ℝ) = ((m : ℝ) ^ (-1 : ℝ)) * (m : ℝ) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm_pos]; congr 1; norm_num
      have hd_sqrt : (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / Real.sqrt (A₀ : ℝ) := by
        rw [Real.rpow_neg hm_pos.le, ← Real.sqrt_eq_rpow, one_div]
        exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (by exact_mod_cast hm.1))
      have hd_inv : (m : ℝ) ^ (-1 : ℝ) ≤ 1 / (A₀ : ℝ) := by
        rw [Real.rpow_neg_one, one_div]
        exact inv_anti₀ (by positivity) (by exact_mod_cast hm.1)
      dsimp [R_psi1, C_coef]
      have h1 := mul_le_mul_of_nonneg_right hd_sqrt (Real.rpow_nonneg hm_pos.le (3 / 2 : ℝ))
      have h2 := mul_le_mul_of_nonneg_right hd_inv (Real.rpow_nonneg hm_pos.le (3 / 2 : ℝ))
      rw [← hr_m] at h1; rw [← hr_s] at h2
      have hdist : ((3 / 10 : ℝ) + 25 / Real.sqrt (A₀ : ℝ) + 24 / (A₀ : ℝ)) * (m : ℝ) ^ (3 / 2 : ℝ) =
          (3 / 10 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) +
          25 * ((1 / Real.sqrt (A₀ : ℝ)) * (m : ℝ) ^ (3 / 2 : ℝ)) +
          24 * ((1 / (A₀ : ℝ)) * (m : ℝ) ^ (3 / 2 : ℝ)) := by ring
      rw [hdist]
      linarith only [hb, h1, h2, hm_pos, Real.sqrt_nonneg (m : ℝ)]
    have hm_div : (m : ℝ) ≤ (10 / 9 : ℝ) * ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by lia : 1 ≤ m), Nat.cast_one]
      have : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans hA0_ge10 hm.1)
      linarith
    have hm_32 : (m : ℝ) ^ (3 / 2 : ℝ) ≤ (6 / 5 : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
      calc (m : ℝ) ^ (3 / 2 : ℝ)
          ≤ ((10 / 9 : ℝ) * ((m - 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow hm_pos.le hm_div (by norm_num)
        _ = (10 / 9 : ℝ) ^ (3 / 2 : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
            Real.mul_rpow (by norm_num) hm1_pos.le
        _ ≤ (6 / 5 : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hratio_32 (by positivity)
    have hd2_L0 : invNLog ((m + 1 : ℕ) : ℝ) - 2 * invNLog (m : ℝ) + invNLog ((m - 1 : ℕ) : ℝ) ≤
        (12 / 5 : ℝ) / (((m - 1 : ℕ) : ℝ) ^ 3 * L₀) :=
      hd2_ub.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left
          (Real.log_le_log (by exact_mod_cast (show 0 < A₀ - 1 by lia))
            (by exact_mod_cast (show A₀ - 1 ≤ m - 1 by lia))) (by positivity)))
    have hprod_le : |R_psi1 m| * (τ m *
        (invNLog ((m + 1 : ℕ) : ℝ) - 2 * invNLog (m : ℝ) + invNLog ((m - 1 : ℕ) : ℝ))) ≤
        (C_coef * ((6 / 5 : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) *
          ((12 / 5 : ℝ) / (((m - 1 : ℕ) : ℝ) ^ 3 * L₀)) :=
      mul_le_mul (hR_m.trans (mul_le_mul_of_nonneg_left hm_32 hC_nn))
        ((mul_le_of_le_one_left hd2_nn hτ1).trans hd2_L0)
        (mul_nonneg hτ0 hd2_nn) (by positivity)
    have hrp_simp : ((m - 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) / ((m - 1 : ℕ) : ℝ) ^ 3 =
        ((m - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast ((m - 1 : ℕ) : ℝ) 3, ← Real.rpow_neg hm1_pos.le,
        ← Real.rpow_add hm1_pos]; congr 1; norm_num
    have h72 : (6 / 5 : ℝ) * (12 / 5 : ℝ) ≤ 3 := by norm_num
    calc R_psi1 m * (τ m * (invNLog ((m + 1 : ℕ) : ℝ) - 2 * invNLog (m : ℝ) + invNLog ((m - 1 : ℕ) : ℝ)))
        ≤ |R_psi1 m| * (τ m * (invNLog ((m + 1 : ℕ) : ℝ) - 2 * invNLog (m : ℝ) + invNLog ((m - 1 : ℕ) : ℝ))) := by
          conv_rhs => rw [← abs_of_nonneg (mul_nonneg hτ0 hd2_nn), ← abs_mul]
          exact le_abs_self _
      _ ≤ (C_coef * ((6 / 5 : ℝ) * (12 / 5 : ℝ)) / L₀) *
            (((m - 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) / ((m - 1 : ℕ) : ℝ) ^ 3) := by
          refine hprod_le.trans_eq ?_; ring
      _ = (C_coef * ((6 / 5 : ℝ) * (12 / 5 : ℝ)) / L₀) * ((m - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [hrp_simp]
      _ ≤ ((3 * C_coef) / L₀) * ((m - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact div_le_div_of_nonneg_right (by nlinarith) hL0_pos.le
  have hsum_32 : ∑ m ∈ Finset.Icc A₀ B₁, ((m - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      2 / Real.sqrt ((A₀ - 2 : ℕ) : ℝ) := by
    have hc_rpow : ∀ u v : ℝ, 0 < u → u ≤ v →
        IntervalIntegrable (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) volume u v := fun u v hu huv =>
      (continuousOn_id.rpow_const fun x hx => Or.inl (by
        rw [Set.uIcc_of_le huv] at hx; exact (by linarith [hx.1] : (0 : ℝ) < x).ne')).intervalIntegrable
    have hstep32 : ∀ m ∈ Finset.Icc A₀ B₁,
        ((m - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
          ∫ t : ℝ in ((m - 2 : ℕ) : ℝ)..((m - 1 : ℕ) : ℝ), t ^ (-(3 / 2 : ℝ)) := by
      intro m hm; rw [Finset.mem_Icc] at hm
      have hu_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
      have hv_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
      have huv : ((m - 2 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show m - 2 ≤ m - 1 by lia)
      have hm_int := intervalIntegral.integral_mono_on (f := fun _ : ℝ => ((m - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))
        huv intervalIntegrable_const (hc_rpow _ _ hu_pos huv) fun t ht => by
        rw [Real.rpow_neg hv_pos.le, Real.rpow_neg (lt_of_lt_of_le hu_pos ht.1).le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (lt_of_lt_of_le hu_pos ht.1) _)
          (Real.rpow_le_rpow (lt_of_lt_of_le hu_pos ht.1).le ht.2 (by norm_num))
      have hlen1 : ((m - 1 : ℕ) : ℝ) - ((m - 2 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by lia), Nat.cast_sub (by lia)]; push_cast; ring
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen1, one_mul] at hm_int
      exact hm_int
    have htel_int : ∑ m ∈ Finset.Icc A₀ B₁,
        (∫ t : ℝ in ((m - 2 : ℕ) : ℝ)..((m - 1 : ℕ) : ℝ), t ^ (-(3 / 2 : ℝ))) =
        ∫ t : ℝ in ((A₀ - 2 : ℕ) : ℝ)..((B₁ - 1 : ℕ) : ℝ), t ^ (-(3 / 2 : ℝ)) := by
      clear hpt_c hstep32
      obtain ⟨K, hB1K⟩ : ∃ K, B₁ = A₀ + K := ⟨B₁ - A₀, by lia⟩
      rw [hB1K]; clear hB1K
      induction K with
      | zero => simp
      | succ k ih =>
        have hs : Finset.Icc A₀ (A₀ + (k + 1)) = insert (A₀ + (k + 1)) (Finset.Icc A₀ (A₀ + k)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
        rw [hs, Finset.sum_insert (by simp), ih]
        have hi1 := hc_rpow ((A₀ - 2 : ℕ) : ℝ) ((A₀ + k - 1 : ℕ) : ℝ)
          (Nat.cast_pos.mpr (by lia)) (by exact_mod_cast (show A₀ - 2 ≤ A₀ + k - 1 by lia))
        have hi2 := hc_rpow ((A₀ + k - 1 : ℕ) : ℝ) ((A₀ + (k + 1) - 1 : ℕ) : ℝ)
          (Nat.cast_pos.mpr (by lia)) (by exact_mod_cast (show A₀ + k - 1 ≤ A₀ + (k + 1) - 1 by lia))
        rw [show A₀ + (k + 1) - 2 = A₀ + k - 1 by lia, add_comm,
          intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hint_val : ∫ t : ℝ in ((A₀ - 2 : ℕ) : ℝ)..((B₁ - 1 : ℕ) : ℝ), t ^ (-(3 / 2 : ℝ)) ≤
        2 / Real.sqrt ((A₀ - 2 : ℕ) : ℝ) := by
      have hu_pos : (0 : ℝ) < ((A₀ - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
      have huv : ((A₀ - 2 : ℕ) : ℝ) < ((B₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (by lia)
      rw [integral_rpow (Or.inr ⟨by norm_num, Set.notMem_uIcc_of_lt hu_pos (lt_trans hu_pos huv)⟩)]
      have htop_nn : 0 ≤ ((B₁ - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hbot_eq : ((A₀ - 2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ) + 1) = 1 / Real.sqrt ((A₀ - 2 : ℕ) : ℝ) := by
        rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hu_pos.le,
          ← Real.sqrt_eq_rpow, one_div]
      rw [hbot_eq, show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num]
      have hdiv : (((B₁ - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - 1 / Real.sqrt ((A₀ - 2 : ℕ) : ℝ)) / -(1 / 2 : ℝ) =
          2 / Real.sqrt ((A₀ - 2 : ℕ) : ℝ) - 2 * ((B₁ - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
      rw [hdiv]; linarith only [htop_nn]
    exact (Finset.sum_le_sum hstep32).trans ((htel_int).le.trans hint_val)
  calc ∑ m ∈ Finset.Icc A₀ B₁, R_psi1 m *
          (τ m * (invNLog ((m + 1 : ℕ) : ℝ) - 2 * invNLog (m : ℝ) + invNLog ((m - 1 : ℕ) : ℝ)))
      ≤ ∑ m ∈ Finset.Icc A₀ B₁, ((3 * C_coef) / L₀) * ((m - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Finset.sum_le_sum hpt_c
    _ = ((3 * C_coef) / L₀) * ∑ m ∈ Finset.Icc A₀ B₁, ((m - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((3 * C_coef) / L₀) * (2 / Real.sqrt ((A₀ - 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_32 (by positivity)
    _ = (6 * C_coef) / (Real.sqrt ((A₀ - 2 : ℕ) : ℝ) * L₀) := by ring

private lemma sum_prime_inv_Icc_tent_slope_le (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {A B H₁ H₂ : ℕ} (hH1 : 1 ≤ H₁) (hH1A : H₁ < A) (hAB : A ≤ B) (hH2 : 1 ≤ H₂)
    (hexp11 : Real.exp 11 ≤ ((A - H₁ - 1 : ℕ) : ℝ)) (sh : ℕ) (hsh : sh ≤ 1) :
    ∑ m ∈ Finset.Icc (A - H₁) (B + H₂), R_psi1 m *
      ((tentWeight (A - H₁) A B (B + H₂) (m - sh + 1) - tentWeight (A - H₁) A B (B + H₂) (m - sh)) *
        (invNLog ((m - sh + 1 : ℕ) : ℝ) - invNLog ((m - sh : ℕ) : ℝ))) ≤
      (2 * ((A : ℝ) / ((A - H₁ : ℕ) : ℝ)) * E_rel_psi1 ((A - H₁ : ℕ) : ℝ)) / Real.log ((A - H₁ - 1 : ℕ) : ℝ) +
        (2 * (((B + H₂ : ℕ) : ℝ) / (B : ℝ)) * E_rel_psi1 (B : ℝ)) / Real.log (B : ℝ) := by
  set A₀ : ℕ := A - H₁
  set B₁ : ℕ := B + H₂
  have hA0_ge10 : 10 ≤ A₀ := by
    have he11 : (10 : ℝ) ≤ Real.exp 11 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) (le_of_lt Real.exp_one_gt_d9)
      calc (10 : ℝ) ≤ (2 : ℝ) ^ 11 := by norm_num
        _ ≤ (Real.exp 1) ^ 11 := pow_le_pow_left₀ zero_le_two h1 11
        _ = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
    have h9 : (10 : ℝ) ≤ ((A₀ - 1 : ℕ) : ℝ) := he11.trans hexp11
    have h9n : 10 ≤ A₀ - 1 := by exact_mod_cast h9
    lia
  have hA0_lt_A : A₀ < A := by dsimp [A₀]; lia
  have hB_lt_B1 : B < B₁ := by dsimp [B₁]; lia
  have hA0_sub : A - A₀ = H₁ := by dsimp [A₀]; lia
  have hB1_sub : B₁ - B = H₂ := by dsimp [B₁]; lia
  set L₀ : ℝ := Real.log ((A₀ - 1 : ℕ) : ℝ)
  have hL0_ge11 : 11 ≤ L₀ := by
    have h := Real.log_le_log (Real.exp_pos 11) hexp11
    rwa [Real.log_exp] at h
  have hL0_pos : 0 < L₀ := by linarith
  have hA0_pos : (0 : ℝ) < (A₀ : ℝ) := Nat.cast_pos.mpr (by lia)
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by lia)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by lia)
  have hH1_pos : (0 : ℝ) < (H₁ : ℝ) := Nat.cast_pos.mpr (by lia)
  have hH2_pos : (0 : ℝ) < (H₂ : ℝ) := Nat.cast_pos.mpr (by lia)
  let τ : ℕ → ℝ := tentWeight A₀ A B B₁
  let Δτ : ℕ → ℝ := fun k => τ (k + 1) - τ k
  let Δg : ℕ → ℝ := fun k => invNLog ((k + 1 : ℕ) : ℝ) - invNLog (k : ℝ)
  change ∑ m ∈ Finset.Icc A₀ B₁, R_psi1 m * (Δτ (m - sh) * Δg (m - sh)) ≤ _
  have hterm_le : ∀ m ∈ Finset.Icc A₀ B₁,
      R_psi1 m * (Δτ (m - sh) * Δg (m - sh)) ≤
        (if A₀ ≤ m - sh ∧ m - sh < A then
          (E_rel_psi1 (A₀ : ℝ) * (A : ℝ) ^ 2 / (H₁ : ℝ)) *
            (invNLog ((m - sh : ℕ) : ℝ) - invNLog ((m - sh + 1 : ℕ) : ℝ)) else 0) +
        (if B ≤ m - sh ∧ m - sh < B₁ then
          (E_rel_psi1 (B : ℝ) * (B₁ : ℝ) ^ 2 / (H₂ : ℝ)) *
            (invNLog ((m - sh : ℕ) : ℝ) - invNLog ((m - sh + 1 : ℕ) : ℝ)) else 0) := by
    intro m hm; rw [Finset.mem_Icc] at hm
    set k : ℕ := m - sh
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by dsimp [k]; lia)
    have hdg_nn : 0 ≤ invNLog (k : ℝ) - invNLog ((k + 1 : ℕ) : ℝ) :=
      sub_nonneg.mpr (invNLog_antitoneOn (Set.mem_Ioi.mpr hk1)
        (Set.mem_Ioi.mpr (lt_trans hk1 (by exact_mod_cast Nat.lt_succ_self k)))
        (by exact_mod_cast Nat.le_succ k))
    have hdτ : Δτ k = (if A₀ ≤ k ∧ k < A then 1 / (H₁ : ℝ) else 0) -
        (if B ≤ k ∧ k < B₁ then 1 / (H₂ : ℝ) else 0) := by
      dsimp [Δτ, τ]; rw [tentWeight_succ_sub hA0_lt_A hAB hB_lt_B1 k, hA0_sub, hB1_sub]
    by_cases hkL : A₀ ≤ k ∧ k < A
    · have hkR : ¬(B ≤ k ∧ k < B₁) := by lia
      simp only [hkL, hkR, and_self, ↓reduceIte, add_zero]
      have hm_le_A : m ≤ A := by dsimp [k] at hkL; lia
      have hR_bd : |R_psi1 m| ≤ E_rel_psi1 (A₀ : ℝ) * (A : ℝ) ^ 2 :=
        (abs_R_psi1_le_E_rel hRH (by lia)).trans
          (mul_le_mul (E_rel_psi1_anti hA0_pos (by exact_mod_cast hm.1))
            (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm_le_A) 2)
            (by positivity) (by unfold E_rel_psi1; positivity))
      calc R_psi1 m * (Δτ k * Δg k)
          ≤ |R_psi1 m * (Δτ k * Δg k)| := le_abs_self _
        _ = |R_psi1 m| * ((1 / (H₁ : ℝ)) * (invNLog (k : ℝ) - invNLog ((k + 1 : ℕ) : ℝ))) := by
            rw [hdτ]; simp only [hkL, hkR, and_self, ↓reduceIte, sub_zero]
            dsimp [Δg]; rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (H₁ : ℝ)),
              abs_sub_comm, abs_of_nonneg hdg_nn]
        _ ≤ (E_rel_psi1 (A₀ : ℝ) * (A : ℝ) ^ 2) *
              ((1 / (H₁ : ℝ)) * (invNLog (k : ℝ) - invNLog ((k + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hR_bd (by positivity)
        _ = _ := by ring
    · by_cases hkR : B ≤ k ∧ k < B₁
      · simp only [hkL, hkR, and_self, ↓reduceIte, zero_add]
        have hm_ge_B : B ≤ m := by dsimp [k] at hkR; lia
        have hR_bd : |R_psi1 m| ≤ E_rel_psi1 (B : ℝ) * (B₁ : ℝ) ^ 2 :=
          (abs_R_psi1_le_E_rel hRH (by lia)).trans
            (mul_le_mul (E_rel_psi1_anti hB_pos (by exact_mod_cast hm_ge_B))
              (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm.2) 2)
              (by positivity) (by unfold E_rel_psi1; positivity))
        calc R_psi1 m * (Δτ k * Δg k)
            ≤ |R_psi1 m * (Δτ k * Δg k)| := le_abs_self _
          _ = |R_psi1 m| * ((1 / (H₂ : ℝ)) * (invNLog (k : ℝ) - invNLog ((k + 1 : ℕ) : ℝ))) := by
              rw [hdτ]; simp only [hkL, hkR, and_self, ↓reduceIte, zero_sub]
              rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / (H₂ : ℝ))]
              dsimp [Δg]; rw [abs_sub_comm, abs_of_nonneg hdg_nn]
          _ ≤ (E_rel_psi1 (B : ℝ) * (B₁ : ℝ) ^ 2) *
                ((1 / (H₂ : ℝ)) * (invNLog (k : ℝ) - invNLog ((k + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hR_bd (by positivity)
          _ = _ := by ring
      · simp only [hkL, hkR, ↓reduceIte, add_zero]
        rw [hdτ]; simp [hkL, hkR]
  have htel_sub : ∀ (L U : ℕ), A₀ ≤ L → L < U → U ≤ B₁ →
      ∑ m ∈ Finset.Icc A₀ B₁,
        (if L ≤ m - sh ∧ m - sh < U then invNLog ((m - sh : ℕ) : ℝ) - invNLog ((m - sh + 1 : ℕ) : ℝ) else 0) ≤
        invNLog (L : ℝ) - invNLog (U : ℝ) := by
    intro L U hLA0 hLU hUB1
    have hinj : ∑ m ∈ (Finset.Icc A₀ B₁).filter (fun m => L ≤ m - sh ∧ m - sh < U),
        (invNLog ((m - sh : ℕ) : ℝ) - invNLog ((m - sh + 1 : ℕ) : ℝ)) ≤
        ∑ k ∈ Finset.Ico L U, (invNLog (k : ℝ) - invNLog ((k + 1 : ℕ) : ℝ)) := by
      have hmap : ((Finset.Icc A₀ B₁).filter (fun m => L ≤ m - sh ∧ m - sh < U)).image (· - sh) ⊆
          Finset.Ico L U := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
        exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hm).2
      have hinj_on : Set.InjOn (· - sh)
          (((Finset.Icc A₀ B₁).filter (fun m => L ≤ m - sh ∧ m - sh < U)) : Set ℕ) := by
        intro m₁ hm₁ m₂ hm₂ heq
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)).1).1
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)).1).1
        dsimp at heq; lia
      rw [← Finset.sum_image (f := fun k : ℕ => invNLog (k : ℝ) - invNLog ((k + 1 : ℕ) : ℝ)) hinj_on]
      refine Finset.sum_le_sum_of_subset_of_nonneg hmap fun k hk _ => ?_
      have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by rw [Finset.mem_Ico] at hk; lia)
      exact sub_nonneg.mpr (invNLog_antitoneOn (Set.mem_Ioi.mpr hk1)
        (Set.mem_Ioi.mpr (lt_trans hk1 (by exact_mod_cast Nat.lt_succ_self k)))
        (by exact_mod_cast Nat.le_succ k))
    have htel_ico : ∑ k ∈ Finset.Ico L U, (invNLog (k : ℝ) - invNLog ((k + 1 : ℕ) : ℝ)) =
        invNLog (L : ℝ) - invNLog (U : ℝ) := by
      rw [Finset.sum_Ico_eq_sub _ hLU.le,
        Finset.sum_range_sub' (fun k : ℕ => invNLog (k : ℝ)) U,
        Finset.sum_range_sub' (fun k : ℕ => invNLog (k : ℝ)) L]; ring
    rw [← Finset.sum_filter]
    exact hinj.trans_eq htel_ico
  have he1_A0 : Real.exp 1 ≤ (A₀ : ℝ) :=
    le_trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 11))
      (hexp11.trans (by exact_mod_cast (show A₀ - 1 ≤ A₀ by lia)))
  have hd_L : invNLog (A₀ : ℝ) - invNLog (A : ℝ) ≤ (2 * (H₁ : ℝ)) / ((A₀ : ℝ) * (A : ℝ) * L₀) := by
    have h1 := invNLog_sub_le (b := (A : ℝ)) he1_A0 (by exact_mod_cast hA0_lt_A.le)
    have hsub : (A : ℝ) - (A₀ : ℝ) = (H₁ : ℝ) := by rw [← hA0_sub, Nat.cast_sub hA0_lt_A.le]
    rw [hsub] at h1
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by exact_mod_cast (show 0 < A₀ - 1 by lia))
          (by exact_mod_cast (show A₀ - 1 ≤ A₀ by lia))) (by positivity)))
  have hd_R : invNLog (B : ℝ) - invNLog (B₁ : ℝ) ≤
      (2 * (H₂ : ℝ)) / ((B : ℝ) * (B₁ : ℝ) * Real.log (B : ℝ)) := by
    have h1 := invNLog_sub_le (a := (B : ℝ)) (b := (B₁ : ℝ))
      (he1_A0.trans (by exact_mod_cast (show A₀ ≤ B by lia)))
      (by exact_mod_cast hB_lt_B1.le)
    have hsub : (B₁ : ℝ) - (B : ℝ) = (H₂ : ℝ) := by rw [← hB1_sub, Nat.cast_sub hB_lt_B1.le]
    rwa [hsub] at h1
  have hsum1 := (Finset.sum_le_sum hterm_le).trans_eq (Finset.sum_add_distrib)
  have hpartL : ∑ m ∈ Finset.Icc A₀ B₁,
      (if A₀ ≤ m - sh ∧ m - sh < A then
        (E_rel_psi1 (A₀ : ℝ) * (A : ℝ) ^ 2 / (H₁ : ℝ)) *
          (invNLog ((m - sh : ℕ) : ℝ) - invNLog ((m - sh + 1 : ℕ) : ℝ)) else 0) ≤
      (2 * ((A : ℝ) / (A₀ : ℝ)) * E_rel_psi1 (A₀ : ℝ)) / L₀ := by
    have hfac : ∑ m ∈ Finset.Icc A₀ B₁,
        (if A₀ ≤ m - sh ∧ m - sh < A then
          (E_rel_psi1 (A₀ : ℝ) * (A : ℝ) ^ 2 / (H₁ : ℝ)) *
            (invNLog ((m - sh : ℕ) : ℝ) - invNLog ((m - sh + 1 : ℕ) : ℝ)) else 0) =
        (E_rel_psi1 (A₀ : ℝ) * (A : ℝ) ^ 2 / (H₁ : ℝ)) *
          ∑ m ∈ Finset.Icc A₀ B₁,
            (if A₀ ≤ m - sh ∧ m - sh < A then
              invNLog ((m - sh : ℕ) : ℝ) - invNLog ((m - sh + 1 : ℕ) : ℝ) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hfac]
    have hm := mul_le_mul_of_nonneg_left ((htel_sub A₀ A le_rfl hA0_lt_A (by lia)).trans hd_L)
      (show 0 ≤ E_rel_psi1 (A₀ : ℝ) * (A : ℝ) ^ 2 / (H₁ : ℝ) by unfold E_rel_psi1; positivity)
    refine hm.trans_eq ?_
    have hH1_ne : (H₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    have hA0_ne : (A₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    have hA_ne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    field_simp [hH1_ne, hA0_ne, hA_ne, hL0_pos.ne']
  have hpartR : ∑ m ∈ Finset.Icc A₀ B₁,
      (if B ≤ m - sh ∧ m - sh < B₁ then
        (E_rel_psi1 (B : ℝ) * (B₁ : ℝ) ^ 2 / (H₂ : ℝ)) *
          (invNLog ((m - sh : ℕ) : ℝ) - invNLog ((m - sh + 1 : ℕ) : ℝ)) else 0) ≤
      (2 * ((B₁ : ℝ) / (B : ℝ)) * E_rel_psi1 (B : ℝ)) / Real.log (B : ℝ) := by
    have hfac : ∑ m ∈ Finset.Icc A₀ B₁,
        (if B ≤ m - sh ∧ m - sh < B₁ then
          (E_rel_psi1 (B : ℝ) * (B₁ : ℝ) ^ 2 / (H₂ : ℝ)) *
            (invNLog ((m - sh : ℕ) : ℝ) - invNLog ((m - sh + 1 : ℕ) : ℝ)) else 0) =
        (E_rel_psi1 (B : ℝ) * (B₁ : ℝ) ^ 2 / (H₂ : ℝ)) *
          ∑ m ∈ Finset.Icc A₀ B₁,
            (if B ≤ m - sh ∧ m - sh < B₁ then
              invNLog ((m - sh : ℕ) : ℝ) - invNLog ((m - sh + 1 : ℕ) : ℝ) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hfac]
    have hm := mul_le_mul_of_nonneg_left ((htel_sub B B₁ (by lia) hB_lt_B1 le_rfl).trans hd_R)
      (show 0 ≤ E_rel_psi1 (B : ℝ) * (B₁ : ℝ) ^ 2 / (H₂ : ℝ) by unfold E_rel_psi1; positivity)
    refine hm.trans_eq ?_
    have hH2_ne : (H₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    have hB1_ne : (B₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    have hlB_ne : Real.log (B : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < B by lia))).ne'
    field_simp [hH2_ne, hB_ne, hB1_ne, hlB_ne]
  linarith only [hsum1, hpartL, hpartR]

/-- **General Trapezoidal-Tent Analytic Prime-Reciprocal Bound**:
for integers `A, B, H₁, H₂` with `1 ≤ H₁ < A ≤ B`, `1 ≤ H₂`, and `Real.exp 11 ≤ A - H₁ - 1`,
bounds `∑_{p ∈ [A, B], p.Prime} 1 / p - log (log B / log A)` explicitly from `hRH`. -/
theorem sum_prime_inv_Icc_tent_le (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {A B H₁ H₂ : ℕ} (hH1 : 1 ≤ H₁) (hH1A : H₁ < A) (hAB : A ≤ B) (hH2 : 1 ≤ H₂)
    (hexp11 : Real.exp 11 ≤ ((A - H₁ - 1 : ℕ) : ℝ)) :
    ∑ p ∈ (Finset.Icc A B).filter Nat.Prime, (1 / (p : ℝ)) ≤
      Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) +
        (((H₁ : ℝ) / (2 * ((A - H₁ : ℕ) : ℝ))) / Real.log ((A - H₁ - 1 : ℕ) : ℝ) +
          1 / ((A : ℝ) * Real.log (A : ℝ)) +
          ((H₂ : ℝ) / (2 * (B : ℝ))) / Real.log (B : ℝ) +
          E_rel_psi1 ((A - H₁ : ℕ) : ℝ) *
            ((((A - H₁ : ℕ) : ℝ) + (A : ℝ)) / ((H₁ : ℝ) * Real.log ((A - H₁ - 1 : ℕ) : ℝ))) +
          E_rel_psi1 (B : ℝ) *
            (((2 * (B : ℝ) + (H₂ : ℝ))) / ((H₂ : ℝ) * Real.log (B : ℝ))) +
          (4 * ((A : ℝ) / ((A - H₁ : ℕ) : ℝ)) * E_rel_psi1 ((A - H₁ : ℕ) : ℝ)) /
            Real.log ((A - H₁ - 1 : ℕ) : ℝ) +
          (4 * (((B + H₂ : ℕ) : ℝ) / (B : ℝ)) * E_rel_psi1 (B : ℝ)) / Real.log (B : ℝ) +
    ((6 * ((3 / 10 : ℝ) + 25 / Real.sqrt ((A - H₁ : ℕ) : ℝ) + 24 / ((A - H₁ : ℕ) : ℝ))) /
      (Real.sqrt ((A - H₁ - 2 : ℕ) : ℝ) * Real.log ((A - H₁ - 1 : ℕ) : ℝ)))) := by
  set A₀ : ℕ := A - H₁
  set B₁ : ℕ := B + H₂
  have hA0_ge10 : 10 ≤ A₀ := by
    by_contra hlt
    have hle9 : ((A₀ - 1 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast (show A₀ - 1 ≤ 9 by lia)
    have he11 : (20 : ℝ) < Real.exp 11 := by
      calc (20 : ℝ) < (2 : ℝ) ^ 11 := by norm_num
        _ ≤ (Real.exp 1) ^ 11 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 11
        _ = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hA0_lt_A : A₀ < A := by dsimp [A₀]; lia
  have hB_lt_B1 : B < B₁ := by dsimp [B₁]; lia
  have hA0_sub : A - A₀ = H₁ := by dsimp [A₀]; lia
  have hB1_sub : B₁ - B = H₂ := by dsimp [B₁]; lia
  set L₀ : ℝ := Real.log ((A₀ - 1 : ℕ) : ℝ)
  have hL0_ge11 : 11 ≤ L₀ := by dsimp [L₀]; simpa using Real.log_le_log (Real.exp_pos 11) hexp11
  have hL0_pos : 0 < L₀ := by linarith
  have hA0_pos : (0 : ℝ) < (A₀ : ℝ) := Nat.cast_pos.mpr (by lia)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by lia)
  have hH1_pos : (0 : ℝ) < (H₁ : ℝ) := Nat.cast_pos.mpr (by lia)
  have hH2_pos : (0 : ℝ) < (H₂ : ℝ) := Nat.cast_pos.mpr (by lia)
  let τ : ℕ → ℝ := tentWeight A₀ A B B₁
  let ϕ : ℕ → ℝ := fun m => τ m * invNLog (m : ℝ)
  have h_wron := discrete_wronskian_sum (A₀ := A₀) (B₁ := B₁) (by lia) (by lia) ϕ
    (by dsimp [ϕ, τ, tentWeight]; simp [show A₀ - 1 ≤ A₀ by lia])
    (by dsimp [ϕ, τ, tentWeight]; simp)
    (by dsimp [ϕ, τ, tentWeight]; simp [show ¬(B₁ ≤ A₀) by lia, show ¬(B₁ < A) by lia, show ¬(B₁ ≤ B) by lia])
    (by dsimp [ϕ, τ, tentWeight]; simp [show ¬(B₁ + 1 ≤ A₀) by lia, show ¬(B₁ + 1 < A) by lia,
      show ¬(B₁ + 1 ≤ B) by lia, show ¬(B₁ + 1 < B₁) by lia])
  -- 1. Lower bound: prime reciprocal sum ≤ ∑ ϕ m * Λ m
  have hprime_le : ∑ p ∈ (Finset.Icc A B).filter Nat.Prime, (1 / (p : ℝ)) ≤
      ∑ m ∈ Finset.Icc A₀ B₁, ϕ m * Λ m := by
    have hsub : (Finset.Icc A B).filter Nat.Prime ⊆ Finset.Icc A₀ B₁ := fun p hp => by
      have hp_icc := (Finset.mem_filter.mp hp).1; rw [Finset.mem_Icc] at hp_icc ⊢; lia
    have hle1 : ∑ p ∈ (Finset.Icc A B).filter Nat.Prime, (1 / (p : ℝ)) =
        ∑ p ∈ (Finset.Icc A B).filter Nat.Prime, ϕ p * Λ p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hp_icc, hp_pr⟩
      rw [Finset.mem_Icc] at hp_icc
      have hτ1 : τ p = 1 := by
        dsimp [τ, tentWeight]
        simp [show ¬(p ≤ A₀) by lia, show ¬(p < A) by lia, hp_icc.2]
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.one_lt
      dsimp [ϕ, invNLog]
      rw [hτ1, one_mul, ArithmeticFunction.vonMangoldt_apply_prime hp_pr]
      field_simp [(by positivity : (p : ℝ) ≠ 0), (Real.log_pos hp1).ne']
    rw [hle1]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by rw [Finset.mem_Icc] at hm; lia)
    exact mul_nonneg ( mul_nonneg (tentWeight_bounds hA0_lt_A hAB hB_lt_B1 m).1
      (by dsimp [invNLog]; have := Real.log_pos hm1; positivity) ) ArithmeticFunction.vonMangoldt_nonneg
  -- 2. Main term: ∑_{A₀}^{B₁} ϕ m
  have hmain_le : ∑ m ∈ Finset.Icc A₀ B₁, ϕ m ≤
      Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) +
        ((H₁ : ℝ) / (2 * (A₀ : ℝ))) / L₀ +
        1 / ((A : ℝ) * Real.log (A : ℝ)) +
        ((H₂ : ℝ) / (2 * (B : ℝ))) / Real.log (B : ℝ) := by
    have hsplit1 : Finset.Icc A₀ B₁ = Finset.Ico A₀ A ∪ Finset.Ico A (B₁ + 1) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; lia
    have hdisj1 : Disjoint (Finset.Ico A₀ A) (Finset.Ico A (B₁ + 1)) := by
      rw [Finset.disjoint_left]; intro m h1 h2; rw [Finset.mem_Ico] at h1 h2; lia
    have hsplit2 : Finset.Ico A (B₁ + 1) = {A} ∪ (Finset.Ico (A + 1) (B + 1) ∪ Finset.Ico (B + 1) (B₁ + 1)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; lia
    have hdisj2 : Disjoint ({A} : Finset ℕ) (Finset.Ico (A + 1) (B + 1) ∪ Finset.Ico (B + 1) (B₁ + 1)) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      rw [Finset.mem_singleton] at h1; subst h1
      simp only [Finset.mem_union, Finset.mem_Ico] at h2; lia
    have hdisj3 : Disjoint (Finset.Ico (A + 1) (B + 1)) (Finset.Ico (B + 1) (B₁ + 1)) := by
      rw [Finset.disjoint_left]; intro m h1 h2; rw [Finset.mem_Ico] at h1 h2; lia
    rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2,
      Finset.sum_singleton, Finset.sum_union hdisj3]
    -- Left ramp:
    have hramp_L : ∑ m ∈ Finset.Ico A₀ A, ϕ m ≤ ((H₁ : ℝ) / (2 * (A₀ : ℝ))) / L₀ := by
      have hterm : ∀ m ∈ Finset.Ico A₀ A, ϕ m ≤ (((m - A₀ : ℕ) : ℝ) / (H₁ : ℝ)) * (1 / ((A₀ : ℝ) * L₀)) := by
        intro m hm; rw [Finset.mem_Ico] at hm
        have hτ : τ m = ((m - A₀ : ℕ) : ℝ) / (H₁ : ℝ) := by
          dsimp [τ, tentWeight]
          by_cases hm0 : m = A₀
          · subst hm0; simp
          · simp [show ¬(m ≤ A₀) by lia, hm.2, hA0_sub]
        have hg : invNLog (m : ℝ) ≤ 1 / ((A₀ : ℝ) * L₀) := by
          dsimp [invNLog]
          exact one_div_le_one_div_of_le (mul_pos (by positivity) hL0_pos)
            (mul_le_mul (by exact_mod_cast hm.1)
              (Real.log_le_log (by exact_mod_cast (show 0 < A₀ - 1 by lia))
                (by exact_mod_cast (show A₀ - 1 ≤ m by lia))) hL0_pos.le (by positivity))
        dsimp [ϕ]; rw [hτ]; exact mul_le_mul_of_nonneg_left hg (by positivity)
      have hbij : ∑ m ∈ Finset.Ico A₀ A, ((m - A₀ : ℕ) : ℝ) = ∑ k ∈ Finset.range H₁, (k : ℝ) := by
        refine Finset.sum_bij (fun m _ => m - A₀) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro m hm; rw [Finset.mem_Ico] at hm; exact Finset.mem_range.mpr (by lia)
        · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Ico] at hm₁ hm₂; lia
        · intro k hk; exact ⟨A₀ + k, Finset.mem_Ico.mpr ⟨by lia, by have := Finset.mem_range.mp hk; lia⟩, by lia⟩
      calc ∑ m ∈ Finset.Ico A₀ A, ϕ m
          ≤ ∑ m ∈ Finset.Ico A₀ A, (((m - A₀ : ℕ) : ℝ) / (H₁ : ℝ)) * (1 / ((A₀ : ℝ) * L₀)) :=
            Finset.sum_le_sum hterm
        _ = (∑ k ∈ Finset.range H₁, (k : ℝ)) / (H₁ : ℝ) * (1 / ((A₀ : ℝ) * L₀)) := by
            rw [← Finset.sum_mul, ← Finset.sum_div, hbij]
        _ ≤ ((H₁ : ℝ) ^ 2 / 2) / (H₁ : ℝ) * (1 / ((A₀ : ℝ) * L₀)) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (sum_range_cast_le_half_sq H₁) (by positivity))
              (by positivity)
        _ = ((H₁ : ℝ) / (2 * (A₀ : ℝ))) / L₀ := by
            have hH1_ne : (H₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
            have hA0_ne : (A₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
            field_simp [hH1_ne, hA0_ne, hL0_pos.ne']
    -- Point m = A:
    have hpt_A : ϕ A = 1 / ((A : ℝ) * Real.log (A : ℝ)) := by
      dsimp [ϕ, τ, tentWeight, invNLog]
      simp [show ¬(A ≤ A₀) by lia, hAB]
    -- Plateau m ∈ [A + 1, B]:
    have hplat : ∑ m ∈ Finset.Ico (A + 1) (B + 1), ϕ m ≤
        Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) := by
      have hc_int : ∀ u v : ℝ, 1 < u → u ≤ v → IntervalIntegrable invNLog volume u v := by
        intro u v hu huv
        refine (ContinuousOn.div continuousOn_const ?_ ?_).intervalIntegrable
        · exact continuousOn_id.mul (Real.continuousOn_log.mono fun x hx => by
            rw [Set.uIcc_of_le huv] at hx; exact (by linarith [hx.1] : (0 : ℝ) < x).ne')
        · intro x hx; rw [Set.uIcc_of_le huv] at hx
          exact mul_ne_zero (by linarith [hx.1]) (Real.log_pos (lt_of_lt_of_le hu hx.1)).ne'
      have hstep_p : ∀ m ∈ Finset.Ico (A + 1) (B + 1),
          ϕ m ≤ ∫ t : ℝ in ((m - 1 : ℕ) : ℝ)..(m : ℝ), invNLog t := by
        intro m hm; rw [Finset.mem_Ico] at hm
        have hτ1 : τ m = 1 := by
          dsimp [τ, tentWeight]
          simp [show ¬(m ≤ A₀) by lia, show ¬(m < A) by lia, show m ≤ B by lia]
        dsimp [ϕ]; rw [hτ1, one_mul]
        have hm1_gt1 : (1 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < m - 1 by lia)
        have hle_m : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
        have hm_int := intervalIntegral.integral_mono_on hle_m intervalIntegrable_const
          (hc_int _ _ hm1_gt1 hle_m) fun t ht =>
            invNLog_antitoneOn (Set.mem_Ioi.mpr (lt_of_lt_of_le hm1_gt1 ht.1))
              (Set.mem_Ioi.mpr (lt_of_lt_of_le hm1_gt1 hle_m)) ht.2
        have hlen1 : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
          rw [Nat.cast_sub (by lia : 1 ≤ m), Nat.cast_one]; ring
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen1, one_mul] at hm_int
        exact hm_int
      have hsum_int : ∑ m ∈ Finset.Ico (A + 1) (B + 1),
          (∫ t : ℝ in ((m - 1 : ℕ) : ℝ)..(m : ℝ), invNLog t) =
          ∫ t : ℝ in (A : ℝ)..(B : ℝ), invNLog t := by
        clear hstep_p
        obtain ⟨K, hBK⟩ : ∃ K, B = A + K := ⟨B - A, by lia⟩
        rw [hBK]; clear hBK
        induction K with
        | zero => simp
        | succ k ih =>
          rw [show A + (k + 1) + 1 = (A + k + 1) + 1 by ring,
            Finset.sum_Ico_succ_top (by lia), ih]
          have hi1 := hc_int (A : ℝ) ((A + k : ℕ) : ℝ) (by exact_mod_cast (show 1 < A by lia))
            (by exact_mod_cast (show A ≤ A + k by lia))
          have hi2 := hc_int ((A + k : ℕ) : ℝ) ((A + (k + 1) : ℕ) : ℝ)
            (by exact_mod_cast (show 1 < A + k by lia))
            (by exact_mod_cast (show A + k ≤ A + (k + 1) by lia))
          rw [show A + k + 1 - 1 = A + k by lia,
            show ((A + k + 1 : ℕ) : ℝ) = ((A + (k + 1) : ℕ) : ℝ) by push_cast; ring,
            intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hftc_ll : ∫ t : ℝ in (A : ℝ)..(B : ℝ), invNLog t =
          Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) := by
        have hA1 : (1 : ℝ) < (A : ℝ) := by exact_mod_cast (show 1 < A by lia)
        have hAB_r : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
        have hd_ll : ∀ t ∈ Set.uIcc (A : ℝ) (B : ℝ),
            HasDerivAt (fun u : ℝ => Real.log (Real.log u)) (invNLog t) t := by
          intro t ht
          rw [Set.uIcc_of_le hAB_r] at ht
          have ht1 : 1 < t := lt_of_lt_of_le hA1 ht.1
          have ht0 : 0 < t := by linarith
          have hlt0 : 0 < Real.log t := Real.log_pos ht1
          refine ((Real.hasDerivAt_log hlt0.ne').comp t (Real.hasDerivAt_log ht0.ne')).congr_deriv ?_
          dsimp [invNLog]; field_simp [ht0.ne', hlt0.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_ll (hc_int _ _ hA1 hAB_r),
          Real.log_div (Real.log_pos (lt_of_lt_of_le hA1 hAB_r)).ne' (Real.log_pos hA1).ne']
      exact (Finset.sum_le_sum hstep_p).trans_eq (hsum_int.trans hftc_ll)
    -- Right ramp:
    have hramp_R : ∑ m ∈ Finset.Ico (B + 1) (B₁ + 1), ϕ m ≤
        ((H₂ : ℝ) / (2 * (B : ℝ))) / Real.log (B : ℝ) := by
      have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (show 1 < B by lia)
      have hlB_pos : 0 < Real.log (B : ℝ) := Real.log_pos hB1
      have hterm : ∀ m ∈ Finset.Ico (B + 1) (B₁ + 1),
          ϕ m ≤ (((B₁ - m : ℕ) : ℝ) / (H₂ : ℝ)) * (1 / ((B : ℝ) * Real.log (B : ℝ))) := by
        intro m hm; rw [Finset.mem_Ico] at hm
        have hτ : τ m = ((B₁ - m : ℕ) : ℝ) / (H₂ : ℝ) := by
          dsimp [τ, tentWeight]
          by_cases hmB1 : m = B₁
          · subst hmB1; simp [show ¬(B₁ ≤ A₀) by lia, show ¬(B₁ < A) by lia, show ¬(B₁ ≤ B) by lia]
          · simp [show ¬(m ≤ A₀) by lia, show ¬(m < A) by lia, show ¬(m ≤ B) by lia,
              show m < B₁ by lia, hB1_sub]
        have hg : invNLog (m : ℝ) ≤ 1 / ((B : ℝ) * Real.log (B : ℝ)) :=
          invNLog_antitoneOn (Set.mem_Ioi.mpr hB1)
            (Set.mem_Ioi.mpr (lt_trans hB1 (by exact_mod_cast hm.1)))
            (by exact_mod_cast (by lia : B ≤ m))
        dsimp [ϕ]; rw [hτ]; exact mul_le_mul_of_nonneg_left hg (by positivity)
      have hbij : ∑ m ∈ Finset.Ico (B + 1) (B₁ + 1), ((B₁ - m : ℕ) : ℝ) =
          ∑ k ∈ Finset.range H₂, (k : ℝ) := by
        refine Finset.sum_bij (fun m _ => B₁ - m) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro m hm; rw [Finset.mem_Ico] at hm; exact Finset.mem_range.mpr (by lia)
        · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Ico] at hm₁ hm₂; lia
        · intro k hk
          have hkr := Finset.mem_range.mp hk
          exact ⟨B₁ - k, Finset.mem_Ico.mpr ⟨by lia, by lia⟩, by lia⟩
      calc ∑ m ∈ Finset.Ico (B + 1) (B₁ + 1), ϕ m
          ≤ ∑ m ∈ Finset.Ico (B + 1) (B₁ + 1),
              (((B₁ - m : ℕ) : ℝ) / (H₂ : ℝ)) * (1 / ((B : ℝ) * Real.log (B : ℝ))) :=
            Finset.sum_le_sum hterm
        _ = (∑ k ∈ Finset.range H₂, (k : ℝ)) / (H₂ : ℝ) * (1 / ((B : ℝ) * Real.log (B : ℝ))) := by
            rw [← Finset.sum_mul, ← Finset.sum_div, hbij]
        _ ≤ ((H₂ : ℝ) ^ 2 / 2) / (H₂ : ℝ) * (1 / ((B : ℝ) * Real.log (B : ℝ))) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (sum_range_cast_le_half_sq H₂) (by positivity))
              (by positivity)
        _ = ((H₂ : ℝ) / (2 * (B : ℝ))) / Real.log (B : ℝ) := by
            have hH2_ne : (H₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
            have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
            field_simp [hH2_ne, hB_ne, hlB_pos.ne']
    linarith only [hramp_L, hpt_A, hplat, hramp_R]
  -- 3. Remainder: ∑_{A₀}^{B₁} R_psi1 m * Δ²ϕ m
  let Δτ : ℕ → ℝ := fun k => τ (k + 1) - τ k
  let Δg : ℕ → ℝ := fun k => invNLog ((k + 1 : ℕ) : ℝ) - invNLog (k : ℝ)
  have hprod_id : ∀ m ∈ Finset.Icc A₀ B₁,
      ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1) =
        (Δτ m - Δτ (m - 1)) * invNLog (m : ℝ) +
          Δτ m * Δg m + Δτ (m - 1) * Δg (m - 1) +
          τ m * (invNLog ((m + 1 : ℕ) : ℝ) - 2 * invNLog (m : ℝ) + invNLog ((m - 1 : ℕ) : ℝ)) := by
    intro m hm
    have hm1 : 1 ≤ m := by rw [Finset.mem_Icc] at hm; lia
    dsimp [ϕ, Δτ, Δg]
    rw [show m - 1 + 1 = m by lia]; ring
  have hrem_split : ∑ m ∈ Finset.Icc A₀ B₁, R_psi1 m * (ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1)) =
      (∑ m ∈ Finset.Icc A₀ B₁, R_psi1 m * ((Δτ m - Δτ (m - 1)) * invNLog (m : ℝ))) +
        (∑ m ∈ Finset.Icc A₀ B₁, R_psi1 m * (Δτ m * Δg m)) +
        (∑ m ∈ Finset.Icc A₀ B₁, R_psi1 m * (Δτ (m - 1) * Δg (m - 1))) +
        (∑ m ∈ Finset.Icc A₀ B₁, R_psi1 m *
          (τ m * (invNLog ((m + 1 : ℕ) : ℝ) - 2 * invNLog (m : ℝ) + invNLog ((m - 1 : ℕ) : ℝ)))) := by
    calc ∑ m ∈ Finset.Icc A₀ B₁, R_psi1 m * (ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1))
        = ∑ m ∈ Finset.Icc A₀ B₁,
            (R_psi1 m * ((Δτ m - Δτ (m - 1)) * invNLog (m : ℝ)) +
              R_psi1 m * (Δτ m * Δg m) +
              R_psi1 m * (Δτ (m - 1) * Δg (m - 1)) +
              R_psi1 m * (τ m * (invNLog ((m + 1 : ℕ) : ℝ) - 2 * invNLog (m : ℝ) +
                invNLog ((m - 1 : ℕ) : ℝ)))) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [hprod_id m hm]; ring
      _ = _ := by repeat rw [Finset.sum_add_distrib]
  -- 3a. Kink sum bound:
  have hkink_le : ∑ m ∈ Finset.Icc A₀ B₁, R_psi1 m * ((Δτ m - Δτ (m - 1)) * invNLog (m : ℝ)) ≤
      E_rel_psi1 (A₀ : ℝ) * (((A₀ : ℝ) + (A : ℝ)) / ((H₁ : ℝ) * L₀)) +
        E_rel_psi1 (B : ℝ) * ((2 * (B : ℝ) + (H₂ : ℝ)) / ((H₂ : ℝ) * Real.log (B : ℝ))) := by
    have hΔ2 : ∀ m ∈ Finset.Icc A₀ B₁,
        Δτ m - Δτ (m - 1) =
          (1 / (H₁ : ℝ)) * ((if m = A₀ then 1 else 0) - (if m = A then 1 else 0)) -
            (1 / (H₂ : ℝ)) * ((if m = B then 1 else 0) - (if m = B₁ then 1 else 0)) := by
      intro m hm
      have hm1 : 1 ≤ m := by rw [Finset.mem_Icc] at hm; lia
      dsimp [Δτ, τ]
      rw [tentWeight_succ_sub hA0_lt_A hAB hB_lt_B1 m,
        tentWeight_succ_sub hA0_lt_A hAB hB_lt_B1 (m - 1), hA0_sub, hB1_sub]
      have s1 := step_indicator_diff (L := A₀) (U := A) (m := m) (by lia) hA0_lt_A hm1
      have s2 := step_indicator_diff (L := B) (U := B₁) (m := m) (by lia) hB_lt_B1 hm1
      have e1 : (if A₀ ≤ m ∧ m < A then 1 / (H₁ : ℝ) else 0) -
          (if A₀ ≤ m - 1 ∧ m - 1 < A then 1 / (H₁ : ℝ) else 0) =
          (1 / (H₁ : ℝ)) * ((if A₀ ≤ m ∧ m < A then (1 : ℝ) else 0) -
            (if A₀ ≤ m - 1 ∧ m - 1 < A then (1 : ℝ) else 0)) := by
        split_ifs <;> ring
      have e2 : (if B ≤ m ∧ m < B₁ then 1 / (H₂ : ℝ) else 0) -
          (if B ≤ m - 1 ∧ m - 1 < B₁ then 1 / (H₂ : ℝ) else 0) =
          (1 / (H₂ : ℝ)) * ((if B ≤ m ∧ m < B₁ then (1 : ℝ) else 0) -
            (if B ≤ m - 1 ∧ m - 1 < B₁ then (1 : ℝ) else 0)) := by
        split_ifs <;> ring
      linear_combination e1 - e2 + (1 / (H₁ : ℝ)) * s1 - (1 / (H₂ : ℝ)) * s2
    have heval : ∑ m ∈ Finset.Icc A₀ B₁, R_psi1 m * ((Δτ m - Δτ (m - 1)) * invNLog (m : ℝ)) =
        (1 / (H₁ : ℝ)) * (R_psi1 A₀ * invNLog (A₀ : ℝ) - R_psi1 A * invNLog (A : ℝ)) -
          (1 / (H₂ : ℝ)) * (R_psi1 B * invNLog (B : ℝ) - R_psi1 B₁ * invNLog (B₁ : ℝ)) := by
      have hcongr : ∑ m ∈ Finset.Icc A₀ B₁, R_psi1 m * ((Δτ m - Δτ (m - 1)) * invNLog (m : ℝ)) =
          ∑ m ∈ Finset.Icc A₀ B₁,
            ((1 / (H₁ : ℝ)) * ((if m = A₀ then R_psi1 m * invNLog (m : ℝ) else 0) -
                (if m = A then R_psi1 m * invNLog (m : ℝ) else 0)) -
              (1 / (H₂ : ℝ)) * ((if m = B then R_psi1 m * invNLog (m : ℝ) else 0) -
                (if m = B₁ then R_psi1 m * invNLog (m : ℝ) else 0))) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [hΔ2 m hm]; split_ifs <;> ring
      rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_Icc]
      simp [show A₀ ≤ B₁ by lia, show A₀ ≤ A by lia, show A ≤ B₁ by lia,
        show A₀ ≤ B by lia, show B ≤ B₁ by lia]
    rw [heval]
    have hpt_bd : ∀ m : ℕ, A₀ ≤ m → ∀ L_ref : ℝ, 0 < L_ref → L_ref ≤ Real.log (m : ℝ) →
        |R_psi1 m * invNLog (m : ℝ)| ≤ E_rel_psi1 (m : ℝ) * ((m : ℝ) / L_ref) := by
      intro m hm L_ref hL_pos hL_le
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by lia)
      have hinv_pos : 0 < invNLog (m : ℝ) := by
        dsimp [invNLog]
        have : 0 < Real.log (m : ℝ) := lt_of_lt_of_le hL_pos hL_le
        positivity
      rw [abs_mul, abs_of_pos hinv_pos]
      calc |R_psi1 m| * invNLog (m : ℝ)
          ≤ (E_rel_psi1 (m : ℝ) * (m : ℝ) ^ 2) * (1 / ((m : ℝ) * L_ref)) :=
            mul_le_mul (abs_R_psi1_le_E_rel hRH (by lia))
              (one_div_le_one_div_of_le (mul_pos hm_pos hL_pos)
                (mul_le_mul_of_nonneg_left hL_le hm_pos.le))
              hinv_pos.le (by unfold E_rel_psi1; positivity)
        _ = E_rel_psi1 (m : ℝ) * ((m : ℝ) / L_ref) := by
            field_simp [hm_pos.ne', hL_pos.ne']
    have h1 : R_psi1 A₀ * invNLog (A₀ : ℝ) ≤ E_rel_psi1 (A₀ : ℝ) * ((A₀ : ℝ) / L₀) :=
      (le_abs_self _).trans (hpt_bd A₀ le_rfl L₀ hL0_pos
        (Real.log_le_log (by exact_mod_cast (show 0 < A₀ - 1 by lia))
          (by exact_mod_cast (show A₀ - 1 ≤ A₀ by lia))))
    have h2 : -(R_psi1 A * invNLog (A : ℝ)) ≤ E_rel_psi1 (A₀ : ℝ) * ((A : ℝ) / L₀) := by
      have ha := (neg_le_abs _).trans (hpt_bd A (by lia) L₀ hL0_pos
        (Real.log_le_log (by exact_mod_cast (show 0 < A₀ - 1 by lia))
          (by exact_mod_cast (show A₀ - 1 ≤ A by lia))))
      exact ha.trans (mul_le_mul_of_nonneg_right
        (E_rel_psi1_anti (by positivity) (by exact_mod_cast (show A₀ ≤ A by lia))) (by positivity))
    have hB1_gt1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (show 1 < B by lia)
    have hlB_pos : 0 < Real.log (B : ℝ) := Real.log_pos hB1_gt1
    have h3 : -(R_psi1 B * invNLog (B : ℝ)) ≤ E_rel_psi1 (B : ℝ) * ((B : ℝ) / Real.log (B : ℝ)) :=
      (neg_le_abs _).trans (hpt_bd B (by lia) (Real.log (B : ℝ)) hlB_pos le_rfl)
    have h4 : R_psi1 B₁ * invNLog (B₁ : ℝ) ≤ E_rel_psi1 (B : ℝ) * ((B₁ : ℝ) / Real.log (B : ℝ)) := by
      have hb := (le_abs_self _).trans (hpt_bd B₁ (by lia) (Real.log (B : ℝ)) hlB_pos
        (Real.log_le_log (by positivity) (by exact_mod_cast (show B ≤ B₁ by lia))))
      exact hb.trans (mul_le_mul_of_nonneg_right
        (E_rel_psi1_anti (by positivity) (by exact_mod_cast (show B ≤ B₁ by lia))) (by positivity))
    have hB1_eq : (B₁ : ℝ) = (B : ℝ) + (H₂ : ℝ) := by dsimp [B₁]; push_cast; rfl
    have hL_comb : (1 / (H₁ : ℝ)) * (R_psi1 A₀ * invNLog (A₀ : ℝ) - R_psi1 A * invNLog (A : ℝ)) ≤
        E_rel_psi1 (A₀ : ℝ) * (((A₀ : ℝ) + (A : ℝ)) / ((H₁ : ℝ) * L₀)) := by
      have hs : R_psi1 A₀ * invNLog (A₀ : ℝ) - R_psi1 A * invNLog (A : ℝ) ≤
          E_rel_psi1 (A₀ : ℝ) * ((A₀ : ℝ) / L₀) + E_rel_psi1 (A₀ : ℝ) * ((A : ℝ) / L₀) := by linarith
      calc (1 / (H₁ : ℝ)) * (R_psi1 A₀ * invNLog (A₀ : ℝ) - R_psi1 A * invNLog (A : ℝ))
          ≤ (1 / (H₁ : ℝ)) * (E_rel_psi1 (A₀ : ℝ) * ((A₀ : ℝ) / L₀) +
              E_rel_psi1 (A₀ : ℝ) * ((A : ℝ) / L₀)) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ = E_rel_psi1 (A₀ : ℝ) * (((A₀ : ℝ) + (A : ℝ)) / ((H₁ : ℝ) * L₀)) := by
            have hH1_ne : (H₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
            field_simp [hH1_ne, hL0_pos.ne']
    have hR_comb : -(1 / (H₂ : ℝ)) * (R_psi1 B * invNLog (B : ℝ) - R_psi1 B₁ * invNLog (B₁ : ℝ)) ≤
        E_rel_psi1 (B : ℝ) * ((2 * (B : ℝ) + (H₂ : ℝ)) / ((H₂ : ℝ) * Real.log (B : ℝ))) := by
      have hs : -(R_psi1 B * invNLog (B : ℝ) - R_psi1 B₁ * invNLog (B₁ : ℝ)) ≤
          E_rel_psi1 (B : ℝ) * ((B : ℝ) / Real.log (B : ℝ)) +
            E_rel_psi1 (B : ℝ) * ((B₁ : ℝ) / Real.log (B : ℝ)) := by linarith
      calc -(1 / (H₂ : ℝ)) * (R_psi1 B * invNLog (B : ℝ) - R_psi1 B₁ * invNLog (B₁ : ℝ))
          = (1 / (H₂ : ℝ)) * (-(R_psi1 B * invNLog (B : ℝ) - R_psi1 B₁ * invNLog (B₁ : ℝ))) := by ring
        _ ≤ (1 / (H₂ : ℝ)) * (E_rel_psi1 (B : ℝ) * ((B : ℝ) / Real.log (B : ℝ)) +
              E_rel_psi1 (B : ℝ) * ((B₁ : ℝ) / Real.log (B : ℝ))) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ = E_rel_psi1 (B : ℝ) * ((2 * (B : ℝ) + (H₂ : ℝ)) / ((H₂ : ℝ) * Real.log (B : ℝ))) := by
            have hH2_ne : (H₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
            rw [hB1_eq]; field_simp [hH2_ne, hlB_pos.ne']; ring
    linarith only [hL_comb, hR_comb]
  -- 3b. Slope sums:
  have hslope0 : ∑ m ∈ Finset.Icc A₀ B₁, R_psi1 m * (Δτ m * Δg m) ≤
      (2 * ((A : ℝ) / (A₀ : ℝ)) * E_rel_psi1 (A₀ : ℝ)) / L₀ +
        (2 * ((B₁ : ℝ) / (B : ℝ)) * E_rel_psi1 (B : ℝ)) / Real.log (B : ℝ) := by
    have h := sum_prime_inv_Icc_tent_slope_le hRH hH1 hH1A hAB hH2 hexp11 0 (by norm_num)
    simpa only [Nat.sub_zero] using h
  have hslope1 : ∑ m ∈ Finset.Icc A₀ B₁, R_psi1 m * (Δτ (m - 1) * Δg (m - 1)) ≤
      (2 * ((A : ℝ) / (A₀ : ℝ)) * E_rel_psi1 (A₀ : ℝ)) / L₀ +
        (2 * ((B₁ : ℝ) / (B : ℝ)) * E_rel_psi1 (B : ℝ)) / Real.log (B : ℝ) :=
    sum_prime_inv_Icc_tent_slope_le hRH hH1 hH1A hAB hH2 hexp11 1 le_rfl
  -- 3c. Curvature sum bound:
  have hcurv_le : ∑ m ∈ Finset.Icc A₀ B₁, R_psi1 m *
      (τ m * (invNLog ((m + 1 : ℕ) : ℝ) - 2 * invNLog (m : ℝ) + invNLog ((m - 1 : ℕ) : ℝ))) ≤
      (6 * ((3 / 10 : ℝ) + 25 / Real.sqrt (A₀ : ℝ) + 24 / (A₀ : ℝ))) /
        (Real.sqrt ((A₀ - 2 : ℕ) : ℝ) * L₀) :=
    sum_prime_inv_Icc_tent_curv_le hRH hH1 hH1A hAB hH2 hexp11
  have h24A : 2 * ((A : ℝ) / (A₀ : ℝ)) * E_rel_psi1 (A₀ : ℝ) / L₀ +
      2 * ((A : ℝ) / (A₀ : ℝ)) * E_rel_psi1 (A₀ : ℝ) / L₀ =
      4 * ((A : ℝ) / (A₀ : ℝ)) * E_rel_psi1 (A₀ : ℝ) / L₀ := by ring
  have h24B : 2 * ((B₁ : ℝ) / (B : ℝ)) * E_rel_psi1 (B : ℝ) / Real.log (B : ℝ) +
      2 * ((B₁ : ℝ) / (B : ℝ)) * E_rel_psi1 (B : ℝ) / Real.log (B : ℝ) =
      4 * ((B₁ : ℝ) / (B : ℝ)) * E_rel_psi1 (B : ℝ) / Real.log (B : ℝ) := by ring
  linarith only [hprime_le, h_wron, hmain_le, hrem_split, hkink_le, hslope0, hslope1, hcurv_le, h24A, h24B]

private lemma sum_prime_inv_pred2_sub_inv_le {A B : ℕ} (hA : 3 ≤ A) :
    (∑ p ∈ (Finset.Icc A B).filter Nat.Prime, (1 / ((p : ℝ) - 2))) -
      (∑ p ∈ (Finset.Icc A B).filter Nat.Prime, (1 / (p : ℝ))) ≤
      2 / ((A : ℝ) - 2) := by
  rw [← Finset.sum_sub_distrib]
  by_cases hAB : A ≤ B
  · have hterm : ∀ p ∈ (Finset.Icc A B).filter Nat.Prime,
        1 / ((p : ℝ) - 2) - 1 / (p : ℝ) ≤
          2 * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) := by
      intro p hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast le_trans hA (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have d1 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      have d2 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have d3 : (0 : ℝ) < (p : ℝ) := by linarith
      have eq1 : 1 / ((p : ℝ) - 2) - 1 / (p : ℝ) = 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
        field_simp [d1.ne', d3.ne']; ring
      have eq2 : 2 * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) = 2 / (((p : ℝ) - 1) * ((p : ℝ) - 2)) := by
        field_simp [d1.ne', d2.ne']; ring
      rw [eq1, eq2]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    have hsub : (Finset.Icc A B).filter Nat.Prime ⊆ Finset.Ico A (B + 1) := fun p hp => by
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Ico.mpr ⟨h1.1, by lia⟩
    have htel : ∑ n ∈ Finset.Ico A (B + 1), (2 * (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1))) =
        2 * (1 / ((A : ℝ) - 2) - 1 / (((B + 1 : ℕ) : ℝ) - 2)) := by
      rw [← Finset.mul_sum]
      congr 1
      have hcongr : ∑ n ∈ Finset.Ico A (B + 1), (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) =
          ∑ n ∈ Finset.Ico A (B + 1), ((-1 / (((n + 1 : ℕ) : ℝ) - 2)) - (-1 / ((n : ℝ) - 2))) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        push_cast; ring
      rw [hcongr, Finset.sum_Ico_eq_sub _ (by lia : A ≤ B + 1),
        Finset.sum_range_sub (fun k : ℕ => -1 / ((k : ℝ) - 2)) (B + 1),
        Finset.sum_range_sub (fun k : ℕ => -1 / ((k : ℝ) - 2)) A]; ring
    have hB_nn : 0 ≤ 1 / (((B + 1 : ℕ) : ℝ) - 2) := by
      have : (3 : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := by exact_mod_cast (by lia : 3 ≤ B + 1)
      exact one_div_nonneg.mpr (by linarith)
    calc ∑ p ∈ (Finset.Icc A B).filter Nat.Prime, (1 / ((p : ℝ) - 2) - 1 / (p : ℝ))
        ≤ ∑ p ∈ (Finset.Icc A B).filter Nat.Prime, 2 * (1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1)) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ n ∈ Finset.Ico A (B + 1), 2 * (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => ?_
          have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hA (Finset.mem_Ico.mp hn).1
          have : 1 / ((n : ℝ) - 1) ≤ 1 / ((n : ℝ) - 2) :=
            one_div_le_one_div_of_le (by linarith) (by linarith)
          linarith
      _ = 2 * (1 / ((A : ℝ) - 2) - 1 / (((B + 1 : ℕ) : ℝ) - 2)) := htel
      _ ≤ 2 / ((A : ℝ) - 2) := by
          have h2A : 2 * (1 / ((A : ℝ) - 2)) = 2 / ((A : ℝ) - 2) := by ring
          linarith
  · have hemp : (Finset.Icc A B).filter Nat.Prime = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; lia
    rw [hemp, Finset.sum_empty]
    have : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    exact div_nonneg zero_le_two (by linarith)

/-- **Analytic Prime-Reciprocal `1 / (p - 2)` Bound above `202500`** (`≤ 107 / 10000 = 0.0107`). -/
theorem sum_prime_inv_pred2_Ico_le_from_202500 (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {w z₁ : ℝ} (hw : 202500 ≤ w) (hwz : w ≤ z₁) :
    ∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
      Real.log (Real.log z₁ / Real.log w) + 107 / 10000 := by
  by_cases hlt_c : Nat.ceil w < Nat.ceil z₁
  · set A : ℕ := Nat.ceil w
    set B : ℕ := Nat.ceil z₁ - 1
    have hA_ge : 202500 ≤ A := by exact_mod_cast (hw.trans (Nat.le_ceil w))
    have hAB : A ≤ B := by dsimp [A, B]; lia
    have hico_eq : Finset.Ico (Nat.ceil w) (Nat.ceil z₁) = Finset.Icc A B := by
      ext p; simp only [Finset.mem_Ico, Finset.mem_Icc, A, B]; lia
    rw [hico_eq]
    set H₁ : ℕ := A / 22
    set H₂ : ℕ := B / 22
    have hH1_ge : 9204 ≤ H₁ := by dsimp [H₁]; lia
    have hH2_ge : 9204 ≤ H₂ := by dsimp [H₂]; lia
    have hA0_ge : 193295 ≤ A - H₁ := by dsimp [H₁]; lia
    have hexp11 : Real.exp 11 ≤ ((A - H₁ - 1 : ℕ) : ℝ) := by
      have he1 : Real.exp 1 ≤ 2718282 / 1000000 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 11 = (Real.exp 1) ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (2718282 / 1000000 : ℝ) ^ 11 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 11
        _ ≤ 193294 := by norm_num
        _ ≤ ((A - H₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (by lia : 193294 ≤ A - H₁ - 1)
    have htent := sum_prime_inv_Icc_tent_le hRH (A := A) (B := B) (H₁ := H₁) (H₂ := H₂)
      (by lia) (by dsimp [H₁]; lia) hAB (by lia) hexp11
    have hsh2 := sum_prime_inv_pred2_sub_inv_le (A := A) (B := B) (by lia)
    -- Bound log(log B / log A) ≤ log(log z₁ / log w):
    have hw_le_A : w ≤ (A : ℝ) := Nat.le_ceil w
    have hB_lt_z1 : (B : ℝ) < z₁ := by
      by_contra hge; push Not at hge
      have hc := Nat.ceil_le.mpr hge; dsimp [B] at hc; lia
    have hll_le : Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) ≤
        Real.log (Real.log z₁ / Real.log w) := by
      refine Real.log_le_log (div_pos (Real.log_pos (by exact_mod_cast (by lia : 1 < B)))
        (Real.log_pos (by exact_mod_cast (by lia : 1 < A)))) ?_
      exact div_le_div₀ (Real.log_pos (by linarith)).le
        (Real.log_le_log (by exact_mod_cast (by lia : 0 < B)) hB_lt_z1.le)
        (Real.log_pos (by linarith))
        (Real.log_le_log (by linarith) hw_le_A)
    -- Bound every rational/rpow piece at A ≥ 202500, B ≥ 202500:
    have hL0 : (1217 / 100 : ℝ) ≤ Real.log ((A - H₁ - 1 : ℕ) : ℝ) := by
      have h1 : (1217 / 100 : ℝ) ≤ Real.log 193294 := by
        calc (1217 / 100 : ℝ) = ((12 : ℕ) : ℝ) + 17 / 100 := by norm_num
          _ ≤ Real.log 193294 :=
            log_ge_nat_add_small (k := 12) (r := 17 / 100) (a := 193294) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num)
      exact h1.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by lia : 193294 ≤ A - H₁ - 1)))
    have h202500_log : (1221 / 100 : ℝ) ≤ Real.log 202500 := by
      calc (1221 / 100 : ℝ) = ((12 : ℕ) : ℝ) + 21 / 100 := by norm_num
        _ ≤ Real.log 202500 :=
          log_ge_nat_add_small (k := 12) (r := 21 / 100) (a := 202500) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num)
    have hLB : (1221 / 100 : ℝ) ≤ Real.log (B : ℝ) :=
      h202500_log.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by lia : 202500 ≤ B)))
    have hLA : (1221 / 100 : ℝ) ≤ Real.log (A : ℝ) :=
      h202500_log.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hA_ge))
    have hE_A0 : E_rel_psi1 ((A - H₁ : ℕ) : ℝ) ≤ 812 / 1000000 := by
      refine (E_rel_psi1_anti (by norm_num : (0 : ℝ) < 193295)
        (by exact_mod_cast hA0_ge)).trans ?_
      unfold E_rel_psi1
      have hs : (43965 / 100 : ℝ) ≤ Real.sqrt 193295 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have r1 : (193295 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 100 / 43965 := by
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
          show (100 / 43965 : ℝ) = (43965 / 100 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ (by norm_num) hs
      have r2 : (193295 : ℝ) ^ (-1 : ℝ) = 1 / 193295 := by rw [Real.rpow_neg_one, one_div]
      have r3 : (193295 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (1 / 193295) * (100 / 43965) := by
        rw [show -(3 / 2 : ℝ) = (-1 : ℝ) + -(1 / 2 : ℝ) by norm_num,
          Real.rpow_add (by norm_num : (0 : ℝ) < 193295), r2]
        exact mul_le_mul_of_nonneg_left r1 (by norm_num)
      linarith
    have hE_B : E_rel_psi1 (B : ℝ) ≤ 795 / 1000000 := by
      refine (E_rel_psi1_anti (by norm_num : (0 : ℝ) < 202500)
        (by exact_mod_cast (by lia : 202500 ≤ B))).trans ?_
      unfold E_rel_psi1
      have r1 : (202500 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 450 := by
        rw [show (202500 : ℝ) = (450 : ℝ) ^ (2 : ℕ) by norm_num,
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have r2 : (202500 : ℝ) ^ (-1 : ℝ) = 1 / 202500 := by rw [Real.rpow_neg_one, one_div]
      have r3 : (202500 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 202500 := by
        rw [Real.rpow_neg (by norm_num), one_div]
        refine inv_anti₀ (by norm_num) ?_
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 202500) (by norm_num : (1 : ℝ) ≤ 3 / 2)
      linarith
    have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by lia)
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by lia)
    have hH1_pos : (0 : ℝ) < (H₁ : ℝ) := Nat.cast_pos.mpr (by lia)
    have hH2_pos : (0 : ℝ) < (H₂ : ℝ) := Nat.cast_pos.mpr (by lia)
    have hA0_pos : (0 : ℝ) < ((A - H₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
    have hp1 : ((H₁ : ℝ) / (2 * ((A - H₁ : ℕ) : ℝ))) / Real.log ((A - H₁ - 1 : ℕ) : ℝ) ≤ 196 / 100000 := by
      have hrat : (H₁ : ℝ) / (2 * ((A - H₁ : ℕ) : ℝ)) ≤ 1 / 42 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast (show H₁ * 42 ≤ 1 * (2 * (A - H₁)) by dsimp [H₁]; lia)
      exact (div_le_div₀ (by norm_num) hrat (by norm_num) hL0).trans (by norm_num)
    have hp2 : 1 / ((A : ℝ) * Real.log (A : ℝ)) ≤ 1 / 1000000 := by
      refine (one_div_le_one_div_of_le (a := 202500 * (1221 / 100)) (by norm_num) ?_).trans (by norm_num)
      exact mul_le_mul (by exact_mod_cast hA_ge : (202500 : ℝ) ≤ A) hLA (by norm_num) (by positivity)
    have hp3 : ((H₂ : ℝ) / (2 * (B : ℝ))) / Real.log (B : ℝ) ≤ 187 / 100000 := by
      have hrat : (H₂ : ℝ) / (2 * (B : ℝ)) ≤ 1 / 44 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast (show H₂ * 44 ≤ 1 * (2 * B) by dsimp [H₂]; lia)
      exact (div_le_div₀ (by norm_num) hrat (by norm_num) hLB).trans (by norm_num)
    have hp4 : E_rel_psi1 ((A - H₁ : ℕ) : ℝ) *
        ((((A - H₁ : ℕ) : ℝ) + (A : ℝ)) / ((H₁ : ℝ) * Real.log ((A - H₁ - 1 : ℕ) : ℝ))) ≤ 288 / 100000 := by
      have hrat : (((A - H₁ : ℕ) : ℝ) + (A : ℝ)) / (H₁ : ℝ) ≤ 4301 / 100 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast (show (A - H₁ + A) * 100 ≤ 4301 * H₁ by dsimp [H₁]; lia)
      have hd : (((A - H₁ : ℕ) : ℝ) + (A : ℝ)) / ((H₁ : ℝ) * Real.log ((A - H₁ - 1 : ℕ) : ℝ)) ≤
          (4301 / 100) / (1217 / 100) := by
        rw [← div_div]; exact div_le_div₀ (by norm_num) hrat (by norm_num) hL0
      exact (mul_le_mul hE_A0 hd (by positivity) (by norm_num)).trans (by norm_num)
    have hp5 : E_rel_psi1 (B : ℝ) *
        ((2 * (B : ℝ) + (H₂ : ℝ)) / ((H₂ : ℝ) * Real.log (B : ℝ))) ≤ 294 / 100000 := by
      have hrat : (2 * (B : ℝ) + (H₂ : ℝ)) / (H₂ : ℝ) ≤ 4501 / 100 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast (show (2 * B + H₂) * 100 ≤ 4501 * H₂ by dsimp [H₂]; lia)
      have hd : (2 * (B : ℝ) + (H₂ : ℝ)) / ((H₂ : ℝ) * Real.log (B : ℝ)) ≤
          (4501 / 100) / (1221 / 100) := by
        rw [← div_div]; exact div_le_div₀ (by norm_num) hrat (by norm_num) hLB
      exact (mul_le_mul hE_B hd (by positivity) (by norm_num)).trans (by norm_num)
    have hp6 : (4 * ((A : ℝ) / ((A - H₁ : ℕ) : ℝ)) * E_rel_psi1 ((A - H₁ : ℕ) : ℝ)) /
        Real.log ((A - H₁ - 1 : ℕ) : ℝ) ≤ 29 / 100000 := by
      have hrat : (A : ℝ) / ((A - H₁ : ℕ) : ℝ) ≤ 22 / 21 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast (show A * 21 ≤ 22 * (A - H₁) by dsimp [H₁]; lia)
      have hnum : 4 * ((A : ℝ) / ((A - H₁ : ℕ) : ℝ)) * E_rel_psi1 ((A - H₁ : ℕ) : ℝ) ≤
          4 * (22 / 21) * (812 / 1000000) := by
        nlinarith [show 0 ≤ E_rel_psi1 ((A - H₁ : ℕ) : ℝ) by unfold E_rel_psi1; positivity]
      exact (div_le_div₀ (by norm_num) hnum (by norm_num) hL0).trans (by norm_num)
    have hp7 : (4 * (((B + H₂ : ℕ) : ℝ) / (B : ℝ)) * E_rel_psi1 (B : ℝ)) / Real.log (B : ℝ) ≤
        28 / 100000 := by
      have hrat : ((B + H₂ : ℕ) : ℝ) / (B : ℝ) ≤ 23 / 22 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast (show (B + H₂) * 22 ≤ 23 * B by dsimp [H₂]; lia)
      have hnum : 4 * (((B + H₂ : ℕ) : ℝ) / (B : ℝ)) * E_rel_psi1 (B : ℝ) ≤
          4 * (23 / 22) * (795 / 1000000) := by
        nlinarith [show 0 ≤ E_rel_psi1 (B : ℝ) by unfold E_rel_psi1; positivity]
      exact (div_le_div₀ (by norm_num) hnum (by norm_num) hLB).trans (by norm_num)
    have hp8 : (6 * ((3 / 10 : ℝ) + 25 / Real.sqrt ((A - H₁ : ℕ) : ℝ) + 24 / ((A - H₁ : ℕ) : ℝ))) /
        (Real.sqrt ((A - H₁ - 2 : ℕ) : ℝ) * Real.log ((A - H₁ - 1 : ℕ) : ℝ)) ≤ 41 / 100000 := by
      have hs1 : (439 : ℝ) ≤ Real.sqrt ((A - H₁ : ℕ) : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (by lia : 439 ^ 2 ≤ A - H₁)
      have hs2 : (439 : ℝ) ≤ Real.sqrt ((A - H₁ - 2 : ℕ) : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (by lia : 439 ^ 2 ≤ A - H₁ - 2)
      have hnum : 6 * ((3 / 10 : ℝ) + 25 / Real.sqrt ((A - H₁ : ℕ) : ℝ) + 24 / ((A - H₁ : ℕ) : ℝ)) ≤
          6 * ((3 / 10 : ℝ) + 25 / 439 + 24 / 193295) := by
        have d1 : 25 / Real.sqrt ((A - H₁ : ℕ) : ℝ) ≤ 25 / 439 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs1
        have d2 : 24 / ((A - H₁ : ℕ) : ℝ) ≤ 24 / 193295 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hA0_ge)
        linarith
      exact (div_le_div₀ (by norm_num) hnum (by norm_num)
        (mul_le_mul hs2 hL0 (by norm_num) (by positivity))).trans (by norm_num)
    have hp9 : 2 / ((A : ℝ) - 2) ≤ 2 / 100000 := by
      refine (div_le_div_of_nonneg_left zero_le_two (by norm_num : (0 : ℝ) < 202498) ?_).trans (by norm_num)
      have : (202500 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge
      linarith
    linarith
  · have hemp : Finset.Ico (Nat.ceil w) (Nat.ceil z₁) = ∅ := by
      ext p; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; lia
    rw [hemp, Finset.filter_empty, Finset.sum_empty]
    have hll_nn : 0 ≤ Real.log (Real.log z₁ / Real.log w) :=
      Real.log_nonneg ((one_le_div (Real.log_pos (by linarith))).mpr
        (Real.log_le_log (by linarith) hwz))
    linarith

/-- **Analytic Prime-Reciprocal `1 / (p - 2)` Bound above `10 ^ 10`** (`≤ 8 / 10000`). -/
theorem sum_prime_inv_pred2_Ico_le_from_ten_pow_10 (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {w z₁ : ℝ} (hw : (10 : ℝ) ^ (10 : ℕ) ≤ w) (hwz : w ≤ z₁) :
    ∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
      Real.log (Real.log z₁ / Real.log w) + 8 / 10000 := by
  by_cases hlt_c : Nat.ceil w < Nat.ceil z₁
  · set A : ℕ := Nat.ceil w
    set B : ℕ := Nat.ceil z₁ - 1
    have hA_ge : 10 ^ 10 ≤ A := by
      have : ((10 ^ 10 : ℕ) : ℝ) ≤ (A : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat]; exact hw.trans (Nat.le_ceil w)
      exact_mod_cast this
    have hAB : A ≤ B := by dsimp [A, B]; lia
    have hico_eq : Finset.Ico (Nat.ceil w) (Nat.ceil z₁) = Finset.Icc A B := by
      ext p; simp only [Finset.mem_Ico, Finset.mem_Icc, A, B]; lia
    rw [hico_eq]
    set H₁ : ℕ := A / 1000
    set H₂ : ℕ := B / 1000
    have hA0_ge : 9989999999 ≤ A - H₁ := by dsimp [H₁]; lia
    have hexp11 : Real.exp 11 ≤ ((A - H₁ - 1 : ℕ) : ℝ) := by
      have he1 : Real.exp 1 ≤ 2718282 / 1000000 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 11 = (Real.exp 1) ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (2718282 / 1000000 : ℝ) ^ 11 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 11
        _ ≤ 9989999998 := by norm_num
        _ ≤ ((A - H₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (by lia : 9989999998 ≤ A - H₁ - 1)
    have htent := sum_prime_inv_Icc_tent_le hRH (A := A) (B := B) (H₁ := H₁) (H₂ := H₂)
      (by dsimp [H₁]; lia) (by dsimp [H₁]; lia) hAB (by dsimp [H₂]; lia) hexp11
    have hsh2 := sum_prime_inv_pred2_sub_inv_le (A := A) (B := B) (by lia)
    have hw_le_A : w ≤ (A : ℝ) := Nat.le_ceil w
    have hB_lt_z1 : (B : ℝ) < z₁ := by
      by_contra hge; push Not at hge
      have hc := Nat.ceil_le.mpr hge; dsimp [B] at hc; lia
    have hll_le : Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) ≤
        Real.log (Real.log z₁ / Real.log w) := by
      refine Real.log_le_log (div_pos (Real.log_pos (by exact_mod_cast (by lia : 1 < B)))
        (Real.log_pos (by exact_mod_cast (by lia : 1 < A)))) ?_
      exact div_le_div₀ (Real.log_pos (by linarith)).le
        (Real.log_le_log (by exact_mod_cast (by lia : 0 < B)) hB_lt_z1.le)
        (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hw_le_A)
    have hlog_99 : (22 : ℝ) ≤ Real.log 9989999998 :=
      log_ge_nat_of_pow (k := 22) (a := 9989999998) (by norm_num) (by norm_num)
    have hL0 : (22 : ℝ) ≤ Real.log ((A - H₁ - 1 : ℕ) : ℝ) :=
      hlog_99.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by lia : 9989999998 ≤ A - H₁ - 1)))
    have hLB : (22 : ℝ) ≤ Real.log (B : ℝ) :=
      hlog_99.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by lia : 9989999998 ≤ B)))
    have hLA : (22 : ℝ) ≤ Real.log (A : ℝ) :=
      hlog_99.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by lia : 9989999998 ≤ A)))
    have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by lia)
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by lia)
    have hH1_pos : (0 : ℝ) < (H₁ : ℝ) := Nat.cast_pos.mpr (by dsimp [H₁]; lia)
    have hH2_pos : (0 : ℝ) < (H₂ : ℝ) := Nat.cast_pos.mpr (by dsimp [H₂]; lia)
    have hA0_pos : (0 : ℝ) < ((A - H₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
    have hE_A0 : E_rel_psi1 ((A - H₁ : ℕ) : ℝ) ≤ 4 / 1000000 := by
      refine (E_rel_psi1_anti (by norm_num : (0 : ℝ) < 9989999999)
        (by exact_mod_cast hA0_ge)).trans ?_
      unfold E_rel_psi1
      have hs : (99949 : ℝ) ≤ Real.sqrt 9989999999 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have r1 : (9989999999 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 99949 := by
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div]; exact inv_anti₀ (by norm_num) hs
      have r2 : (9989999999 : ℝ) ^ (-1 : ℝ) = 1 / 9989999999 := by rw [Real.rpow_neg_one, one_div]
      have r3 : (9989999999 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 9989999999 := by
        rw [Real.rpow_neg (by norm_num), one_div]; refine inv_anti₀ (by norm_num) ?_
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 9989999999) (by norm_num : (1 : ℝ) ≤ 3 / 2)
      linarith
    have hE_B : E_rel_psi1 (B : ℝ) ≤ 4 / 1000000 :=
      (E_rel_psi1_anti (by positivity) (by exact_mod_cast (by lia : A - H₁ ≤ B))).trans hE_A0
    have hp1 : ((H₁ : ℝ) / (2 * ((A - H₁ : ℕ) : ℝ))) / Real.log ((A - H₁ - 1 : ℕ) : ℝ) ≤ 25 / 1000000 := by
      have hrat : (H₁ : ℝ) / (2 * ((A - H₁ : ℕ) : ℝ)) ≤ 1 / 1998 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast (show H₁ * 1998 ≤ 1 * (2 * (A - H₁)) by dsimp [H₁]; lia)
      exact (div_le_div₀ (by norm_num) hrat (by norm_num) hL0).trans (by norm_num)
    have hp2 : 1 / ((A : ℝ) * Real.log (A : ℝ)) ≤ 1 / 1000000 := by
      refine (one_div_le_one_div_of_le (a := (10 : ℝ) ^ (10 : ℕ) * 22) (by norm_num) ?_).trans (by norm_num)
      exact mul_le_mul (by exact_mod_cast hA_ge : (10 ^ 10 : ℝ) ≤ A) hLA (by norm_num) (by positivity)
    have hp3 : ((H₂ : ℝ) / (2 * (B : ℝ))) / Real.log (B : ℝ) ≤ 25 / 1000000 := by
      have hrat : (H₂ : ℝ) / (2 * (B : ℝ)) ≤ 1 / 2000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast (show H₂ * 2000 ≤ 1 * (2 * B) by dsimp [H₂]; lia)
      exact (div_le_div₀ (by norm_num) hrat (by norm_num) hLB).trans (by norm_num)
    have hp4 : E_rel_psi1 ((A - H₁ : ℕ) : ℝ) *
        ((((A - H₁ : ℕ) : ℝ) + (A : ℝ)) / ((H₁ : ℝ) * Real.log ((A - H₁ - 1 : ℕ) : ℝ))) ≤ 365 / 1000000 := by
      have hrat : (((A - H₁ : ℕ) : ℝ) + (A : ℝ)) / (H₁ : ℝ) ≤ 2000 := by
        rw [div_le_iff₀ (by positivity)]
        exact_mod_cast (show A - H₁ + A ≤ 2000 * H₁ by dsimp [H₁]; lia)
      have hd : (((A - H₁ : ℕ) : ℝ) + (A : ℝ)) / ((H₁ : ℝ) * Real.log ((A - H₁ - 1 : ℕ) : ℝ)) ≤ 2000 / 22 := by
        rw [← div_div]; exact div_le_div₀ (by norm_num) hrat (by norm_num) hL0
      exact (mul_le_mul hE_A0 hd (by positivity) (by norm_num)).trans (by norm_num)
    have hp5 : E_rel_psi1 (B : ℝ) *
        ((2 * (B : ℝ) + (H₂ : ℝ)) / ((H₂ : ℝ) * Real.log (B : ℝ))) ≤ 365 / 1000000 := by
      have hrat : (2 * (B : ℝ) + (H₂ : ℝ)) / (H₂ : ℝ) ≤ 2002 := by
        rw [div_le_iff₀ (by positivity)]
        exact_mod_cast (show 2 * B + H₂ ≤ 2002 * H₂ by dsimp [H₂]; lia)
      have hd : (2 * (B : ℝ) + (H₂ : ℝ)) / ((H₂ : ℝ) * Real.log (B : ℝ)) ≤ 2002 / 22 := by
        rw [← div_div]; exact div_le_div₀ (by norm_num) hrat (by norm_num) hLB
      exact (mul_le_mul hE_B hd (by positivity) (by norm_num)).trans (by norm_num)
    have hp6 : (4 * ((A : ℝ) / ((A - H₁ : ℕ) : ℝ)) * E_rel_psi1 ((A - H₁ : ℕ) : ℝ)) /
        Real.log ((A - H₁ - 1 : ℕ) : ℝ) ≤ 2 / 1000000 := by
      have hrat : (A : ℝ) / ((A - H₁ : ℕ) : ℝ) ≤ 1000 / 998 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast (show A * 998 ≤ 1000 * (A - H₁) by dsimp [H₁]; lia)
      have hnum : 4 * ((A : ℝ) / ((A - H₁ : ℕ) : ℝ)) * E_rel_psi1 ((A - H₁ : ℕ) : ℝ) ≤
          4 * (1000 / 998) * (4 / 1000000) := by
        nlinarith [show 0 ≤ E_rel_psi1 ((A - H₁ : ℕ) : ℝ) by unfold E_rel_psi1; positivity]
      exact (div_le_div₀ (by norm_num) hnum (by norm_num) hL0).trans (by norm_num)
    have hp7 : (4 * (((B + H₂ : ℕ) : ℝ) / (B : ℝ)) * E_rel_psi1 (B : ℝ)) / Real.log (B : ℝ) ≤
        2 / 1000000 := by
      have hrat : ((B + H₂ : ℕ) : ℝ) / (B : ℝ) ≤ 1001 / 1000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast (show (B + H₂) * 1000 ≤ 1001 * B by dsimp [H₂]; lia)
      have hnum : 4 * (((B + H₂ : ℕ) : ℝ) / (B : ℝ)) * E_rel_psi1 (B : ℝ) ≤
          4 * (1001 / 1000) * (4 / 1000000) := by
        nlinarith [show 0 ≤ E_rel_psi1 (B : ℝ) by unfold E_rel_psi1; positivity]
      exact (div_le_div₀ (by norm_num) hnum (by norm_num) hLB).trans (by norm_num)
    have hp8 : (6 * ((3 / 10 : ℝ) + 25 / Real.sqrt ((A - H₁ : ℕ) : ℝ) + 24 / ((A - H₁ : ℕ) : ℝ))) /
        (Real.sqrt ((A - H₁ - 2 : ℕ) : ℝ) * Real.log ((A - H₁ - 1 : ℕ) : ℝ)) ≤ 2 / 1000000 := by
      have hs1 : (99949 : ℝ) ≤ Real.sqrt ((A - H₁ : ℕ) : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (by lia : 99949 ^ 2 ≤ A - H₁)
      have hs2 : (99949 : ℝ) ≤ Real.sqrt ((A - H₁ - 2 : ℕ) : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (by lia : 99949 ^ 2 ≤ A - H₁ - 2)
      have hnum : 6 * ((3 / 10 : ℝ) + 25 / Real.sqrt ((A - H₁ : ℕ) : ℝ) + 24 / ((A - H₁ : ℕ) : ℝ)) ≤ 2 := by
        have d1 : 25 / Real.sqrt ((A - H₁ : ℕ) : ℝ) ≤ 25 / 99949 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs1
        have d2 : 24 / ((A - H₁ : ℕ) : ℝ) ≤ 24 / 9989999999 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hA0_ge)
        linarith
      exact (div_le_div₀ (by norm_num) hnum (by norm_num)
        (mul_le_mul hs2 hL0 (by norm_num) (by positivity))).trans (by norm_num)
    have hp9 : 2 / ((A : ℝ) - 2) ≤ 1 / 1000000 := by
      refine (div_le_div_of_nonneg_left zero_le_two (by norm_num : (0 : ℝ) < 9999999998) ?_).trans (by norm_num)
      have : (10 ^ 10 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge
      linarith
    linarith
  · have hemp : Finset.Ico (Nat.ceil w) (Nat.ceil z₁) = ∅ := by
      ext p; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; lia
    rw [hemp, Finset.filter_empty, Finset.sum_empty]
    have hll_nn : 0 ≤ Real.log (Real.log z₁ / Real.log w) :=
      Real.log_nonneg ((one_le_div (Real.log_pos (by linarith))).mpr
        (Real.log_le_log (by linarith) hwz))
    linarith

/-- Asymmetric tent bound from `202500` to `y ≥ 10 ^ 20` (`≤ 6 / 1000 = 0.006`). -/
private lemma sum_prime_inv_pred2_202500_to_large (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {y : ℕ} (hy : 10 ^ 20 ≤ y) :
    ∑ p ∈ (Finset.Ico 202500 y).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
      Real.log (Real.log (y : ℝ) / Real.log 202500) + 6 / 1000 := by
  set A : ℕ := 202500
  set B : ℕ := y - 1
  have hAB : A ≤ B := by dsimp [A, B]; lia
  have hico_eq : Finset.Ico 202500 y = Finset.Icc A B := by
    ext p; simp only [Finset.mem_Ico, Finset.mem_Icc, A, B]; lia
  rw [hico_eq]
  set H₁ : ℕ := 6982
  set H₂ : ℕ := B / 10000
  have hA0_eq : A - H₁ = 195518 := by norm_num [A, H₁]
  have hA0_sub1 : A - H₁ - 1 = 195517 := by norm_num [A, H₁]
  have hA0_sub2 : A - H₁ - 2 = 195516 := by norm_num [A, H₁]
  have hexp11 : Real.exp 11 ≤ ((A - H₁ - 1 : ℕ) : ℝ) := by
    rw [hA0_sub1]
    have he1 : Real.exp 1 ≤ 2718282 / 1000000 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp 11 = (Real.exp 1) ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (2718282 / 1000000 : ℝ) ^ 11 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 11
      _ ≤ ((195517 : ℕ) : ℝ) := by norm_num
  have htent := sum_prime_inv_Icc_tent_le hRH (A := A) (B := B) (H₁ := H₁) (H₂ := H₂)
    (by norm_num [H₁]) (by norm_num [A, H₁]) hAB (by dsimp [H₂, B]; lia) hexp11
  rw [hA0_sub2, hA0_sub1, hA0_eq] at htent
  have hsh2 := sum_prime_inv_pred2_sub_inv_le (A := A) (B := B) (by norm_num [A])
  have hll_le : Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) ≤
      Real.log (Real.log (y : ℝ) / Real.log 202500) := by
    refine Real.log_le_log (div_pos (Real.log_pos (by exact_mod_cast (by lia : 1 < B)))
      (Real.log_pos (by norm_num [A]))) ?_
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast (by lia : 0 < B)) (by exact_mod_cast (by lia : B ≤ y)))
      (Real.log_pos (by norm_num [A])).le
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by lia)
  have hH2_pos : (0 : ℝ) < (H₂ : ℝ) := Nat.cast_pos.mpr (by dsimp [H₂, B]; lia)
  have hL0 : (1218 / 100 : ℝ) ≤ Real.log ((195517 : ℕ) : ℝ) := by
    push_cast
    calc (1218 / 100 : ℝ) = ((12 : ℕ) : ℝ) + 18 / 100 := by norm_num
      _ ≤ Real.log 195517 :=
        log_ge_nat_add_small (k := 12) (r := 18 / 100) (a := 195517) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
  have hLA : (1221 / 100 : ℝ) ≤ Real.log (A : ℝ) := by
    dsimp [A]
    calc (1221 / 100 : ℝ) = ((12 : ℕ) : ℝ) + 21 / 100 := by norm_num
      _ ≤ Real.log 202500 :=
        log_ge_nat_add_small (k := 12) (r := 21 / 100) (a := 202500) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
  have hLB : (45 : ℝ) ≤ Real.log (B : ℝ) := by
    have h1 : (45 : ℝ) ≤ Real.log ((10 ^ 20 - 1 : ℕ) : ℝ) :=
      log_ge_nat_of_pow (k := 45) (a := ((10 ^ 20 - 1 : ℕ) : ℝ)) (by norm_num) (by norm_num)
    exact h1.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by lia : 10 ^ 20 - 1 ≤ B)))
  have hE_A0 : E_rel_psi1 ((195518 : ℕ) : ℝ) ≤ 807 / 1000000 := by
    push_cast; unfold E_rel_psi1
    have hs : (442 : ℝ) ≤ Real.sqrt 195518 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have r1 : (195518 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 442 := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div]; exact inv_anti₀ (by norm_num) hs
    have r2 : (195518 : ℝ) ^ (-1 : ℝ) = 1 / 195518 := by rw [Real.rpow_neg_one, one_div]
    have r3 : (195518 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (1 / 195518) * (1 / 442) := by
      rw [show -(3 / 2 : ℝ) = (-1 : ℝ) + -(1 / 2 : ℝ) by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 195518), r2]
      exact mul_le_mul_of_nonneg_left r1 (by norm_num)
    linarith
  have hE_B : E_rel_psi1 (B : ℝ) ≤ 1 / 1000000000 := by
    refine (E_rel_psi1_anti (by norm_num : (0 : ℝ) < (10 ^ 20 - 1 : ℕ))
      (by exact_mod_cast (by lia : 10 ^ 20 - 1 ≤ B))).trans ?_
    unfold E_rel_psi1
    have hs : (9999999999 : ℝ) ≤ Real.sqrt ((10 ^ 20 - 1 : ℕ) : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have r1 : (((10 ^ 20 - 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ 1 / 9999999999 := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div]; exact inv_anti₀ (by norm_num) hs
    have hbig : (10 ^ 19 : ℝ) ≤ ((10 ^ 20 - 1 : ℕ) : ℝ) := by norm_num
    have r2 : (((10 ^ 20 - 1 : ℕ) : ℝ)) ^ (-1 : ℝ) ≤ 1 / (10 ^ 19 : ℝ) := by
      rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hbig
    have r3 : (((10 ^ 20 - 1 : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ)) ≤ 1 / (10 ^ 19 : ℝ) := by
      rw [Real.rpow_neg (by norm_num), one_div]; refine inv_anti₀ (by norm_num) ?_
      have hN1 : (1 : ℝ) ≤ ((10 ^ 20 - 1 : ℕ) : ℝ) := by norm_num
      have hrp1 : (((10 ^ 20 - 1 : ℕ) : ℝ)) ≤ (((10 ^ 20 - 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) := by
        simpa using (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) ≤ 3 / 2))
      exact hbig.trans hrp1
    linarith
  have hp1 : ((H₁ : ℝ) / (2 * ((195518 : ℕ) : ℝ))) / Real.log ((195517 : ℕ) : ℝ) ≤ 147 / 100000 := by
    have hnum : (H₁ : ℝ) / (2 * ((195518 : ℕ) : ℝ)) = 6982 / (2 * 195518) := by norm_num [H₁]
    rw [hnum]
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL0).trans (by norm_num)
  have hp2 : 1 / ((A : ℝ) * Real.log (A : ℝ)) ≤ 1 / 1000000 := by
    refine (one_div_le_one_div_of_le (a := 202500 * (1221 / 100)) (by norm_num) ?_).trans (by norm_num)
    exact mul_le_mul (by norm_num [A] : (202500 : ℝ) ≤ A) hLA (by norm_num) (by positivity)
  have hp3 : ((H₂ : ℝ) / (2 * (B : ℝ))) / Real.log (B : ℝ) ≤ 2 / 1000000 := by
    have hrat : (H₂ : ℝ) / (2 * (B : ℝ)) ≤ 1 / 20000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast (show H₂ * 20000 ≤ 1 * (2 * B) by dsimp [H₂]; lia)
    exact (div_le_div₀ (by norm_num) hrat (by norm_num) hLB).trans (by norm_num)
  have hp4 : E_rel_psi1 ((195518 : ℕ) : ℝ) *
      ((((195518 : ℕ) : ℝ) + (A : ℝ)) / ((H₁ : ℝ) * Real.log ((195517 : ℕ) : ℝ))) ≤ 378 / 100000 := by
    have hd : (((195518 : ℕ) : ℝ) + (A : ℝ)) / ((H₁ : ℝ) * Real.log ((195517 : ℕ) : ℝ)) ≤
        (398018 / 6982) / (1218 / 100) := by
      rw [← div_div]; exact div_le_div₀ (by norm_num) (by norm_num [A, H₁]) (by norm_num) hL0
    exact (mul_le_mul hE_A0 hd (by positivity) (by norm_num)).trans (by norm_num)
  have hp5 : E_rel_psi1 (B : ℝ) *
      ((2 * (B : ℝ) + (H₂ : ℝ)) / ((H₂ : ℝ) * Real.log (B : ℝ))) ≤ 1 / 1000000 := by
    have hrat : (2 * (B : ℝ) + (H₂ : ℝ)) / (H₂ : ℝ) ≤ 20002 := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (show 2 * B + H₂ ≤ 20002 * H₂ by dsimp [H₂]; lia)
    have hd : (2 * (B : ℝ) + (H₂ : ℝ)) / ((H₂ : ℝ) * Real.log (B : ℝ)) ≤ 20002 / 45 := by
      rw [← div_div]; exact div_le_div₀ (by norm_num) hrat (by norm_num) hLB
    exact (mul_le_mul hE_B hd (by positivity) (by norm_num)).trans (by norm_num)
  have hp6 : (4 * ((A : ℝ) / ((195518 : ℕ) : ℝ)) * E_rel_psi1 ((195518 : ℕ) : ℝ)) /
      Real.log ((195517 : ℕ) : ℝ) ≤ 28 / 100000 := by
    have hnum : 4 * ((A : ℝ) / ((195518 : ℕ) : ℝ)) * E_rel_psi1 ((195518 : ℕ) : ℝ) ≤
        4 * (202500 / 195518) * (807 / 1000000) := by
      have hratio : (A : ℝ) / ((195518 : ℕ) : ℝ) = 202500 / 195518 := by norm_num [A]
      rw [hratio]; linarith only [hE_A0]
    exact (div_le_div₀ (by norm_num) hnum (by norm_num) hL0).trans (by norm_num)
  have hp7 : (4 * (((B + H₂ : ℕ) : ℝ) / (B : ℝ)) * E_rel_psi1 (B : ℝ)) / Real.log (B : ℝ) ≤
      1 / 1000000 := by
    have hrat : ((B + H₂ : ℕ) : ℝ) / (B : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (show B + H₂ ≤ 2 * B by dsimp [H₂]; lia)
    have hnum : 4 * (((B + H₂ : ℕ) : ℝ) / (B : ℝ)) * E_rel_psi1 (B : ℝ) ≤ 8 * (1 / 1000000000) := by
      have hEB_nn : 0 ≤ E_rel_psi1 (B : ℝ) := by unfold E_rel_psi1; positivity
      have hrat_nn : 0 ≤ ((B + H₂ : ℕ) : ℝ) / (B : ℝ) := by positivity
      nlinarith only [hrat, hE_B, hEB_nn, hrat_nn]
    exact (div_le_div₀ (by norm_num) hnum (by norm_num) hLB).trans (by norm_num)
  have hp8 : (6 * ((3 / 10 : ℝ) + 25 / Real.sqrt ((195518 : ℕ) : ℝ) + 24 / ((195518 : ℕ) : ℝ))) /
      (Real.sqrt ((195516 : ℕ) : ℝ) * Real.log ((195517 : ℕ) : ℝ)) ≤ 41 / 100000 := by
    have hs1 : (442 : ℝ) ≤ Real.sqrt ((195518 : ℕ) : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hs2 : (442 : ℝ) ≤ Real.sqrt ((195516 : ℕ) : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hnum : 6 * ((3 / 10 : ℝ) + 25 / Real.sqrt ((195518 : ℕ) : ℝ) + 24 / ((195518 : ℕ) : ℝ)) ≤
        6 * ((3 / 10 : ℝ) + 25 / 442 + 24 / 195518) := by
      have d1 : 25 / Real.sqrt ((195518 : ℕ) : ℝ) ≤ 25 / 442 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs1
      push_cast; linarith
    exact (div_le_div₀ (by norm_num) hnum (by norm_num)
      (mul_le_mul hs2 hL0 (by norm_num) (by positivity))).trans (by norm_num)
  have hp9 : 2 / ((A : ℝ) - 2) ≤ 2 / 100000 := by norm_num [A]
  linarith

/-! ### Certified Finite Excursion Tables on `[29, 202500]` -/

private def SCALE12 : ℕ := 1000000000000

private def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

private lemma ceilDiv_ge {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  unfold ceilDiv
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  have hnat : a ≤ ((a + b - 1) / b) * b := by
    have hsub : a + b - 1 + 1 = a + b := by lia
    nlinarith [mul_comm b ((a + b - 1) / b)]
  exact_mod_cast hnat

private lemma floorDiv_le {a b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private def expHiScaled (u : ℕ) : ℕ :=
  let t := ceilDiv u 32
  let p1 := t
  let p2 := ceilDiv (p1 * t) SCALE12
  let p3 := ceilDiv (p2 * t) SCALE12
  let p4 := ceilDiv (p3 * t) SCALE12
  let p5 := ceilDiv (p4 * t) SCALE12
  let p6 := ceilDiv (p5 * t) SCALE12
  let p7 := ceilDiv (p6 * t) SCALE12
  let p8 := ceilDiv (p7 * t) SCALE12
  let y0 := SCALE12 + p1 + ceilDiv p2 2 + ceilDiv p3 6 + ceilDiv p4 24 +
    ceilDiv p5 120 + ceilDiv p6 720 + ceilDiv p7 5040 + ceilDiv (p8 * 9) 322560
  let y1 := ceilDiv (y0 * y0) SCALE12
  let y2 := ceilDiv (y1 * y1) SCALE12
  let y3 := ceilDiv (y2 * y2) SCALE12
  let y4 := ceilDiv (y3 * y3) SCALE12
  ceilDiv (y4 * y4) SCALE12

private def expLoScaled (u : ℕ) : ℕ :=
  let t := u / 32
  let p1 := t
  let p2 := (p1 * t) / SCALE12
  let p3 := (p2 * t) / SCALE12
  let p4 := (p3 * t) / SCALE12
  let p5 := (p4 * t) / SCALE12
  let p6 := (p5 * t) / SCALE12
  let p7 := (p6 * t) / SCALE12
  let y0 := SCALE12 + p1 + p2 / 2 + p3 / 6 + p4 / 24 + p5 / 120 + p6 / 720 + p7 / 5040
  let y1 := (y0 * y0) / SCALE12
  let y2 := (y1 * y1) / SCALE12
  let y3 := (y2 * y2) / SCALE12
  let y4 := (y3 * y3) / SCALE12
  (y4 * y4) / SCALE12

private lemma sq_ceil_step {r : ℝ} {y : ℕ} (hr0 : 0 ≤ r) (hry : r ≤ (y : ℝ) / (SCALE12 : ℝ)) :
    r * r ≤ (ceilDiv (y * y) SCALE12 : ℝ) / (SCALE12 : ℝ) := by
  have hS : (0 : ℝ) < (SCALE12 : ℝ) := by norm_num [SCALE12]
  calc r * r ≤ ((y : ℝ) / (SCALE12 : ℝ)) * ((y : ℝ) / (SCALE12 : ℝ)) :=
        mul_le_mul hry hry hr0 (by positivity)
    _ = (((y * y : ℕ) : ℝ) / (SCALE12 : ℝ)) / (SCALE12 : ℝ) := by push_cast; ring
    _ ≤ (ceilDiv (y * y) SCALE12 : ℝ) / (SCALE12 : ℝ) :=
        div_le_div_of_nonneg_right (ceilDiv_ge (by norm_num [SCALE12])) hS.le

private lemma sq_floor_step {r : ℝ} {y : ℕ} (hry : (y : ℝ) / (SCALE12 : ℝ) ≤ r) :
    ((y * y / SCALE12 : ℕ) : ℝ) / (SCALE12 : ℝ) ≤ r * r := by
  have hS : (0 : ℝ) < (SCALE12 : ℝ) := by norm_num [SCALE12]
  calc ((y * y / SCALE12 : ℕ) : ℝ) / (SCALE12 : ℝ)
      ≤ (((y * y : ℕ) : ℝ) / (SCALE12 : ℝ)) / (SCALE12 : ℝ) :=
        div_le_div_of_nonneg_right (floorDiv_le (by norm_num [SCALE12])) hS.le
    _ = ((y : ℝ) / (SCALE12 : ℝ)) * ((y : ℝ) / (SCALE12 : ℝ)) := by push_cast; ring
    _ ≤ r * r := mul_le_mul hry hry (by positivity) ((by positivity : 0 ≤ (y : ℝ) / (SCALE12 : ℝ)).trans hry)

private lemma expHiScaled_ge {u : ℕ} (hu : u ≤ 16 * SCALE12) :
    Real.exp ((u : ℝ) / (SCALE12 : ℝ)) ≤ (expHiScaled u : ℝ) / (SCALE12 : ℝ) := by
  have hS_pos : (0 : ℝ) < (SCALE12 : ℝ) := by norm_num [SCALE12]
  have hS_gt : 0 < SCALE12 := by norm_num [SCALE12]
  set t := ceilDiv u 32
  have ht_le : t ≤ 500000000000 := by dsimp [t, ceilDiv, SCALE12] at hu ⊢; lia
  set z : ℝ := (t : ℝ) / (SCALE12 : ℝ)
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hz_half : z ≤ 1 / 2 := by
    dsimp [z]; rw [div_le_iff₀ hS_pos]
    have : (t : ℝ) ≤ 500000000000 := by exact_mod_cast ht_le
    norm_num [SCALE12] at *; linarith
  have hu_le_z : ((u : ℝ) / (SCALE12 : ℝ)) / 32 ≤ z := by
    dsimp [z, t]
    rw [div_div, mul_comm (SCALE12 : ℝ) 32, ← div_div]
    exact div_le_div_of_nonneg_right (ceilDiv_ge (by norm_num)) hS_pos.le
  set p1 := t
  set p2 := ceilDiv (p1 * t) SCALE12
  set p3 := ceilDiv (p2 * t) SCALE12
  set p4 := ceilDiv (p3 * t) SCALE12
  set p5 := ceilDiv (p4 * t) SCALE12
  set p6 := ceilDiv (p5 * t) SCALE12
  set p7 := ceilDiv (p6 * t) SCALE12
  set p8 := ceilDiv (p7 * t) SCALE12
  have mul_step : ∀ {k pk : ℕ}, z ^ k ≤ (pk : ℝ) / (SCALE12 : ℝ) →
      z ^ (k + 1) ≤ (ceilDiv (pk * t) SCALE12 : ℝ) / (SCALE12 : ℝ) := by
    intro k pk hk
    rw [pow_succ]
    calc z ^ k * z ≤ ((pk : ℝ) / (SCALE12 : ℝ)) * ((t : ℝ) / (SCALE12 : ℝ)) :=
          mul_le_mul hk le_rfl hz0 (by positivity)
      _ = (((pk * t : ℕ) : ℝ) / (SCALE12 : ℝ)) / (SCALE12 : ℝ) := by push_cast; ring
      _ ≤ (ceilDiv (pk * t) SCALE12 : ℝ) / (SCALE12 : ℝ) :=
          div_le_div_of_nonneg_right (ceilDiv_ge hS_gt) hS_pos.le
  have hp1 : z ^ 1 ≤ (p1 : ℝ) / (SCALE12 : ℝ) := by simp [z, p1]
  have hp2 : z ^ 2 ≤ (p2 : ℝ) / (SCALE12 : ℝ) := mul_step hp1
  have hp3 : z ^ 3 ≤ (p3 : ℝ) / (SCALE12 : ℝ) := mul_step hp2
  have hp4 : z ^ 4 ≤ (p4 : ℝ) / (SCALE12 : ℝ) := mul_step hp3
  have hp5 : z ^ 5 ≤ (p5 : ℝ) / (SCALE12 : ℝ) := mul_step hp4
  have hp6 : z ^ 6 ≤ (p6 : ℝ) / (SCALE12 : ℝ) := mul_step hp5
  have hp7 : z ^ 7 ≤ (p7 : ℝ) / (SCALE12 : ℝ) := mul_step hp6
  have hp8 : z ^ 8 ≤ (p8 : ℝ) / (SCALE12 : ℝ) := mul_step hp7
  have hexp_b := Real.exp_bound (x := z) (by rw [abs_of_nonneg hz0]; linarith) (n := 8) (by norm_num)
  rw [abs_of_nonneg hz0] at hexp_b
  have hsum8 : Real.exp z ≤ 1 + z ^ 1 + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 +
      z ^ 5 / 120 + z ^ 6 / 720 + z ^ 7 / 5040 + z ^ 8 * (9 / 322560) := by
    have h1 := (abs_le.mp hexp_b).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h1
    linarith
  set y0 := SCALE12 + p1 + ceilDiv p2 2 + ceilDiv p3 6 + ceilDiv p4 24 +
    ceilDiv p5 120 + ceilDiv p6 720 + ceilDiv p7 5040 + ceilDiv (p8 * 9) 322560
  have hy0 : Real.exp (((u : ℝ) / (SCALE12 : ℝ)) / 32) ≤ (y0 : ℝ) / (SCALE12 : ℝ) := by
    refine (Real.exp_le_exp.mpr hu_le_z).trans (hsum8.trans ?_)
    have d_step : ∀ {pk d : ℕ} {zk : ℝ}, 0 < d → zk ≤ (pk : ℝ) / (SCALE12 : ℝ) →
        zk / (d : ℝ) ≤ (ceilDiv pk d : ℝ) / (SCALE12 : ℝ) := by
      intro pk d zk hd hzk
      calc zk / (d : ℝ) ≤ ((pk : ℝ) / (SCALE12 : ℝ)) / (d : ℝ) :=
            div_le_div_of_nonneg_right hzk (Nat.cast_nonneg d)
        _ = ((pk : ℝ) / (d : ℝ)) / (SCALE12 : ℝ) := by ring
        _ ≤ (ceilDiv pk d : ℝ) / (SCALE12 : ℝ) :=
            div_le_div_of_nonneg_right (ceilDiv_ge hd) hS_pos.le
    have c2 := d_step (by norm_num : 0 < 2) hp2
    have c3 := d_step (by norm_num : 0 < 6) hp3
    have c4 := d_step (by norm_num : 0 < 24) hp4
    have c5 := d_step (by norm_num : 0 < 120) hp5
    have c6 := d_step (by norm_num : 0 < 720) hp6
    have c7 := d_step (by norm_num : 0 < 5040) hp7
    have c8 : z ^ 8 * (9 / 322560) ≤ (ceilDiv (p8 * 9) 322560 : ℝ) / (SCALE12 : ℝ) := by
      calc z ^ 8 * (9 / 322560) ≤ ((p8 : ℝ) / (SCALE12 : ℝ)) * (9 / 322560) :=
            mul_le_mul_of_nonneg_right hp8 (by norm_num)
        _ = (((p8 * 9 : ℕ) : ℝ) / 322560) / (SCALE12 : ℝ) := by push_cast; ring
        _ ≤ (ceilDiv (p8 * 9) 322560 : ℝ) / (SCALE12 : ℝ) :=
            div_le_div_of_nonneg_right (ceilDiv_ge (by norm_num)) hS_pos.le
    dsimp [y0]; push_cast
    rw [add_div, add_div, add_div, add_div, add_div, add_div, add_div, add_div, div_self hS_pos.ne']
    linarith
  set x := (u : ℝ) / (SCALE12 : ℝ)
  set y1 := ceilDiv (y0 * y0) SCALE12
  set y2 := ceilDiv (y1 * y1) SCALE12
  set y3 := ceilDiv (y2 * y2) SCALE12
  set y4 := ceilDiv (y3 * y3) SCALE12
  have hy1 : Real.exp (x / 16) ≤ (y1 : ℝ) / (SCALE12 : ℝ) := by
    rw [show x / 16 = x / 32 + x / 32 by ring, Real.exp_add]
    exact sq_ceil_step (Real.exp_pos _).le hy0
  have hy2 : Real.exp (x / 8) ≤ (y2 : ℝ) / (SCALE12 : ℝ) := by
    rw [show x / 8 = x / 16 + x / 16 by ring, Real.exp_add]
    exact sq_ceil_step (Real.exp_pos _).le hy1
  have hy3 : Real.exp (x / 4) ≤ (y3 : ℝ) / (SCALE12 : ℝ) := by
    rw [show x / 4 = x / 8 + x / 8 by ring, Real.exp_add]
    exact sq_ceil_step (Real.exp_pos _).le hy2
  have hy4 : Real.exp (x / 2) ≤ (y4 : ℝ) / (SCALE12 : ℝ) := by
    rw [show x / 2 = x / 4 + x / 4 by ring, Real.exp_add]
    exact sq_ceil_step (Real.exp_pos _).le hy3
  unfold expHiScaled
  rw [show x = x / 2 + x / 2 by ring, Real.exp_add]
  exact sq_ceil_step (Real.exp_pos _).le hy4

private lemma expLoScaled_le (u : ℕ) :
    (expLoScaled u : ℝ) / (SCALE12 : ℝ) ≤ Real.exp ((u : ℝ) / (SCALE12 : ℝ)) := by
  have hS_pos : (0 : ℝ) < (SCALE12 : ℝ) := by norm_num [SCALE12]
  have hS_gt : 0 < SCALE12 := by norm_num [SCALE12]
  set t := u / 32
  set z : ℝ := (t : ℝ) / (SCALE12 : ℝ)
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hz_le : z ≤ ((u : ℝ) / (SCALE12 : ℝ)) / 32 := by
    dsimp [z, t]
    rw [div_div, mul_comm (SCALE12 : ℝ) 32, ← div_div]
    exact div_le_div_of_nonneg_right (floorDiv_le (by norm_num)) hS_pos.le
  set p1 := t
  set p2 := (p1 * t) / SCALE12
  set p3 := (p2 * t) / SCALE12
  set p4 := (p3 * t) / SCALE12
  set p5 := (p4 * t) / SCALE12
  set p6 := (p5 * t) / SCALE12
  set p7 := (p6 * t) / SCALE12
  have mul_step : ∀ {k pk : ℕ}, (pk : ℝ) / (SCALE12 : ℝ) ≤ z ^ k →
      ((pk * t / SCALE12 : ℕ) : ℝ) / (SCALE12 : ℝ) ≤ z ^ (k + 1) := by
    intro k pk hk
    rw [pow_succ]
    calc ((pk * t / SCALE12 : ℕ) : ℝ) / (SCALE12 : ℝ)
        ≤ (((pk * t : ℕ) : ℝ) / (SCALE12 : ℝ)) / (SCALE12 : ℝ) :=
          div_le_div_of_nonneg_right (floorDiv_le hS_gt) hS_pos.le
      _ = ((pk : ℝ) / (SCALE12 : ℝ)) * ((t : ℝ) / (SCALE12 : ℝ)) := by push_cast; ring
      _ ≤ z ^ k * z := mul_le_mul hk le_rfl hz0 (pow_nonneg hz0 k)
  have hp1 : (p1 : ℝ) / (SCALE12 : ℝ) ≤ z ^ 1 := by simp [z, p1]
  have hp2 : (p2 : ℝ) / (SCALE12 : ℝ) ≤ z ^ 2 := mul_step hp1
  have hp3 : (p3 : ℝ) / (SCALE12 : ℝ) ≤ z ^ 3 := mul_step hp2
  have hp4 : (p4 : ℝ) / (SCALE12 : ℝ) ≤ z ^ 4 := mul_step hp3
  have hp5 : (p5 : ℝ) / (SCALE12 : ℝ) ≤ z ^ 5 := mul_step hp4
  have hp6 : (p6 : ℝ) / (SCALE12 : ℝ) ≤ z ^ 6 := mul_step hp5
  have hp7 : (p7 : ℝ) / (SCALE12 : ℝ) ≤ z ^ 7 := mul_step hp6
  have hsum8 := Real.sum_le_exp_of_nonneg hz0 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at hsum8
  set y0 := SCALE12 + p1 + p2 / 2 + p3 / 6 + p4 / 24 + p5 / 120 + p6 / 720 + p7 / 5040
  have hy0 : (y0 : ℝ) / (SCALE12 : ℝ) ≤ Real.exp (((u : ℝ) / (SCALE12 : ℝ)) / 32) := by
    refine (?_ : (y0 : ℝ) / (SCALE12 : ℝ) ≤ Real.exp z).trans (Real.exp_le_exp.mpr hz_le)
    refine (?_ : (y0 : ℝ) / (SCALE12 : ℝ) ≤
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 + z ^ 6 / 720 + z ^ 7 / 5040).trans hsum8
    have d_step : ∀ {pk d : ℕ} {zk : ℝ}, 0 < d → (pk : ℝ) / (SCALE12 : ℝ) ≤ zk →
        ((pk / d : ℕ) : ℝ) / (SCALE12 : ℝ) ≤ zk / (d : ℝ) := by
      intro pk d zk hd hzk
      calc ((pk / d : ℕ) : ℝ) / (SCALE12 : ℝ)
          ≤ ((pk : ℝ) / (d : ℝ)) / (SCALE12 : ℝ) :=
            div_le_div_of_nonneg_right (floorDiv_le hd) hS_pos.le
        _ = ((pk : ℝ) / (SCALE12 : ℝ)) / (d : ℝ) := by ring
        _ ≤ zk / (d : ℝ) := div_le_div_of_nonneg_right hzk (Nat.cast_nonneg d)
    have c2 := d_step (by norm_num : 0 < 2) hp2
    have c3 := d_step (by norm_num : 0 < 6) hp3
    have c4 := d_step (by norm_num : 0 < 24) hp4
    have c5 := d_step (by norm_num : 0 < 120) hp5
    have c6 := d_step (by norm_num : 0 < 720) hp6
    have c7 := d_step (by norm_num : 0 < 5040) hp7
    dsimp [y0]; push_cast
    rw [add_div, add_div, add_div, add_div, add_div, add_div, add_div, div_self hS_pos.ne']
    linarith [hp1]
  set x := (u : ℝ) / (SCALE12 : ℝ)
  set y1 := (y0 * y0) / SCALE12
  set y2 := (y1 * y1) / SCALE12
  set y3 := (y2 * y2) / SCALE12
  set y4 := (y3 * y3) / SCALE12
  have hy1 : (y1 : ℝ) / (SCALE12 : ℝ) ≤ Real.exp (x / 16) := by
    rw [show x / 16 = x / 32 + x / 32 by ring, Real.exp_add]; exact sq_floor_step hy0
  have hy2 : (y2 : ℝ) / (SCALE12 : ℝ) ≤ Real.exp (x / 8) := by
    rw [show x / 8 = x / 16 + x / 16 by ring, Real.exp_add]; exact sq_floor_step hy1
  have hy3 : (y3 : ℝ) / (SCALE12 : ℝ) ≤ Real.exp (x / 4) := by
    rw [show x / 4 = x / 8 + x / 8 by ring, Real.exp_add]; exact sq_floor_step hy2
  have hy4 : (y4 : ℝ) / (SCALE12 : ℝ) ≤ Real.exp (x / 2) := by
    rw [show x / 2 = x / 4 + x / 4 by ring, Real.exp_add]; exact sq_floor_step hy3
  unfold expLoScaled
  rw [show x = x / 2 + x / 2 by ring, Real.exp_add]; exact sq_floor_step hy4

private def llBoundsOk (n lo hi : ℕ) : Bool :=
  3 ≤ n && lo * 100000 ≤ 16 * SCALE12 &&
    expHiScaled (lo * 100000) ≤ 16 * SCALE12 &&
    expHiScaled (expHiScaled (lo * 100000)) ≤ n * SCALE12 &&
    n * SCALE12 ≤ expLoScaled (expLoScaled (hi * 100000))

private lemma llBoundsOk_sound {n lo hi : ℕ} (h : llBoundsOk n lo hi = true) :
    (lo : ℝ) / 10000000 ≤ Real.log (Real.log (n : ℝ)) ∧
      Real.log (Real.log (n : ℝ)) ≤ (hi : ℝ) / 10000000 := by
  unfold llBoundsOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hn3, hlo1⟩, hlo2⟩, hlo3⟩, hhi⟩
  have hS_pos : (0 : ℝ) < (SCALE12 : ℝ) := by norm_num [SCALE12]
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by lia : 1 < n)
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  constructor
  · set e1 := expHiScaled (lo * 100000)
    have he1 : Real.exp ((lo : ℝ) / 10000000) ≤ (e1 : ℝ) / (SCALE12 : ℝ) := by
      have h1 := expHiScaled_ge hlo1
      have hdiv : ((lo * 100000 : ℕ) : ℝ) / (SCALE12 : ℝ) = (lo : ℝ) / 10000000 := by
        push_cast; norm_num [SCALE12]; ring
      rwa [hdiv] at h1
    have he2 : Real.exp ((e1 : ℝ) / (SCALE12 : ℝ)) ≤ (n : ℝ) := by
      have h2 := expHiScaled_ge hlo2
      have h3 : (expHiScaled e1 : ℝ) / (SCALE12 : ℝ) ≤ (n : ℝ) := by
        rw [div_le_iff₀ hS_pos]; exact_mod_cast hlo3
      exact h2.trans h3
    have hexp2 : Real.exp (Real.exp ((lo : ℝ) / 10000000)) ≤ (n : ℝ) :=
      (Real.exp_le_exp.mpr he1).trans he2
    have hl1 := Real.log_le_log (Real.exp_pos _) hexp2
    rw [Real.log_exp] at hl1
    have hl2 := Real.log_le_log (Real.exp_pos _) hl1
    rwa [Real.log_exp] at hl2
  · set f1 := expLoScaled (hi * 100000)
    have hf1 : (f1 : ℝ) / (SCALE12 : ℝ) ≤ Real.exp ((hi : ℝ) / 10000000) := by
      have h1 := expLoScaled_le (hi * 100000)
      have hdiv : ((hi * 100000 : ℕ) : ℝ) / (SCALE12 : ℝ) = (hi : ℝ) / 10000000 := by
        push_cast; norm_num [SCALE12]; ring
      rwa [hdiv] at h1
    have hf2 : (n : ℝ) ≤ Real.exp ((f1 : ℝ) / (SCALE12 : ℝ)) := by
      have h2 := expLoScaled_le f1
      have h3 : (n : ℝ) ≤ (expLoScaled f1 : ℝ) / (SCALE12 : ℝ) := by
        rw [le_div_iff₀ hS_pos]; exact_mod_cast hhi
      exact h3.trans h2
    have hexp2 : (n : ℝ) ≤ Real.exp (Real.exp ((hi : ℝ) / 10000000)) :=
      hf2.trans (Real.exp_le_exp.mpr hf1)
    have hl1 := Real.log_le_log (by linarith) hexp2
    rw [Real.log_exp] at hl1
    have hl2 := Real.log_le_log hln_pos hl1
    rwa [Real.log_exp] at hl2

private def ps450 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449]

private lemma ps450_ge2 : ps450.all (fun q => decide (2 ≤ q)) = true := by decide

private def isCandFrom (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => if p * p > n then true else (n % p != 0) && isCandFrom n ps

private def isCand450 (n : ℕ) : Bool :=
  2 ≤ n && isCandFrom n ps450

private lemma prime_imp_isCandFrom {p : ℕ} (hp : p.Prime) :
    ∀ (ps : List ℕ), ps.all (fun q => decide (2 ≤ q)) = true → isCandFrom p ps = true
  | [], _ => rfl
  | q :: qs, hq => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hq
    unfold isCandFrom
    split_ifs with hgt
    · rfl
    · rw [Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨fun hmod => ?_, prime_imp_isCandFrom hp qs hq.2⟩
      rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
      · lia
      · nlinarith

private lemma prime_imp_isCand450 {p : ℕ} (hp : p.Prime) : isCand450 p = true := by
  unfold isCand450
  rw [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, prime_imp_isCandFrom hp ps450 ps450_ge2⟩

private def treeFuel : ℕ → (ℕ → ℕ) → ℕ → ℕ
  | 0, f, a => f a
  | d + 1, f, a => treeFuel d f a + treeFuel d f (a + 2 ^ d)

private lemma treeFuel_eq_sum_Ico (d : ℕ) (f : ℕ → ℕ) (a : ℕ) :
    treeFuel d f a = ∑ n ∈ Finset.Ico a (a + 2 ^ d), f n := by
  induction d generalizing a with
  | zero => simp [treeFuel]
  | succ d ih =>
    simp only [treeFuel, ih a, ih (a + 2 ^ d)]
    have heq : a + 2 ^ (d + 1) = (a + 2 ^ d) + 2 ^ d := by rw [pow_succ]; ring
    rw [heq, Finset.sum_Ico_consecutive f (by lia) (by lia)]

private def candTerm (b n : ℕ) : ℕ :=
  if n < b && isCand450 n then ceilDiv 10000000 (n - 2) else 0

private def candSumIco (a b : ℕ) : ℕ :=
  let len := b - a
  if len ≤ 1 then treeFuel 0 (candTerm b) a
  else if len ≤ 4 then treeFuel 2 (candTerm b) a
  else if len ≤ 16 then treeFuel 4 (candTerm b) a
  else if len ≤ 64 then treeFuel 6 (candTerm b) a
  else if len ≤ 256 then treeFuel 8 (candTerm b) a
  else if len ≤ 512 then treeFuel 9 (candTerm b) a
  else if len ≤ 1024 then treeFuel 10 (candTerm b) a
  else if len ≤ 2048 then treeFuel 11 (candTerm b) a
  else treeFuel 12 (candTerm b) a

private lemma candSumIco_eq_filter_sum {a b : ℕ} (hab : a ≤ b) (hlen : b - a ≤ 4096) :
    candSumIco a b =
      ∑ n ∈ (Finset.Ico a b).filter (fun n => isCand450 n = true), ceilDiv 10000000 (n - 2) := by
  have htree : ∀ d : ℕ, b - a ≤ 2 ^ d →
      treeFuel d (candTerm b) a =
        ∑ n ∈ (Finset.Ico a b).filter (fun n => isCand450 n = true), ceilDiv 10000000 (n - 2) := by
    intro d hd
    rw [treeFuel_eq_sum_Ico]
    have hsplit : Finset.Ico a (a + 2 ^ d) = Finset.Ico a b ∪ Finset.Ico b (a + 2 ^ d) :=
      (Finset.Ico_union_Ico_eq_Ico hab (by lia)).symm
    have hdisj : Disjoint (Finset.Ico a b) (Finset.Ico b (a + 2 ^ d)) := by
      rw [Finset.disjoint_left]; intro n h1 h2; rw [Finset.mem_Ico] at h1 h2; lia
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ n ∈ Finset.Ico b (a + 2 ^ d), candTerm b n = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hge := (Finset.mem_Ico.mp hn).1
      unfold candTerm; simp [show ¬(n < b) by lia]
    rw [hzero, add_zero, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hlt := (Finset.mem_Ico.mp hn).2
    unfold candTerm; simp [hlt]
  unfold candSumIco; dsimp only
  split_ifs with c0 c1 c2 c3 c4 c5 c6 c7
  · exact htree 0 (by lia)
  · exact htree 2 (by lia)
  · exact htree 4 (by lia)
  · exact htree 6 (by lia)
  · exact htree 8 (by lia)
  · exact htree 9 (by lia)
  · exact htree 10 (by lia)
  · exact htree 11 (by lia)
  · exact htree 12 (by lia)

private lemma prime_sum_Ico_le_candSumIco {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) (hlen : b - a ≤ 4096) :
    ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
      (candSumIco a b : ℝ) / 10000000 := by
  rw [candSumIco_eq_filter_sum hab hlen]
  have hsub : (Finset.Ico a b).filter Nat.Prime ⊆
      (Finset.Ico a b).filter (fun n => isCand450 n = true) := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨h1, prime_imp_isCand450 h2⟩
  have hle1 : ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
      ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, ((ceilDiv 10000000 (p - 2) : ℝ) / 10000000) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp3 : 3 ≤ p := le_trans ha (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    have h1 := ceilDiv_ge (a := 10000000) (b := p - 2) (by lia)
    rw [Nat.cast_sub (by lia : 2 ≤ p)] at h1
    have hm := div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 10000000)
    have hdiv : (10000000 : ℝ) / ((p : ℝ) - 2) / 10000000 = 1 / ((p : ℝ) - 2) := by ring
    exact hdiv ▸ hm
  refine hle1.trans ?_
  rw [Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

private def P29_449_list : List ℕ := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449]

private def prodList : List ℕ → ℕ
  | [] => 1
  | q :: qs => q * prodList qs

private def P29_449 : ℕ := 214945946290422171538949676743140999475870893805426819832528616970910539000494892979553549914336412648194785380666505574998168033683126201485583628297089959943185152676974408263

private lemma P29_449_eq : P29_449 = prodList P29_449_list := by decide +kernel

private lemma P29_449_list_lt : P29_449_list.all (fun q => decide (1 ≤ q ∧ q < 2000)) = true := by
  decide

private lemma coprime_prodList_of_prime {p : ℕ} (hp : p.Prime) (hp2000 : 2000 ≤ p) :
    ∀ (qs : List ℕ), qs.all (fun q => decide (1 ≤ q ∧ q < 2000)) = true →
      Nat.Coprime p (prodList qs)
  | [], _ => Nat.coprime_one_right p
  | q :: qs, hq => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hq
    refine Nat.Coprime.mul_right ?_ (coprime_prodList_of_prime hp hp2000 qs hq.2)
    rw [hp.coprime_iff_not_dvd]
    intro hdvd
    have hle := Nat.le_of_dvd (by lia : 0 < q) hdvd
    lia

private def gcdFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k + 1, a, b => if b == 0 then a else gcdFuel k b (a % b)

private lemma gcdFuel_eq_one_of_gcd_eq_one :
    ∀ (k a b : ℕ), Nat.gcd a b = 1 → gcdFuel k a b = 1
  | 0, _, _, _ => rfl
  | k + 1, a, b, hg => by
    unfold gcdFuel
    by_cases hb : b = 0
    · subst hb; simp only [beq_self_eq_true, ↓reduceIte]; simpa using hg
    · simp only [beq_iff_eq, hb, ↓reduceIte]
      have hg' : Nat.gcd b (a % b) = 1 := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm] at hg; exact hg
      exact gcdFuel_eq_one_of_gcd_eq_one k b (a % b) hg'

private def isCandFast (n : ℕ) : Bool :=
  if n % 7 == 0 then false
  else if n % 11 == 0 then false
  else if n % 13 == 0 then false
  else if n % 17 == 0 then false
  else if n % 19 == 0 then false
  else if n % 23 == 0 then false
  else gcdFuel 25 n (P29_449 % n) == 1

private lemma prime_mod_ne_zero_of_lt {p q : ℕ} (hp : p.Prime) (hq1 : 1 < q) (hqp : q < p) :
    p % q ≠ 0 := by
  intro h0
  rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h0) with rfl | rfl <;> lia

private lemma prime_imp_isCandFast {p : ℕ} (hp : p.Prime) (hp2000 : 2000 ≤ p) :
    isCandFast p = true := by
  unfold isCandFast
  have h7 := prime_mod_ne_zero_of_lt hp (by norm_num) (by lia : 7 < p)
  have h11 := prime_mod_ne_zero_of_lt hp (by norm_num) (by lia : 11 < p)
  have h13 := prime_mod_ne_zero_of_lt hp (by norm_num) (by lia : 13 < p)
  have h17 := prime_mod_ne_zero_of_lt hp (by norm_num) (by lia : 17 < p)
  have h19 := prime_mod_ne_zero_of_lt hp (by norm_num) (by lia : 19 < p)
  have h23 := prime_mod_ne_zero_of_lt hp (by norm_num) (by lia : 23 < p)
  simp only [beq_iff_eq, h7, h11, h13, h17, h19, h23, ↓reduceIte]
  have hcop : Nat.gcd p P29_449 = 1 := by
    rw [P29_449_eq]; exact coprime_prodList_of_prime hp hp2000 P29_449_list P29_449_list_lt
  rw [Nat.gcd_rec, Nat.gcd_comm] at hcop
  exact gcdFuel_eq_one_of_gcd_eq_one 25 p (P29_449 % p) hcop

private def fastTerm (a b n : ℕ) : ℕ :=
  if a ≤ n && n < b && isCandFast n then ceilDiv 10000000 (n - 2) else 0

private def addIfCand (a b n acc : ℕ) : ℕ :=
  if a ≤ n && n < b && isCandFast n then acc + ceilDiv 10000000 (n - 2) else acc

private lemma addIfCand_eq (a b n acc : ℕ) :
    addIfCand a b n acc = acc + fastTerm a b n := by
  unfold addIfCand fastTerm; split_ifs <;> simp

private def wheel30Block (a b base acc : ℕ) : ℕ :=
  let acc := addIfCand a b (base + 1) acc
  let acc := addIfCand a b (base + 7) acc
  let acc := addIfCand a b (base + 11) acc
  let acc := addIfCand a b (base + 13) acc
  let acc := addIfCand a b (base + 17) acc
  let acc := addIfCand a b (base + 19) acc
  let acc := addIfCand a b (base + 23) acc
  addIfCand a b (base + 29) acc

private def wheel30Set (base : ℕ) : Finset ℕ :=
  {base + 1, base + 7, base + 11, base + 13, base + 17, base + 19, base + 23, base + 29}

private lemma wheel30Block_eq (a b base acc : ℕ) :
    wheel30Block a b base acc = acc + ∑ n ∈ wheel30Set base, fastTerm a b n := by
  unfold wheel30Block wheel30Set
  simp only [addIfCand_eq]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  ring

private def wheel30Loop (a b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, base, acc => wheel30Loop a b k (base + 30) (wheel30Block a b base acc)

private lemma wheel30Loop_eq (a b : ℕ) :
    ∀ (k q acc : ℕ),
      wheel30Loop a b k (q * 30) acc =
        acc + ∑ j ∈ Finset.Ico q (q + k), ∑ n ∈ wheel30Set (j * 30), fastTerm a b n
  | 0, q, acc => by simp [wheel30Loop]
  | k + 1, q, acc => by
    unfold wheel30Loop
    rw [show q * 30 + 30 = (q + 1) * 30 by ring, wheel30Loop_eq a b k (q + 1), wheel30Block_eq]
    have hsplit : Finset.Ico q (q + (k + 1)) = insert q (Finset.Ico (q + 1) (q + 1 + k)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
    rw [hsplit, Finset.sum_insert (by simp)]
    ring

private def candSumFast (a b : ℕ) : ℕ :=
  let q0 := a / 30
  let q1 := (b + 29) / 30
  wheel30Loop a b (q1 - q0) (q0 * 30) 0

private lemma prime_sum_Ico_le_candSumFast {a b : ℕ} (ha : 2000 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
      (candSumFast a b : ℝ) / 10000000 := by
  have hsum_nat : ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, ceilDiv 10000000 (p - 2) ≤
      candSumFast a b := by
    unfold candSumFast; dsimp only
    rw [wheel30Loop_eq, zero_add]
    have hq_le : a / 30 ≤ (b + 29) / 30 := by lia
    rw [Nat.add_sub_of_le hq_le]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico (a / 30) ((b + 29) / 30)) : Set ℕ)
        (fun j => wheel30Set (j * 30)) := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n hni hnj
      simp only [wheel30Set, Finset.mem_insert, Finset.mem_singleton] at hni hnj
      rcases hni with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hnj with h | h | h | h | h | h | h | h <;> lia
    rw [← Finset.sum_biUnion hdisj]
    have hsub : (Finset.Ico a b).filter Nat.Prime ⊆
        (Finset.Ico (a / 30) ((b + 29) / 30)).biUnion (fun j => wheel30Set (j * 30)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hico, hpr⟩
      rcases Finset.mem_Ico.mp hico with ⟨hap, hpb⟩
      rw [Finset.mem_biUnion]
      refine ⟨p / 30, Finset.mem_Ico.mpr ⟨by lia, by lia⟩, ?_⟩
      have h2 := prime_mod_ne_zero_of_lt hpr (by norm_num) (by lia : 2 < p)
      have h3 := prime_mod_ne_zero_of_lt hpr (by norm_num) (by lia : 3 < p)
      have h5 := prime_mod_ne_zero_of_lt hpr (by norm_num) (by lia : 5 < p)
      simp only [wheel30Set, Finset.mem_insert, Finset.mem_singleton]
      lia
    have hcongr : ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, ceilDiv 10000000 (p - 2) =
        ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, fastTerm a b p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hico, hpr⟩
      rcases Finset.mem_Ico.mp hico with ⟨hap, hpb⟩
      have hc := prime_imp_isCandFast hpr (le_trans ha hap)
      unfold fastTerm
      simp only [hap, hpb, hc, decide_true, Bool.and_self, ↓reduceIte]
    rw [hcongr]
    exact Finset.sum_le_sum_of_subset hsub
  have hle1 : ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
      ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, ((ceilDiv 10000000 (p - 2) : ℝ) / 10000000) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp3 : 3 ≤ p := le_trans (by lia : 3 ≤ a) (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    have h1 := ceilDiv_ge (a := 10000000) (b := p - 2) (by lia)
    rw [Nat.cast_sub (by lia : 2 ≤ p)] at h1
    have hm := div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 10000000)
    have hdiv : (10000000 : ℝ) / ((p : ℝ) - 2) / 10000000 = 1 / ((p : ℝ) - 2) := by ring
    exact hdiv ▸ hm
  refine hle1.trans ?_
  rw [← Finset.sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hsum_nat) (by norm_num)

private def lo29Table : List (ℕ × ℕ × ℕ × ℕ) := [
  (29, 12141099, 12141100, 370371), (31, 12337220, 12337221, 344828), (37, 12839620, 12839621, 285715), (41, 13119942, 13119943, 256411), (43, 13247380, 13247381, 243903),
  (47, 13481114, 13481115, 222223), (53, 13788396, 13788397, 196079), (59, 14054932, 14054933, 175439), (61, 14136356, 14136357, 169492), (67, 14362011, 14362012, 153847),
  (71, 14498980, 14498981, 144928), (73, 14563938, 14563939, 140846), (79, 14746366, 14746367, 129871), (83, 14858773, 14858774, 123457), (89, 15015489, 15015490, 114943),
  (97, 15205435, 15205436, 105264), (101, 15293379, 15293380, 101011), (103, 15335777, 15335778, 99010), (107, 15417646, 15417647, 95239), (109, 15457199, 15457200, 93458),
  (113, 15533727, 15533728, 90091), (127, 15777794, 15777795, 80000), (131, 15841605, 15841606, 77520), (137, 15933046, 15933047, 74075), (139, 15962460, 15962461, 72993),
  (149, 16102268, 16102269, 68028), (151, 16128879, 16128880, 67115), (157, 16206242, 16206243, 64517), (163, 16280143, 16280144, 62112), (167, 16327625, 16327626, 60607),
  (173, 16396356, 16396357, 58480), (179, 16462298, 16462299, 56498), (181, 16483695, 16483696, 55866), (191, 16586610, 16586611, 52911), (193, 16606423, 16606424, 52357),
  (197, 16645326, 16645327, 51283), (199, 16664427, 16664428, 50762), (211, 16774438, 16774439, 47847), (223, 16877261, 16877262, 45249), (227, 16910086, 16910087, 44445),
  (229, 16926243, 16926244, 44053), (233, 16958061, 16958062, 43291), (239, 17004595, 17004596, 42195), (241, 17019800, 17019801, 41842), (251, 17093652, 17093653, 40161),
  (257, 17136314, 17136315, 39216), (263, 17177816, 17177817, 38315), (269, 17218217, 17218218, 37454), (271, 17231448, 17231449, 37175), (277, 17270462, 17270463, 36364),
  (281, 17295922, 17295923, 35843), (283, 17308493, 17308494, 35588), (293, 17369816, 17369817, 34365), (307, 17451652, 17451653, 32787), (311, 17474231, 17474232, 32363),
  (313, 17485393, 17485394, 32155), (317, 17507467, 17507468, 31747), (331, 17582230, 17582231, 30396), (337, 17613145, 17613146, 29851), (347, 17663262, 17663263, 28986),
  (349, 17673082, 17673083, 28819), (353, 17692527, 17692528, 28491), (359, 17721216, 17721217, 28012), (367, 17758607, 17758608, 27398), (373, 17786030, 17786031, 26955),
  (379, 17812942, 17812943, 26526), (383, 17830609, 17830610, 26247), (389, 17856708, 17856709, 25840), (397, 17890785, 17890786, 25317), (401, 17907525, 17907526, 25063),
  (409, 17940427, 17940428, 24571), (419, 17980514, 17980515, 23981), (421, 17988398, 17988399, 23867), (431, 18027172, 18027173, 23311), (433, 18034801, 18034802, 23202),
  (439, 18057444, 18057445, 22884), (443, 18072340, 18072341, 22676), (449, 18094394, 18094395, 22372), (457, 18123270, 18123271, 21979), (461, 18137489, 18137490, 21787),
  (463, 18144544, 18144545, 21692), (467, 18158550, 18158551, 21506), (479, 18199744, 18199745, 20965), (487, 18226546, 18226547, 20619), (491, 18239755, 18239757, 20450),
  (499, 18265804, 18265805, 20121), (503, 18278647, 18278648, 19961), (509, 18297691, 18297692, 19724), (521, 18335010, 18335011, 19268), (523, 18341133, 18341134, 19194),
  (541, 18395045, 18395046, 18553), (547, 18412555, 18412556, 18349), (557, 18441250, 18441251, 18019), (563, 18458182, 18458183, 17826), (569, 18474906, 18474907, 17637),
  (571, 18480435, 18480436, 17575), (577, 18496890, 18496891, 17392), (587, 18523879, 18523880, 17095), (593, 18539819, 18539820, 16921), (599, 18555573, 18555574, 16751),
  (601, 18560784, 18560785, 16695), (607, 18576297, 18576298, 16529), (613, 18591634, 18591635, 16367), (617, 18601762, 18601763, 16261), (619, 18606798, 18606799, 16208),
  (631, 18636623, 18636624, 15899), (641, 18660981, 18660982, 15650), (643, 18665800, 18665801, 15601), (647, 18675386, 18675387, 15504), (653, 18689638, 18689639, 15361),
  (659, 18703740, 18703741, 15221), (661, 18708407, 18708408, 15175), (673, 18736075, 18736076, 14904), (677, 18745171, 18745172, 14815), (683, 18758700, 18758701, 14685),
  (691, 18776526, 18776527, 14514), (701, 18798478, 18798479, 14307), (709, 18815781, 18815782, 14145), (719, 18837096, 18837097, 13948), (727, 18853904, 18853905, 13794),
  (733, 18866370, 18866371, 13680), (739, 18878720, 18878721, 13569), (743, 18886889, 18886890, 13496), (751, 18903076, 18903077, 13352), (757, 18915087, 18915088, 13246),
  (761, 18923034, 18923035, 13176), (769, 18938783, 18938784, 13038), (773, 18946588, 18946589, 12971), (787, 18973541, 18973542, 12739), (797, 18992459, 18992460, 12579),
  (809, 19014803, 19014804, 12392), (811, 19018489, 19018490, 12361), (821, 19036769, 19036770, 12211), (823, 19040394, 19040395, 12181), (827, 19047614, 19047615, 12122),
  (829, 19051209, 19051210, 12092), (839, 19069035, 19069036, 11948), (853, 19093587, 19093588, 11751), (857, 19100516, 19100517, 11696), (859, 19103967, 19103968, 11669),
  (863, 19110842, 19110843, 11615), (877, 19134617, 19134618, 11429), (881, 19141330, 19141331, 11377), (883, 19144674, 19144675, 11351), (887, 19151335, 19151336, 11300),
  (907, 19184130, 19184131, 11050), (911, 19190589, 19190590, 11002), (919, 19203411, 19203412, 10906), (929, 19219260, 19219261, 10788), (937, 19231799, 19231800, 10696),
  (941, 19238022, 19238023, 10650), (947, 19247301, 19247302, 10583), (953, 19256513, 19256514, 10516), (967, 19277750, 19277751, 10363), (971, 19283753, 19283754, 10320),
  (977, 19292705, 19292706, 10257), (983, 19301594, 19301595, 10194), (991, 19313350, 19313351, 10112), (997, 19322096, 19322097, 10051), (1009, 19339409, 19339410, 9931),
  (1013, 19345128, 19345129, 9892), (1019, 19353657, 19353658, 9833), (1021, 19356487, 19356488, 9814), (1031, 19370545, 19370546, 9719), (1033, 19373338, 19373339, 9700),
  (1039, 19381679, 19381680, 9644), (1049, 19395460, 19395461, 9552), (1051, 19398198, 19398199, 9533), (1061, 19411799, 19411800, 9443), (1063, 19414502, 19414503, 9426),
  (1069, 19422576, 19422577, 9373), (1087, 19446489, 19446490, 9217), (1091, 19451741, 19451742, 9183), (1093, 19454359, 19454360, 9166), (1097, 19459579, 19459580, 9133),
  (1103, 19467368, 19467369, 9083), (1109, 19475108, 19475109, 9034), (1117, 19485355, 19485356, 8969), (1123, 19492985, 19492986, 8921), (1129, 19500569, 19500570, 8874),
  (1151, 19527987, 19527988, 8704), (1153, 19530449, 19530450, 8689), (1163, 19542691, 19542692, 8614), (1171, 19552398, 19552399, 8555), (1181, 19564426, 19564427, 8482),
  (1187, 19571587, 19571588, 8439), (1193, 19578706, 19578707, 8397), (1201, 19588136, 19588137, 8341), (1213, 19602147, 19602148, 8258), (1217, 19606782, 19606783, 8231),
  (1223, 19613703, 19613704, 8191), (1229, 19620585, 19620586, 8150), (1231, 19622870, 19622871, 8137), (1237, 19629701, 19629702, 8098), (1249, 19643250, 19643251, 8020),
  (1259, 19654428, 19654429, 7956), (1277, 19674296, 19674297, 7844), (1279, 19676484, 19676485, 7831), (1283, 19680848, 19680849, 7807), (1289, 19687364, 19687365, 7771),
  (1291, 19689529, 19689530, 7758), (1297, 19696000, 19696001, 7723), (1301, 19700295, 19700296, 7699), (1303, 19702437, 19702438, 7687), (1307, 19706710, 19706711, 7663),
  (1319, 19719439, 19719440, 7594), (1321, 19721547, 19721548, 7582), (1327, 19727851, 19727852, 7548), (1361, 19762973, 19762974, 7359), (1367, 19769067, 19769068, 7327),
  (1373, 19775131, 19775132, 7294), (1381, 19783169, 19783170, 7252), (1399, 19801063, 19801064, 7159), (1409, 19810891, 19810892, 7108), (1423, 19824518, 19824519, 7038),
  (1427, 19828383, 19828384, 7018), (1429, 19830311, 19830312, 7008), (1433, 19834158, 19834159, 6989), (1439, 19839906, 19839907, 6959), (1447, 19847527, 19847528, 6921),
  (1451, 19851319, 19851320, 6902), (1453, 19853211, 19853212, 6892), (1459, 19858869, 19858870, 6864), (1471, 19870106, 19870107, 6808), (1481, 19879391, 19879392, 6762),
  (1483, 19881239, 19881240, 6753), (1487, 19884927, 19884928, 6735), (1489, 19886767, 19886768, 6725), (1493, 19890439, 19890440, 6707), (1499, 19895925, 19895926, 6681),
  (1511, 19906823, 19906824, 6627), (1523, 19917623, 19917624, 6575), (1531, 19924769, 19924770, 6541), (1543, 19935409, 19935410, 6490), (1549, 19940694, 19940695, 6465),
  (1553, 19944205, 19944206, 6448), (1559, 19949451, 19949452, 6423), (1567, 19956411, 19956412, 6390), (1571, 19959875, 19959876, 6374), (1579, 19966775, 19966776, 6342),
  (1583, 19970210, 19970211, 6326), (1597, 19982155, 19982156, 6270), (1601, 19985546, 19985547, 6254), (1607, 19990614, 19990615, 6231), (1609, 19992299, 19992300, 6223),
  (1613, 19995661, 19995662, 6208), (1619, 20000687, 20000688, 6185), (1621, 20002357, 20002358, 6177), (1627, 20007355, 20007356, 6154), (1637, 20015638, 20015639, 6117),
  (1657, 20032033, 20032034, 6043), (1663, 20036908, 20036909, 6021), (1667, 20040147, 20040148, 6007), (1669, 20041763, 20041764, 5999), (1693, 20060986, 20060987, 5914),
  (1697, 20064160, 20064161, 5900), (1699, 20065744, 20065745, 5893), (1709, 20073631, 20073632, 5859), (1721, 20083027, 20083028, 5818), (1723, 20084585, 20084586, 5811),
  (1733, 20092348, 20092349, 5778), (1741, 20098522, 20098523, 5751), (1747, 20103132, 20103133, 5731), (1753, 20107723, 20107724, 5712), (1759, 20112297, 20112298, 5692),
  (1777, 20125912, 20125913, 5634), (1783, 20130416, 20130417, 5615), (1787, 20133409, 20133410, 5603), (1789, 20134903, 20134904, 5596), (1801, 20143825, 20143826, 5559),
  (1811, 20151209, 20151210, 5528), (1823, 20160009, 20160010, 5492), (1831, 20165839, 20165840, 5468), (1847, 20177413, 20177414, 5421), (1861, 20187448, 20187449, 5380),
  (1867, 20191723, 20191724, 5362), (1871, 20194564, 20194565, 5351), (1873, 20195982, 20195983, 5345), (1877, 20198812, 20198813, 5334), (1879, 20200225, 20200226, 5328),
  (1889, 20207264, 20207265, 5300), (1901, 20215654, 20215655, 5266), (1907, 20219827, 20219828, 5250), (1913, 20223985, 20223986, 5233), (1931, 20236372, 20236373, 5185),
  (1933, 20237740, 20237741, 5179), (1949, 20248628, 20248629, 5137), (1951, 20249982, 20249983, 5131), (1973, 20264771, 20264772, 5074), (1979, 20268773, 20268774, 5059),
  (1987, 20274086, 20274087, 5038), (1993, 20278055, 20278057, 5023), (1997, 20280694, 20280695, 5013), (1999, 20282011, 20282012, 5008)
]

private def lo2000 : ℕ := 20282669
private def hi2000 : ℕ := 20282670
private def lo202500 : ℕ := 25029507
private def hi202500 : ℕ := 25029509

private def checkLoPairsFrom (hi_i lim acc : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => acc + hi_i ≤ lo2000 + 21000
  | (_, lo_j, _, ds_j) :: rest =>
    (acc + ds_j + hi_i ≤ lo_j + lim) && checkLoPairsFrom hi_i lim (acc + ds_j) rest

private def checkLoTable : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | [(p, lo, hi, ds)] =>
    3 ≤ p && p < 2000 && 2000 - (p + 1) ≤ 64 && llBoundsOk p lo hi &&
      ceilDiv 10000000 (p - 2) ≤ ds && candSumIco (p + 1) 2000 == 0 &&
      checkLoPairsFrom hi (if 151 ≤ p then 131000 else 520000) 0 [(p, lo, hi, ds)]
  | (p, lo, hi, ds) :: (p', lo', hi', ds') :: rest =>
    3 ≤ p && p < p' && p' - (p + 1) ≤ 64 && llBoundsOk p lo hi &&
      ceilDiv 10000000 (p - 2) ≤ ds && candSumIco (p + 1) p' == 0 &&
      checkLoPairsFrom hi (if 151 ≤ p then 131000 else 520000) 0
        ((p, lo, hi, ds) :: (p', lo', hi', ds') :: rest) &&
      checkLoTable ((p', lo', hi', ds') :: rest)

private lemma cert_lo29_ok :
    (llBoundsOk 2000 lo2000 hi2000 && llBoundsOk 202500 lo202500 hi202500 &&
      checkLoTable lo29Table) = true := by decide +kernel

private def midChunk0 : List (ℕ × ℕ × ℕ × ℕ) := [
  (2000, 20282669, 20282670, 14939), (2025, 20298999, 20299000, 14783), (2050, 20315103, 20315104, 14567), (2075, 20330986, 20330987, 23975), (2100, 20346654, 20346655, 9480),
  (2126, 20362727, 20362728, 23431), (2152, 20378579, 20378580, 9282), (2178, 20394216, 20394217, 9138), (2205, 20410232, 20410233, 13566), (2232, 20426029, 20426030, 17856),
  (2259, 20441611, 20441612, 17620), (2287, 20457549, 20457550, 21766), (2315, 20473269, 20473270, 12846), (2343, 20488776, 20488777, 16992), (2372, 20504617, 20504618, 25160),
  (2401, 20520241, 20520242, 12424), (2430, 20535654, 20535655, 16369), (2460, 20551381, 20551382, 12145), (2490, 20566894, 20566895, 3999), (2520, 20582197, 20582198, 19730),
  (2551, 20597795, 20597796, 11719), (2582, 20613182, 20613183, 11559), (2613, 20628362, 20628363, 11445), (2645, 20643820, 20643821, 18817), (2677, 20659068, 20659069, 26038),
  (2710, 20674580, 20674581, 22046), (2743, 20689880, 20689881, 10894), (2776, 20704974, 20704975, 21501), (2810, 20720316, 20720317, 14131), (2844, 20735450, 20735451, 10512),
  (2879, 20750818, 20750819, 17286), (2914, 20765977, 20765978, 10255), (2949, 20780933, 20780934, 16892), (2985, 20796109, 20796110, 13311), (3021, 20811080, 20811081, 13179),
  (3058, 20826260, 20826261, 16269), (3095, 20841234, 20841235, 9635), (3133, 20856405, 20856406, 12672), (3171, 20871371, 20871372, 15666), (3210, 20886522, 20886523, 9317),
  (3249, 20901468, 20901469, 15358), (3288, 20916214, 20916215, 18140), (3328, 20931135, 20931136, 17951), (3368, 20945855, 20945856, 14777), (3409, 20960742, 20960743, 8749),
  (3450, 20975429, 20975430, 17316), (3492, 20990272, 20990273, 17061), (3534, 21004916, 21004917, 16902), (3577, 21019708, 21019709, 16684), (3620, 21034301, 21034302, 13752),
  (3664, 21049034, 21049035, 16295), (3708, 21063570, 21063571, 13431), (3753, 21078237, 21078238, 15895), (3799, 21093028, 21093029, 10479), (3845, 21107620, 21107621, 18120),
  (3892, 21122327, 21122328, 17872), (3939, 21136837, 21136838, 7596), (3987, 21151457, 21151458, 19965), (4035, 21165881, 21165882, 12318), (4084, 21180409, 21180410, 17036),
  (4134, 21195033, 21195034, 12037), (4184, 21209460, 21209461, 14234), (4235, 21223978, 21223979, 18790), (4286, 21238302, 21238303, 9282), (4338, 21252712, 21252713, 11486),
  (4391, 21267201, 21267202, 13603), (4444, 21281495, 21281496, 15677), (4498, 21295865, 21295866, 15479), (4552, 21310042, 21310043, 13099), (4607, 21324290, 21324291, 15088),
  (4663, 21338603, 21338604, 10687), (4719, 21352725, 21352726, 12678), (4776, 21366909, 21366910, 18755), (4834, 21381147, 21381148, 8212), (4893, 21395437, 21395438, 16242),
  (4952, 21409536, 21409537, 20068), (5012, 21423682, 21423683, 9930), (5073, 21437871, 21437872, 15702), (5134, 21451871, 21451872, 11618), (5196, 21465912, 21465913, 11496),
  (5259, 21479988, 21479989, 13252), (5323, 21494097, 21494098, 9357), (5387, 21508017, 21508018, 22155), (5452, 21521967, 21521968, 12761), (5518, 21535943, 21535944, 16230),
  (5585, 21549941, 21549942, 10661), (5653, 21563958, 21563959, 17607), (5721, 21577788, 21577789, 10432), (5790, 21591635, 21591636, 18889), (5860, 21605496, 21605497, 15290),
  (5931, 21619367, 21619368, 6710), (6003, 21633247, 21633248, 14910), (6076, 21647130, 21647131, 14737), (6149, 21660829, 21660830, 14543), (6223, 21674532, 21674533, 12783),
  (6298, 21688236, 21688237, 20532), (6374, 21701939, 21701940, 9366), (6451, 21715637, 21715638, 9264), (6529, 21729329, 21729330, 16758), (6608, 21743012, 21743013, 10527),
  (6688, 21756683, 21756684, 14888), (6769, 21770341, 21770342, 14694), (6851, 21783984, 21783985, 13078), (6934, 21797609, 21797610, 17210), (7018, 21811215, 21811216, 9941),
  (7103, 21824800, 21824801, 12613), (7189, 21838361, 21838362, 13850), (7276, 21851898, 21851899, 12303), (7364, 21865408, 21865409, 8099), (7453, 21878891, 21878892, 17345),
  (7543, 21892344, 21892345, 15842), (7634, 21905766, 21905767, 15634), (7726, 21919156, 21919157, 10308), (7819, 21932513, 21932514, 13991), (7913, 21945835, 21945836, 10075),
  (8008, 21959121, 21959122, 14899), (8105, 21972508, 21972509, 11048), (8203, 21985853, 21985854, 16972), (8302, 21999155, 21999156, 10780), (8402, 22012415, 22012416, 10663),
  (8503, 22025630, 22025631, 12868), (8606, 22038928, 22038929, 16174), (8710, 22052177, 22052178, 13713), (8815, 22065377, 22065378, 12435), (8921, 22078527, 22078528, 14502),
  (9029, 22091747, 22091748, 13223), (9138, 22104913, 22104914, 14147), (9248, 22118025, 22118026, 12899), (9359, 22131081, 22131082, 15931), (9472, 22144198, 22144199, 10518),
  (9586, 22157255, 22157256, 14529), (9702, 22170367, 22170368, 14344), (9819, 22183416, 22183417, 14183), (9937, 22196403, 22196404, 8014), (10057, 22209437, 22209438, 16816),
  (10178, 22222405, 22222406, 11725), (10301, 22235414, 22235415, 11611), (10425, 22248356, 22248357, 13373), (10551, 22261333, 22261334, 13193), (10678, 22274240, 22274241, 12113),
  (10807, 22287177, 22287178, 11049), (10937, 22300043, 22300044, 11835), (11069, 22312935, 22312936, 14389), (11202, 22325753, 22325754, 12423), (11337, 22338593, 22338594, 11400),
  (11474, 22351451, 22351452, 11278), (11612, 22364233, 22364234, 11134), (11752, 22377029, 22377030, 12700), (11894, 22389836, 22389837, 13397), (12037, 22402564, 22402565, 14058),
  (12182, 22415300, 22415301, 12251), (12329, 22428042, 22428043, 12912), (12477, 22440702, 22440703, 15951), (12627, 22453364, 22453365, 11826), (12779, 22466027, 22466028, 13229),
  (12933, 22478688, 22478689, 12317), (13089, 22491344, 22491345, 13688), (13247, 22503994, 22503995, 11267), (13406, 22516556, 22516557, 11141), (13567, 22529110, 22529111, 15385),
  (13730, 22541654, 22541655, 11589), (13895, 22554184, 22554185, 12176), (14062, 22566700, 22566701, 9906), (14231, 22579200, 22579201, 10485), (14402, 22591683, 22591684, 14507),
  (14575, 22604145, 22604146, 12960), (14750, 22616587, 22616588, 13497), (14928, 22629076, 22629077, 11996), (15108, 22641539, 22641540, 13820), (15290, 22653975, 22653976, 14313),
  (15474, 22666383, 22666384, 11564), (15660, 22678761, 22678762, 13348), (15848, 22691108, 22691109, 11306), (16039, 22703488, 22703490, 13649), (16232, 22715834, 22715835, 9803),
  (16427, 22728144, 22728145, 11513), (16625, 22740480, 22740481, 11380), (16825, 22752777, 22752778, 12419), (17027, 22765034, 22765035, 12861), (17232, 22777311, 22777312, 12120),
  (17439, 22789545, 22789546, 12560), (17649, 22801793, 22801794, 11280), (17861, 22813997, 22813998, 13373), (18076, 22826211, 22826212, 13758), (18293, 22838378, 22838379, 12515),
  (18513, 22850551, 22850552, 10215), (18736, 22862729, 22862730, 9561), (18961, 22874856, 22874857, 10496), (19189, 22886983, 22886984, 11411), (19420, 22899109, 22899110, 13858),
  (19654, 22911232, 22911233, 12154), (19890, 22923299, 22923300, 13506), (20129, 22935359, 22935360, 12851), (20371, 22947411, 22947412, 10749), (20616, 22959453, 22959454, 10620),
  (20864, 22971483, 22971484, 12879), (21115, 22983500, 22983501, 11321), (21369, 22995501, 22995502, 14896), (21626, 23007485, 23007486, 11958), (21886, 23019451, 23019452, 12722),
  (22149, 23031397, 23031398, 11234), (22415, 23043321, 23043322, 11098), (22684, 23055222, 23055223, 11856), (22957, 23067143, 23067144, 13879), (23233, 23079038, 23079039, 9428),
  (23512, 23090905, 23090906, 13550), (23795, 23102784, 23102786, 13384), (24081, 23114634, 23114635, 10761), (24370, 23126451, 23126452, 10631), (24663, 23138276, 23138277, 10898),
  (24959, 23150066, 23150067, 11966), (25259, 23161859, 23161860, 10642), (25563, 23173654, 23173655, 12466), (25870, 23185410, 23185411, 11930), (26181, 23197164, 23197165, 12167),
  (26496, 23208914, 23208915, 12019), (26814, 23220621, 23220622, 12622)
]

private def midChunk1 : List (ℕ × ℕ × ℕ × ℕ) := [
  (27136, 23232321, 23232322, 9531), (27462, 23244012, 23244013, 11593), (27792, 23255692, 23255693, 12893), (28126, 23267360, 23267361, 9905), (28464, 23279014, 23279015, 13641),
  (28806, 23290652, 23290653, 11063), (29152, 23302273, 23302274, 12296), (29502, 23313876, 23313877, 9791), (29857, 23325491, 23325492, 11668), (30216, 23337083, 23337084, 10869),
  (30579, 23348653, 23348654, 11390), (30946, 23360197, 23360198, 12222), (31318, 23371747, 23371748, 10811), (31694, 23383269, 23383270, 10364), (32075, 23394792, 23394793, 13036),
  (32460, 23406285, 23406286, 12268), (32850, 23417776, 23417777, 11520), (33245, 23429262, 23429264, 13467), (33644, 23440715, 23440716, 10653), (34048, 23452160, 23452161, 10817),
  (34457, 23463595, 23463597, 12144), (34871, 23475021, 23475022, 10853), (35290, 23486434, 23486435, 10168), (35714, 23497833, 23497834, 11988), (36143, 23509216, 23509217, 11019),
  (36577, 23520583, 23520584, 12796), (37016, 23531931, 23531932, 10494), (37461, 23543285, 23543286, 11971), (37911, 23554618, 23554619, 10502), (38366, 23565927, 23565928, 10642),
  (38827, 23577237, 23577238, 11544), (39293, 23588521, 23588522, 11159), (39765, 23599802, 23599803, 12024), (40243, 23611078, 23611079, 9156), (40726, 23622324, 23622325, 12226),
  (41215, 23633562, 23633564, 11600), (41710, 23644791, 23644792, 12179), (42211, 23656008, 23656009, 12507), (42718, 23667212, 23667213, 10964), (43231, 23678402, 23678403, 9679),
  (43750, 23689575, 23689576, 12293), (44276, 23700753, 23700754, 10569), (44808, 23711911, 23711912, 11113), (45346, 23723049, 23723050, 10325), (45891, 23734185, 23734186, 9984),
  (46442, 23745298, 23745299, 11164), (47000, 23756406, 23756407, 11024), (47565, 23767507, 23767509, 11314), (48136, 23778581, 23778583, 10558), (48714, 23789646, 23789647, 11867),
  (49299, 23800699, 23800700, 11319), (49891, 23811740, 23811741, 11190), (50490, 23822767, 23822768, 10065), (51096, 23833778, 23833779, 12092), (51710, 23844789, 23844791, 11181)
]

private def midChunk2 : List (ℕ × ℕ × ℕ × ℕ) := [
  (52331, 23855782, 23855784, 10281), (52959, 23866755, 23866757, 10731), (53595, 23877724, 23877725, 10792), (54239, 23888687, 23888689, 11582), (54890, 23899626, 23899627, 10173),
  (55549, 23910556, 23910557, 11844), (56216, 23921475, 23921476, 11171), (56891, 23932383, 23932384, 11746), (57574, 23943276, 23943277, 11773), (58265, 23954155, 23954156, 9928),
  (58965, 23965033, 23965034, 12515), (59673, 23975893, 23975894, 9856), (60390, 23986748, 23986749, 10236), (61115, 23997583, 23997584, 10606), (61849, 24008410, 24008411, 10320),
  (62592, 24019228, 24019229, 10036), (63344, 24030036, 24030037, 11972), (64105, 24040831, 24040832, 9332), (64875, 24051613, 24051614, 11682), (65654, 24062379, 24062381, 10031),
  (66442, 24073130, 24073131, 11406), (67240, 24083876, 24083877, 11279), (68047, 24094603, 24094604, 9671), (68864, 24105322, 24105323, 9710), (69691, 24116032, 24116034, 11166),
  (70528, 24126732, 24126733, 11457), (71375, 24137420, 24137421, 11458), (72232, 24148094, 24148095, 10770), (73099, 24158753, 24158754, 9824), (73977, 24169408, 24169409, 11056),
  (74865, 24180046, 24180047, 10799), (75764, 24190675, 24190677, 10266), (76674, 24201296, 24201298, 11061)
]

private def midChunk3 : List (ℕ × ℕ × ℕ × ℕ) := [
  (77595, 24211907, 24211908, 10157), (78527, 24222506, 24222507, 10424), (79470, 24233091, 24233092, 10675), (80424, 24243661, 24243662, 11418), (81390, 24254226, 24254227, 10909),
  (82367, 24264774, 24264775, 10067), (83356, 24275313, 24275314, 10290), (84357, 24285843, 24285844, 10538), (85370, 24296361, 24296362, 10635), (86395, 24306867, 24306868, 9819),
  (87432, 24317358, 24317359, 10065), (88482, 24327844, 24327845, 10825), (89544, 24338313, 24338314, 11044), (90619, 24348773, 24348775, 10145), (91707, 24359224, 24359225, 11315),
  (92808, 24369663, 24369664, 10222), (93922, 24380089, 24380090, 10637), (95050, 24390510, 24390511, 11042), (96191, 24400915, 24400916, 9862), (97346, 24411312, 24411313, 10159),
  (98515, 24421699, 24421700, 10549), (99698, 24432076, 24432077, 9928), (100895, 24442439, 24442441, 11487), (102106, 24452789, 24452790, 9493)
]

private def midChunk4 : List (ℕ × ℕ × ℕ × ℕ) := [
  (103332, 24463132, 24463133, 10345), (104572, 24473459, 24473460, 10320), (105827, 24483775, 24483777, 10860), (107097, 24494081, 24494082, 9702), (108383, 24504382, 24504383, 10787),
  (109684, 24514669, 24514670, 9937), (111001, 24524948, 24524950, 10448), (112334, 24535219, 24535220, 9703), (113683, 24545478, 24545479, 10025), (115048, 24555726, 24555727, 10604),
  (116429, 24565960, 24565961, 10301), (117827, 24576187, 24576188, 10097), (119241, 24586398, 24586399, 9980), (120672, 24596598, 24596600, 11022), (122121, 24606794, 24606796, 10320),
  (123587, 24616977, 24616978, 10120), (125071, 24627153, 24627154, 10400), (126572, 24637312, 24637313, 9639)
]

private def midChunk5 : List (ℕ × ℕ × ℕ × ℕ) := [
  (128091, 24647461, 24647462, 11009), (129629, 24657605, 24657606, 9719), (131185, 24667735, 24667736, 10444), (132760, 24677857, 24677858, 10024), (134354, 24687970, 24687971, 10050),
  (135967, 24698071, 24698072, 10826), (137599, 24708160, 24708162, 9540), (139251, 24718242, 24718243, 10865), (140923, 24728314, 24728315, 10224), (142615, 24738376, 24738377, 9256),
  (144327, 24748425, 24748426, 10122), (146059, 24758462, 24758463, 10281), (147812, 24768489, 24768490, 10303), (149586, 24778507, 24778508, 10050), (151382, 24788518, 24788519, 10440)
]

private def midChunk6 : List (ℕ × ℕ × ℕ × ℕ) := [
  (153199, 24798516, 24798517, 9931), (155038, 24808505, 24808506, 9636), (156899, 24818484, 24818485, 10170), (158782, 24828451, 24828452, 9954), (160688, 24838410, 24838411, 9597),
  (162617, 24848360, 24848361, 10239), (164569, 24858299, 24858301, 9150), (166544, 24868227, 24868228, 10034), (168543, 24878145, 24878147, 10045), (170566, 24888055, 24888056, 10188),
  (172613, 24897952, 24897954, 9918), (174685, 24907843, 24907844, 10027), (176782, 24917724, 24917725, 9774)
]

private def midChunk7 : List (ℕ × ℕ × ℕ × ℕ) := [
  (178904, 24927594, 24927595, 10024), (181051, 24937453, 24937454, 9849), (183224, 24947302, 24947304, 10104), (185423, 24957142, 24957144, 10530), (187649, 24966975, 24966976, 9829),
  (189901, 24976795, 24976796, 9699), (192180, 24986606, 24986607, 9891), (194487, 24996409, 24996410, 9771), (196821, 25006200, 25006201, 10047), (199183, 25015981, 25015982, 9366),
  (201574, 25025756, 25025757, 4050)
]

private def midB0 : ℕ × ℕ × ℕ × ℕ := (2000, 20282669, 20282670, 14939)
private def midB1 : ℕ × ℕ × ℕ × ℕ := (27136, 23232321, 23232322, 9531)
private def midB2 : ℕ × ℕ × ℕ × ℕ := (52331, 23855782, 23855784, 10281)
private def midB3 : ℕ × ℕ × ℕ × ℕ := (77595, 24211907, 24211908, 10157)
private def midB4 : ℕ × ℕ × ℕ × ℕ := (103332, 24463132, 24463133, 10345)
private def midB5 : ℕ × ℕ × ℕ × ℕ := (128091, 24647461, 24647462, 11009)
private def midB6 : ℕ × ℕ × ℕ × ℕ := (153199, 24798516, 24798517, 9931)
private def midB7 : ℕ × ℕ × ℕ × ℕ := (178904, 24927594, 24927595, 10024)
private def midB8 : ℕ × ℕ × ℕ × ℕ := (202500, 25029507, 25029509, 0)

private def checkAdjSteps : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | [(x, lo, hi, _)] => 2000 ≤ x && llBoundsOk x lo hi
  | (x, lo, hi, ds) :: (x', lo', hi', ds') :: rest =>
    2000 ≤ x && x < x' && x' - x ≤ 4096 && llBoundsOk x lo hi &&
      candSumFast x x' ≤ ds && checkAdjSteps ((x', lo', hi', ds') :: rest)

private lemma checkAdjSteps_append_cons :
    ∀ (xs : List (ℕ × ℕ × ℕ × ℕ)) (y : ℕ × ℕ × ℕ × ℕ) (ys : List (ℕ × ℕ × ℕ × ℕ)),
      xs ≠ [] → checkAdjSteps (xs ++ [y]) = true → checkAdjSteps (y :: ys) = true →
      checkAdjSteps (xs ++ y :: ys) = true
  | [], _, _, hne, _, _ => absurd rfl hne
  | [x], y, ys, _, h1, h2 => by
    rcases x with ⟨xa, xb, xc, xd⟩
    rcases y with ⟨ya, yb, yc, yd⟩
    simp only [List.singleton_append, checkAdjSteps, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, h2⟩
  | x1 :: x2 :: rest, y, ys, _, h1, h2 => by
    rcases x1 with ⟨xa, xb, xc, xd⟩
    rcases x2 with ⟨x2a, x2b, x2c, x2d⟩
    simp only [List.cons_append, checkAdjSteps, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, checkAdjSteps_append_cons ((x2a, x2b, x2c, x2d) :: rest) y ys (List.cons_ne_nil _ _) h1.2 h2⟩

private lemma cert_mid_adj0 : checkAdjSteps (midChunk0 ++ [midB1]) = true := by decide +kernel
private lemma cert_mid_adj1 : checkAdjSteps (midChunk1 ++ [midB2]) = true := by decide +kernel
private lemma cert_mid_adj2 : checkAdjSteps (midChunk2 ++ [midB3]) = true := by decide +kernel
private lemma cert_mid_adj3 : checkAdjSteps (midChunk3 ++ [midB4]) = true := by decide +kernel
private lemma cert_mid_adj4 : checkAdjSteps (midChunk4 ++ [midB5]) = true := by decide +kernel
private lemma cert_mid_adj5 : checkAdjSteps (midChunk5 ++ [midB6]) = true := by decide +kernel
private lemma cert_mid_adj6 : checkAdjSteps (midChunk6 ++ [midB7]) = true := by decide +kernel
private lemma cert_mid_adj7 : checkAdjSteps (midChunk7 ++ [midB8]) = true := by decide +kernel

private def midPtsTable : List (ℕ × ℕ × ℕ × ℕ) :=
  midChunk0 ++ midChunk1 ++ midChunk2 ++ midChunk3 ++
    midChunk4 ++ midChunk5 ++ midChunk6 ++ midChunk7 ++ [midB8]

private lemma midChunk_heads :
    midChunk1 = midB1 :: midChunk1.tail ∧
    midChunk2 = midB2 :: midChunk2.tail ∧
    midChunk3 = midB3 :: midChunk3.tail ∧
    midChunk4 = midB4 :: midChunk4.tail ∧
    midChunk5 = midB5 :: midChunk5.tail ∧
    midChunk6 = midB6 :: midChunk6.tail ∧
    midChunk7 = midB7 :: midChunk7.tail :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma cert_mid_adj_all : checkAdjSteps midPtsTable = true := by
  rcases midChunk_heads with ⟨e1, e2, e3, e4, e5, e6, e7⟩
  have s7 : checkAdjSteps (midB7 :: (midChunk7.tail ++ [midB8])) = true := by
    have h := cert_mid_adj7; rw [e7, List.cons_append] at h; exact h
  have s6 := checkAdjSteps_append_cons midChunk6 midB7 _ (by rw [e6]; exact List.cons_ne_nil _ _) cert_mid_adj6 s7
  have s6' : checkAdjSteps (midB6 :: (midChunk6.tail ++ midB7 :: (midChunk7.tail ++ [midB8]))) = true := by
    rw [e6, List.cons_append] at s6; exact s6
  have s5 := checkAdjSteps_append_cons midChunk5 midB6 _ (by rw [e5]; exact List.cons_ne_nil _ _) cert_mid_adj5 s6'
  have s5' : checkAdjSteps (midB5 :: (midChunk5.tail ++ midB6 :: (midChunk6.tail ++ midB7 :: (midChunk7.tail ++ [midB8])))) = true := by
    rw [e5, List.cons_append] at s5; exact s5
  have s4 := checkAdjSteps_append_cons midChunk4 midB5 _ (by rw [e4]; exact List.cons_ne_nil _ _) cert_mid_adj4 s5'
  have s4' : checkAdjSteps (midB4 :: (midChunk4.tail ++ midB5 :: (midChunk5.tail ++ midB6 :: (midChunk6.tail ++ midB7 :: (midChunk7.tail ++ [midB8]))))) = true := by
    rw [e4, List.cons_append] at s4; exact s4
  have s3 := checkAdjSteps_append_cons midChunk3 midB4 _ (by rw [e3]; exact List.cons_ne_nil _ _) cert_mid_adj3 s4'
  have s3' : checkAdjSteps (midB3 :: (midChunk3.tail ++ midB4 :: (midChunk4.tail ++ midB5 :: (midChunk5.tail ++ midB6 :: (midChunk6.tail ++ midB7 :: (midChunk7.tail ++ [midB8])))))) = true := by
    rw [e3, List.cons_append] at s3; exact s3
  have s2 := checkAdjSteps_append_cons midChunk2 midB3 _ (by rw [e2]; exact List.cons_ne_nil _ _) cert_mid_adj2 s3'
  have s2' : checkAdjSteps (midB2 :: (midChunk2.tail ++ midB3 :: (midChunk3.tail ++ midB4 :: (midChunk4.tail ++ midB5 :: (midChunk5.tail ++ midB6 :: (midChunk6.tail ++ midB7 :: (midChunk7.tail ++ [midB8]))))))) = true := by
    rw [e2, List.cons_append] at s2; exact s2
  have s1 := checkAdjSteps_append_cons midChunk1 midB2 _ (by rw [e1]; exact List.cons_ne_nil _ _) cert_mid_adj1 s2'
  have s1' : checkAdjSteps (midB1 :: (midChunk1.tail ++ midB2 :: (midChunk2.tail ++ midB3 :: (midChunk3.tail ++ midB4 :: (midChunk4.tail ++ midB5 :: (midChunk5.tail ++ midB6 :: (midChunk6.tail ++ midB7 :: (midChunk7.tail ++ [midB8])))))))) = true := by
    rw [e1, List.cons_append] at s1; exact s1
  have h0ne : midChunk0 ≠ [] := by intro h; cases h
  have s0 := checkAdjSteps_append_cons midChunk0 midB1 _ h0ne cert_mid_adj0 s1'
  have heq_list : midPtsTable =
      midChunk0 ++ midB1 :: (midChunk1.tail ++ midB2 :: (midChunk2.tail ++ midB3 :: (midChunk3.tail ++
        midB4 :: (midChunk4.tail ++ midB5 :: (midChunk5.tail ++ midB6 :: (midChunk6.tail ++
          midB7 :: (midChunk7.tail ++ [midB8]))))))) := by
    conv_lhs => unfold midPtsTable; rw [e1, e2, e3, e4, e5, e6, e7]
    simp only [List.append_assoc, List.cons_append]
  rw [heq_list]; exact s0

private def checkMidPairsFrom (hi_next lim_in add_lhs add_rhs acc : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | [(x_end, _, _, _)] => x_end == 202500 && acc + add_lhs + hi_next ≤ lo202500 + add_rhs
  | (_, lo_j, _, ds_j) :: r2 :: rest =>
    (acc + ds_j + hi_next ≤ lo_j + lim_in) &&
      checkMidPairsFrom hi_next lim_in add_lhs add_rhs (acc + ds_j) (r2 :: rest)

private def checkAllMidPairs : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | (x1, lo1, hi1, ds1) :: (x2, lo2, hi2, ds2) :: rest =>
    checkMidPairsFrom hi2 55000 0 20000 0 ((x1, lo1, hi1, ds1) :: (x2, lo2, hi2, ds2) :: rest) &&
      checkAllMidPairs ((x2, lo2, hi2, ds2) :: rest)

private lemma cert_mid_pairs_ok :
    (midB0.1 == 2000 && midB8.1 == 202500 &&
      checkAllMidPairs midPtsTable &&
      checkMidPairsFrom hi2000 24000 15000 0 0 midPtsTable) = true := by decide +kernel

-- Soundness of inner `checkLoPairsFrom` (carrying `prev` with `prev < z₁` and `acc + hi_i ≤ lo_prev + lim`):
private lemma candSumIco_zero_empty {a b : ℕ} (ha3 : 3 ≤ a) (hab : a ≤ b) (hlen : b - a ≤ 4096)
    (h0 : candSumIco a b = 0) :
    (Finset.Ico a b).filter Nat.Prime = ∅ := by
  rw [candSumIco_eq_filter_sum hab hlen] at h0
  ext p
  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
  rintro ⟨hp_ico, hpr⟩
  have hp3 : 3 ≤ p := le_trans ha3 (Finset.mem_Ico.mp hp_ico).1
  have hmem : p ∈ (Finset.Ico a b).filter (fun n => isCand450 n = true) :=
    Finset.mem_filter.mpr ⟨hp_ico, prime_imp_isCand450 hpr⟩
  have hle := Finset.single_le_sum (f := fun n => ceilDiv 10000000 (n - 2)) (fun _ _ => Nat.zero_le _) hmem
  rw [h0] at hle
  have hpos : 0 < ceilDiv 10000000 (p - 2) := by
    unfold ceilDiv
    exact Nat.div_pos (by lia) (by lia)
  lia

private def loGapPred (prev : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Prop
  | [] => prev < 2000 ∧ 2000 - (prev + 1) ≤ 64 ∧ candSumIco (prev + 1) 2000 = 0
  | r :: tl =>
    prev < r.1 ∧ r.1 - (prev + 1) ≤ 64 ∧ candSumIco (prev + 1) r.1 = 0 ∧ checkLoTable (r :: tl) = true

private lemma checkLoPairsFrom_step :
    ∀ (rest : List (ℕ × ℕ × ℕ × ℕ)) (prev lo_prev hi_prev hi_i lim acc : ℕ) (z₁ : ℝ),
      3 ≤ prev → (prev : ℝ) < z₁ → z₁ ≤ 2000 →
      llBoundsOk prev lo_prev hi_prev = true →
      acc + hi_i ≤ lo_prev + lim →
      loGapPred prev rest →
      checkLoPairsFrom hi_i lim acc rest = true →
      ((acc : ℝ) / 10000000 +
          ∑ p ∈ (Finset.Ico (prev + 1) (Nat.ceil z₁)).filter Nat.Prime, (1 / ((p : ℝ) - 2))) +
        (hi_i : ℝ) / 10000000 ≤ Real.log (Real.log z₁) + (lim : ℝ) / 10000000 ∧
      (z₁ = 2000 →
        ((acc : ℝ) / 10000000 +
            ∑ p ∈ (Finset.Ico (prev + 1) 2000).filter Nat.Prime, (1 / ((p : ℝ) - 2))) +
          (hi_i : ℝ) / 10000000 ≤ (lo2000 : ℝ) / 10000000 + 21000 / 10000000)
  | [], prev, lo_prev, hi_prev, hi_i, lim, acc, z₁, hp3, hpz, hz2000, hll_prev, hacc, hgap, hchk => by
    rcases hgap with ⟨hp2000, hlen, hcand0⟩
    have hemp2000 := candSumIco_zero_empty (by lia) (by lia : prev + 1 ≤ 2000) (by lia) hcand0
    have hcz : Nat.ceil z₁ ≤ 2000 := Nat.ceil_le.mpr hz2000
    have hemp_z : (Finset.Ico (prev + 1) (Nat.ceil z₁)).filter Nat.Prime = ∅ := by
      rw [← Finset.subset_empty, ← hemp2000]
      exact Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right hcz)
    rw [hemp_z, hemp2000, Finset.sum_empty, add_zero]
    have hlo_p := (llBoundsOk_sound hll_prev).1.trans
      (Real.log_le_log (Real.log_pos (by exact_mod_cast (by lia : 1 < prev)))
        (Real.log_le_log (by positivity) hpz.le))
    have hacc_r : (acc : ℝ) + (hi_i : ℝ) ≤ (lo_prev : ℝ) + (lim : ℝ) := by exact_mod_cast hacc
    simp only [checkLoPairsFrom, decide_eq_true_eq] at hchk
    have hchk_r : (acc : ℝ) + (hi_i : ℝ) ≤ (lo2000 : ℝ) + 21000 := by exact_mod_cast hchk
    exact ⟨by linarith, fun _ => by linarith⟩
  | (p', lo', hi', ds') :: tl, prev, lo_prev, hi_prev, hi_i, lim, acc, z₁,
      hp3, hpz, hz2000, hll_prev, hacc, hgap, hchk => by
    rcases hgap with ⟨hlt_p, hlen, hcand0, htbl⟩
    simp only [checkLoPairsFrom, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨hacc_next, hchk_tl⟩
    have hemp_gap := candSumIco_zero_empty (by lia) (by lia : prev + 1 ≤ p') (by lia) hcand0
    rcases le_or_gt z₁ (p' : ℝ) with hzp' | hzp'
    · have hcz : Nat.ceil z₁ ≤ p' := Nat.ceil_le.mpr hzp'
      have hemp_z : (Finset.Ico (prev + 1) (Nat.ceil z₁)).filter Nat.Prime = ∅ := by
        rw [← Finset.subset_empty, ← hemp_gap]
        exact Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right hcz)
      rw [hemp_z, Finset.sum_empty, add_zero]
      have hlo_p := (llBoundsOk_sound hll_prev).1.trans
        (Real.log_le_log (Real.log_pos (by exact_mod_cast (by lia : 1 < prev)))
          (Real.log_le_log (by positivity) hpz.le))
      have hacc_r : (acc : ℝ) + (hi_i : ℝ) ≤ (lo_prev : ℝ) + (lim : ℝ) := by exact_mod_cast hacc
      have hp'_lt2000 : p' < 2000 := by
        cases tl with
        | nil =>
          simp only [checkLoTable, Bool.and_eq_true, decide_eq_true_eq] at htbl
          exact htbl.1.1.1.1.1.2
        | cons r2 tl2 =>
          -- if z₁ = 2000 and z₁ ≤ p', absurd once we note all entries < 2000, or simply:
          -- Wait: if z₁ = 2000 and z₁ ≤ p', let's prove ∀ row ∈ L, checkLoTable L → row.1 < 2000?
          -- Even simpler: checkLoTable checks p' < 2000 at nil and p' < p'' inductively!
          by_contra hge
          have hmono : ∀ L0 : List (ℕ × ℕ × ℕ × ℕ), checkLoTable L0 = true →
              ∀ r ∈ L0, r.1 < 2000 := by
            intro L0
            induction L0 with
            | nil => simp
            | cons a as iha =>
              rcases a with ⟨pa, la, ha, da⟩
              cases as with
              | nil =>
                intro ht r hr; simp at hr; subst hr
                simp only [checkLoTable, Bool.and_eq_true, decide_eq_true_eq] at ht
                exact ht.1.1.1.1.1.2
              | cons b bs =>
                rcases b with ⟨pb, lb, hb, db⟩
                intro ht r hr
                simp only [checkLoTable, Bool.and_eq_true, decide_eq_true_eq] at ht
                have hb2000 := iha ht.2 (pb, lb, hb, db) List.mem_cons_self
                rcases List.mem_cons.mp hr with rfl | hrm
                · dsimp at hb2000 ⊢; linarith [ht.1.1.1.1.1.1.2]
                · exact iha ht.2 r hrm
          exact hge (hmono ((p', lo', hi', ds') :: r2 :: tl2) htbl (p', lo', hi', ds') List.mem_cons_self)
      exact ⟨by linarith, fun hz_eq => absurd (hz_eq ▸ hzp') (by exact_mod_cast Nat.not_le_of_lt hp'_lt2000)⟩
    · -- p' < z₁: split Ico (prev + 1) C into Ico (prev + 1) p' ∪ {p'} ∪ Ico (p' + 1) C!
      have hgap_tl : (3 ≤ p' ∧ llBoundsOk p' lo' hi' = true ∧ ceilDiv 10000000 (p' - 2) ≤ ds') ∧
          loGapPred p' tl := by
        cases tl with
        | nil =>
          simp only [checkLoTable, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htbl
          exact ⟨⟨htbl.1.1.1.1.1.1, htbl.1.1.1.2, htbl.1.1.2⟩,
            ⟨htbl.1.1.1.1.1.2, htbl.1.1.1.1.2, htbl.1.2⟩⟩
        | cons r2 tl2 =>
          rcases r2 with ⟨p'', lo'', hi'', ds''⟩
          simp only [checkLoTable, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htbl
          exact ⟨⟨htbl.1.1.1.1.1.1.1, htbl.1.1.1.1.2, htbl.1.1.1.2⟩,
            ⟨htbl.1.1.1.1.1.1.2, htbl.1.1.1.1.1.2, htbl.1.1.2, htbl.2⟩⟩
      have ih := checkLoPairsFrom_step tl p' lo' hi' hi_i lim (acc + ds') z₁
        hgap_tl.1.1 hzp' hz2000 hgap_tl.1.2.1 hacc_next hgap_tl.2 hchk_tl
      have hcz_gt : p' + 1 ≤ Nat.ceil z₁ := Nat.succ_le_of_lt (Nat.lt_ceil.mpr hzp')
      have hsplit_sum : ∀ C : ℕ, p' + 1 ≤ C →
          ∑ p ∈ (Finset.Ico (prev + 1) C).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
            (ds' : ℝ) / 10000000 +
              ∑ p ∈ (Finset.Ico (p' + 1) C).filter Nat.Prime, (1 / ((p : ℝ) - 2)) := by
        intro C hC
        have hs1 : Finset.Ico (prev + 1) C = Finset.Ico (prev + 1) p' ∪ (Finset.Ico p' (p' + 1) ∪ Finset.Ico (p' + 1) C) := by
          rw [Finset.Ico_union_Ico_eq_Ico (by lia : p' ≤ p' + 1) hC,
            Finset.Ico_union_Ico_eq_Ico (by lia : prev + 1 ≤ p') (by lia : p' ≤ C)]
        have hd1 : Disjoint (Finset.Ico (prev + 1) p') (Finset.Ico p' (p' + 1) ∪ Finset.Ico (p' + 1) C) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          simp only [Finset.mem_Ico, Finset.mem_union] at h1 h2; lia
        have hd2 : Disjoint (Finset.Ico p' (p' + 1)) (Finset.Ico (p' + 1) C) := by
          rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_Ico] at h1 h2; lia
        rw [hs1, Finset.filter_union, Finset.sum_union (hd1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          hemp_gap, Finset.sum_empty, zero_add, Finset.filter_union,
          Finset.sum_union (hd2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        have hsingle : ∑ p ∈ (Finset.Ico p' (p' + 1)).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
            (ds' : ℝ) / 10000000 := by
          rw [Nat.Ico_succ_singleton]
          by_cases hpr : Nat.Prime p'
          · rw [Finset.filter_true_of_mem (fun x hx => by rw [Finset.mem_singleton] at hx; rwa [hx]),
              Finset.sum_singleton]
            have hc := ceilDiv_ge (a := 10000000) (b := p' - 2) (by lia)
            rw [Nat.cast_sub (by lia : 2 ≤ p')] at hc
            have hc2 : (ceilDiv 10000000 (p' - 2) : ℝ) ≤ (ds' : ℝ) := by exact_mod_cast hgap_tl.1.2.2
            have hm := div_le_div_of_nonneg_right (hc.trans hc2) (by norm_num : (0 : ℝ) ≤ 10000000)
            have hdiv : (10000000 : ℝ) / ((p' : ℝ) - 2) / 10000000 = 1 / ((p' : ℝ) - 2) := by ring
            exact hdiv ▸ hm
          · rw [Finset.filter_false_of_mem (fun x hx => by rw [Finset.mem_singleton] at hx; rwa [hx]),
              Finset.sum_empty]
            positivity
        linarith
      have hb1 := hsplit_sum (Nat.ceil z₁) hcz_gt
      have hcast_add : ((acc + ds' : ℕ) : ℝ) / 10000000 = (acc : ℝ) / 10000000 + (ds' : ℝ) / 10000000 := by
        push_cast; ring
      rw [hcast_add] at ih
      refine ⟨by linarith [ih.1], fun hz_eq => ?_⟩
      have hb2 := hsplit_sum 2000 (by subst hz_eq; simpa using hcz_gt)
      linarith [ih.2 hz_eq]

private lemma lo29Table_outer :
    ∀ (L : List (ℕ × ℕ × ℕ × ℕ)) (prev p_cut lim : ℕ) (w z₁ : ℝ),
      2 ≤ prev → 1 < w → (prev : ℝ) < w → w ≤ z₁ → z₁ ≤ 2000 →
      (p_cut = 29 ∧ lim = 520000 ∨ p_cut = 151 ∧ lim = 131000) →
      (p_cut : ℝ) ≤ w →
      checkLoTable L = true →
      (match L with
        | [] => prev < 2000 ∧ 2000 - (prev + 1) ≤ 64 ∧ candSumIco (prev + 1) 2000 = 0
        | (p0, _, _, _) :: _ => prev < p0 ∧ p0 - (prev + 1) ≤ 64 ∧ candSumIco (prev + 1) p0 = 0) →
      (∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
        Real.log (Real.log z₁ / Real.log w) + (lim : ℝ) / 10000000) ∧
      (z₁ = 2000 →
        ∑ p ∈ (Finset.Ico (Nat.ceil w) 2000).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
          (lo2000 : ℝ) / 10000000 - Real.log (Real.log w) + 21000 / 10000000)
  | [], prev, p_cut, lim, w, z₁, hprev2, hw1, hpw, hwz, hz2000, hmode, _, _, hgap => by
    rcases hgap with ⟨_, hlen, hcand0⟩
    have hemp2000 := candSumIco_zero_empty (by lia) (by lia : prev + 1 ≤ 2000) (by lia) hcand0
    have hcw_ge : prev + 1 ≤ Nat.ceil w := Nat.succ_le_of_lt (Nat.lt_ceil.mpr hpw)
    have hcz_le : Nat.ceil z₁ ≤ 2000 := Nat.ceil_le.mpr hz2000
    have hemp1 : (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime = ∅ := by
      rw [← Finset.subset_empty, ← hemp2000]
      exact Finset.filter_subset_filter _ (Finset.Ico_subset_Ico hcw_ge hcz_le)
    have hemp2 : (Finset.Ico (Nat.ceil w) 2000).filter Nat.Prime = ∅ := by
      rw [← Finset.subset_empty, ← hemp2000]
      exact Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_left hcw_ge)
    rw [hemp1, hemp2, Finset.sum_empty]
    have hll_nn : 0 ≤ Real.log (Real.log z₁ / Real.log w) :=
      Real.log_nonneg ((one_le_div (Real.log_pos hw1)).mpr
        (Real.log_le_log (by linarith) hwz))
    have hlim_nn : 0 ≤ (lim : ℝ) / 10000000 := by positivity
    refine ⟨by linarith, fun hz_eq => ?_⟩
    -- Wait: for z₁ = 2000 and empty prime sum (1999 < w ≤ 2000), lo2000 / 10^7 - log(log w) ≥ lo2000/10^7 - log(log 2000) ≥ -2 / 10^7 ≥ -21000 / 10^7!
    have h2000_ll := llBoundsOk_sound (by
      have h := cert_lo29_ok; simp only [Bool.and_eq_true] at h; exact h.1.1)
    have hlw_le : Real.log (Real.log w) ≤ Real.log (Real.log 2000) :=
      Real.log_le_log (Real.log_pos hw1) (Real.log_le_log (by linarith) (hwz.trans hz2000))
    have hgap2000 : hi2000 ≤ lo2000 + 21000 := by decide
    have hgap_r : (hi2000 : ℝ) ≤ (lo2000 : ℝ) + 21000 := by exact_mod_cast hgap2000
    linarith [h2000_ll.2]
  | (p0, lo0, hi0, ds0) :: tl, prev, p_cut, lim, w, z₁, hprev2, hw1, hpw, hwz, hz2000, hmode, hpcut, htbl, hgap => by
    rcases hgap with ⟨hlt_p0, hlen0, hcand0⟩
    have hemp_pre := candSumIco_zero_empty (by lia) (by lia : prev + 1 ≤ p0) (by lia) hcand0
    have hcw_ge : prev + 1 ≤ Nat.ceil w := Nat.succ_le_of_lt (Nat.lt_ceil.mpr hpw)
    rcases lt_or_ge (p0 : ℝ) w with hp0_lt_w | hw_le_p0
    · -- p0 < w: recurse on tl with prev' := p0!
      cases tl with
      | nil =>
        simp only [checkLoTable, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htbl
        exact lo29Table_outer [] p0 p_cut lim w z₁ (by lia) hw1 hp0_lt_w hwz hz2000 hmode hpcut rfl
          ⟨htbl.1.1.1.1.1.2, htbl.1.1.1.1.2, htbl.1.2⟩
      | cons r2 tl2 =>
        rcases r2 with ⟨p1, lo1, hi1, ds1⟩
        simp only [checkLoTable, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htbl
        exact lo29Table_outer ((p1, lo1, hi1, ds1) :: tl2) p0 p_cut lim w z₁ (by lia) hw1 hp0_lt_w hwz
          hz2000 hmode hpcut htbl.2 ⟨htbl.1.1.1.1.1.1.2, htbl.1.1.1.1.1.2, htbl.1.1.2⟩
    · rcases le_or_gt z₁ (p0 : ℝ) with hzp0 | hp0_lt_z
      · -- z₁ ≤ p0: no primes in [⌈w⌉, ⌈z₁⌉)
        have hcz_le : Nat.ceil z₁ ≤ p0 := Nat.ceil_le.mpr hzp0
        have hemp1 : (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime = ∅ := by
          rw [← Finset.subset_empty, ← hemp_pre]
          exact Finset.filter_subset_filter _ (Finset.Ico_subset_Ico hcw_ge hcz_le)
        rw [hemp1, Finset.sum_empty]
        have hll_nn : 0 ≤ Real.log (Real.log z₁ / Real.log w) :=
          Real.log_nonneg ((one_le_div (Real.log_pos hw1)).mpr
            (Real.log_le_log (by linarith) hwz))
        have hp0_lt2000 : p0 < 2000 := by
          have hmono : ∀ L0 : List (ℕ × ℕ × ℕ × ℕ), checkLoTable L0 = true →
              ∀ r ∈ L0, r.1 < 2000 := by
            intro L0; induction L0 with
            | nil => simp
            | cons a as iha =>
              rcases a with ⟨pa, la, ha, da⟩
              cases as with
              | nil =>
                intro ht r hr; simp at hr; subst hr
                simp only [checkLoTable, Bool.and_eq_true, decide_eq_true_eq] at ht
                exact ht.1.1.1.1.1.2
              | cons b bs =>
                rcases b with ⟨pb, lb, hb, db⟩
                intro ht r hr
                simp only [checkLoTable, Bool.and_eq_true, decide_eq_true_eq] at ht
                have hb2000 := iha ht.2 (pb, lb, hb, db) List.mem_cons_self
                rcases List.mem_cons.mp hr with rfl | hrm
                · dsimp at hb2000 ⊢; linarith [ht.1.1.1.1.1.1.2]
                · exact iha ht.2 r hrm
          exact hmono _ htbl (p0, lo0, hi0, ds0) List.mem_cons_self
        have hlim_nn : 0 ≤ (lim : ℝ) / 10000000 := by positivity
        exact ⟨by linarith, fun hz_eq => absurd (hz_eq ▸ hzp0) (by exact_mod_cast Nat.not_le_of_lt hp0_lt2000)⟩
      · -- w ≤ p0 < z₁: apply checkLoPairsFrom_step starting at p0!
        set lim0 : ℕ := if 151 ≤ p0 then 131000 else 520000
        have hlim_le : lim0 ≤ lim := by
          dsimp [lim0]
          rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · split_ifs <;> lia
          · have : 151 ≤ p0 := by exact_mod_cast hpcut.trans hw_le_p0
            simp [this]
        have hextr : 3 ≤ p0 ∧ llBoundsOk p0 lo0 hi0 = true ∧ ceilDiv 10000000 (p0 - 2) ≤ ds0 ∧
            ds0 + hi0 ≤ lo0 + lim0 ∧ checkLoPairsFrom hi0 lim0 ds0 tl = true ∧
            loGapPred p0 tl := by
          cases tl with
          | nil =>
            simp only [checkLoTable, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htbl
            have hp0p := htbl.2
            simp only [checkLoPairsFrom, zero_add, Bool.and_eq_true, decide_eq_true_eq] at hp0p
            exact ⟨htbl.1.1.1.1.1.1, htbl.1.1.1.2, htbl.1.1.2, hp0p.1,
              by simp only [checkLoPairsFrom, decide_eq_true_eq]; exact hp0p.2,
              ⟨htbl.1.1.1.1.1.2, htbl.1.1.1.1.2, htbl.1.2⟩⟩
          | cons r2 tl2 =>
            rcases r2 with ⟨p1, lo1, hi1, ds1⟩
            simp only [checkLoTable, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htbl
            have hp0p := htbl.1.2
            rw [checkLoPairsFrom] at hp0p
            simp only [zero_add, Bool.and_eq_true, decide_eq_true_eq] at hp0p
            exact ⟨htbl.1.1.1.1.1.1.1, htbl.1.1.1.1.2, htbl.1.1.1.2, hp0p.1, hp0p.2,
              ⟨htbl.1.1.1.1.1.1.2, htbl.1.1.1.1.1.2, htbl.1.1.2, htbl.2⟩⟩
        have hstep := checkLoPairsFrom_step tl p0 lo0 hi0 hi0 lim0 ds0 z₁
          hextr.1 hp0_lt_z hz2000 hextr.2.1 hextr.2.2.2.1 hextr.2.2.2.2.2 hextr.2.2.2.2.1
        have hhi_w : Real.log (Real.log w) ≤ (hi0 : ℝ) / 10000000 :=
          (Real.log_le_log (Real.log_pos hw1) (Real.log_le_log (by linarith) hw_le_p0)).trans
            (llBoundsOk_sound hextr.2.1).2
        have hsplit_w : ∀ C : ℕ, p0 + 1 ≤ C →
            ∑ p ∈ (Finset.Ico (Nat.ceil w) C).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
              (ds0 : ℝ) / 10000000 +
                ∑ p ∈ (Finset.Ico (p0 + 1) C).filter Nat.Prime, (1 / ((p : ℝ) - 2)) := by
          intro C hC
          have hcw_le_p0 : Nat.ceil w ≤ p0 := Nat.ceil_le.mpr hw_le_p0
          have hs1 : Finset.Ico (Nat.ceil w) C =
              Finset.Ico (Nat.ceil w) p0 ∪ (Finset.Ico p0 (p0 + 1) ∪ Finset.Ico (p0 + 1) C) := by
            rw [Finset.Ico_union_Ico_eq_Ico (by lia : p0 ≤ p0 + 1) hC, Finset.Ico_union_Ico_eq_Ico hcw_le_p0 (by lia : p0 ≤ C)]
          have hd1 : Disjoint (Finset.Ico (Nat.ceil w) p0) (Finset.Ico p0 (p0 + 1) ∪ Finset.Ico (p0 + 1) C) := by
            rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ico, Finset.mem_union] at h1 h2; lia
          have hd2 : Disjoint (Finset.Ico p0 (p0 + 1)) (Finset.Ico (p0 + 1) C) := by
            rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_Ico] at h1 h2; lia
          have hemp_w : (Finset.Ico (Nat.ceil w) p0).filter Nat.Prime = ∅ := by
            rw [← Finset.subset_empty, ← hemp_pre]
            exact Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_left hcw_ge)
          rw [hs1, Finset.filter_union, Finset.sum_union (hd1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
            hemp_w, Finset.sum_empty, zero_add, Finset.filter_union,
            Finset.sum_union (hd2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
            Nat.Ico_succ_singleton]
          have hsingle : ∑ p ∈ ({p0} : Finset ℕ).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
              (ds0 : ℝ) / 10000000 := by
            by_cases hpr : Nat.Prime p0
            · rw [Finset.filter_true_of_mem (fun x hx => by rw [Finset.mem_singleton] at hx; rwa [hx]),
                Finset.sum_singleton]
              have hc := ceilDiv_ge (a := 10000000) (b := p0 - 2) (by lia)
              rw [Nat.cast_sub (by lia : 2 ≤ p0)] at hc
              have hc2 : (ceilDiv 10000000 (p0 - 2) : ℝ) ≤ (ds0 : ℝ) := by exact_mod_cast hextr.2.2.1
              have hm := div_le_div_of_nonneg_right (hc.trans hc2) (by norm_num : (0 : ℝ) ≤ 10000000)
              have hdiv : (10000000 : ℝ) / ((p0 : ℝ) - 2) / 10000000 = 1 / ((p0 : ℝ) - 2) := by ring
              exact hdiv ▸ hm
            · rw [Finset.filter_false_of_mem (fun x hx => by rw [Finset.mem_singleton] at hx; rwa [hx]),
                Finset.sum_empty]; positivity
          linarith
        have hcz_gt : p0 + 1 ≤ Nat.ceil z₁ := Nat.succ_le_of_lt (Nat.lt_ceil.mpr hp0_lt_z)
        have hb1 := hsplit_w (Nat.ceil z₁) hcz_gt
        have hll_div : Real.log (Real.log z₁) - Real.log (Real.log w) =
            Real.log (Real.log z₁ / Real.log w) :=
          (Real.log_div (Real.log_pos (lt_trans hw1 (lt_of_le_of_lt hw_le_p0 hp0_lt_z))).ne'
            (Real.log_pos hw1).ne').symm
        have hlim_r : (lim0 : ℝ) ≤ (lim : ℝ) := by exact_mod_cast hlim_le
        refine ⟨by linarith [hstep.1, hll_div], fun hz_eq => ?_⟩
        have hb2 := hsplit_w 2000 (by subst hz_eq; simpa using hcz_gt)
        linarith [hstep.2 hz_eq]

private lemma checkMidSteps_lt_end :
    ∀ (L : List (ℕ × ℕ × ℕ × ℕ)),
      checkAdjSteps L = true →
      (∃ r_last ∈ L, r_last.1 = 202500 ∧ L.getLast? = some r_last) →
      ∀ x0 lo0 hi0 ds0 b tl2, L = (x0, lo0, hi0, ds0) :: b :: tl2 → b.1 ≤ 202500 := by
  intro L
  induction L with
  | nil => intros _ _ _ _ _ _ _ _ h; simp at h
  | cons a tl ih =>
    intro hadj ⟨rl, _, hrl_eq, hlast⟩ x0 lo0 hi0 ds0 b tl2 heq
    rcases heq with ⟨rfl, rfl⟩
    rcases b with ⟨x1, lo1, hi1, ds1⟩
    simp only [checkAdjSteps, Bool.and_eq_true, decide_eq_true_eq] at hadj
    cases tl2 with
    | nil =>
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast; dsimp at hrl_eq ⊢; lia
    | cons c tl3 =>
      have hsub := ih hadj.2 ⟨rl, by
        rw [List.getLast?_cons_cons] at hlast
        exact List.mem_of_getLast? hlast, hrl_eq, by rwa [List.getLast?_cons_cons] at hlast⟩
        x1 lo1 hi1 ds1 c tl3 rfl
      simp only [checkAdjSteps, Bool.and_eq_true, decide_eq_true_eq] at hadj
      have hlt_c : x1 < c.1 := by
        rcases c with ⟨xc, lc, hc, dc⟩
        exact hadj.2.1.1.1.1.2
      dsimp; lia

private lemma checkMidPairsFrom_sound :
    ∀ (L : List (ℕ × ℕ × ℕ × ℕ)) (hi_next lim_in add_lhs add_rhs acc : ℕ) (z₁ : ℝ),
      checkAdjSteps L = true →
      checkMidPairsFrom hi_next lim_in add_lhs add_rhs acc L = true →
      ∀ r0, L.head? = some r0 →
      (r0.1 : ℝ) < z₁ → z₁ ≤ 202500 →
      (((acc : ℝ) / 10000000 +
          ∑ p ∈ (Finset.Ico r0.1 (Nat.ceil z₁)).filter Nat.Prime, (1 / ((p : ℝ) - 2))) +
        (hi_next : ℝ) / 10000000 ≤ Real.log (Real.log z₁) + (lim_in : ℝ) / 10000000) ∧
      (z₁ = 202500 →
        ((acc : ℝ) / 10000000 +
            ∑ p ∈ (Finset.Ico r0.1 202500).filter Nat.Prime, (1 / ((p : ℝ) - 2))) +
          (add_lhs : ℝ) / 10000000 + (hi_next : ℝ) / 10000000 ≤
            (lo202500 : ℝ) / 10000000 + (add_rhs : ℝ) / 10000000) := by
  intro L
  induction L with
  | nil => intros _ _ _ _ _ _ _ _ _ hh; simp at hh
  | cons a tl ih =>
    rcases a with ⟨x0, lo0, hi0, ds0⟩
    cases tl with
    | nil =>
      intro hi_next lim_in add_lhs add_rhs acc z₁ _ hchk r0 hh hxz hzW
      simp at hh; subst hh
      simp only [checkMidPairsFrom, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      rcases hchk with ⟨hx_eq, _⟩
      subst hx_eq; dsimp at hxz; linarith
    | cons b tl2 =>
      rcases b with ⟨x1, lo1, hi1, ds1⟩
      intro hi_next lim_in add_lhs add_rhs acc z₁ hadj hchk r0 hh hxz hzW
      simp at hh; subst hh; dsimp at hxz ⊢
      simp only [checkAdjSteps, Bool.and_eq_true, decide_eq_true_eq] at hadj
      rcases hadj with ⟨⟨⟨⟨⟨hx2000, hlt_x⟩, _hlen⟩, hll0⟩, hcand_ds⟩, hadj_tl⟩
      have hx3 : 3 ≤ x0 := by lia
      simp only [checkMidPairsFrom, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨hacc_in, hchk_tl⟩
      have hseg : ∑ p ∈ (Finset.Ico x0 x1).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
          (ds0 : ℝ) / 10000000 := by
        refine (prime_sum_Ico_le_candSumFast hx2000 hlt_x.le).trans ?_
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcand_ds) (by norm_num)
      rcases le_or_gt z₁ (x1 : ℝ) with hzx1 | hx1z
      · have hcz_le : Nat.ceil z₁ ≤ x1 := Nat.ceil_le.mpr hzx1
        have hsub_z : ∑ p ∈ (Finset.Ico x0 (Nat.ceil z₁)).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
            (ds0 : ℝ) / 10000000 := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right hcz_le)) ?_).trans hseg
          intro p hp _
          have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast le_trans (by lia : 3 ≤ x0) (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
          exact one_div_nonneg.mpr (by linarith)
        have hlo0_z := (llBoundsOk_sound hll0).1.trans
          (Real.log_le_log (Real.log_pos (by exact_mod_cast (by lia : 1 < x0)))
            (Real.log_le_log (by positivity) hxz.le))
        have hacc_r : (acc : ℝ) + (ds0 : ℝ) + (hi_next : ℝ) ≤ (lo0 : ℝ) + (lim_in : ℝ) := by
          exact_mod_cast hacc_in
        refine ⟨by linarith, fun hz_eq => ?_⟩
        cases tl2 with
        | nil =>
          simp only [checkMidPairsFrom, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk_tl
          rcases hchk_tl with ⟨hx1_eq, hacc_end⟩
          subst hx1_eq; subst hz_eq
          have hend_r : (acc : ℝ) + (ds0 : ℝ) + (add_lhs : ℝ) + (hi_next : ℝ) ≤
              (lo202500 : ℝ) + (add_rhs : ℝ) := by exact_mod_cast hacc_end
          linarith
        | cons r3 tl3 =>
          exfalso
          -- Extract x_end = 202500 from checkMidPairsFrom on (x1, ..) :: r3 :: tl3:
          have hget_end : ∀ M0 acc0, checkAdjSteps M0 = true →
              checkMidPairsFrom hi_next lim_in add_lhs add_rhs acc0 M0 = true →
              ∀ u v ws, M0 = u :: v :: ws → u.1 < 202500 := by
            intro M0
            induction M0 with
            | nil => intros _ _ _ _ _ _ h; simp at h
            | cons m0 ms ihm =>
              intro acc0 hadjM hchkM u v ws heqM
              rcases heqM with ⟨rfl, rfl⟩
              rcases m0 with ⟨xu, lu, hu, du⟩
              rcases v with ⟨xv, lv, hv, dv⟩
              simp only [checkAdjSteps, Bool.and_eq_true, decide_eq_true_eq] at hadjM
              simp only [checkMidPairsFrom, Bool.and_eq_true, decide_eq_true_eq] at hchkM
              cases ws with
              | nil =>
                have hm2 := hchkM.2
                simp only [checkMidPairsFrom, Bool.and_eq_true, beq_iff_eq] at hm2
                dsimp; linarith [hadjM.1.1.1.1.2, hm2.1]
              | cons w0 ws2 =>
                have hlt_v := ihm (acc0 + du) hadjM.2 hchkM.2 (xv, lv, hv, dv) w0 ws2 rfl
                dsimp at hlt_v ⊢; linarith [hadjM.1.1.1.1.2]
          have hx1_lt := hget_end ((x1, lo1, hi1, ds1) :: r3 :: tl3) (acc + ds0) hadj_tl hchk_tl
            (x1, lo1, hi1, ds1) r3 tl3 rfl
          dsimp at hx1_lt; subst hz_eq
          exact absurd hzx1 (by exact_mod_cast Nat.not_le_of_lt hx1_lt)
      · -- x1 < z₁: split at x1 and apply IH!
        have hstep := ih hi_next lim_in add_lhs add_rhs (acc + ds0) z₁ hadj_tl hchk_tl
          (x1, lo1, hi1, ds1) rfl hx1z hzW
        have hcz_ge : x1 ≤ Nat.ceil z₁ := le_of_lt (Nat.lt_ceil.mpr hx1z)
        have hsplit : ∀ C : ℕ, x1 ≤ C →
            ∑ p ∈ (Finset.Ico x0 C).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
              (ds0 : ℝ) / 10000000 +
                ∑ p ∈ (Finset.Ico x1 C).filter Nat.Prime, (1 / ((p : ℝ) - 2)) := by
          intro C hC
          have hs : Finset.Ico x0 C = Finset.Ico x0 x1 ∪ Finset.Ico x1 C :=
            (Finset.Ico_union_Ico_eq_Ico hlt_x.le hC).symm
          have hd : Disjoint (Finset.Ico x0 x1) (Finset.Ico x1 C) := by
            rw [Finset.disjoint_left]; intro p h1 h2; rw [Finset.mem_Ico] at h1 h2; lia
          rw [hs, Finset.filter_union,
            Finset.sum_union (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
          linarith
        have hcast_a : ((acc + ds0 : ℕ) : ℝ) / 10000000 = (acc : ℝ) / 10000000 + (ds0 : ℝ) / 10000000 := by
          push_cast; ring
        rw [hcast_a] at hstep
        have hb1 := hsplit (Nat.ceil z₁) hcz_ge
        refine ⟨by linarith [hstep.1], fun hz_eq => ?_⟩
        have hb2 := hsplit 202500 (by subst hz_eq; simpa using hcz_ge)
        linarith [hstep.2 hz_eq]

private lemma midPts_outer :
    ∀ (L : List (ℕ × ℕ × ℕ × ℕ)) (w z₁ : ℝ),
      checkAdjSteps L = true →
      checkAllMidPairs L = true →
      (∃ rl, L.getLast? = some rl ∧ rl.1 = 202500) →
      ∀ r0, L.head? = some r0 →
      (r0.1 : ℝ) ≤ w → w < z₁ → z₁ ≤ 202500 →
      (∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
        Real.log (Real.log z₁ / Real.log w) + 55000 / 10000000) ∧
      (z₁ = 202500 →
        ∑ p ∈ (Finset.Ico (Nat.ceil w) 202500).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
          (lo202500 : ℝ) / 10000000 - Real.log (Real.log w) + 20000 / 10000000) := by
  intro L
  induction L with
  | nil => intros _ _ _ _ _ _ hh; simp at hh
  | cons a tl ih =>
    rcases a with ⟨x0, lo0, hi0, ds0⟩
    cases tl with
    | nil =>
      intro w z₁ _ _ ⟨rl, hlast, hrl_eq⟩ r0 hh hxw hwz hzW
      simp at hh hlast; subst hh; subst hlast; dsimp at hrl_eq hxw
      subst hrl_eq; push_cast at hxw; linarith
    | cons b tl2 =>
      rcases b with ⟨x1, lo1, hi1, ds1⟩
      intro w z₁ hadj hall hlast r0 hh hxw hwz hzW
      simp at hh; subst hh; dsimp at hxw
      have hadj_full := hadj
      simp only [checkAdjSteps, Bool.and_eq_true, decide_eq_true_eq] at hadj
      rcases hadj with ⟨⟨⟨⟨⟨hx3, _⟩, _⟩, _⟩, _⟩, hadj_tl⟩
      simp only [checkAllMidPairs, Bool.and_eq_true] at hall
      rcases hall with ⟨hpairs, hall_tl⟩
      have hlast_tl : ∃ rl, ((x1, lo1, hi1, ds1) :: tl2).getLast? = some rl ∧ rl.1 = 202500 := by
        rcases hlast with ⟨rl, hl, heq⟩
        rw [List.getLast?_cons_cons] at hl
        exact ⟨rl, hl, heq⟩
      rcases lt_or_ge (x1 : ℝ) w with hx1w | hwx1
      · exact ih w z₁ hadj_tl hall_tl hlast_tl (x1, lo1, hi1, ds1) rfl hx1w.le hwz hzW
      · have hll1 : llBoundsOk x1 lo1 hi1 = true := by
          cases tl2 with
          | nil =>
            simp only [checkAdjSteps, Bool.and_eq_true] at hadj_tl
            exact hadj_tl.2
          | cons c tl3 =>
            rcases c with ⟨xc, lc, hc, dc⟩
            simp only [checkAdjSteps, Bool.and_eq_true] at hadj_tl
            exact hadj_tl.1.1.2
        have hw1 : 1 < w := lt_of_lt_of_le (by exact_mod_cast (by lia : 1 < x0)) hxw
        have hhi_w : Real.log (Real.log w) ≤ (hi1 : ℝ) / 10000000 :=
          (Real.log_le_log (Real.log_pos hw1) (Real.log_le_log (by linarith) hwx1)).trans
            (llBoundsOk_sound hll1).2
        have hstep := checkMidPairsFrom_sound
          ((x0, lo0, hi0, ds0) :: (x1, lo1, hi1, ds1) :: tl2)
          hi1 55000 0 20000 0 z₁ hadj_full hpairs (x0, lo0, hi0, ds0) rfl
          (lt_of_le_of_lt hxw hwz) hzW
        dsimp at hstep
        simp only [Nat.cast_zero, zero_div, zero_add] at hstep
        have hcw_ge : x0 ≤ Nat.ceil w := by exact_mod_cast hxw.trans (Nat.le_ceil w)
        have hsub_sum : ∀ C : ℕ,
            ∑ p ∈ (Finset.Ico (Nat.ceil w) C).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
              ∑ p ∈ (Finset.Ico x0 C).filter Nat.Prime, (1 / ((p : ℝ) - 2)) := by
          intro C
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_left hcw_ge)) fun p hp _ => ?_
          have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast le_trans (by lia : 3 ≤ x0) (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
          exact one_div_nonneg.mpr (by linarith)
        have hll_div : Real.log (Real.log z₁) - Real.log (Real.log w) =
            Real.log (Real.log z₁ / Real.log w) :=
          (Real.log_div (Real.log_pos (lt_trans hw1 hwz)).ne' (Real.log_pos hw1).ne').symm
        exact ⟨by linarith [hsub_sum (Nat.ceil z₁), hstep.1, hll_div],
          fun hz_eq => by linarith [hsub_sum 202500, hstep.2 hz_eq]⟩

private lemma sum_Ico_2000_to_mid (z₁ : ℝ) (hz1 : 2000 < z₁) (hz2 : z₁ ≤ 202500) :
    (∑ p ∈ (Finset.Ico 2000 (Nat.ceil z₁)).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
      Real.log (Real.log z₁) - (hi2000 : ℝ) / 10000000 + 24000 / 10000000) ∧
    (z₁ = 202500 →
      ∑ p ∈ (Finset.Ico 2000 202500).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
        (lo202500 : ℝ) / 10000000 - (hi2000 : ℝ) / 10000000 - 15000 / 10000000) := by
  have hpairs := cert_mid_pairs_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hpairs
  have hhead : midPtsTable.head? = some midB0 := by decide
  have hstep := checkMidPairsFrom_sound midPtsTable hi2000 24000 15000 0 0 z₁
    cert_mid_adj_all hpairs.2 midB0 hhead (by rw [hpairs.1.1.1]; exact_mod_cast hz1) hz2
  rw [hpairs.1.1.1] at hstep
  simp only [Nat.cast_zero, zero_div, zero_add] at hstep
  exact ⟨by linarith [hstep.1], fun hz_eq => by linarith [hstep.2 hz_eq]⟩

private lemma midPtsTable_head_last :
    midPtsTable.head? = some midB0 ∧ midB0.1 = 2000 ∧
    (∃ rl, midPtsTable.getLast? = some rl ∧ rl.1 = 202500) := by
  refine ⟨by decide, by decide, ⟨midB8, ?_, by decide⟩⟩
  unfold midPtsTable
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil midB8 [])]
  rfl

private lemma sum_prime_inv_pred2_master (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {p_cut lim : ℕ} (hmode : p_cut = 29 ∧ lim = 520000 ∨ p_cut = 151 ∧ lim = 131000)
    {w z₁ : ℝ} (hw : (p_cut : ℝ) ≤ w) (hwz : w ≤ z₁) :
    ∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
      Real.log (Real.log z₁ / Real.log w) + (lim : ℝ) / 10000000 := by
  have hw_gt1 : 1 < w := by
    rcases hmode with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num at hw <;> linarith
  have hlim_ge : (131000 : ℝ) ≤ (lim : ℝ) := by
    rcases hmode with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  rcases eq_or_lt_of_le hwz with rfl | hwz_lt
  · simp; positivity
  have hlo_cert := cert_lo29_ok
  simp only [Bool.and_eq_true] at hlo_cert
  have h2000_ll := llBoundsOk_sound hlo_cert.1.1
  have hW_ll := llBoundsOk_sound hlo_cert.1.2
  have hgap2000 : (hi2000 : ℝ) - (lo2000 : ℝ) ≤ 10 := by
    have : hi2000 ≤ lo2000 + 10 := by decide
    have hr : (hi2000 : ℝ) ≤ (lo2000 : ℝ) + 10 := by exact_mod_cast this
    linarith
  have hgapW : (hi202500 : ℝ) - (lo202500 : ℝ) ≤ 10 := by
    have : hi202500 ≤ lo202500 + 10 := by decide
    have hr : (hi202500 : ℝ) ≤ (lo202500 : ℝ) + 10 := by exact_mod_cast this
    linarith
  have hsplit_ico : ∀ {a b c : ℕ}, a ≤ b → b ≤ c →
      ∑ p ∈ (Finset.Ico a c).filter Nat.Prime, (1 / ((p : ℝ) - 2)) =
        (∑ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 / ((p : ℝ) - 2))) +
          ∑ p ∈ (Finset.Ico b c).filter Nat.Prime, (1 / ((p : ℝ) - 2)) := by
    intro a b c hab hbc
    have hs : Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c :=
      (Finset.Ico_union_Ico_eq_Ico hab hbc).symm
    have hd : Disjoint (Finset.Ico a b) (Finset.Ico b c) := by
      rw [Finset.disjoint_left]; intro p h1 h2; rw [Finset.mem_Ico] at h1 h2; lia
    rw [hs, Finset.filter_union,
      Finset.sum_union (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  -- Split on w < 2000 vs 2000 ≤ w < 202500 vs 202500 ≤ w:
  rcases lt_or_ge w 2000 with hw2000 | hw2000
  · have hlo_gap : match lo29Table with
        | [] => 28 < 2000 ∧ 2000 - (28 + 1) ≤ 64 ∧ candSumIco (28 + 1) 2000 = 0
        | (p0, _, _, _) :: _ => 28 < p0 ∧ p0 - (28 + 1) ≤ 64 ∧ candSumIco (28 + 1) p0 = 0 := by
      dsimp only [lo29Table]; decide
    have hpw28 : (28 : ℝ) < w := by
      rcases hmode with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num at hw <;> linarith
    rcases le_or_gt z₁ 2000 with hz2000 | hz2000
    · exact (lo29Table_outer lo29Table 28 p_cut lim w z₁ (by norm_num) hw_gt1 hpw28 hwz hz2000
        hmode hw hlo_cert.2 hlo_gap).1
    · have hc_lo := (lo29Table_outer lo29Table 28 p_cut lim w 2000 (by norm_num) hw_gt1 hpw28
        hw2000.le le_rfl hmode hw hlo_cert.2 hlo_gap).2 rfl
      rcases le_or_gt z₁ 202500 with hzW | hzW
      · have hc_mid := (sum_Ico_2000_to_mid z₁ hz2000 hzW).1
        rw [hsplit_ico (Nat.ceil_le.mpr hw2000.le) (le_of_lt (Nat.lt_ceil.mpr hz2000))]
        have hll_div : Real.log (Real.log z₁) - Real.log (Real.log w) =
            Real.log (Real.log z₁ / Real.log w) :=
          (Real.log_div (Real.log_pos (by linarith)).ne' (Real.log_pos hw_gt1).ne').symm
        linarith
      · have hc_mid := (sum_Ico_2000_to_mid 202500 (by norm_num) le_rfl).2 rfl
        have hc_ana := sum_prime_inv_pred2_Ico_le_from_202500 hRH (w := 202500) (z₁ := z₁)
          le_rfl hzW.le
        simp only [Nat.ceil_ofNat] at hc_ana
        rw [hsplit_ico (b := 202500) (Nat.ceil_le.mpr (by linarith : w ≤ 202500))
            (le_of_lt (Nat.lt_ceil.mpr hzW)),
          hsplit_ico (b := 2000) (Nat.ceil_le.mpr hw2000.le) (by norm_num : 2000 ≤ 202500)]
        have hll1 : Real.log (Real.log z₁ / Real.log 202500) =
            Real.log (Real.log z₁) - Real.log (Real.log 202500) :=
          Real.log_div (Real.log_pos (by linarith)).ne' (Real.log_pos (by norm_num)).ne'
        have hll2 : Real.log (Real.log z₁ / Real.log w) =
            Real.log (Real.log z₁) - Real.log (Real.log w) :=
          Real.log_div (Real.log_pos (by linarith)).ne' (Real.log_pos hw_gt1).ne'
        linarith [hW_ll.2]
  · rcases lt_or_ge w 202500 with hwW | hwW
    · rcases midPtsTable_head_last with ⟨hhd, hb0_eq, hlast⟩
      have hpairs := cert_mid_pairs_ok
      simp only [Bool.and_eq_true] at hpairs
      rcases le_or_gt z₁ 202500 with hzW | hzW
      · have hm := (midPts_outer midPtsTable w z₁ cert_mid_adj_all hpairs.1.2 hlast
          midB0 hhd (by rw [hb0_eq]; exact_mod_cast hw2000) hwz_lt hzW).1
        linarith
      · have hm := (midPts_outer midPtsTable w 202500 cert_mid_adj_all hpairs.1.2 hlast
          midB0 hhd (by rw [hb0_eq]; exact_mod_cast hw2000) hwW le_rfl).2 rfl
        have hc_ana := sum_prime_inv_pred2_Ico_le_from_202500 hRH (w := 202500) (z₁ := z₁)
          le_rfl hzW.le
        simp only [Nat.ceil_ofNat] at hc_ana
        rw [hsplit_ico (Nat.ceil_le.mpr hwW.le) (le_of_lt (Nat.lt_ceil.mpr hzW))]
        have hll1 : Real.log (Real.log z₁ / Real.log 202500) =
            Real.log (Real.log z₁) - Real.log (Real.log 202500) :=
          Real.log_div (Real.log_pos (by linarith)).ne' (Real.log_pos (by norm_num)).ne'
        have hll2 : Real.log (Real.log z₁ / Real.log w) =
            Real.log (Real.log z₁) - Real.log (Real.log w) :=
          Real.log_div (Real.log_pos (by linarith)).ne' (Real.log_pos hw_gt1).ne'
        linarith [hW_ll.2]
    · have hc_ana := sum_prime_inv_pred2_Ico_le_from_202500 hRH hwW hwz
      linarith

/-- **Prime-Reciprocal `1 / (p - 2)` Bound above `p_star = 29`** (`≤ 52 / 1000`). -/
theorem sum_prime_inv_pred2_Ico_le_from_29 (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {w z₁ : ℝ} (hw : 29 ≤ w) (hwz : w ≤ z₁) :
    ∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
      Real.log (Real.log z₁ / Real.log w) + 52 / 1000 := by
  have h := sum_prime_inv_pred2_master hRH (Or.inl ⟨rfl, rfl⟩) (by simpa using hw) hwz
  linarith

/-- **Prime-Reciprocal `1 / (p - 2)` Bound above `p_star = 151`** (`≤ 131 / 10000`). -/
theorem sum_prime_inv_pred2_Ico_le_from_151 (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {w z₁ : ℝ} (hw : 151 ≤ w) (hwz : w ≤ z₁) :
    ∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
      Real.log (Real.log z₁ / Real.log w) + 131 / 10000 := by
  have h := sum_prime_inv_pred2_master hRH (Or.inr ⟨rfl, rfl⟩) (by simpa using hw) hwz
  linarith

private lemma exp_small_le_rat {c K : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hb : 1 + c + c ^ 2 / 2 + c ^ 3 * (4 / 18) ≤ K) :
    Real.exp c ≤ K := by
  have hexp := Real.exp_bound (x := c) (by rw [abs_of_nonneg hc0]; exact hc1) (n := 3) (by norm_num)
  rw [abs_of_nonneg hc0] at hexp
  have h1 := (abs_le.mp hexp).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1
  linarith

private lemma prod_inv_one_sub_le_of_pred2_sum {P : Finset ℕ} {w z₁ C K : ℝ}
    (hw3 : 3 ≤ w) (hwz : w < z₁)
    (hsum : ∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
      Real.log (Real.log z₁ / Real.log w) + C)
    (hK : Real.exp C ≤ K)
    (hP : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁),
      (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤ K * (Real.log z₁ / Real.log w) := by
  have hsub : P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁) ⊆
      (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpP, hpw, hpz⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hpw, Nat.lt_ceil.mpr hpz⟩, hP p hpP⟩
  have hterm : ∀ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁),
      (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤ Real.exp (1 / ((p : ℝ) - 2)) := by
    intro p hp
    have hpw : w ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2.1
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := hw3.trans hpw
    have eq1 : (1 - 1 / ((p : ℝ) - 1))⁻¹ = 1 + 1 / ((p : ℝ) - 2) := by
      have d1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have d2 : (p : ℝ) - 2 ≠ 0 := by linarith
      refine inv_eq_of_mul_eq_one_right ?_
      field_simp [d1, d2]; ring
    rw [eq1, add_comm]
    exact Real.add_one_le_exp _
  have hprod1 : ∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁),
      (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
      Real.exp (∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, (1 / ((p : ℝ) - 2))) := by
    calc ∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁), (1 - 1 / ((p : ℝ) - 1))⁻¹
        ≤ ∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁), Real.exp (1 / ((p : ℝ) - 2)) := by
          refine Finset.prod_le_prod₀ (fun p hp => ?_) hterm
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := hw3.trans (Finset.mem_filter.mp hp).2.1
          have : 1 / ((p : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          exact inv_nonneg.mpr (by linarith)
      _ = Real.exp (∑ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁), (1 / ((p : ℝ) - 2))) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, (1 / ((p : ℝ) - 2))) := by
          refine Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_)
          have hp3 : (3 : ℝ) ≤ (p : ℝ) :=
            hw3.trans ((Nat.le_ceil w).trans (by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1))
          exact one_div_nonneg.mpr (by linarith)
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlz : 0 < Real.log z₁ := Real.log_pos (by linarith)
  have hexp_rhs : Real.exp (Real.log (Real.log z₁ / Real.log w) + C) =
      Real.exp C * (Real.log z₁ / Real.log w) := by
    rw [Real.exp_add, Real.exp_log (div_pos hlz hlw), mul_comm]
  exact hprod1.trans ((Real.exp_le_exp.mpr hsum).trans
    (hexp_rhs.le.trans (mul_le_mul_of_nonneg_right hK (div_nonneg hlz.le hlw.le))))

/-- **All-Levels Mertens Condition above `p_star = 29`** (`K = 1 + 1 / 16 = 1.0625 ≤ 1.063`):
matches `TAIL_HLEMMAS_PLAN.md` (`Q₀ = {3, 5, 7, 11, 13, 17, 19, 23}`). -/
theorem allLevelsMertensCond_from_29 (hRH : CitedPremises.RiemannZetaZerosOnLine)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 29 ≤ p) :
    BuchstabSwitching.AllLevelsMertensCond (fun p : ℕ => 1 / ((p : ℝ) - 1)) P (1 + 1 / 16) := by
  rw [BuchstabSwitching.allLevelsMertensCond_iff_from_one]
  refine BuchstabSwitching.allLevelsMertensCondFrom_of_prod_bound (u₀ := 29)
    (by norm_num) (by norm_num) (fun p hp => ?_) (fun p hp => by exact_mod_cast (hP p hp).2)
    (fun w z₁ hw hwz => ?_)
  · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast le_trans (by norm_num : 3 ≤ 29) (hP p hp).2
    exact ⟨one_div_nonneg.mpr (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  · have hw29 : 29 ≤ w := (le_max_left 29 1).trans hw
    exact prod_inv_one_sub_le_of_pred2_sum (by linarith) hwz
      (sum_prime_inv_pred2_Ico_le_from_29 hRH hw29 hwz.le)
      (exp_small_le_rat (by norm_num) (by norm_num) (by norm_num))
      (fun p hp => (hP p hp).1)

/-- **All-Levels Mertens Condition above `p_star = 151`** (`K = 1 + 1 / 75 ≤ 1 + 1 / 74`):
satisfies the `ε ≤ 1 / 74` hypothesis of `BuchstabSwitching.bjs_linear_sieve_lower`/`upper`. -/
theorem allLevelsMertensCond_from_151 (hRH : CitedPremises.RiemannZetaZerosOnLine)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 151 ≤ p) :
    BuchstabSwitching.AllLevelsMertensCond (fun p : ℕ => 1 / ((p : ℝ) - 1)) P (1 + 1 / 75) := by
  rw [BuchstabSwitching.allLevelsMertensCond_iff_from_one]
  refine BuchstabSwitching.allLevelsMertensCondFrom_of_prod_bound (u₀ := 151)
    (by norm_num) (by norm_num) (fun p hp => ?_) (fun p hp => by exact_mod_cast (hP p hp).2)
    (fun w z₁ hw hwz => ?_)
  · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast le_trans (by norm_num : 3 ≤ 151) (hP p hp).2
    exact ⟨one_div_nonneg.mpr (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  · have hw151 : 151 ≤ w := (le_max_left 151 1).trans hw
    exact prod_inv_one_sub_le_of_pred2_sum (by linarith) hwz
      (sum_prime_inv_pred2_Ico_le_from_151 hRH hw151 hwz.le)
      (exp_small_le_rat (by norm_num) (by norm_num) (by norm_num))
      (fun p hp => (hP p hp).1)

/-- **Large-`u` All-Levels Mertens Condition above `10 ^ 10`** (`K = 1 + 1 / 500`). -/
theorem allLevelsMertensCondFrom_ten_pow_10 (hRH : CitedPremises.RiemannZetaZerosOnLine)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ (10 : ℝ) ^ (10 : ℕ) ≤ (p : ℝ)) :
    BuchstabSwitching.AllLevelsMertensCondFrom (fun p : ℕ => 1 / ((p : ℝ) - 1)) P
      ((10 : ℝ) ^ (10 : ℕ)) (1 + 1 / 500) := by
  refine BuchstabSwitching.allLevelsMertensCondFrom_of_prod_bound (u₀ := (10 : ℝ) ^ (10 : ℕ))
    (by norm_num) (by norm_num) (fun p hp => ?_) (fun p hp => (hP p hp).2)
    (fun w z₁ hw hwz => ?_)
  · have hp3 : (3 : ℝ) ≤ p := le_trans (by norm_num) (hP p hp).2
    exact ⟨one_div_nonneg.mpr (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  · have hw10 : (10 : ℝ) ^ (10 : ℕ) ≤ w := (le_max_left _ _).trans hw
    exact prod_inv_one_sub_le_of_pred2_sum (by linarith) hwz
      (sum_prime_inv_pred2_Ico_le_from_ten_pow_10 hRH hw10 hwz.le)
      (exp_small_le_rat (by norm_num) (by norm_num) (by norm_num))
      (fun p hp => (hP p hp).1)

/-! ### Section 4: Two-Sided Prime-Reciprocal & Euler-Product Enclosures (`10 ^ 20 ≤ w ≤ z₁`) -/

private lemma theta_nat_sub_pred {n : ℕ} (hn : 1 ≤ n) :
    Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ) =
      if n.Prime then Real.log (n : ℝ) else 0 := by
  unfold Chebyshev.theta
  rw [Nat.floor_natCast, Nat.floor_natCast,
    show Finset.Ioc 0 n = insert n (Finset.Ioc 0 (n - 1)) by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; lia]
  have hnot : n ∉ Finset.Ioc 0 (n - 1) := by simp
  by_cases hpr : n.Prime
  · simp [Finset.filter_insert, hpr, hnot]
  · simp [Finset.filter_insert, hpr]

private lemma abs_sum_Rtheta_diff_le {w : ℝ} {A B : ℕ}
    (hw : (10 : ℝ) ^ (20 : ℕ) ≤ w) (hA_def : A = Nat.ceil w) (hAB_lt : A < B)
    (hRθ_bd : ∀ k : ℕ, A ≤ k → |Chebyshev.theta (k : ℝ) - (k : ℝ)| ≤ 40 * (k : ℝ) ^ (3 / 4 : ℝ)) :
    |∑ n ∈ Finset.Ico (A + 1) B,
        (Chebyshev.theta (n : ℝ) - (n : ℝ)) * (invNLog (n : ℝ) - invNLog ((n + 1 : ℕ) : ℝ))| ≤
      360 / (w ^ (1 / 4 : ℝ) * Real.log w) := by
  have hw_pos : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hw_gt1 : 1 < w := lt_of_lt_of_le (by norm_num) hw
  have hlw_pos : 0 < Real.log w := Real.log_pos hw_gt1
  have hA_ge : 10 ^ 20 ≤ A := by
    have : ((10 ^ 20 : ℕ) : ℝ) ≤ (A : ℝ) := by
      rw [hA_def, Nat.cast_pow, Nat.cast_ofNat]; exact hw.trans (Nat.le_ceil w)
    exact_mod_cast this
  have hw_le_A : w ≤ (A : ℝ) := by rw [hA_def]; exact Nat.le_ceil w
  let Rθ : ℕ → ℝ := fun k => Chebyshev.theta (k : ℝ) - (k : ℝ)
  have hterm_s : ∀ n ∈ Finset.Ico (A + 1) B,
      |Rθ n * (invNLog (n : ℝ) - invNLog ((n + 1 : ℕ) : ℝ))| ≤
        (80 / Real.log w) * ∫ t : ℝ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), t ^ (-(5 / 4 : ℝ)) := by
    intro n hn; rw [Finset.mem_Ico] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by lia)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
    have he1_n : Real.exp 1 ≤ (n : ℝ) :=
      le_trans (le_of_lt Real.exp_one_lt_d9) (le_trans (by linarith) (hw_le_A.trans (by exact_mod_cast (by lia : A ≤ n))))
    have hdg_nn : 0 ≤ invNLog (n : ℝ) - invNLog ((n + 1 : ℕ) : ℝ) :=
      sub_nonneg.mpr (invNLog_antitoneOn (Set.mem_Ioi.mpr (by exact_mod_cast (by lia : 1 < n)))
        (Set.mem_Ioi.mpr (by exact_mod_cast (by lia : 1 < n + 1))) (by exact_mod_cast Nat.le_succ n))
    have hdg_ub : invNLog (n : ℝ) - invNLog ((n + 1 : ℕ) : ℝ) ≤ 2 / ((n : ℝ) ^ 2 * Real.log w) := by
      have h1 := invNLog_sub_le he1_n (by exact_mod_cast Nat.le_succ n : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
      have hsub1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      rw [hsub1, mul_one] at h1
      refine h1.trans (div_le_div_of_nonneg_left zero_le_two (by positivity) ?_)
      rw [sq]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ n) hn_pos.le)
        (Real.log_le_log hw_pos (hw_le_A.trans (by exact_mod_cast (by lia : A ≤ n))))
        hlw_pos.le (by positivity)
    have hprod1 : |Rθ n * (invNLog (n : ℝ) - invNLog ((n + 1 : ℕ) : ℝ))| ≤
        (80 / Real.log w) * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
      rw [abs_mul, abs_of_nonneg hdg_nn]
      calc |Rθ n| * (invNLog (n : ℝ) - invNLog ((n + 1 : ℕ) : ℝ))
          ≤ (40 * (n : ℝ) ^ (3 / 4 : ℝ)) * (2 / ((n : ℝ) ^ 2 * Real.log w)) :=
            mul_le_mul (hRθ_bd n (by lia)) hdg_ub hdg_nn (by positivity)
        _ = (80 / Real.log w) * ((n : ℝ) ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (2 : ℕ))⁻¹) := by ring
        _ = (80 / Real.log w) * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
            congr 1; rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hn_pos.le,
              ← Real.rpow_add hn_pos]; congr 1; norm_num
    have hint_n : (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤
        ∫ t : ℝ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), t ^ (-(5 / 4 : ℝ)) := by
      have huv : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have hc_r : IntervalIntegrable (fun t : ℝ => t ^ (-(5 / 4 : ℝ))) volume ((n - 1 : ℕ) : ℝ) (n : ℝ) :=
        (continuousOn_id.rpow_const fun x hx => Or.inl (by
          rw [Set.uIcc_of_le huv] at hx; exact (by linarith [hx.1] : (0 : ℝ) < x).ne')).intervalIntegrable
      have hm := intervalIntegral.integral_mono_on (f := fun _ : ℝ => (n : ℝ) ^ (-(5 / 4 : ℝ)))
        huv intervalIntegrable_const hc_r fun t ht => by
        rw [Real.rpow_neg hn_pos.le, Real.rpow_neg (lt_of_lt_of_le hn1_pos ht.1).le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (lt_of_lt_of_le hn1_pos ht.1) _)
          (Real.rpow_le_rpow (lt_of_lt_of_le hn1_pos ht.1).le ht.2 (by norm_num))
      have hlen1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen1, one_mul] at hm; exact hm
    exact hprod1.trans (mul_le_mul_of_nonneg_left hint_n (by positivity))
  have hc_54 : ∀ u v : ℝ, 0 < u → u ≤ v →
      IntervalIntegrable (fun t : ℝ => t ^ (-(5 / 4 : ℝ))) volume u v := fun u v hu huv =>
    (continuousOn_id.rpow_const fun x hx => Or.inl (by
      rw [Set.uIcc_of_le huv] at hx; exact (by linarith [hx.1] : (0 : ℝ) < x).ne')).intervalIntegrable
  have htel_54 : ∑ n ∈ Finset.Ico (A + 1) B,
      (∫ t : ℝ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), t ^ (-(5 / 4 : ℝ))) =
      ∫ t : ℝ in (A : ℝ)..((B - 1 : ℕ) : ℝ), t ^ (-(5 / 4 : ℝ)) := by
    clear hterm_s
    obtain ⟨K, hBK⟩ : ∃ K, B = A + 1 + K := ⟨B - (A + 1), by lia⟩
    rw [hBK]; clear hBK
    induction K with
    | zero => simp
    | succ k ih =>
      rw [show A + 1 + (k + 1) = (A + 1 + k) + 1 by ring,
        Finset.sum_Ico_succ_top (by lia), ih]
      have hi1 := hc_54 (A : ℝ) ((A + k : ℕ) : ℝ) (Nat.cast_pos.mpr (by lia))
        (by exact_mod_cast (by lia))
      have hi2 := hc_54 ((A + k : ℕ) : ℝ) ((A + 1 + k : ℕ) : ℝ) (Nat.cast_pos.mpr (by lia))
        (by exact_mod_cast (by lia))
      rw [show A + 1 + k - 1 = A + k by lia,
        show (A + 1 + k) + 1 - 1 = A + 1 + k by lia,
        intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hint_val : ∫ t : ℝ in (A : ℝ)..((B - 1 : ℕ) : ℝ), t ^ (-(5 / 4 : ℝ)) ≤
      4 / w ^ (1 / 4 : ℝ) := by
    rcases eq_or_lt_of_le (show A ≤ B - 1 by lia) with hA_eq | hA_lt
    · rw [← hA_eq, intervalIntegral.integral_same]; positivity
    · have hu_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by lia)
      have huv : (A : ℝ) < ((B - 1 : ℕ) : ℝ) := by exact_mod_cast hA_lt
      rw [integral_rpow (Or.inr ⟨by norm_num, Set.notMem_uIcc_of_lt hu_pos (lt_trans hu_pos huv)⟩)]
      have htop_nn : 0 ≤ ((B - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hbot_le : (A : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / w ^ (1 / 4 : ℝ) := by
        rw [Real.rpow_neg hu_pos.le, one_div (w ^ (1 / 4 : ℝ))]
        exact inv_anti₀ (Real.rpow_pos_of_pos hw_pos (1 / 4 : ℝ))
          (Real.rpow_le_rpow hw_pos.le hw_le_A (by norm_num : (0 : ℝ) ≤ 1 / 4))
      rw [show -(5 / 4 : ℝ) + 1 = -(1 / 4 : ℝ) by norm_num]
      have hdiv : (((B - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (A : ℝ) ^ (-(1 / 4 : ℝ))) / -(1 / 4 : ℝ) =
          4 * (A : ℝ) ^ (-(1 / 4 : ℝ)) - 4 * ((B - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by ring
      have h4w : 4 * (1 / w ^ (1 / 4 : ℝ)) = 4 / w ^ (1 / 4 : ℝ) := by ring
      rw [hdiv]; linarith
  calc |∑ n ∈ Finset.Ico (A + 1) B, Rθ n * (invNLog (n : ℝ) - invNLog ((n + 1 : ℕ) : ℝ))|
      ≤ ∑ n ∈ Finset.Ico (A + 1) B, |Rθ n * (invNLog (n : ℝ) - invNLog ((n + 1 : ℕ) : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Ico (A + 1) B,
          (80 / Real.log w) * ∫ t : ℝ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), t ^ (-(5 / 4 : ℝ)) :=
        Finset.sum_le_sum hterm_s
    _ = (80 / Real.log w) * ∫ t : ℝ in (A : ℝ)..((B - 1 : ℕ) : ℝ), t ^ (-(5 / 4 : ℝ)) := by
        rw [← Finset.mul_sum, htel_54]
    _ ≤ (80 / Real.log w) * (4 / w ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hint_val (by positivity)
    _ ≤ 360 / (w ^ (1 / 4 : ℝ) * Real.log w) := by
        have heq : (80 / Real.log w) * (4 / w ^ (1 / 4 : ℝ)) = 320 / (w ^ (1 / 4 : ℝ) * Real.log w) := by ring
        rw [heq]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- **Sharp Two-Sided Prime-Reciprocal `1 / p` Enclosure (`10 ^ 20 ≤ w ≤ z₁`)**:
proved by 1st-order summation by parts of `SmoothExplicitFormula.abs_chebyshev_theta_sub_le`. -/
theorem abs_sum_prime_inv_Ico_sub_le (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {w z₁ : ℝ} (hw : (10 : ℝ) ^ (20 : ℕ) ≤ w) (hwz : w ≤ z₁) :
    |∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, (1 / (p : ℝ)) -
        Real.log (Real.log z₁ / Real.log w)| ≤
      450 / (w ^ (1 / 4 : ℝ) * Real.log w) := by
  have hw_pos : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hw_gt1 : 1 < w := lt_of_lt_of_le (by norm_num) hw
  have hlw_pos : 0 < Real.log w := Real.log_pos hw_gt1
  have hlw_46 : 46 ≤ Real.log w := by
    have h1 : (46 : ℝ) ≤ Real.log ((10 : ℝ) ^ (20 : ℕ)) :=
      log_ge_nat_of_pow (k := 46) (a := (10 : ℝ) ^ (20 : ℕ)) (by positivity) (by norm_num)
    exact h1.trans (Real.log_le_log (by positivity) hw)
  set A : ℕ := Nat.ceil w
  set B : ℕ := Nat.ceil z₁
  have hAB : A ≤ B := Nat.ceil_mono hwz
  have hA_ge : 10 ^ 20 ≤ A := by
    have : ((10 ^ 20 : ℕ) : ℝ) ≤ (A : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat]; exact hw.trans (Nat.le_ceil w)
    exact_mod_cast this
  -- Log-log rounding from (w, z₁) to (A, B):
  have hll_round : |Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) -
      Real.log (Real.log z₁ / Real.log w)| ≤ 4 / (w * Real.log w) := by
    have hA_diff : |Real.log (Real.log (A : ℝ)) - Real.log (Real.log w)| ≤ 2 / (w * Real.log w) := by
      have hwA : w ≤ (A : ℝ) := Nat.le_ceil w
      have hAw1 : (A : ℝ) ≤ w + 1 := (Nat.ceil_lt_add_one hw_pos.le).le
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hlw_pos (Real.log_le_log hw_pos hwA)))]
      have he1 : Real.exp 1 ≤ w := le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith)
      have hd1 := invNLog_sub_le he1 hwA
      -- Simpler: log(log A) - log(log w) ≤ (log A - log w) / log w ≤ ((A - w) / w) / log w ≤ 1 / (w * log w)!
      have hl1 : Real.log (A : ℝ) - Real.log w ≤ 1 / w := by
        have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < (A : ℝ)) hw_pos)
        rw [Real.log_div (by linarith) hw_pos.ne'] at h
        have h2 : (A : ℝ) / w - 1 ≤ 1 / w := by rw [div_sub_one hw_pos.ne']; exact div_le_div_of_nonneg_right (by linarith) hw_pos.le
        linarith
      have hl2 : Real.log (Real.log (A : ℝ)) - Real.log (Real.log w) ≤
          (Real.log (A : ℝ) - Real.log w) / Real.log w := by
        have h := Real.log_le_sub_one_of_pos (div_pos (Real.log_pos (lt_of_lt_of_le hw_gt1 hwA)) hlw_pos)
        rw [Real.log_div (Real.log_pos (lt_of_lt_of_le hw_gt1 hwA)).ne' hlw_pos.ne'] at h
        have h2 : Real.log (A : ℝ) / Real.log w - 1 = (Real.log (A : ℝ) - Real.log w) / Real.log w :=
          div_sub_one hlw_pos.ne'
        linarith
      have hl3 : (Real.log (A : ℝ) - Real.log w) / Real.log w ≤ (1 / w) / Real.log w :=
        div_le_div_of_nonneg_right hl1 hlw_pos.le
      rw [div_div] at hl3; have h2d : 1 / (w * Real.log w) + 1 / (w * Real.log w) = 2 / (w * Real.log w) := by ring
      have h2d : 1 / (w * Real.log w) + 1 / (w * Real.log w) = 2 / (w * Real.log w) := by ring
      linarith [show 0 ≤ 1 / (w * Real.log w) by positivity]
    have hB_diff : |Real.log (Real.log (B : ℝ)) - Real.log (Real.log z₁)| ≤ 2 / (w * Real.log w) := by
      have hz_pos : 0 < z₁ := lt_of_lt_of_le hw_pos hwz
      have hz_gt1 : 1 < z₁ := lt_of_lt_of_le hw_gt1 hwz
      have hlz_pos : 0 < Real.log z₁ := Real.log_pos hz_gt1
      have hzB : z₁ ≤ (B : ℝ) := Nat.le_ceil z₁
      have hBz1 : (B : ℝ) ≤ z₁ + 1 := (Nat.ceil_lt_add_one hz_pos.le).le
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hlz_pos (Real.log_le_log hz_pos hzB)))]
      have hl1 : Real.log (B : ℝ) - Real.log z₁ ≤ 1 / z₁ := by
        have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < (B : ℝ)) hz_pos)
        rw [Real.log_div (by linarith) hz_pos.ne'] at h
        have h2 : (B : ℝ) / z₁ - 1 ≤ 1 / z₁ := by rw [div_sub_one hz_pos.ne']; exact div_le_div_of_nonneg_right (by linarith) hz_pos.le
        linarith
      have hl2 : Real.log (Real.log (B : ℝ)) - Real.log (Real.log z₁) ≤
          (Real.log (B : ℝ) - Real.log z₁) / Real.log z₁ := by
        have h := Real.log_le_sub_one_of_pos (div_pos (Real.log_pos (lt_of_lt_of_le hz_gt1 hzB)) hlz_pos)
        rw [Real.log_div (Real.log_pos (lt_of_lt_of_le hz_gt1 hzB)).ne' hlz_pos.ne'] at h
        have h2 : Real.log (B : ℝ) / Real.log z₁ - 1 = (Real.log (B : ℝ) - Real.log z₁) / Real.log z₁ :=
          div_sub_one hlz_pos.ne'
        linarith
      have hl3 : (Real.log (B : ℝ) - Real.log z₁) / Real.log z₁ ≤ 1 / (w * Real.log w) := by
        calc (Real.log (B : ℝ) - Real.log z₁) / Real.log z₁
            ≤ (1 / z₁) / Real.log z₁ := div_le_div_of_nonneg_right hl1 hlz_pos.le
          _ = 1 / (z₁ * Real.log z₁) := by rw [div_div]
          _ ≤ 1 / (w * Real.log w) := one_div_le_one_div_of_le (by positivity)
              (mul_le_mul hwz (Real.log_le_log hw_pos hwz) hlw_pos.le hz_pos.le)
      have h2d : 1 / (w * Real.log w) + 1 / (w * Real.log w) = 2 / (w * Real.log w) := by ring
      linarith [show 0 ≤ 1 / (w * Real.log w) by positivity]
    have heq_d : Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) - Real.log (Real.log z₁ / Real.log w) =
        (Real.log (Real.log (B : ℝ)) - Real.log (Real.log z₁)) -
          (Real.log (Real.log (A : ℝ)) - Real.log (Real.log w)) := by
      rw [Real.log_div (Real.log_pos (by exact_mod_cast (by lia : 1 < B))).ne'
          (Real.log_pos (by exact_mod_cast (by lia : 1 < A))).ne',
        Real.log_div (Real.log_pos (lt_of_lt_of_le hw_gt1 hwz)).ne' hlw_pos.ne']
      ring
    rw [heq_d]
    have h4d : 2 / (w * Real.log w) + 2 / (w * Real.log w) = 4 / (w * Real.log w) := by ring
    exact (abs_sub _ _).trans (by linarith)
  have hw_quarter : 1 / (w * Real.log w) ≤ 1 / (w ^ (1 / 4 : ℝ) * Real.log w) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right
        (by simpa using Real.rpow_le_rpow_of_exponent_le hw_gt1.le (by norm_num : (1 / 4 : ℝ) ≤ 1))
        hlw_pos.le)
  rcases eq_or_lt_of_le hAB with hAB_eq | hAB_lt
  · rw [hAB_eq, div_self (Real.log_pos (by exact_mod_cast (by lia : 1 < B))).ne',
      Real.log_one, zero_sub, abs_neg] at hll_round
    rw [hAB_eq, Finset.Ico_self, Finset.filter_empty, Finset.sum_empty, zero_sub, abs_neg]
    have h4q : 4 / (w * Real.log w) ≤ 450 / (w ^ (1 / 4 : ℝ) * Real.log w) := by
      have h1 : 4 * (1 / (w * Real.log w)) ≤ 4 * (1 / (w ^ (1 / 4 : ℝ) * Real.log w)) :=
        mul_le_mul_of_nonneg_left hw_quarter (by norm_num)
      have h2 : 4 * (1 / (w * Real.log w)) = 4 / (w * Real.log w) := by ring
      have h3 : 4 * (1 / (w ^ (1 / 4 : ℝ) * Real.log w)) = 4 / (w ^ (1 / 4 : ℝ) * Real.log w) := by ring
      have h4 : 4 / (w ^ (1 / 4 : ℝ) * Real.log w) ≤ 450 / (w ^ (1 / 4 : ℝ) * Real.log w) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
    exact hll_round.trans h4q
  -- A < B: separate n = A, then Abel-sum n ∈ Ico (A + 1) B!
  have hsplitA : Finset.Ico A B = insert A (Finset.Ico (A + 1) B) := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
  have hnotA : A ∉ Finset.Ico (A + 1) B := by simp
  rw [hsplitA, Finset.filter_insert]
  set termA : ℝ := if A.Prime then 1 / (A : ℝ) else 0
  have hsum_sep : ∑ p ∈ (if A.Prime then insert A ((Finset.Ico (A + 1) B).filter Nat.Prime)
      else (Finset.Ico (A + 1) B).filter Nat.Prime), (1 / (p : ℝ)) =
      termA + ∑ p ∈ (Finset.Ico (A + 1) B).filter Nat.Prime, (1 / (p : ℝ)) := by
    dsimp [termA]; split_ifs with hpr
    · rw [Finset.sum_insert (fun h => hnotA (Finset.mem_filter.mp h).1)]
    · simp
  rw [hsum_sep]
  have htermA_bd : |termA| ≤ 1 / (w ^ (1 / 4 : ℝ) * Real.log w) := by
    have h1 : |termA| ≤ 1 / w := by
      dsimp [termA]; split_ifs
      · rw [abs_of_pos (by positivity)]; exact one_div_le_one_div_of_le hw_pos (Nat.le_ceil w)
      · rw [abs_zero]; positivity
    refine h1.trans (one_div_le_one_div_of_le (by positivity) ?_)
    have hr34 : (1000 : ℝ) ≤ w ^ (3 / 4 : ℝ) := by
      have : ((10 : ℝ) ^ (20 : ℕ)) ^ (3 / 4 : ℝ) ≤ w ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hw (by norm_num)
      rw [← Real.rpow_natCast (10 : ℝ) 20, ← Real.rpow_mul (by norm_num)] at this
      norm_num at this; linarith
    have hmul_w : w ^ (1 / 4 : ℝ) * w ^ (3 / 4 : ℝ) = w := by
      rw [← Real.rpow_add hw_pos]; norm_num
    -- Oops: we want w ^ (1 / 4) * log w ≤ w! Check log w ≤ w ^ (3 / 4)!
    have hlog_le_34 : Real.log w ≤ w ^ (3 / 4 : ℝ) := by
      have hq : 0 < w ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hw_pos _
      have hl1 := Real.log_le_sub_one_of_pos hq
      rw [Real.log_rpow hw_pos] at hl1
      have hge1 : 1 ≤ w ^ (1 / 2 : ℝ) := Real.one_le_rpow hw_gt1.le (by norm_num)
      have hp : w ^ (1 / 4 : ℝ) * w ^ (1 / 2 : ℝ) = w ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hw_pos]; norm_num
      have h4 : Real.log w ≤ 4 * w ^ (1 / 4 : ℝ) := by linarith
      have h10 : (4 : ℝ) ≤ w ^ (1 / 2 : ℝ) := by
        have : ((10 : ℝ) ^ (20 : ℕ)) ^ (1 / 2 : ℝ) ≤ w ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hw (by norm_num)
        rw [← Real.rpow_natCast (10 : ℝ) 20, ← Real.rpow_mul (by norm_num)] at this
        norm_num at this; linarith
      nlinarith
    calc w ^ (1 / 4 : ℝ) * Real.log w ≤ w ^ (1 / 4 : ℝ) * w ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le_34 (by positivity)
      _ = w := hmul_w
  -- Rewrite ∑_{p ∈ Ico (A+1) B, p.Prime} 1/p via theta_nat_sub_pred:
  let Rθ : ℕ → ℝ := fun k => Chebyshev.theta (k : ℝ) - (k : ℝ)
  have hRθ_bd : ∀ k : ℕ, A ≤ k → |Rθ k| ≤ 40 * (k : ℝ) ^ (3 / 4 : ℝ) := fun k hk =>
    SmoothExplicitFormula.abs_chebyshev_theta_sub_le hRH
      (hw.trans ((Nat.le_ceil w).trans (by exact_mod_cast hk)))
  have hsum_eq_theta : ∑ p ∈ (Finset.Ico (A + 1) B).filter Nat.Prime, (1 / (p : ℝ)) =
      (∑ n ∈ Finset.Ico (A + 1) B, invNLog (n : ℝ)) +
        ∑ n ∈ Finset.Ico (A + 1) B, (Rθ n - Rθ (n - 1)) * invNLog (n : ℝ) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 < n := by have := (Finset.mem_Ico.mp hn).1; lia
    have hth := theta_nat_sub_pred (by lia : 1 ≤ n)
    have hdiff_R : Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ) =
        1 + (Rθ n - Rθ (n - 1)) := by
      dsimp [Rθ]; rw [Nat.cast_sub (by lia : 1 ≤ n), Nat.cast_one]; ring
    rw [hdiff_R] at hth
    have h1n : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos h1n).ne'
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    calc (if n.Prime then 1 / (n : ℝ) else 0)
        = (if n.Prime then Real.log (n : ℝ) else 0) * invNLog (n : ℝ) := by
          dsimp [invNLog]; split_ifs
          · field_simp [hn0, hln]
          · simp
      _ = (1 + (Rθ n - Rθ (n - 1))) * invNLog (n : ℝ) := by rw [← hth]
      _ = invNLog (n : ℝ) + (Rθ n - Rθ (n - 1)) * invNLog (n : ℝ) := by ring
  -- Main discrete integral comparison: |∑_{A+1}^{B-1} invNLog n - log(log B / log A)| ≤ 2 / (w * log w)
  have hmain_diff : |(∑ n ∈ Finset.Ico (A + 1) B, invNLog (n : ℝ)) -
      Real.log (Real.log (B : ℝ) / Real.log (A : ℝ))| ≤ 2 / (w * Real.log w) := by
    have hc_int : ∀ u v : ℝ, 1 < u → u ≤ v → IntervalIntegrable invNLog volume u v := by
      intro u v hu huv
      refine (ContinuousOn.div continuousOn_const ?_ ?_).intervalIntegrable
      · exact continuousOn_id.mul (Real.continuousOn_log.mono fun x hx => by
          rw [Set.uIcc_of_le huv] at hx; exact (by linarith [hx.1] : (0 : ℝ) < x).ne')
      · intro x hx; rw [Set.uIcc_of_le huv] at hx
        exact mul_ne_zero (by linarith [hx.1]) (Real.log_pos (lt_of_lt_of_le hu hx.1)).ne'
    have hftc : ∀ u v : ℝ, 1 < u → u ≤ v →
        ∫ t : ℝ in u..v, invNLog t = Real.log (Real.log v / Real.log u) := by
      intro u v hu huv
      have hd : ∀ t ∈ Set.uIcc u v, HasDerivAt (fun x : ℝ => Real.log (Real.log x)) (invNLog t) t := by
        intro t ht; rw [Set.uIcc_of_le huv] at ht
        have ht1 : 1 < t := lt_of_lt_of_le hu ht.1
        refine ((Real.hasDerivAt_log (Real.log_pos ht1).ne').comp t (Real.hasDerivAt_log (by linarith))).congr_deriv ?_
        dsimp [invNLog]; field_simp [(by linarith : t ≠ 0), (Real.log_pos ht1).ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_int u v hu huv),
        Real.log_div (Real.log_pos (lt_of_lt_of_le hu huv)).ne' (Real.log_pos hu).ne']
    have hub : ∑ n ∈ Finset.Ico (A + 1) B, invNLog (n : ℝ) ≤
        Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) := by
      have hstep : ∀ n ∈ Finset.Ico (A + 1) B,
          invNLog (n : ℝ) ≤ ∫ t : ℝ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), invNLog t := by
        intro n hn; have := (Finset.mem_Ico.mp hn).1
        have hu1 : (1 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by lia : 1 < n - 1)
        have huv : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        have hm := intervalIntegral.integral_mono_on huv intervalIntegrable_const
          (hc_int _ _ hu1 huv) fun t ht =>
            invNLog_antitoneOn (Set.mem_Ioi.mpr (lt_of_lt_of_le hu1 ht.1))
              (Set.mem_Ioi.mpr (lt_of_lt_of_le hu1 huv)) ht.2
        have hlen1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen1, one_mul] at hm; exact hm
      have htel : ∑ n ∈ Finset.Ico (A + 1) B, (∫ t : ℝ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), invNLog t) =
          ∫ t : ℝ in (A : ℝ)..((B - 1 : ℕ) : ℝ), invNLog t := by
        clear hstep
        obtain ⟨K, hBK⟩ : ∃ K, B = A + 1 + K := ⟨B - (A + 1), by lia⟩
        rw [hBK]; clear hBK
        induction K with
        | zero => simp
        | succ k ih =>
          rw [show A + 1 + (k + 1) = (A + 1 + k) + 1 by ring,
            Finset.sum_Ico_succ_top (by lia), ih]
          have hi1 := hc_int (A : ℝ) ((A + k : ℕ) : ℝ) (by exact_mod_cast (by lia : 1 < A))
            (by exact_mod_cast (by lia : A ≤ A + k))
          have hi2 := hc_int ((A + k : ℕ) : ℝ) ((A + 1 + k : ℕ) : ℝ)
            (by exact_mod_cast (by lia : 1 < A + k)) (by exact_mod_cast (by lia : A + k ≤ A + 1 + k))
          rw [show A + 1 + k - 1 = A + k by lia,
            show (A + 1 + k) + 1 - 1 = A + 1 + k by lia,
            intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      refine (Finset.sum_le_sum hstep).trans (htel.le.trans ?_)
      rw [hftc (A : ℝ) ((B - 1 : ℕ) : ℝ) (by exact_mod_cast (by lia : 1 < A))
        (by exact_mod_cast (by lia : A ≤ B - 1))]
      exact Real.log_le_log (div_pos (Real.log_pos (by exact_mod_cast (by lia : 1 < B - 1)))
        (Real.log_pos (by exact_mod_cast (by lia : 1 < A))))
        (div_le_div_of_nonneg_right
          (Real.log_le_log (by exact_mod_cast (by lia : 0 < B - 1)) (by exact_mod_cast (by lia : B - 1 ≤ B)))
          (Real.log_pos (by exact_mod_cast (by lia : 1 < A))).le)
    have hlb : Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) - 2 / (w * Real.log w) ≤
        ∑ n ∈ Finset.Ico (A + 1) B, invNLog (n : ℝ) := by
      have hstep : ∀ n ∈ Finset.Ico (A + 1) B,
          ∫ t : ℝ in (n : ℝ)..((n + 1 : ℕ) : ℝ), invNLog t ≤ invNLog (n : ℝ) := by
        intro n hn; have := (Finset.mem_Ico.mp hn).1
        have hu1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by lia : 1 < n)
        have huv : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
        have hm := intervalIntegral.integral_mono_on huv (hc_int _ _ hu1 huv)
          intervalIntegrable_const fun t ht =>
            invNLog_antitoneOn (Set.mem_Ioi.mpr hu1) (Set.mem_Ioi.mpr (lt_of_lt_of_le hu1 ht.1)) ht.1
        have hlen1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen1, one_mul] at hm; exact hm
      have htel : ∑ n ∈ Finset.Ico (A + 1) B, (∫ t : ℝ in (n : ℝ)..((n + 1 : ℕ) : ℝ), invNLog t) =
          ∫ t : ℝ in ((A + 1 : ℕ) : ℝ)..(B : ℝ), invNLog t := by
        clear hstep
        obtain ⟨K, hBK⟩ : ∃ K, B = A + 1 + K := ⟨B - (A + 1), by lia⟩
        rw [hBK]; clear hBK
        induction K with
        | zero => simp
        | succ k ih =>
          rw [show A + 1 + (k + 1) = (A + 1 + k) + 1 by ring,
            Finset.sum_Ico_succ_top (by lia), ih]
          have hi1 := hc_int ((A + 1 : ℕ) : ℝ) ((A + 1 + k : ℕ) : ℝ)
            (by exact_mod_cast (by lia : 1 < A + 1)) (by exact_mod_cast (by lia : A + 1 ≤ A + 1 + k))
          have hi2 := hc_int ((A + 1 + k : ℕ) : ℝ) ((A + 1 + k + 1 : ℕ) : ℝ)
            (by exact_mod_cast (by lia : 1 < A + 1 + k)) (by exact_mod_cast Nat.le_succ _)
          rw [show ((A + 1 + k + 1 : ℕ) : ℝ) = (((A + 1 + k) + 1 : ℕ) : ℝ) by rfl,
            intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hgapA : ∫ t : ℝ in (A : ℝ)..((A + 1 : ℕ) : ℝ), invNLog t ≤ invNLog (A : ℝ) := by
        have hu1 : (1 : ℝ) < (A : ℝ) := by exact_mod_cast (by lia : 1 < A)
        have huv : (A : ℝ) ≤ ((A + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ A
        have hm := intervalIntegral.integral_mono_on huv (hc_int _ _ hu1 huv)
          intervalIntegrable_const fun t ht =>
            invNLog_antitoneOn (Set.mem_Ioi.mpr hu1) (Set.mem_Ioi.mpr (lt_of_lt_of_le hu1 ht.1)) ht.1
        have hlen1 : ((A + 1 : ℕ) : ℝ) - (A : ℝ) = 1 := by push_cast; ring
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen1, one_mul] at hm; exact hm
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hc_int (A : ℝ) ((A + 1 : ℕ) : ℝ) (by exact_mod_cast (by lia : 1 < A)) (by exact_mod_cast Nat.le_succ A))
        (hc_int ((A + 1 : ℕ) : ℝ) (B : ℝ) (by exact_mod_cast (by lia : 1 < A + 1)) (by exact_mod_cast hAB_lt))
      rw [hftc (A : ℝ) (B : ℝ) (by exact_mod_cast (by lia : 1 < A)) (by exact_mod_cast hAB)] at hadj
      have hgA_w : invNLog (A : ℝ) ≤ 2 / (w * Real.log w) := by
        dsimp [invNLog]
        have h1 : 1 / ((A : ℝ) * Real.log (A : ℝ)) ≤ 1 / (w * Real.log w) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul (Nat.le_ceil w) (Real.log_le_log hw_pos (Nat.le_ceil w)) hlw_pos.le (by positivity))
        have h2d : 1 / (w * Real.log w) + 1 / (w * Real.log w) = 2 / (w * Real.log w) := by ring
        linarith [show 0 ≤ 1 / (w * Real.log w) by positivity]
      have hge := htel.symm.le.trans (Finset.sum_le_sum hstep)
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith [show 0 ≤ 2 / (w * Real.log w) by positivity]⟩
  -- Abel summation of ∑_{A+1}^{B-1} (Rθ n - Rθ (n - 1)) * invNLog n:
  have habel_bd : |∑ n ∈ Finset.Ico (A + 1) B, (Rθ n - Rθ (n - 1)) * invNLog (n : ℝ)| ≤
      440 / (w ^ (1 / 4 : ℝ) * Real.log w) := by
    have hid : ∀ n ∈ Finset.Ico (A + 1) B,
        (Rθ n - Rθ (n - 1)) * invNLog (n : ℝ) =
          (Rθ n * invNLog ((n + 1 : ℕ) : ℝ) - Rθ (n - 1) * invNLog (n : ℝ)) +
            Rθ n * (invNLog (n : ℝ) - invNLog ((n + 1 : ℕ) : ℝ)) := fun _ _ => by ring
    have hsplit_s : ∑ n ∈ Finset.Ico (A + 1) B, (Rθ n - Rθ (n - 1)) * invNLog (n : ℝ) =
        (∑ n ∈ Finset.Ico (A + 1) B, (Rθ n * invNLog ((n + 1 : ℕ) : ℝ) - Rθ (n - 1) * invNLog (n : ℝ))) +
          ∑ n ∈ Finset.Ico (A + 1) B, Rθ n * (invNLog (n : ℝ) - invNLog ((n + 1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hid
    have htel_R : ∑ n ∈ Finset.Ico (A + 1) B,
        (Rθ n * invNLog ((n + 1 : ℕ) : ℝ) - Rθ (n - 1) * invNLog (n : ℝ)) =
        Rθ (B - 1) * invNLog (B : ℝ) - Rθ A * invNLog ((A + 1 : ℕ) : ℝ) := by
      let f : ℕ → ℝ := fun k => Rθ k * invNLog ((k + 1 : ℕ) : ℝ)
      have hbij : ∑ n ∈ Finset.Ico (A + 1) B, (f n - f (n - 1)) =
          ∑ k ∈ Finset.Ico A (B - 1), (f (k + 1) - f k) := by
        refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
        · intro n hn; rw [Finset.mem_Ico] at hn ⊢; lia
        · intro n₁ hn₁ n₂ hn₂ heq; rw [Finset.mem_Ico] at hn₁ hn₂; lia
        · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨k + 1, Finset.mem_Ico.mpr (by lia), by lia⟩
        · intro n hn; rw [Finset.mem_Ico] at hn; rw [show n - 1 + 1 = n by lia]
      have hcongr : ∑ n ∈ Finset.Ico (A + 1) B,
          (Rθ n * invNLog ((n + 1 : ℕ) : ℝ) - Rθ (n - 1) * invNLog (n : ℝ)) =
          ∑ n ∈ Finset.Ico (A + 1) B, (f n - f (n - 1)) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have := (Finset.mem_Ico.mp hn).1
        dsimp [f]; rw [show n - 1 + 1 = n by lia]
      rw [hcongr, hbij, Finset.sum_Ico_eq_sub _ (by lia : A ≤ B - 1),
        Finset.sum_range_sub f (B - 1), Finset.sum_range_sub f A]
      dsimp [f]; rw [show B - 1 + 1 = B by lia]; ring
    have hbnd_pt : ∀ (k m : ℕ), A ≤ k → k ≤ m →
        |Rθ k * invNLog (m : ℝ)| ≤ 40 / (w ^ (1 / 4 : ℝ) * Real.log w) := by
      intro k m hk hkm
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by lia)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by lia)
      have hw_le_k : w ≤ (k : ℝ) := (Nat.le_ceil w).trans (by exact_mod_cast hk)
      have hlk_pos : 0 < Real.log (m : ℝ) := Real.log_pos (lt_of_lt_of_le hw_gt1 (hw_le_k.trans (by exact_mod_cast hkm)))
      have hinv_pos : 0 < invNLog (m : ℝ) := by dsimp [invNLog]; positivity
      rw [abs_mul, abs_of_pos hinv_pos]
      calc |Rθ k| * invNLog (m : ℝ)
          ≤ (40 * (k : ℝ) ^ (3 / 4 : ℝ)) * (1 / ((k : ℝ) * Real.log w)) :=
            mul_le_mul (hRθ_bd k hk)
              (one_div_le_one_div_of_le (mul_pos hk_pos hlw_pos)
                (mul_le_mul (by exact_mod_cast hkm)
                  (Real.log_le_log hw_pos (hw_le_k.trans (by exact_mod_cast hkm))) hlw_pos.le hm_pos.le))
              hinv_pos.le (by positivity)
        _ = 40 / ((k : ℝ) ^ (1 / 4 : ℝ) * Real.log w) := by
            have hk_eq : (k : ℝ) ^ (3 / 4 : ℝ) / (k : ℝ) = 1 / (k : ℝ) ^ (1 / 4 : ℝ) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hk_pos,
                show (3 / 4 : ℝ) + -1 = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg hk_pos.le, ← one_div]
            calc (40 * (k : ℝ) ^ (3 / 4 : ℝ)) * (1 / ((k : ℝ) * Real.log w))
                = 40 * ((k : ℝ) ^ (3 / 4 : ℝ) / (k : ℝ)) / Real.log w := by ring
              _ = 40 * (1 / (k : ℝ) ^ (1 / 4 : ℝ)) / Real.log w := by rw [hk_eq]
              _ = 40 / ((k : ℝ) ^ (1 / 4 : ℝ) * Real.log w) := by ring
        _ ≤ 40 / (w ^ (1 / 4 : ℝ) * Real.log w) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hw_pos.le hw_le_k (by norm_num)) hlw_pos.le)
    have hbnd_sum := abs_sum_Rtheta_diff_le hw rfl hAB_lt hRθ_bd
    rw [hsplit_s, htel_R]
    have hb1 := hbnd_pt (B - 1) B (by lia) (by lia)
    have hb2 := hbnd_pt A (A + 1) le_rfl (by lia)
    have ht1 := abs_add_le (Rθ (B - 1) * invNLog (B : ℝ) - Rθ A * invNLog ((A + 1 : ℕ) : ℝ))
      (∑ n ∈ Finset.Ico (A + 1) B, Rθ n * (invNLog (n : ℝ) - invNLog ((n + 1 : ℕ) : ℝ)))
    have ht2 := abs_sub (Rθ (B - 1) * invNLog (B : ℝ)) (Rθ A * invNLog ((A + 1 : ℕ) : ℝ))
    have h440 : 40 / (w ^ (1 / 4 : ℝ) * Real.log w) + 40 / (w ^ (1 / 4 : ℝ) * Real.log w) +
        360 / (w ^ (1 / 4 : ℝ) * Real.log w) = 440 / (w ^ (1 / 4 : ℝ) * Real.log w) := by ring
    linarith
  rw [hsum_eq_theta]
  set M_sum := ∑ n ∈ Finset.Ico (A + 1) B, invNLog (n : ℝ)
  set A_sum := ∑ n ∈ Finset.Ico (A + 1) B, (Rθ n - Rθ (n - 1)) * invNLog (n : ℝ)
  set LL_AB := Real.log (Real.log (B : ℝ) / Real.log (A : ℝ))
  set LL_wz := Real.log (Real.log z₁ / Real.log w)
  have hdecomp : termA + (M_sum + A_sum) - LL_wz =
      termA + (M_sum - LL_AB) + A_sum + (LL_AB - LL_wz) := by ring
  rw [hdecomp]
  have t1 := abs_add_le (termA + (M_sum - LL_AB) + A_sum) (LL_AB - LL_wz)
  have t2 := abs_add_le (termA + (M_sum - LL_AB)) A_sum
  have t3 := abs_add_le termA (M_sum - LL_AB)
  have h6w : 2 / (w * Real.log w) + 4 / (w * Real.log w) = 6 * (1 / (w * Real.log w)) := by ring
  have h6q : 6 * (1 / (w * Real.log w)) ≤ 6 * (1 / (w ^ (1 / 4 : ℝ) * Real.log w)) :=
    mul_le_mul_of_nonneg_left hw_quarter (by norm_num)
  have h450 : 1 / (w ^ (1 / 4 : ℝ) * Real.log w) + 6 * (1 / (w ^ (1 / 4 : ℝ) * Real.log w)) +
      440 / (w ^ (1 / 4 : ℝ) * Real.log w) ≤ 450 / (w ^ (1 / 4 : ℝ) * Real.log w) := by
    have ha : 1 / (w ^ (1 / 4 : ℝ) * Real.log w) + 6 * (1 / (w ^ (1 / 4 : ℝ) * Real.log w)) +
        440 / (w ^ (1 / 4 : ℝ) * Real.log w) = 447 / (w ^ (1 / 4 : ℝ) * Real.log w) := by ring
    rw [ha]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith

/-- **Sharp Two-Sided Shifted Prime-Reciprocal `1 / (p - 1)` Enclosure (`10 ^ 20 ≤ w ≤ z₁`)**. -/
theorem abs_sum_prime_inv_pred1_Ico_sub_le (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {w z₁ : ℝ} (hw : (10 : ℝ) ^ (20 : ℕ) ≤ w) (hwz : w ≤ z₁) :
    |∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, (1 / ((p : ℝ) - 1)) -
        Real.log (Real.log z₁ / Real.log w)| ≤
      451 / (w ^ (1 / 4 : ℝ) * Real.log w) := by
  have hbase := abs_sum_prime_inv_Ico_sub_le hRH hw hwz
  set S1 := ∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, (1 / ((p : ℝ) - 1))
  set S0 := ∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, (1 / (p : ℝ))
  have hdiff_nn : 0 ≤ S1 - S0 := by
    dsimp [S1, S0]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ p := le_trans (by linarith)
      ((Nat.le_ceil w).trans (by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1))
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hdiff_ub : S1 - S0 ≤ 1 / (w ^ (1 / 4 : ℝ) * Real.log w) := by
    have h1 : S1 - S0 ≤ ∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime,
        (1 / ((p : ℝ) - 2) - 1 / (p : ℝ)) := by
      dsimp [S1, S0]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ p := le_trans (by linarith)
        ((Nat.le_ceil w).trans (by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1))
      linarith [one_div_le_one_div_of_le (by linarith : (0 : ℝ) < (p : ℝ) - 2) (by linarith : (p : ℝ) - 2 ≤ (p : ℝ) - 1)]
    have hw_pos : 0 < w := lt_of_lt_of_le (by positivity) hw
    have hlw_pos : 0 < Real.log w := Real.log_pos (lt_of_lt_of_le (by norm_num) hw)
    by_cases hlt : Nat.ceil w < Nat.ceil z₁
    · have hico : Finset.Ico (Nat.ceil w) (Nat.ceil z₁) = Finset.Icc (Nat.ceil w) (Nat.ceil z₁ - 1) := by
        ext p; simp only [Finset.mem_Ico, Finset.mem_Icc]; lia
      rw [hico, Finset.sum_sub_distrib] at h1
      have h2 := sum_prime_inv_pred2_sub_inv_le (A := Nat.ceil w) (B := Nat.ceil z₁ - 1)
        (by
          have : ((3 : ℕ) : ℝ) ≤ (Nat.ceil w : ℝ) :=
            le_trans (le_trans (by norm_num : ((3 : ℕ) : ℝ) ≤ (10 : ℝ) ^ (20 : ℕ)) hw) (Nat.le_ceil w)
          exact_mod_cast this)
      have hlog_le : Real.log w ≤ 4 * w ^ (1 / 4 : ℝ) := by
        have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hw_pos (1 / 4 : ℝ))
        rw [Real.log_rpow hw_pos] at hl; linarith
      have hden_le : 2 * (w ^ (1 / 4 : ℝ) * Real.log w) ≤ (Nat.ceil w : ℝ) - 2 := by
        have hw_c : w ≤ (Nat.ceil w : ℝ) := Nat.le_ceil w
        have hr_half : w ^ (1 / 4 : ℝ) * w ^ (1 / 4 : ℝ) = w ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hw_pos]; norm_num
        have h_half_w : 10 * w ^ (1 / 2 : ℝ) ≤ w := by
          have h10 : (10 : ℝ) ≤ w ^ (1 / 2 : ℝ) := by
            have : ((10 : ℝ) ^ (20 : ℕ)) ^ (1 / 2 : ℝ) ≤ w ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hw (by norm_num)
            rw [← Real.rpow_natCast (10 : ℝ) 20, ← Real.rpow_mul (by norm_num)] at this
            norm_num at this; linarith
          have hsq : w ^ (1 / 2 : ℝ) * w ^ (1 / 2 : ℝ) = w := by rw [← Real.rpow_add hw_pos]; norm_num
          nlinarith [Real.rpow_pos_of_pos hw_pos (1 / 2 : ℝ)]
        nlinarith [Real.rpow_pos_of_pos hw_pos (1 / 4 : ℝ)]
      have hdiv : 2 / ((Nat.ceil w : ℝ) - 2) ≤ 1 / (w ^ (1 / 4 : ℝ) * Real.log w) := by
        rw [div_le_div_iff₀ (by have := Nat.le_ceil w; linarith) (by positivity)]
        linarith
      linarith
    · have hemp : Finset.Ico (Nat.ceil w) (Nat.ceil z₁) = ∅ := by
        ext p; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; lia
      dsimp [S1, S0]; rw [hemp]; simp; positivity
  have htri := abs_add_le (S1 - S0) (S0 - Real.log (Real.log z₁ / Real.log w))
  rw [sub_add_sub_cancel, abs_of_nonneg hdiff_nn] at htri
  have h451 : 1 / (w ^ (1 / 4 : ℝ) * Real.log w) + 450 / (w ^ (1 / 4 : ℝ) * Real.log w) =
      451 / (w ^ (1 / 4 : ℝ) * Real.log w) := by ring
  linarith

/-! ### Euler Product `H_0`, `VN N z / VN N y`, and `VN 2 y * H_0 * log y` Enclosures -/

/-- **Monotone Finite Odd-Prime Euler Product Lower Bound on `H_0`**:
for every `K : ℕ`, `∏_{3 ≤ p < K, p.Prime} (1 + 1 / (p * (p - 2))) ≤ BuchstabSwitching.H_0`. -/
theorem prod_odd_euler_le_H0 (K : ℕ) :
    ∏ p ∈ (Finset.range K).filter (fun p => p.Prime ∧ 2 < p),
      (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ BuchstabSwitching.H_0 := by
  have hsum_abs : Summable (fun b : ℕ => |BuchstabSwitching.h_J b|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun b => ?_)
      BuchstabSwitching.summable_abs_h_J_mul_rpow
    rcases eq_or_ne b 0 with rfl | hb0
    · simp [BuchstabSwitching.h_J]
    · have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb0
      exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hb1 (by norm_num))
  have hsum_hJ : Summable BuchstabSwitching.h_J :=
    (hsum_abs.congr fun _ => (Real.norm_eq_abs _).symm).of_norm
  let P_fn : ℕ → Finset ℕ := fun M => (Finset.range M).filter (fun p => p.Prime ∧ 2 < p)
  let seqP : ℕ → ℝ := fun M => ∏ p ∈ P_fn M, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))
  have htend : Tendsto seqP atTop (𝓝 BuchstabSwitching.H_0) := by
    have hdiff_bd : ∀ M : ℕ, |seqP M - ∑ b ∈ Finset.range M, BuchstabSwitching.h_J b| ≤
        (∑' b : ℕ, |BuchstabSwitching.h_J b|) - ∑ b ∈ Finset.range M, |BuchstabSwitching.h_J b| := by
      intro M
      have hP : ∀ p ∈ P_fn M, p.Prime ∧ 2 < p := fun p hp => (Finset.mem_filter.mp hp).2
      have hprod_eq : seqP M = ∑ b ∈ BuchstabSwitching.B_cubefree (P_fn M), BuchstabSwitching.h_J b :=
        (BuchstabSwitching.sum_B_cubefree_h_J (P_fn M) hP).symm
      set F_M := (Finset.range M).filter (fun b => Odd b ∧ ∀ p ∈ b.primeFactors, b.factorization p ≤ 2)
      have hsub_F : F_M ⊆ BuchstabSwitching.B_cubefree (P_fn M) := by
        intro b hb
        simp only [F_M, Finset.mem_filter, Finset.mem_range, BuchstabSwitching.B_cubefree, Finset.mem_Icc] at hb ⊢
        rcases hb with ⟨hbM, hb_odd, hb_fac⟩
        have hb0 : b ≠ 0 := by rintro rfl; exact absurd hb_odd (by decide)
        have hb_pf : b.primeFactors ⊆ P_fn M := by
          intro p hp
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          have hp_dvd := Nat.dvd_of_mem_primeFactors hp
          have hp_ne2 : p ≠ 2 := by
            rintro rfl; exact Nat.not_even_iff_odd.mpr hb_odd (even_iff_two_dvd.mpr hp_dvd)
          have hp_le : p ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hp_dvd
          have hp_ge2 := hp_pr.two_le
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by lia), hp_pr, by lia⟩
        have hb_le : b ≤ ∏ p ∈ P_fn M, p ^ 2 := by
          calc b = ∏ p ∈ b.primeFactors, p ^ b.factorization p :=
                (BuchstabSwitching.prod_primeFactors_pow_factorization hb0).symm
            _ ≤ ∏ p ∈ b.primeFactors, p ^ 2 :=
                Finset.prod_le_prod fun p hp =>
                  Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (hb_fac p hp)
            _ ≤ ∏ p ∈ P_fn M, p ^ 2 :=
                Finset.prod_le_prod_of_subset_of_one_le hb_pf fun p hp _ =>
                  Nat.one_le_pow 2 p (hP p hp).1.pos
        exact ⟨⟨Nat.pos_of_ne_zero hb0, hb_le⟩, hb_odd, hb_pf, hb_fac⟩
      have hrange_eq : ∑ b ∈ Finset.range M, BuchstabSwitching.h_J b =
          ∑ b ∈ F_M, BuchstabSwitching.h_J b := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hc : Odd b ∧ ∀ p ∈ b.primeFactors, b.factorization p ≤ 2
        · split_ifs; rfl
        · have hh0 : BuchstabSwitching.h_J b = 0 := by
            unfold BuchstabSwitching.h_J; split_ifs; rfl
          split_ifs; exact hh0
      have hsdiff := (Finset.sum_sdiff (f := BuchstabSwitching.h_J) hsub_F).symm
      rw [hprod_eq, hrange_eq, hsdiff, add_sub_cancel_right]
      have hdisj : Disjoint (Finset.range M) (BuchstabSwitching.B_cubefree (P_fn M) \ F_M) := by
        rw [Finset.disjoint_left]
        intro b hb_r hb_sd
        rcases Finset.mem_sdiff.mp hb_sd with ⟨hb_B, hb_notF⟩
        simp only [BuchstabSwitching.B_cubefree, Finset.mem_filter] at hb_B
        exact hb_notF (Finset.mem_filter.mpr ⟨hb_r, hb_B.2.1, hb_B.2.2.2⟩)
      have hunion_le : (∑ b ∈ Finset.range M, |BuchstabSwitching.h_J b|) +
          (∑ b ∈ BuchstabSwitching.B_cubefree (P_fn M) \ F_M, |BuchstabSwitching.h_J b|) ≤
          ∑' b : ℕ, |BuchstabSwitching.h_J b| := by
        rw [← Finset.sum_union hdisj]
        exact hsum_abs.sum_le_tsum _ fun _ _ => abs_nonneg _
      exact (Finset.abs_sum_le_sum_abs _ _).trans (by linarith)
    have ht_rem : Tendsto (fun M : ℕ => (∑' b : ℕ, |BuchstabSwitching.h_J b|) -
        ∑ b ∈ Finset.range M, |BuchstabSwitching.h_J b|) atTop (𝓝 0) := by
      simpa [sub_self] using
        (tendsto_const_nhds (x := ∑' b : ℕ, |BuchstabSwitching.h_J b|)).sub
          hsum_abs.hasSum.tendsto_sum_nat
    have ht_diff : Tendsto (fun M : ℕ => seqP M - ∑ b ∈ Finset.range M, BuchstabSwitching.h_J b)
        atTop (𝓝 0) :=
      squeeze_zero_norm (fun M => by simpa [Real.norm_eq_abs] using hdiff_bd M) ht_rem
    have ht_part : Tendsto (fun M : ℕ => ∑ b ∈ Finset.range M, BuchstabSwitching.h_J b)
        atTop (𝓝 BuchstabSwitching.H_0) := hsum_hJ.hasSum.tendsto_sum_nat
    simpa using ht_diff.add ht_part
  refine ge_of_tendsto htend ?_
  filter_upwards [Filter.eventually_ge_atTop K] with M hKM
  refine Finset.prod_le_prod_of_subset_of_one_le₀
    (Finset.filter_subset_filter _ (Finset.range_mono hKM))
    (fun p hp => by
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.2
      have : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := div_nonneg zero_le_one (by nlinarith)
      linarith)
    (fun p hp _ => by
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.2
      have : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := div_nonneg zero_le_one (by nlinarith)
      linarith)

/-- For any even `N`, `External.VN 2 y ≤ External.VN N y`. -/
theorem VN_two_le_VN_of_even {N : ℕ} (y : ℕ) (hEven : Even N) :
    BuchstabSwitching.External.VN 2 y ≤ BuchstabSwitching.External.VN N y := by
  unfold BuchstabSwitching.External.VN
  have hsub : (Finset.range y).filter (fun p => p.Prime ∧ ¬ p ∣ N) ⊆
      (Finset.range y).filter (fun p => p.Prime ∧ ¬ p ∣ 2) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hy, hpr, hnd⟩
    exact Finset.mem_filter.mpr ⟨hy, hpr, fun hp2 => hnd (hp2.trans (even_iff_two_dvd.mp hEven))⟩
  refine Finset.prod_le_prod_of_subset_of_le_one₀ hsub (fun p hp => ?_) (fun p hp _ => ?_)
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.two_le
    have : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.two_le
    have : 0 ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    linarith

private def SCALE9 : ℕ := 1000000000

private def prodFloorVNTree : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, b, cur, acc =>
    if cur < b && isCand450 cur then (acc * (cur - 2)) / (cur - 1) else acc
  | d + 1, b, cur, acc =>
    prodFloorVNTree d b (cur + 2 ^ d) (prodFloorVNTree d b cur acc)

private def prodFloorMertTree : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, b, cur, acc =>
    if cur < b && isCand450 cur then (acc * (cur - 1)) / cur else acc
  | d + 1, b, cur, acc =>
    prodFloorMertTree d b (cur + 2 ^ d) (prodFloorMertTree d b cur acc)

private lemma cert_prods_2000 :
    (97275000 ≤ prodFloorVNTree 11 2000 3 SCALE9 &&
      147343000 ≤ prodFloorMertTree 11 2000 2 (2 * SCALE9)) = true := by decide +kernel

private lemma prodFloorVNTree_sound :
    ∀ (d b a acc : ℕ), 3 ≤ a →
      (prodFloorVNTree d b a acc : ℝ) / (SCALE9 : ℝ) ≤
        ((acc : ℝ) / (SCALE9 : ℝ)) *
          ∏ p ∈ (Finset.Ico a (min b (a + 2 ^ d))).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1))
  | 0, b, a, acc, ha3 => by
    simp only [prodFloorVNTree, pow_zero]
    by_cases hab : a < b
    · have hmin : min b (a + 1) = a + 1 := Nat.min_eq_right (by lia)
      rw [hmin, Nat.Ico_succ_singleton]
      by_cases hpr : a.Prime
      · have hc : isCand450 a = true := prime_imp_isCand450 hpr
        simp only [hab, hc, decide_true, Bool.and_self, ↓reduceIte]
        rw [Finset.filter_true_of_mem (fun x hx => by rw [Finset.mem_singleton] at hx; rwa [hx]),
          Finset.prod_singleton]
        have hf := floorDiv_le (a := acc * (a - 2)) (b := a - 1) (by lia)
        have ha3r : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha3
        have d1 : (a : ℝ) - 1 ≠ 0 := by linarith
        have hfac : ((a - 2 : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ) = 1 - 1 / ((a : ℝ) - 1) := by
          rw [Nat.cast_sub (by lia : 2 ≤ a), Nat.cast_sub (by lia : 1 ≤ a)]; push_cast
          field_simp [d1]; ring
        calc (((acc * (a - 2)) / (a - 1) : ℕ) : ℝ) / (SCALE9 : ℝ)
            ≤ (((acc * (a - 2) : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ)) / (SCALE9 : ℝ) :=
              div_le_div_of_nonneg_right hf (by norm_num [SCALE9])
          _ = ((acc : ℝ) / (SCALE9 : ℝ)) * (((a - 2 : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ)) := by push_cast; ring
          _ = ((acc : ℝ) / (SCALE9 : ℝ)) * (1 - 1 / ((a : ℝ) - 1)) := by rw [hfac]
      · rw [Finset.filter_false_of_mem (fun x hx => by rw [Finset.mem_singleton] at hx; rwa [hx]),
          Finset.prod_empty, mul_one]
        split_ifs
        · have hle_n : (acc * (a - 2)) / (a - 1) ≤ acc := by
            have : acc * (a - 2) ≤ acc * (a - 1) := Nat.mul_le_mul_left acc (by lia)
            exact (Nat.div_le_div_right this).trans_eq (Nat.mul_div_cancel _ (by lia))
          exact div_le_div_of_nonneg_right (by exact_mod_cast hle_n) (by norm_num [SCALE9])
        · exact le_rfl
    · have hemp : Finset.Ico a (min b (a + 1)) = ∅ := by
        ext p; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; lia
      simp only [hab, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hemp,
        Finset.filter_empty, Finset.prod_empty, mul_one]
      exact le_rfl
  | d + 1, b, a, acc, ha3 => by
    simp only [prodFloorVNTree]
    set mid := a + 2 ^ d
    have ih1 := prodFloorVNTree_sound d b a acc ha3
    have ih2 := prodFloorVNTree_sound d b mid (prodFloorVNTree d b a acc) (by dsimp [mid]; lia)
    have hprod2_nn : 0 ≤ ∏ p ∈ (Finset.Ico mid (min b (mid + 2 ^ d))).filter Nat.Prime,
        (1 - 1 / ((p : ℝ) - 1)) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast le_trans (by dsimp [mid]; lia : 3 ≤ mid) (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      have : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hsplit : (Finset.Ico a (min b (a + 2 ^ (d + 1)))).filter Nat.Prime =
        (Finset.Ico a (min b mid)).filter Nat.Prime ∪
          (Finset.Ico mid (min b (mid + 2 ^ d))).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ico, mid, pow_succ]; lia
    have hdisj : Disjoint ((Finset.Ico a (min b mid)).filter Nat.Prime)
        ((Finset.Ico mid (min b (mid + 2 ^ d))).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_Ico] at h1 h2; lia
    rw [hsplit, Finset.prod_union hdisj, ← mul_assoc]
    exact ih2.trans (mul_le_mul_of_nonneg_right ih1 hprod2_nn)

private lemma prodFloorMertTree_sound :
    ∀ (d b a acc : ℕ), 2 ≤ a →
      (prodFloorMertTree d b a acc : ℝ) / (SCALE9 : ℝ) ≤
        ((acc : ℝ) / (SCALE9 : ℝ)) *
          ∏ p ∈ (Finset.Ico a (min b (a + 2 ^ d))).filter Nat.Prime, (1 - 1 / (p : ℝ))
  | 0, b, a, acc, ha2 => by
    simp only [prodFloorMertTree, pow_zero]
    by_cases hab : a < b
    · have hmin : min b (a + 1) = a + 1 := Nat.min_eq_right (by lia)
      rw [hmin, Nat.Ico_succ_singleton]
      by_cases hpr : a.Prime
      · have hc : isCand450 a = true := prime_imp_isCand450 hpr
        simp only [hab, hc, decide_true, Bool.and_self, ↓reduceIte]
        rw [Finset.filter_true_of_mem (fun x hx => by rw [Finset.mem_singleton] at hx; rwa [hx]),
          Finset.prod_singleton]
        have hf := floorDiv_le (a := acc * (a - 1)) (b := a) (by lia)
        have d1 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
        have hfac : ((a - 1 : ℕ) : ℝ) / (a : ℝ) = 1 - 1 / (a : ℝ) := by
          rw [Nat.cast_sub (by lia : 1 ≤ a), Nat.cast_one]; field_simp [d1]
        calc (((acc * (a - 1)) / a : ℕ) : ℝ) / (SCALE9 : ℝ)
            ≤ (((acc * (a - 1) : ℕ) : ℝ) / (a : ℝ)) / (SCALE9 : ℝ) :=
              div_le_div_of_nonneg_right hf (by norm_num [SCALE9])
          _ = ((acc : ℝ) / (SCALE9 : ℝ)) * (((a - 1 : ℕ) : ℝ) / (a : ℝ)) := by push_cast; ring
          _ = ((acc : ℝ) / (SCALE9 : ℝ)) * (1 - 1 / (a : ℝ)) := by rw [hfac]
      · rw [Finset.filter_false_of_mem (fun x hx => by rw [Finset.mem_singleton] at hx; rwa [hx]),
          Finset.prod_empty, mul_one]
        split_ifs
        · have hle_n : (acc * (a - 1)) / a ≤ acc := by
            have : acc * (a - 1) ≤ acc * a := Nat.mul_le_mul_left acc (by lia)
            exact (Nat.div_le_div_right this).trans_eq (Nat.mul_div_cancel _ (by lia))
          exact div_le_div_of_nonneg_right (by exact_mod_cast hle_n) (by norm_num [SCALE9])
        · exact le_rfl
    · have hemp : Finset.Ico a (min b (a + 1)) = ∅ := by
        ext p; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; lia
      simp only [hab, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hemp,
        Finset.filter_empty, Finset.prod_empty, mul_one]
      exact le_rfl
  | d + 1, b, a, acc, ha2 => by
    simp only [prodFloorMertTree]
    set mid := a + 2 ^ d
    have ih1 := prodFloorMertTree_sound d b a acc ha2
    have ih2 := prodFloorMertTree_sound d b mid (prodFloorMertTree d b a acc) (by dsimp [mid]; lia)
    have hprod2_nn : 0 ≤ ∏ p ∈ (Finset.Ico mid (min b (mid + 2 ^ d))).filter Nat.Prime,
        (1 - 1 / (p : ℝ)) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast le_trans (by dsimp [mid]; lia : 2 ≤ mid) (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      have : 1 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hsplit : (Finset.Ico a (min b (a + 2 ^ (d + 1)))).filter Nat.Prime =
        (Finset.Ico a (min b mid)).filter Nat.Prime ∪
          (Finset.Ico mid (min b (mid + 2 ^ d))).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ico, mid, pow_succ]; lia
    have hdisj : Disjoint ((Finset.Ico a (min b mid)).filter Nat.Prime)
        ((Finset.Ico mid (min b (mid + 2 ^ d))).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_Ico] at h1 h2; lia
    rw [hsplit, Finset.prod_union hdisj, ← mul_assoc]
    exact ih2.trans (mul_le_mul_of_nonneg_right ih1 hprod2_nn)

private lemma VN_two_eq_prod_Ico_three (y : ℕ) (_hy : 3 ≤ y) :
    BuchstabSwitching.External.VN 2 y =
      ∏ p ∈ (Finset.Ico 3 y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1)) := by
  unfold BuchstabSwitching.External.VN
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨hpy, hpr, hnd2⟩
    have hp2 : p ≠ 2 := fun h => hnd2 (by rw [h])
    have hp_ge2 := hpr.two_le
    exact ⟨⟨by lia, hpy⟩, hpr⟩
  · rintro ⟨⟨hp3, hpy⟩, hpr⟩
    exact ⟨hpy, hpr, fun hd2 => by have := Nat.le_of_dvd (by norm_num) hd2; lia⟩

private lemma VN_two_mul_euler_odd_eq_two_mert (y : ℕ) (hy : 3 ≤ y) :
    BuchstabSwitching.External.VN 2 y *
        (∏ p ∈ (Finset.range y).filter (fun p => p.Prime ∧ 2 < p),
          (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))) =
      2 * ∏ p ∈ (Finset.Ico 2 y).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
  rw [VN_two_eq_prod_Ico_three y hy]
  have hfilt_eq : (Finset.range y).filter (fun p => p.Prime ∧ 2 < p) =
      (Finset.Ico 3 y).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; lia
  rw [hfilt_eq, ← Finset.prod_mul_distrib]
  have hterm_eq : ∀ p ∈ (Finset.Ico 3 y).filter Nat.Prime,
      (1 - 1 / ((p : ℝ) - 1)) * (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) = 1 - 1 / (p : ℝ) := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    have d1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have d2 : (p : ℝ) - 2 ≠ 0 := by linarith
    have d3 : (p : ℝ) ≠ 0 := by linarith
    field_simp [d1, d2, d3]; ring
  rw [Finset.prod_congr rfl hterm_eq]
  have hs2 : Finset.Ico 2 y = insert 2 (Finset.Ico 3 y) := by
    ext p; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
  rw [hs2, Finset.filter_insert]
  simp only [Nat.prime_two, ↓reduceIte]
  rw [Finset.prod_insert (by simp), Nat.cast_ofNat, show (1 - 1 / (2 : ℝ)) = 1 / 2 by norm_num]
  ring

/-- **Premise-Free Standalone Lower Bound on `External.VN 2 y * log y`** (`2000 ≤ y`):
`72 / 100 ≤ External.VN 2 y * Real.log (y : ℝ)`. -/
theorem VN_two_mul_log_ge (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {y : ℕ} (hy : 2000 ≤ y) :
    (72 / 100 : ℝ) ≤ BuchstabSwitching.External.VN 2 y * Real.log (y : ℝ) := by
  have hp2000 : (97275000 / 1000000000 : ℝ) ≤ BuchstabSwitching.External.VN 2 2000 := by
    have hc := cert_prods_2000; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hs := prodFloorVNTree_sound 11 2000 3 SCALE9 le_rfl
    rw [show min 2000 (3 + 2 ^ 11) = 2000 by norm_num, div_self (by norm_num [SCALE9]), one_mul,
      ← VN_two_eq_prod_Ico_three 2000 (by norm_num)] at hs
    have hle : (97275000 / 1000000000 : ℝ) ≤ (prodFloorVNTree 11 2000 3 SCALE9 : ℝ) / (SCALE9 : ℝ) := by
      dsimp [SCALE9]; exact div_le_div_of_nonneg_right (by exact_mod_cast hc.1) (by norm_num)
    exact hle.trans hs
  have hlog2000 : (76009 / 10000 : ℝ) ≤ Real.log 2000 := by
    have h2000 := (llBoundsOk_sound (by
      have h := cert_lo29_ok; simp only [Bool.and_eq_true] at h; exact h.1.1)).1
    have hlo_e := expLoScaled_le (lo2000 * 100000)
    have hdiv : ((lo2000 * 100000 : ℕ) : ℝ) / (SCALE12 : ℝ) = (lo2000 : ℝ) / 10000000 := by
      push_cast; norm_num [SCALE12]; ring
    rw [hdiv] at hlo_e
    have hdec : 7600900000000 ≤ expLoScaled (lo2000 * 100000) := by decide +kernel
    have h1 : (76009 / 10000 : ℝ) ≤ (expLoScaled (lo2000 * 100000) : ℝ) / (SCALE12 : ℝ) := by
      have hr : (7600900000000 : ℝ) ≤ (expLoScaled (lo2000 * 100000) : ℝ) := by exact_mod_cast hdec
      dsimp [SCALE12]; linarith
    have h2 := Real.exp_le_exp.mpr h2000
    rw [Real.exp_log (Real.log_pos (by norm_num))] at h2
    exact h1.trans (hlo_e.trans h2)
  rcases eq_or_lt_of_le hy with rfl | hy_gt
  · nlinarith only [hp2000, hlog2000]
  · have hsplit : BuchstabSwitching.External.VN 2 2000 =
        BuchstabSwitching.External.VN 2 y *
          ∏ p ∈ (Finset.Ico 2000 y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
      rw [VN_two_eq_prod_Ico_three 2000 (by norm_num), VN_two_eq_prod_Ico_three y (by lia)]
      have hs : Finset.Ico 3 y = Finset.Ico 3 2000 ∪ Finset.Ico 2000 y :=
        (Finset.Ico_union_Ico_eq_Ico (by norm_num) hy).symm
      have hd : Disjoint (Finset.Ico 3 2000) (Finset.Ico 2000 y) := by
        rw [Finset.disjoint_left]; intro p h1 h2; rw [Finset.mem_Ico] at h1 h2; lia
      rw [hs, Finset.filter_union,
        Finset.prod_union (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        mul_assoc, ← Finset.prod_mul_distrib]
      have h1 : ∏ p ∈ (Finset.Ico 2000 y).filter Nat.Prime,
          ((1 - 1 / ((p : ℝ) - 1)) * (1 - 1 / ((p : ℝ) - 1))⁻¹) = 1 := by
        refine Finset.prod_eq_one fun p hp => ?_
        have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast le_trans (by norm_num : 3 ≤ 2000) (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
        have : 1 / ((p : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        exact mul_inv_cancel₀ (by linarith)
      rw [h1, mul_one]
    have hprod_ub : ∏ p ∈ (Finset.Ico 2000 y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
        (1 + 1 / 75) * (Real.log (y : ℝ) / Real.log 2000) := by
      have hp := prod_inv_one_sub_le_of_pred2_sum (P := (Finset.Ico 2000 y).filter Nat.Prime)
        (w := 2000) (z₁ := (y : ℝ)) (C := 131 / 10000) (K := 1 + 1 / 75)
        (by norm_num) (by exact_mod_cast hy_gt)
        (by simpa using (sum_prime_inv_pred2_Ico_le_from_151 hRH (w := 2000) (z₁ := (y : ℝ))
          (by norm_num) (by exact_mod_cast hy)))
        (exp_small_le_rat (by norm_num) (by norm_num) (by norm_num))
        (fun _ hp => (Finset.mem_filter.mp hp).2)
      have hfeq : ((Finset.Ico 2000 y).filter Nat.Prime).filter
          (fun p : ℕ => (2000 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (y : ℝ)) =
          (Finset.Ico 2000 y).filter Nat.Prime := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨fun h => h.1,
          fun ⟨⟨h1, h2⟩, hpr⟩ => ⟨⟨⟨h1, h2⟩, hpr⟩, by exact_mod_cast h1, by exact_mod_cast h2⟩⟩
      rwa [hfeq] at hp
    have hVN_pos : 0 < BuchstabSwitching.External.VN 2 y :=
      BuchstabSwitching.External.VN_pos_of_even y (by decide)
    have hly_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < y))
    have hl2_pos : 0 < Real.log 2000 := Real.log_pos (by norm_num)
    have hm := mul_le_mul_of_nonneg_left hprod_ub hVN_pos.le
    rw [← hsplit] at hm
    have hm2 := mul_le_mul_of_nonneg_right (hp2000.trans hm) hl2_pos.le
    have hsimp : BuchstabSwitching.External.VN 2 y * ((1 + 1 / 75) * (Real.log (y : ℝ) / Real.log 2000)) *
        Real.log 2000 = (76 / 75 : ℝ) * (BuchstabSwitching.External.VN 2 y * Real.log (y : ℝ)) := by
      field_simp [hl2_pos.ne']; ring
    rw [hsimp] at hm2
    have h76 : (97275000 / 1000000000 : ℝ) * (76009 / 10000) ≤
        (97275000 / 1000000000 : ℝ) * Real.log 2000 :=
      mul_le_mul_of_nonneg_left hlog2000 (by norm_num)
    linarith

/-- **Standalone Lower Bound on `External.VN N y * log y` for Even `N`** (`2000 ≤ y`). -/
theorem VN_even_mul_log_ge (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {N y : ℕ} (hEven : Even N) (hy : 2000 ≤ y) :
    (72 / 100 : ℝ) ≤ BuchstabSwitching.External.VN N y * Real.log (y : ℝ) :=
  (VN_two_mul_log_ge hRH hy).trans
    (mul_le_mul_of_nonneg_right (VN_two_le_VN_of_even y hEven)
      (Real.log_nonneg (by exact_mod_cast (by lia : 1 ≤ y))))

/-- **Premise-Free Asymptotic Lower Bound on `External.VN 2 y * H_0 * log y`** (`10 ^ 20 ≤ y`):
`1114 / 1000 ≤ External.VN 2 y * BuchstabSwitching.H_0 * Real.log (y : ℝ)`. -/
theorem VN_two_mul_H0_mul_log_ge (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {y : ℕ} (hy : 10 ^ 20 ≤ y) :
    (1114 / 1000 : ℝ) ≤
      BuchstabSwitching.External.VN 2 y * BuchstabSwitching.H_0 * Real.log (y : ℝ) := by
  have hm2000 : (147343000 / 1000000000 : ℝ) ≤
      2 * ∏ p ∈ (Finset.Ico 2 2000).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
    have hc := cert_prods_2000; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hs := prodFloorMertTree_sound 11 2000 2 (2 * SCALE9) le_rfl
    rw [show min 2000 (2 + 2 ^ 11) = 2000 by norm_num] at hs
    have hsc : ((2 * SCALE9 : ℕ) : ℝ) / (SCALE9 : ℝ) = 2 := by push_cast; norm_num [SCALE9]
    rw [hsc] at hs
    have hle : (147343000 / 1000000000 : ℝ) ≤ (prodFloorMertTree 11 2000 2 (2 * SCALE9) : ℝ) / (SCALE9 : ℝ) := by
      dsimp [SCALE9]; exact div_le_div_of_nonneg_right (by exact_mod_cast hc.2) (by norm_num)
    exact hle.trans hs
  have hlog2000 : (76009 / 10000 : ℝ) ≤ Real.log 2000 := by
    have h2000 := (llBoundsOk_sound (by
      have h := cert_lo29_ok; simp only [Bool.and_eq_true] at h; exact h.1.1)).1
    have hlo_e := expLoScaled_le (lo2000 * 100000)
    have hdiv : ((lo2000 * 100000 : ℕ) : ℝ) / (SCALE12 : ℝ) = (lo2000 : ℝ) / 10000000 := by
      push_cast; norm_num [SCALE12]; ring
    rw [hdiv] at hlo_e
    have hdec : 7600900000000 ≤ expLoScaled (lo2000 * 100000) := by decide +kernel
    have h1 : (76009 / 10000 : ℝ) ≤ (expLoScaled (lo2000 * 100000) : ℝ) / (SCALE12 : ℝ) := by
      have hr : (7600900000000 : ℝ) ≤ (expLoScaled (lo2000 * 100000) : ℝ) := by exact_mod_cast hdec
      dsimp [SCALE12]; linarith
    have h2 := Real.exp_le_exp.mpr h2000
    rw [Real.exp_log (Real.log_pos (by norm_num))] at h2
    exact h1.trans (hlo_e.trans h2)
  -- Sum of 1/(p-2) on [2000, y) ≤ log(log y / log 2000) + 46 / 10000:
  have hsum_2000_y : ∑ p ∈ (Finset.Ico 2000 y).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
      Real.log (Real.log (y : ℝ) / Real.log 2000) + 46 / 10000 := by
    have hs : Finset.Ico 2000 y = Finset.Ico 2000 202500 ∪ Finset.Ico 202500 y :=
      (Finset.Ico_union_Ico_eq_Ico (by norm_num) (by lia)).symm
    have hd : Disjoint (Finset.Ico 2000 202500) (Finset.Ico 202500 y) := by
      rw [Finset.disjoint_left]; intro p h1 h2; rw [Finset.mem_Ico] at h1 h2; lia
    rw [hs, Finset.filter_union,
      Finset.sum_union (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hm1 := (sum_Ico_2000_to_mid 202500 (by norm_num) le_rfl).2 rfl
    have hm2 := sum_prime_inv_pred2_202500_to_large hRH hy
    have hlo_cert := cert_lo29_ok; simp only [Bool.and_eq_true] at hlo_cert
    have h2000_ll := llBoundsOk_sound hlo_cert.1.1
    have hW_ll := llBoundsOk_sound hlo_cert.1.2
    have hll1 : Real.log (Real.log (y : ℝ) / Real.log 202500) =
        Real.log (Real.log (y : ℝ)) - Real.log (Real.log 202500) :=
      Real.log_div (Real.log_pos (by exact_mod_cast (by lia : 1 < y))).ne' (Real.log_pos (by norm_num)).ne'
    have hll2 : Real.log (Real.log (y : ℝ) / Real.log 2000) =
        Real.log (Real.log (y : ℝ)) - Real.log (Real.log 2000) :=
      Real.log_div (Real.log_pos (by exact_mod_cast (by lia : 1 < y))).ne' (Real.log_pos (by norm_num)).ne'
    linarith [h2000_ll.2, hW_ll.1]
  have hprod_mert_ub : ∏ p ∈ (Finset.Ico 2000 y).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹ ≤
      (1 + 47 / 10000) * (Real.log (y : ℝ) / Real.log 2000) := by
    have hterm : ∀ p ∈ (Finset.Ico 2000 y).filter Nat.Prime,
        (1 - 1 / (p : ℝ))⁻¹ ≤ Real.exp (1 / ((p : ℝ) - 2)) := by
      intro p hp
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast le_trans (by norm_num : 3 ≤ 2000) (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      have eq1 : (1 - 1 / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
        have d1 : (p : ℝ) ≠ 0 := by linarith
        have d2 : (p : ℝ) - 1 ≠ 0 := by linarith
        have d0 : 1 - 1 / (p : ℝ) ≠ 0 := by
          have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          linarith
        field_simp [d0, d1, d2]; ring
      rw [eq1]
      have hle : 1 + 1 / ((p : ℝ) - 1) ≤ 1 + 1 / ((p : ℝ) - 2) :=
        add_le_add_right (one_div_le_one_div_of_le (by linarith) (by linarith)) 1
      exact hle.trans (by rw [add_comm]; exact Real.add_one_le_exp _)
    have hp1 : ∏ p ∈ (Finset.Ico 2000 y).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹ ≤
        Real.exp (∑ p ∈ (Finset.Ico 2000 y).filter Nat.Prime, (1 / ((p : ℝ) - 2))) := by
      calc ∏ p ∈ (Finset.Ico 2000 y).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹
          ≤ ∏ p ∈ (Finset.Ico 2000 y).filter Nat.Prime, Real.exp (1 / ((p : ℝ) - 2)) := by
            refine Finset.prod_le_prod₀ (fun p hp => ?_) hterm
            have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast le_trans (by norm_num : 3 ≤ 2000) (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
            have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
            exact inv_nonneg.mpr (by linarith)
        _ = Real.exp (∑ p ∈ (Finset.Ico 2000 y).filter Nat.Prime, (1 / ((p : ℝ) - 2))) :=
            (Real.exp_sum _ _).symm
    have hly_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < y))
    have hl2_pos : 0 < Real.log 2000 := Real.log_pos (by norm_num)
    have hexp_K : Real.exp (46 / 10000) ≤ 1 + 47 / 10000 :=
      exp_small_le_rat (by norm_num) (by norm_num) (by norm_num)
    have hexp_rhs : Real.exp (Real.log (Real.log (y : ℝ) / Real.log 2000) + 46 / 10000) =
        Real.exp (46 / 10000) * (Real.log (y : ℝ) / Real.log 2000) := by
      rw [Real.exp_add, Real.exp_log (div_pos hly_pos hl2_pos), mul_comm]
    exact hp1.trans ((Real.exp_le_exp.mpr hsum_2000_y).trans
      (hexp_rhs.le.trans (mul_le_mul_of_nonneg_right hexp_K (div_nonneg hly_pos.le hl2_pos.le))))
  have hsplit_mert : (2 * ∏ p ∈ (Finset.Ico 2 2000).filter Nat.Prime, (1 - 1 / (p : ℝ))) =
      (2 * ∏ p ∈ (Finset.Ico 2 y).filter Nat.Prime, (1 - 1 / (p : ℝ))) *
        ∏ p ∈ (Finset.Ico 2000 y).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹ := by
    have hs : Finset.Ico 2 y = Finset.Ico 2 2000 ∪ Finset.Ico 2000 y :=
      (Finset.Ico_union_Ico_eq_Ico (by norm_num) (by lia)).symm
    have hd : Disjoint (Finset.Ico 2 2000) (Finset.Ico 2000 y) := by
      rw [Finset.disjoint_left]; intro p h1 h2; rw [Finset.mem_Ico] at h1 h2; lia
    rw [hs, Finset.filter_union,
      Finset.prod_union (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      mul_assoc, mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : ∏ p ∈ (Finset.Ico 2000 y).filter Nat.Prime,
        ((1 - 1 / (p : ℝ)) * (1 - 1 / (p : ℝ))⁻¹) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast le_trans (by norm_num : 3 ≤ 2000) (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      exact mul_inv_cancel₀ (by linarith)
    rw [h1, mul_one]
  set M_y : ℝ := 2 * ∏ p ∈ (Finset.Ico 2 y).filter Nat.Prime, (1 - 1 / (p : ℝ))
  have hMy_nn : 0 ≤ M_y := by
    dsimp [M_y]; refine mul_nonneg zero_le_two (Finset.prod_nonneg fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have hMy_le_VN_H0 : M_y ≤ BuchstabSwitching.External.VN 2 y * BuchstabSwitching.H_0 := by
    dsimp [M_y]
    rw [← VN_two_mul_euler_odd_eq_two_mert y (by lia)]
    exact mul_le_mul_of_nonneg_left (prod_odd_euler_le_H0 y)
      (BuchstabSwitching.External.VN_nonneg 2 y)
  have hly_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < y))
  have hl2_pos : 0 < Real.log 2000 := Real.log_pos (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hprod_mert_ub hMy_nn
  change M_y * _ ≤ _ at hm
  rw [← hsplit_mert] at hm
  have hm2 := mul_le_mul_of_nonneg_right (hm2000.trans hm) hl2_pos.le
  have hsimp : M_y * ((1 + 47 / 10000) * (Real.log (y : ℝ) / Real.log 2000)) * Real.log 2000 =
      (10047 / 10000 : ℝ) * (M_y * Real.log (y : ℝ)) := by
    field_simp [hl2_pos.ne']; ring
  rw [hsimp] at hm2
  have hnum : (147343000 / 1000000000 : ℝ) * (76009 / 10000) ≤
      (147343000 / 1000000000 : ℝ) * Real.log 2000 :=
    mul_le_mul_of_nonneg_left hlog2000 (by norm_num)
  have hMy_log : (1114 / 1000 : ℝ) ≤ M_y * Real.log (y : ℝ) := by linarith
  exact hMy_log.trans (mul_le_mul_of_nonneg_right hMy_le_VN_H0 hly_pos.le)

/-- **Asymptotic Lower Bound on `External.VN N y * H_0 * log y` for Even `N`** (`10 ^ 20 ≤ y`). -/
theorem VN_even_mul_H0_mul_log_ge (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {N y : ℕ} (hEven : Even N) (hy : 10 ^ 20 ≤ y) :
    (1114 / 1000 : ℝ) ≤
      BuchstabSwitching.External.VN N y * BuchstabSwitching.H_0 * Real.log (y : ℝ) :=
  (VN_two_mul_H0_mul_log_ge hRH hy).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (VN_two_le_VN_of_even y hEven) BuchstabSwitching.H_0_pos.le)
      (Real.log_nonneg (by exact_mod_cast (by lia : 1 ≤ y))))

/-- **Upper Bound on `External.VN N z / External.VN N y` (`10 ^ 20 ≤ z ≤ y`, `Even N`)**. -/
theorem VN_ratio_ub_of_large (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {N z y : ℕ} (hEven : Even N) (hz : 10 ^ 20 ≤ z) (hzy : z ≤ y) :
    BuchstabSwitching.External.VN N z / BuchstabSwitching.External.VN N y ≤
      Real.exp (452 / ((z : ℝ) ^ (1 / 4 : ℝ) * Real.log (z : ℝ))) *
        (Real.log (y : ℝ) / Real.log (z : ℝ)) := by
  have hVNy_pos : 0 < BuchstabSwitching.External.VN N y :=
    BuchstabSwitching.External.VN_pos_of_even y hEven
  have hsplit : BuchstabSwitching.External.VN N z =
      BuchstabSwitching.External.VN N y *
        ∏ p ∈ (Finset.Ico z y).filter (fun p => p.Prime ∧ ¬ p ∣ N),
          (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
    unfold BuchstabSwitching.External.VN
    rw [show Finset.range y = Finset.range z ∪ Finset.Ico z y by
      ext p; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; lia]
    have hd : Disjoint (Finset.range z) (Finset.Ico z y) := by
      rw [Finset.disjoint_left]; intro p h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; lia
    rw [Finset.filter_union,
      Finset.prod_union (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : ∏ p ∈ (Finset.Ico z y).filter (fun p => p.Prime ∧ ¬ p ∣ N),
        ((1 - 1 / ((p : ℝ) - 1)) * (1 - 1 / ((p : ℝ) - 1))⁻¹) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast le_trans (by lia : 3 ≤ z) (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      have : 1 / ((p : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      exact mul_inv_cancel₀ (by linarith)
    rw [h1, mul_one]
  rw [hsplit, mul_div_cancel_left₀ _ hVNy_pos.ne']
  rcases eq_or_lt_of_le hzy with rfl | hzy_lt
  · have hlz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < z))
    rw [Finset.Ico_self, Finset.filter_empty, Finset.prod_empty, div_self hlz.ne', mul_one]
    exact Real.one_le_exp (by positivity)
  have hsum := abs_sum_prime_inv_Ico_sub_le hRH (w := (z : ℝ)) (z₁ := (y : ℝ))
    (by exact_mod_cast hz) (by exact_mod_cast hzy)
  simp only [Nat.ceil_natCast] at hsum
  have hsh2 : ∑ p ∈ (Finset.Ico z y).filter Nat.Prime, (1 / ((p : ℝ) - 2)) ≤
      Real.log (Real.log (y : ℝ) / Real.log (z : ℝ)) +
        452 / ((z : ℝ) ^ (1 / 4 : ℝ) * Real.log (z : ℝ)) := by
    have hico : Finset.Ico z y = Finset.Icc z (y - 1) := by
      ext p; simp only [Finset.mem_Ico, Finset.mem_Icc]; lia
    have hs2 := sum_prime_inv_pred2_sub_inv_le (A := z) (B := y - 1) (by lia)
    rw [← hico] at hs2
    have h2 : 2 / ((z : ℝ) - 2) ≤ 2 / ((z : ℝ) ^ (1 / 4 : ℝ) * Real.log (z : ℝ)) := by
      have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (by lia)
      have hz20 : (10 : ℝ) ^ (20 : ℕ) ≤ (z : ℝ) := by exact_mod_cast hz
      have hl : Real.log (z : ℝ) ≤ 4 * (z : ℝ) ^ (1 / 4 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hz_pos (1 / 4 : ℝ))
        rw [Real.log_rpow hz_pos] at h; linarith
      have hr_half : (z : ℝ) ^ (1 / 4 : ℝ) * (z : ℝ) ^ (1 / 4 : ℝ) = (z : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hz_pos]; norm_num
      have h10 : (10 : ℝ) ≤ (z : ℝ) ^ (1 / 2 : ℝ) := by
        have : ((10 : ℝ) ^ (20 : ℕ)) ^ (1 / 2 : ℝ) ≤ (z : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hz20 (by norm_num)
        rw [← Real.rpow_natCast (10 : ℝ) 20, ← Real.rpow_mul (by norm_num)] at this
        norm_num at this; linarith
      have hsq : (z : ℝ) ^ (1 / 2 : ℝ) * (z : ℝ) ^ (1 / 2 : ℝ) = (z : ℝ) := by
        rw [← Real.rpow_add hz_pos]; norm_num
      have hlz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < z))
      refine div_le_div_of_nonneg_left zero_le_two (by positivity) ?_
      nlinarith [Real.rpow_pos_of_pos hz_pos (1 / 4 : ℝ), Real.rpow_pos_of_pos hz_pos (1 / 2 : ℝ)]
    have h452 : 2 / ((z : ℝ) ^ (1 / 4 : ℝ) * Real.log (z : ℝ)) +
        450 / ((z : ℝ) ^ (1 / 4 : ℝ) * Real.log (z : ℝ)) =
        452 / ((z : ℝ) ^ (1 / 4 : ℝ) * Real.log (z : ℝ)) := by ring
    linarith [(abs_le.mp hsum).2]
  have hp := prod_inv_one_sub_le_of_pred2_sum
    (P := (Finset.Ico z y).filter (fun p => p.Prime ∧ ¬ p ∣ N))
    (w := (z : ℝ)) (z₁ := (y : ℝ))
    (C := 452 / ((z : ℝ) ^ (1 / 4 : ℝ) * Real.log (z : ℝ)))
    (K := Real.exp (452 / ((z : ℝ) ^ (1 / 4 : ℝ) * Real.log (z : ℝ))))
    (by exact_mod_cast (by lia : 3 ≤ z)) (by exact_mod_cast hzy_lt)
    (by simpa [Nat.ceil_natCast] using hsh2) le_rfl (fun _ hp => (Finset.mem_filter.mp hp).2.1)
  have hfeq : ((Finset.Ico z y).filter (fun p => p.Prime ∧ ¬ p ∣ N)).filter
      (fun p : ℕ => (z : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (y : ℝ)) =
      (Finset.Ico z y).filter (fun p => p.Prime ∧ ¬ p ∣ N) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun h => h.1, fun ⟨⟨h1, h2⟩, hpr⟩ => ⟨⟨⟨h1, h2⟩, hpr⟩, by exact_mod_cast h1, by exact_mod_cast h2⟩⟩
  rwa [hfeq] at hp

/-- **Lower Bound on `External.VN N z / External.VN N y` (`10 ^ 20 ≤ z ≤ y`, `Even N`, `0 < N`)**. -/
theorem VN_ratio_lb_of_large (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {N z y : ℕ} (hEven : Even N) (hN : 0 < N) (hz : 10 ^ 20 ≤ z) (hzy : z ≤ y) :
    Real.exp (-451 / ((z : ℝ) ^ (1 / 4 : ℝ) * Real.log (z : ℝ)) -
        (Real.log (N : ℝ) / Real.log (z : ℝ)) / ((z : ℝ) - 2)) *
      (Real.log (y : ℝ) / Real.log (z : ℝ)) ≤
      BuchstabSwitching.External.VN N z / BuchstabSwitching.External.VN N y := by
  have hVNy_pos : 0 < BuchstabSwitching.External.VN N y :=
    BuchstabSwitching.External.VN_pos_of_even y hEven
  have hsplit : BuchstabSwitching.External.VN N z / BuchstabSwitching.External.VN N y =
      ∏ p ∈ (Finset.Ico z y).filter (fun p => p.Prime ∧ ¬ p ∣ N),
        (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
    rw [div_eq_iff hVNy_pos.ne']
    unfold BuchstabSwitching.External.VN
    rw [show Finset.range y = Finset.range z ∪ Finset.Ico z y by
      ext p; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; lia]
    have hd : Disjoint (Finset.range z) (Finset.Ico z y) := by
      rw [Finset.disjoint_left]; intro p h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; lia
    rw [Finset.filter_union,
      Finset.prod_union (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    change _ = (∏ p ∈ (Finset.Ico z y).filter (fun p => p.Prime ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))⁻¹) *
      ((∏ p ∈ (Finset.range z).filter (fun p => p.Prime ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1))) *
        ∏ p ∈ (Finset.Ico z y).filter (fun p => p.Prime ∧ ¬ p ∣ N), (1 - 1 / ((p : ℝ) - 1)))
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    have h1 : ∏ p ∈ (Finset.Ico z y).filter (fun p => p.Prime ∧ ¬ p ∣ N),
        ((1 - 1 / ((p : ℝ) - 1))⁻¹ * (1 - 1 / ((p : ℝ) - 1))) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast le_trans (by lia : 3 ≤ z) (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      have : 1 / ((p : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      exact inv_mul_cancel₀ (by linarith)
    rw [h1, mul_one]
  rw [hsplit]
  set S_all := (Finset.Ico z y).filter Nat.Prime
  set S_nd := (Finset.Ico z y).filter (fun p => p.Prime ∧ ¬ p ∣ N)
  set S_dv := (Finset.Ico z y).filter (fun p => p.Prime ∧ p ∣ N)
  have hS_union : S_all = S_nd ∪ S_dv := by
    ext p; simp only [S_all, S_nd, S_dv, Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨h1, h2⟩ => by by_cases hd : p ∣ N; exact Or.inr ⟨h1, h2, hd⟩; exact Or.inl ⟨h1, h2, hd⟩,
      fun h => h.elim (fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩) (fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩)⟩
  have hS_disj : Disjoint S_nd S_dv := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
  -- Full prime product ≥ exp(-451 / (z^(1/4) log z)) * (log y / log z):
  have hfull_lb : Real.exp (-451 / ((z : ℝ) ^ (1 / 4 : ℝ) * Real.log (z : ℝ))) *
      (Real.log (y : ℝ) / Real.log (z : ℝ)) ≤
      ∏ p ∈ S_all, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
    have hterm_ge : ∀ p ∈ S_all, Real.exp (1 / ((p : ℝ) - 1)) ≤ (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
      intro p hp
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast le_trans (by lia : 3 ≤ z) (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      have h1 : 1 - 1 / ((p : ℝ) - 1) ≤ Real.exp (-(1 / ((p : ℝ) - 1))) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / ((p : ℝ) - 1)))
      have hpos : 0 < 1 - 1 / ((p : ℝ) - 1) := by
        have : 1 / ((p : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      rw [Real.exp_neg] at h1
      exact (inv_inv (Real.exp (1 / ((p : ℝ) - 1)))).symm.trans_le (inv_anti₀ hpos h1)
    have hp1 : Real.exp (∑ p ∈ S_all, (1 / ((p : ℝ) - 1))) ≤
        ∏ p ∈ S_all, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
      rw [Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) hterm_ge
    have hsum1 := (abs_le.mp (abs_sum_prime_inv_pred1_Ico_sub_le hRH (w := (z : ℝ)) (z₁ := (y : ℝ))
      (by exact_mod_cast hz) (by exact_mod_cast hzy))).1
    simp only [Nat.ceil_natCast] at hsum1
    have hlz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < z))
    have hly_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < y))
    have hexp_ge : Real.exp (-451 / ((z : ℝ) ^ (1 / 4 : ℝ) * Real.log (z : ℝ))) *
        (Real.log (y : ℝ) / Real.log (z : ℝ)) ≤
        Real.exp (∑ p ∈ S_all, (1 / ((p : ℝ) - 1))) := by
      have heq : Real.exp (-451 / ((z : ℝ) ^ (1 / 4 : ℝ) * Real.log (z : ℝ))) *
          (Real.log (y : ℝ) / Real.log (z : ℝ)) =
          Real.exp (Real.log (Real.log (y : ℝ) / Real.log (z : ℝ)) -
            451 / ((z : ℝ) ^ (1 / 4 : ℝ) * Real.log (z : ℝ))) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (div_pos hly_pos hlz_pos),
          neg_div, mul_comm]
      rw [heq]
      exact Real.exp_le_exp.mpr (by dsimp [S_all]; linarith)
    exact hexp_ge.trans hp1
  -- Divisors of N in [z, y): S_dv.card ≤ log N / log z!
  have hdv_dvd : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ∣ N) → (∏ p ∈ T, p) ∣ N := by
    intro T; classical
    induction T using Finset.induction with
    | empty => intro _; simp
    | @insert p s hps ih =>
      intro hT
      rw [Finset.prod_insert hps]
      have hp := hT p (Finset.mem_insert_self p s)
      have hs_dvd := ih (fun q hq => hT q (Finset.mem_insert_of_mem hq))
      have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
        Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes hp.1 (hT q (Finset.mem_insert_of_mem hq)).1).mpr
            fun heq => hps (heq ▸ hq)
      exact hcop.mul_dvd_of_dvd_of_dvd hp.2 hs_dvd
  have hcard_le : (S_dv.card : ℝ) ≤ Real.log (N : ℝ) / Real.log (z : ℝ) := by
    have hpow_le : z ^ S_dv.card ≤ N := by
      have h1 : z ^ S_dv.card ≤ ∏ p ∈ S_dv, p := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod fun p hp => (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      exact h1.trans (Nat.le_of_dvd hN (hdv_dvd S_dv fun p hp => (Finset.mem_filter.mp hp).2))
    have hlz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < z))
    rw [le_div_iff₀ hlz_pos]
    have hlog := Real.log_le_log (pow_pos (by exact_mod_cast (by lia : 0 < z)) S_dv.card)
      (by exact_mod_cast hpow_le : ((z : ℝ) ^ S_dv.card) ≤ (N : ℝ))
    rwa [Real.log_pow] at hlog
  have hdv_ub : ∏ p ∈ S_dv, (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
      Real.exp ((Real.log (N : ℝ) / Real.log (z : ℝ)) / ((z : ℝ) - 2)) := by
    have hterm : ∀ p ∈ S_dv, (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤ Real.exp (1 / ((z : ℝ) - 2)) := by
      intro p hp
      have hpz : (z : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      have hz3 : (3 : ℝ) ≤ z := by exact_mod_cast (by lia : 3 ≤ z)
      have eq1 : (1 - 1 / ((p : ℝ) - 1))⁻¹ = 1 + 1 / ((p : ℝ) - 2) := by
        have d1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have d2 : (p : ℝ) - 2 ≠ 0 := by linarith
        refine inv_eq_of_mul_eq_one_right ?_
        field_simp [d1, d2]; ring
      rw [eq1]
      exact (add_le_add_right (one_div_le_one_div_of_le (by linarith : (0 : ℝ) < (z : ℝ) - 2)
        (by linarith : (z : ℝ) - 2 ≤ (p : ℝ) - 2)) 1).trans
        (by rw [add_comm]; exact Real.add_one_le_exp _)
    calc ∏ p ∈ S_dv, (1 - 1 / ((p : ℝ) - 1))⁻¹
        ≤ ∏ _p ∈ S_dv, Real.exp (1 / ((z : ℝ) - 2)) := by
          refine Finset.prod_le_prod₀ (fun p hp => ?_) hterm
          have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast le_trans (by lia : 3 ≤ z) (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
          have : 1 / ((p : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          exact inv_nonneg.mpr (by linarith)
      _ = Real.exp ((S_dv.card : ℝ) * (1 / ((z : ℝ) - 2))) := by
          rw [← Real.exp_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp ((Real.log (N : ℝ) / Real.log (z : ℝ)) / ((z : ℝ) - 2)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [mul_one_div]
          have hz3 : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by lia : 3 ≤ z)
          exact div_le_div_of_nonneg_right hcard_le (by linarith)
  rw [hS_union, Finset.prod_union hS_disj] at hfull_lb
  set P_nd := ∏ p ∈ S_nd, (1 - 1 / ((p : ℝ) - 1))⁻¹
  have hP_nd_nn : 0 ≤ P_nd := by
    dsimp [P_nd]; refine Finset.prod_nonneg fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast le_trans (by lia : 3 ≤ z) (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    have : 1 / ((p : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    exact inv_nonneg.mpr (by linarith)
  set E_dv := Real.exp ((Real.log (N : ℝ) / Real.log (z : ℝ)) / ((z : ℝ) - 2))
  have hcomb := hfull_lb.trans (mul_le_mul_of_nonneg_left hdv_ub hP_nd_nn)
  have hE_pos : 0 < E_dv := Real.exp_pos _
  have hexp_cancel : (P_nd * E_dv) * E_dv⁻¹ = P_nd :=
    mul_inv_cancel_right₀ hE_pos.ne' P_nd
  have hm2 : Real.exp (-451 / ((z : ℝ) ^ (1 / 4 : ℝ) * Real.log (z : ℝ))) *
      (Real.log (y : ℝ) / Real.log (z : ℝ)) * E_dv⁻¹ ≤ P_nd := by
    have := mul_le_mul_of_nonneg_right hcomb (inv_nonneg.mpr hE_pos.le)
    rwa [hexp_cancel] at this
  refine (le_of_eq ?_).trans hm2
  dsimp [E_dv]
  rw [← Real.exp_neg, mul_right_comm, ← Real.exp_add, ← sub_eq_add_neg]

/-- `UpstreamGRHPremise` corollaries for direct import by downstream `TailPureGRH` modules. -/
theorem allLevelsMertensCond_from_29_of_grh (hGRH : CitedPremises.UpstreamGRHPremise)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 29 ≤ p) :
    BuchstabSwitching.AllLevelsMertensCond (fun p : ℕ => 1 / ((p : ℝ) - 1)) P (1 + 1 / 16) :=
  allLevelsMertensCond_from_29 (CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH) P hP

theorem allLevelsMertensCond_from_151_of_grh (hGRH : CitedPremises.UpstreamGRHPremise)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 151 ≤ p) :
    BuchstabSwitching.AllLevelsMertensCond (fun p : ℕ => 1 / ((p : ℝ) - 1)) P (1 + 1 / 75) :=
  allLevelsMertensCond_from_151 (CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH) P hP

theorem allLevelsMertensCondFrom_ten_pow_10_of_grh (hGRH : CitedPremises.UpstreamGRHPremise)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ (10 : ℝ) ^ (10 : ℕ) ≤ (p : ℝ)) :
    BuchstabSwitching.AllLevelsMertensCondFrom (fun p : ℕ => 1 / ((p : ℝ) - 1)) P
      ((10 : ℝ) ^ (10 : ℕ)) (1 + 1 / 500) :=
  allLevelsMertensCondFrom_ten_pow_10 (CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH) P hP

theorem VN_even_mul_log_ge_of_grh (hGRH : CitedPremises.UpstreamGRHPremise)
    {N y : ℕ} (hEven : Even N) (hy : 2000 ≤ y) :
    (72 / 100 : ℝ) ≤ BuchstabSwitching.External.VN N y * Real.log (y : ℝ) :=
  VN_even_mul_log_ge (CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH) hEven hy

theorem VN_even_mul_H0_mul_log_ge_of_grh (hGRH : CitedPremises.UpstreamGRHPremise)
    {N y : ℕ} (hEven : Even N) (hy : 10 ^ 20 ≤ y) :
    (1114 / 1000 : ℝ) ≤
      BuchstabSwitching.External.VN N y * BuchstabSwitching.H_0 * Real.log (y : ℝ) :=
  VN_even_mul_H0_mul_log_ge (CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH) hEven hy

end
end BuchstabSwitchingK2.TailPureGRH
