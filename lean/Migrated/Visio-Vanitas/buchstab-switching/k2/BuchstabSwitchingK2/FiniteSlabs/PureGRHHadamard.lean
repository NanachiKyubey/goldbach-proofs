import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import BuchstabSwitchingK2.External.SmoothExplicitFormula.BochnerWeilExplicitFormula
import BuchstabSwitchingK2.External.SmoothExplicitFormula.CesaroExplicitFormula

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Sharp Pure-GRH Hadamard Zero Sum (`PureGRHHadamard.lean`)

Proves directly from `CitedPremises.RiemannZetaZerosOnLine` (zero external axioms):
1. `eulerMascheroniConstant_gt_577_1000`: `577 / 1000 < Real.eulerMascheroniConstant` via
   monotonicity of the trapezoid sequence `harmonic n - Real.log n - 1 / (2 * n)` at `n = 32`.
2. `log_pi_ge_11447_10000`: `11447 / 10000 ≤ Real.log Real.pi`.
3. Public pole-free completed zeta `xi` (`s * (s - 1) * completedRiemannZeta₀ s + 1`), its
   functional equation `xi_one_sub`, conjugation symmetry `xi_conj`, zero characterization
   `xi_eq_zero_iff_crit`, and wide good shift heights `exists_good_shift_height_xi_wide`.
4. `hadamard_zero_sum_94_le`: for any finite set `S` of critical-line zeros of `riemannZeta`,
   `∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) / (9 / 4 + ρ.im ^ 2) ≤ 51 / 1000`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open Complex Set Filter Topology Metric MeasureTheory ArithmeticFunction
open scoped BigOperators

noncomputable section

/-! ## Section 1: Elementary Log Bounds & Sharp Euler–Mascheroni Lower Bound -/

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

lemma log_ge_nat_add_small {k : ℕ} {r a : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (_ha : 0 < a)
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

lemma log_pi_ge_11447_10000 : (11447 / 10000 : ℝ) ≤ Real.log Real.pi := by
  have hpi : (3141592 / 1000000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
  have h1 : (1 : ℕ) + (1447 / 10000 : ℝ) ≤ Real.log Real.pi :=
    log_ge_nat_add_small (k := 1) (r := 1447 / 10000) (by norm_num) (by norm_num) Real.pi_pos
      (by norm_num at hpi ⊢; linarith)
  norm_num at h1; linarith

lemma log_pi_le_7_5 : Real.log Real.pi ≤ 7 / 5 := by
  have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
  have hl2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  calc Real.log Real.pi ≤ Real.log 4 := Real.log_le_log Real.pi_pos Real.pi_le_four
    _ = 2 * Real.log 2 := by rw [h4, Real.log_pow]; norm_num
    _ ≤ 7 / 5 := by linarith

private lemma one_div_pi_le_had : 1 / Real.pi ≤ 1000 / 3141 := by
  rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d4]

private lemma log_one_add_div_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log ((1 + x) / (1 - x)) ≤ 2 * x / (1 - x ^ 2) := by
  let g : ℝ → ℝ := fun t => 2 * t / (1 - t ^ 2) - Real.log ((1 + t) / (1 - t))
  have hdg : ∀ t : ℝ, 0 ≤ t → t < 1 → HasDerivAt g (4 * t ^ 2 / (1 - t ^ 2) ^ 2) t := by
    intro t ht0 ht1
    have h1pt : 0 < 1 + t := by linarith
    have h1mt : 0 < 1 - t := by linarith
    have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith
    have hd1 : HasDerivAt (fun u : ℝ => 2 * u / (1 - u ^ 2))
        (2 * (1 + t ^ 2) / (1 - t ^ 2) ^ 2) t := by
      have ha : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hb : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-(2 * t)) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).congr_deriv (by ring))
      refine (ha.fun_div hb hsq).congr_deriv ?_
      field_simp [hsq]; ring
    have hd2 : HasDerivAt (fun u : ℝ => Real.log ((1 + u) / (1 - u)))
        (2 / (1 - t ^ 2)) t := by
      have hq : HasDerivAt (fun u : ℝ => (1 + u) / (1 - u)) (2 / (1 - t) ^ 2) t := by
        have ha : HasDerivAt (fun u : ℝ => 1 + u) 1 t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
        have hb : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        refine (ha.fun_div hb h1mt.ne').congr_deriv ?_
        field_simp [h1mt.ne']; ring
      refine (hq.log (div_pos h1pt h1mt).ne').congr_deriv ?_
      have hfac : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
      rw [hfac]; field_simp [h1pt.ne', h1mt.ne']
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [hsq]; ring
  have hg_mono : MonotoneOn g (Set.Ico 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t : ℝ => 4 * t ^ 2 / (1 - t ^ 2) ^ 2) (convex_Ico 0 1)
      (fun t ht => (hdg t ht.1 ht.2).continuousAt.continuousWithinAt)
      (fun t ht => by rw [interior_Ico] at ht; exact (hdg t ht.1.le ht.2).hasDerivWithinAt)
      (fun t _ => by positivity)
  have h0x := hg_mono ⟨le_rfl, zero_lt_one⟩ ⟨hx0, hx1⟩ hx0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0x
  dsimp [g] at h0x
  linarith
theorem eulerMascheroniConstant_gt_577_1000 :
    (577 / 1000 : ℝ) < Real.eulerMascheroniConstant := by
  let a : ℕ → ℝ := fun n => (harmonic n : ℝ) - Real.log (n : ℝ) - 1 / (2 * (n : ℝ))
  have ha_step : ∀ n : ℕ, 1 ≤ n → a n ≤ a (n + 1) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by lia)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hdiff : a (n + 1) - a n =
        (1 / 2 : ℝ) * (1 / (n : ℝ) + 1 / ((n : ℝ) + 1)) -
          Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
      dsimp [a]
      rw [harmonic_succ]
      push_cast
      rw [Real.log_div hn1_pos.ne' hn_pos.ne']
      field_simp [hn_pos.ne', hn1_pos.ne']; ring
    set x : ℝ := 1 / (2 * (n : ℝ) + 1)
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x < 1 := by dsimp [x]; rw [div_lt_one (by linarith)]; linarith
    have h1mx2 : 1 - x ^ 2 ≠ 0 := by nlinarith
    have hq_eq : (1 + x) / (1 - x) = ((n : ℝ) + 1) / (n : ℝ) := by
      have h1mx : 1 - x ≠ 0 := by linarith
      dsimp [x] at h1mx ⊢
      field_simp [hn_pos.ne', (show 2 * (n : ℝ) + 1 ≠ 0 by linarith), h1mx]; ring
    have hr_eq : 2 * x / (1 - x ^ 2) = (1 / 2 : ℝ) * (1 / (n : ℝ) + 1 / ((n : ℝ) + 1)) := by
      have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by linarith
      have hfac : 1 - x ^ 2 = (4 * (n : ℝ) * ((n : ℝ) + 1)) / (2 * (n : ℝ) + 1) ^ 2 := by
        dsimp [x]; field_simp [h2n1]; ring
      rw [hfac]; dsimp [x]; field_simp [hn_pos.ne', hn1_pos.ne', h2n1]; ring
    have hle := log_one_add_div_one_sub_le hx0 hx1
    rw [hq_eq, hr_eq] at hle
    linarith
  have ha_ge : ∀ m : ℕ, 32 ≤ m → a 32 ≤ a m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact ih.trans (ha_step k (by lia))
  have htend_inv : Tendsto (fun n : ℕ => 1 / (2 * (n : ℝ))) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    simpa [Function.comp_def, one_div] using h
  have htend_a : Tendsto a atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa [a] using Real.tendsto_harmonic_sub_log.sub htend_inv
  have ha32_le : a 32 ≤ Real.eulerMascheroniConstant :=
    ge_of_tendsto htend_a (Filter.eventually_atTop.mpr ⟨32, ha_ge⟩)
  have hH32 : (harmonic 32 : ℚ) = 586061125622639 / 144403552893600 := by
    unfold harmonic; norm_num [Finset.sum_range_succ]
  have hlog32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]; norm_num
  have ha32_gt : (577 / 1000 : ℝ) < a 32 := by
    dsimp [a]
    rw [hH32]
    push_cast
    rw [hlog32]
    linarith [Real.log_two_lt_d9]
  linarith

/-! ## Section 2: `√‖z‖` Digamma Bound & Pole-Free Completed Zeta `xi` -/

lemma not_neg_nat_of_re_gt_neg_one {z : ℂ} (hz : -1 < z.re) (hz0 : z ≠ 0) :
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
      linarith [Real.log_two_lt_d9]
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

lemma analyticAt_riemannZeta {s : ℂ} (hs1 : s ≠ 1) : AnalyticAt ℂ riemannZeta s :=
  (DifferentiableOn.analyticOnNhd
    (fun _ hz => (differentiableAt_riemannZeta hz).differentiableWithinAt)
    isOpen_compl_singleton) s hs1

def xi (s : ℂ) : ℂ :=
  s * (s - 1) * completedRiemannZeta₀ s + 1

lemma differentiable_xi : Differentiable ℂ xi :=
  ((differentiable_id.mul (differentiable_id.sub_const 1)).mul
    differentiable_completedZeta₀).add_const 1

lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi; rw [completedRiemannZeta₀_one_sub]; ring

lemma xi_zero : xi 0 = 1 := by unfold xi; simp
lemma xi_one : xi 1 = 1 := by unfold xi; simp

lemma hasDerivAt_conj_comp {f : ℂ → ℂ} {w a : ℂ}
    (hf : HasDerivAt f a (starRingEnd ℂ w)) :
    HasDerivAt (fun z : ℂ => starRingEnd ℂ (f (starRingEnd ℂ z))) (starRingEnd ℂ a) w := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  have hmap : Tendsto (fun u : ℂ => starRingEnd ℂ u) (𝓝[≠] w) (𝓝[≠] (starRingEnd ℂ w)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (Complex.continuous_conj.tendsto w).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun u hu h =>
        hu (by have := congrArg (starRingEnd ℂ) h; simpa using this)
  have hcomp := (Complex.continuous_conj.tendsto a).comp (hf.comp hmap)
  refine hcomp.congr fun z => ?_
  simp only [Function.comp_def, slope_def_field, map_div₀, map_sub, starRingEnd_self_apply]

lemma riemannZeta_conj {s : ℂ} (hs1 : s ≠ 1) :
    riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s) := by
  have hconn : IsPreconnected ({z : ℂ | z ≠ 1}) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have han1 : AnalyticOnNhd ℂ riemannZeta {z : ℂ | z ≠ 1} :=
    fun z hz => analyticAt_riemannZeta hz
  have hdiff2 : DifferentiableOn ℂ (fun z : ℂ => starRingEnd ℂ (riemannZeta (starRingEnd ℂ z)))
      {z : ℂ | z ≠ 1} := by
    intro z hz
    have hzc : starRingEnd ℂ z ≠ 1 := fun h => hz (by have := congrArg (starRingEnd ℂ) h; simpa using this)
    exact (hasDerivAt_conj_comp (differentiableAt_riemannZeta hzc).hasDerivAt).differentiableAt.differentiableWithinAt
  have han2 : AnalyticOnNhd ℂ (fun z : ℂ => starRingEnd ℂ (riemannZeta (starRingEnd ℂ z)))
      {z : ℂ | z ≠ 1} :=
    hdiff2.analyticOnNhd isOpen_compl_singleton
  have hreal : ∀ x : ℝ, 1 < x →
      riemannZeta (x : ℂ) = starRingEnd ℂ (riemannZeta (starRingEnd ℂ (x : ℂ))) := by
    intro x hx
    have hx_re : 1 < ((x : ℂ)).re := by simpa using hx
    rw [Complex.conj_ofReal, zeta_eq_tsum_one_div_nat_cpow hx_re]
    have hsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (x : ℂ)) :=
      Complex.summable_one_div_nat_cpow.mpr hx_re
    have hterm : ∀ n : ℕ, starRingEnd ℂ (1 / (n : ℂ) ^ (x : ℂ)) = 1 / (n : ℂ) ^ (x : ℂ) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn0
      · have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        simp [Complex.zero_cpow hx0]
      · rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
          ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.conj_ofReal]
    have hmap := (Complex.continuous_conj.tendsto _).comp hsum.hasSum.tendsto_sum_nat
    have hfun : ((fun z : ℂ => starRingEnd ℂ z) ∘ fun N => ∑ n ∈ Finset.range N, 1 / (n : ℂ) ^ (x : ℂ)) =
        fun N => ∑ n ∈ Finset.range N, 1 / (n : ℂ) ^ (x : ℂ) := by
      ext N; simp only [Function.comp_def, map_sum]
      exact Finset.sum_congr rfl fun n _ => hterm n
    rw [hfun] at hmap
    exact tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hmap
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ),
      riemannZeta z = starRingEnd ℂ (riemannZeta (starRingEnd ℂ z)) := by
    let seq : ℕ → ℂ := fun m => ((2 + 1 / ((m + 2 : ℕ) : ℝ) : ℝ) : ℂ)
    have hseq : Tendsto seq atTop (𝓝[≠] (2 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m hm => ?_⟩
      · have hr : Tendsto (fun m : ℕ => (2 : ℝ) + 1 / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 2) := by
          have hinv : Tendsto (fun m : ℕ => ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
          simpa [Function.comp_def, one_div, Nat.cast_add, Nat.cast_ofNat] using
            tendsto_const_nhds.add hinv
        simpa [seq, Function.comp_def] using (Complex.continuous_ofReal.tendsto 2).comp hr
      · have hre := congrArg Complex.re hm
        simp [seq] at hre
        rcases hre with h | h <;> exact absurd (show m + 2 = 0 by exact_mod_cast h) (by lia)
    intro hnot
    obtain ⟨m, hm⟩ := (hseq.eventually hnot).exists
    have hgt : (1 : ℝ) < 2 + 1 / ((m + 2 : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < 1 / ((m + 2 : ℕ) : ℝ) := by positivity
      linarith
    exact hm (hreal _ hgt)
  have heq := han1.eqOn_of_preconnected_of_frequently_eq han2 hconn (show (2 : ℂ) ≠ 1 by norm_num) hfreq hs1
  have h := congrArg (starRingEnd ℂ) heq
  simp only [starRingEnd_self_apply] at h
  exact h.symm

lemma Gammaℝ_conj (s : ℂ) : Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (Gammaℝ s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul]
  congr 1
  · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
      ← Complex.exp_conj, map_mul, map_div₀, map_neg, map_ofNat,
      ← Complex.ofReal_log Real.pi_pos.le, Complex.conj_ofReal]
  · rw [← Complex.Gamma_conj, map_div₀, map_ofNat]

lemma Gammaℝ_ne_zero_of_re_gt_neg_two {s : ℂ} (hs : -2 < s.re) (hs0 : s ≠ 0) :
    Gammaℝ s ≠ 0 := by
  rw [Gammaℝ_def]
  have hpi : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => Complex.ofReal_ne_zero.mpr Real.pi_ne_zero h.1
  have hs2_ne0 : s / 2 ≠ 0 := div_ne_zero hs0 two_ne_zero
  have hg : Complex.Gamma (s / 2) ≠ 0 :=
    Complex.Gamma_ne_zero (not_neg_nat_of_re_gt_neg_one (by rw [div_ofNat_re]; linarith) hs2_ne0)
  exact mul_ne_zero hpi hg

lemma differentiableAt_Gammaℝ_of_re_gt_neg_two {s : ℂ} (hs : -2 < s.re) (hs0 : s ≠ 0) :
    DifferentiableAt ℂ Gammaℝ s := by
  have hs2_ne0 : s / 2 ≠ 0 := div_ne_zero hs0 two_ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show Gammaℝ = fun z => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) from funext Gammaℝ_def]
  exact (((differentiableAt_id.neg).div_const 2).const_cpow (Or.inl hpi)).mul
    ((Complex.differentiableAt_Gamma (s / 2)
      (not_neg_nat_of_re_gt_neg_one (by rw [div_ofNat_re]; linarith) hs2_ne0)).comp s
      (differentiableAt_id.div_const 2))

lemma logDeriv_Gammaℝ_of_re_gt_neg_two {s : ℂ} (hs : -2 < s.re) (hs0 : s ≠ 0) :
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

lemma xi_eq_mul_riemannZeta_of_re_gt_neg_two {s : ℂ}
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

lemma xi_conj (s : ℂ) : xi (starRingEnd ℂ s) = starRingEnd ℂ (xi s) := by
  by_cases hs0 : s = 0
  · subst hs0; simp [xi_zero]
  by_cases hs1 : s = 1
  · subst hs1; simp [xi_one]
  have h1 : ∀ z : ℂ, -2 < z.re → z ≠ 0 → z ≠ 1 → xi (starRingEnd ℂ z) = starRingEnd ℂ (xi z) := by
    intro z hz hz0 hz1
    have hzc0 : starRingEnd ℂ z ≠ 0 := fun h => hz0 (by have := congrArg (starRingEnd ℂ) h; simpa using this)
    have hzc1 : starRingEnd ℂ z ≠ 1 := fun h => hz1 (by have := congrArg (starRingEnd ℂ) h; simpa using this)
    have hzc_re : -2 < (starRingEnd ℂ z).re := by simpa using hz
    rw [xi_eq_mul_riemannZeta_of_re_gt_neg_two hzc_re hzc0 hzc1,
      xi_eq_mul_riemannZeta_of_re_gt_neg_two hz hz0 hz1,
      riemannZeta_conj hz1, Gammaℝ_conj]
    simp [map_mul, map_sub]
  rcases lt_or_ge (-2 : ℝ) s.re with hs_gt | hs_le
  · exact h1 s hs_gt hs0 hs1
  · have h1s_gt : -2 < (1 - s).re := by simp; linarith
    have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    have h1s1 : 1 - s ≠ 1 := fun h => hs0 (sub_eq_self.mp h)
    have h := h1 (1 - s) h1s_gt h1s0 h1s1
    rw [map_sub, map_one, xi_one_sub, xi_one_sub] at h
    exact h

lemma deriv_xi_conj (w : ℂ) :
    deriv xi (starRingEnd ℂ w) = starRingEnd ℂ (deriv xi w) := by
  have hd : HasDerivAt (fun z : ℂ => starRingEnd ℂ (xi (starRingEnd ℂ z)))
      (starRingEnd ℂ (deriv xi (starRingEnd ℂ w))) w :=
    hasDerivAt_conj_comp (differentiable_xi (starRingEnd ℂ w)).hasDerivAt
  have hfun : (fun z : ℂ => starRingEnd ℂ (xi (starRingEnd ℂ z))) = xi := by
    ext z; rw [xi_conj, starRingEnd_self_apply]
  rw [hfun] at hd
  have := congrArg (starRingEnd ℂ) hd.deriv
  simpa using this.symm

lemma xi_logDeriv_conj (w : ℂ) :
    deriv xi (starRingEnd ℂ w) / xi (starRingEnd ℂ w) =
      starRingEnd ℂ (deriv xi w / xi w) := by
  rw [deriv_xi_conj, xi_conj, map_div₀]

lemma xi_eq_zero_iff_crit (hRH : CitedPremises.RiemannZetaZerosOnLine) (s : ℂ) :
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
    · have h1s_pos : 0 < (1 - s).re := by simp; linarith
      have h1s_ne0 : 1 - s ≠ 0 := Complex.ne_zero_of_re_pos h1s_pos
      have hxi1 : xi (1 - s) = 0 := by rw [xi_one_sub]; exact hxi0
      have h1s_ne1 : 1 - s ≠ 1 := fun h1 => by rw [h1, xi_one] at hxi1; exact one_ne_zero hxi1
      rw [xi_eq_mul_riemannZeta_of_re_gt_neg_two (by linarith) h1s_ne0 h1s_ne1, mul_eq_zero] at hxi1
      have hz1 : riemannZeta (1 - s) = 0 := hxi1.resolve_right
        (mul_ne_zero (mul_ne_zero h1s_ne0 (sub_ne_zero.mpr h1s_ne1))
          (Gammaℝ_ne_zero_of_re_gt_neg_two (by linarith) h1s_ne0))
      have hhalf1 := hRH (1 - s) hz1 (hnot_triv (1 - s) h1s_pos) h1s_ne1
      simp at hhalf1; linarith
  · rintro ⟨hhalf, hs1, hz⟩
    rw [xi_eq_mul_riemannZeta_of_re_gt_neg_two (by linarith)
      (Complex.ne_zero_of_re_pos (by linarith)) hs1, hz, zero_mul]

lemma xi_logDeriv_eq_of_re_gt_neg_two {s : ℂ}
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

lemma xi_neg_logDeriv_eq_one_sub {w : ℂ} :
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

lemma zeta_neg_logDeriv_reflect {w : ℂ}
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

lemma norm_logDeriv_zeta_of_three_halves_le {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖deriv riemannZeta s / riemannZeta s‖ ≤ 4 := by
  have hre : 1 < s.re := by linarith
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
  have heq : deriv riemannZeta s / riemannZeta s = -LSeries (fun n : ℕ => (Λ n : ℂ)) s := by
    rw [hL, neg_div, neg_neg]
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
  have htsum_le : (∑' n : ℕ, Λ n / (n : ℝ) ^ (3 / 2 : ℝ)) ≤ 4 := by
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
        (fun u hu => by
          have hu0 : 0 < u := by rw [interior_Ici] at hu; exact lt_trans (by norm_num) (Set.mem_Ioi.mp hu)
          exact ((Real.hasDerivAt_log hu0.ne').mul
            (Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hu0.ne'))).hasDerivWithinAt)
        (fun u hu => by
          have hu4 : 4 < u := by rw [interior_Ici] at hu; exact hu
          have hu0 : 0 < u := by linarith
          have hl4 : 1 ≤ Real.log u := by
            have he : Real.exp 1 ≤ u := le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith)
            simpa using Real.log_le_log (Real.exp_pos 1) he
          have hr1 : u⁻¹ * u ^ (-(3 / 2 : ℝ)) = u ^ (-(5 / 2 : ℝ)) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hu0]; congr 1; norm_num
          have hr2 : u ^ (-(3 / 2 : ℝ) - 1) = u ^ (-(5 / 2 : ℝ)) := by congr 1; norm_num
          rw [hr1, hr2]; nlinarith [Real.rpow_pos_of_pos hu0 (-(5 / 2 : ℝ))])
    have hc_g_int : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable g volume a b := by
      intro a b ha hab
      exact (ContinuousOn.mul
        (Real.continuousOn_log.mono fun u hu => by rw [Set.uIcc_of_le hab] at hu; exact (by linarith [hu.1] : (0 : ℝ) < u).ne')
        (continuousOn_id.rpow_const fun u hu => Or.inl (by rw [Set.uIcc_of_le hab] at hu; exact (by linarith [hu.1] : (0 : ℝ) < u).ne'))).intervalIntegrable
    have hlog2_le : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
    have hlog3_le : Real.log 3 ≤ 11 / 10 := by
      have h : Real.exp (11 / 10 : ℝ) ≥ 3 := by
        have h1 : (2718281 / 1000000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h10 : (3 : ℝ) ^ (10 : ℕ) ≤ Real.exp 11 := by
          rw [show Real.exp 11 = (Real.exp 1) ^ (11 : ℕ) by rw [← Real.exp_nat_mul]; simp]
          exact (by norm_num : (3 : ℝ) ^ (10 : ℕ) ≤ (2718281 / 1000000 : ℝ) ^ (11 : ℕ)).trans
            (pow_le_pow_left₀ (by norm_num) h1 11)
        have hl := Real.log_le_log (by positivity) h10
        rw [Real.log_pow, Real.log_exp] at hl
        have := Real.exp_le_exp.mpr (show Real.log 3 ≤ 11 / 10 by norm_num at hl; linarith)
        rwa [Real.exp_log (by norm_num)] at this
      have hl := Real.log_le_log (by norm_num) h
      rwa [Real.log_exp] at hl
    have hlog4_le : Real.log 4 ≤ 7 / 5 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num; linarith
    have hhead : ∑ n ∈ Finset.range 5, Λ n / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 3 / 5 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      have h4 : Λ 4 = Real.log 2 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
          ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]; norm_num
      rw [ArithmeticFunction.map_zero, ArithmeticFunction.vonMangoldt_apply_one,
        ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two,
        ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three, h4]
      have hr2 : (14 / 10 : ℝ) * 2 ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
        have hsq : ((14 / 10 : ℝ) * 2) ^ 2 ≤ ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul zero_le_two]
          norm_num
        nlinarith [Real.rpow_nonneg zero_le_two (3 / 2 : ℝ)]
      have hr3 : (51 / 10 : ℝ) ≤ (3 : ℝ) ^ (3 / 2 : ℝ) := by
        have hsq : (51 / 10 : ℝ) ^ 2 ≤ ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast ((3 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
          norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (3 / 2 : ℝ)]
      have hr4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
          ← Real.rpow_mul zero_le_two]; norm_num
      have ht2 : Real.log 2 / (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (7 / 10) / (14 / 5) :=
        div_le_div₀ (by norm_num) hlog2_le (by norm_num) (by linarith)
      have ht3 : Real.log 3 / (3 : ℝ) ^ (3 / 2 : ℝ) ≤ (11 / 10) / (51 / 10) :=
        div_le_div₀ (by norm_num) hlog3_le (by norm_num) hr3
      have ht4 : Real.log 2 / (4 : ℝ) ^ (3 / 2 : ℝ) ≤ (7 / 10) / 8 := by
        rw [hr4]; linarith
      norm_num at ht2 ht3 ht4 ⊢; linarith
    have hrange_le : ∀ N : ℕ, 5 ≤ N → ∑ n ∈ Finset.range N, Λ n / (n : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
      intro N hN
      have hsplit : Finset.range N = Finset.range 5 ∪ Finset.Ico 5 N := by
        ext n; simp; lia
      rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro n h1 h2; simp at h1 h2; lia)]
      have hstep : ∀ n ∈ Finset.Ico 5 N,
          Λ n / (n : ℝ) ^ (3 / 2 : ℝ) ≤ ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), g t := by
        intro n hn
        have hn5 : 5 ≤ n := (Finset.mem_Ico.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by lia)
        have hle1 : Λ n / (n : ℝ) ^ (3 / 2 : ℝ) ≤ g (n : ℝ) := by
          dsimp [g]
          rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log
            (Real.rpow_nonneg hn_pos.le _)
        have hle2 : g (n : ℝ) ≤ ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), g t := by
          have hab : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
          have hlen : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
            rw [Nat.cast_sub (by lia : 1 ≤ n)]; simp
          have hm := intervalIntegral.integral_mono_on hab intervalIntegrable_const
            (hc_g_int _ _ (by exact_mod_cast (show 0 < n - 1 by lia)) hab) fun t ht =>
            hg_anti (Set.mem_Ici.mpr (le_trans (by exact_mod_cast (show 4 ≤ n - 1 by lia)) ht.1))
              (Set.mem_Ici.mpr (by exact_mod_cast (show 4 ≤ n by lia))) ht.2
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul] at hm
          exact hm
        exact hle1.trans hle2
      have hsum_int : ∀ m : ℕ, 5 ≤ m →
          ∑ n ∈ Finset.Ico 5 m, ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), g t =
            ∫ t in (4 : ℝ)..((m - 1 : ℕ) : ℝ), g t := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          rw [Finset.sum_Ico_succ_top hk, ih]
          have h1 : (4 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ k - 1 by lia)
          have h2 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
          have hi1 := hc_g_int 4 ((k - 1 : ℕ) : ℝ) (by norm_num) h1
          have hi2 := hc_g_int ((k - 1 : ℕ) : ℝ) (k : ℝ) (by linarith) h2
          have hks : k + 1 - 1 = k := by lia
          have hks2 : k + 1 - 1 = k := by lia
          rw [show ((k + 1 - 1 : ℕ) : ℝ) = (k : ℝ) by rw [hks]]
          -- Wait: the summand at n = k is ∫ ((k-1):ℝ)..(k:ℝ) g, and ih is ∫ 4..((k-1):ℝ) g!
          exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      -- Note: at m = N, Finset.Ico 5 N sums n = 5..N-1, so integral goes from 4 to N-1!
      have hsum_int' : ∑ n ∈ Finset.Ico 5 N, ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), g t =
          ∫ t in (4 : ℝ)..((N - 1 : ℕ) : ℝ), g t := hsum_int N hN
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
        rw [hr4]; linarith [hlog4_le]
      have hIco := (Finset.sum_le_sum hstep).trans_eq (hsum_int'.trans hftc)
      linarith
    refine hsum_rhs.tsum_le_of_sum_range_le fun N => ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left N 5))
      fun _ _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)).trans
      (hrange_le (max N 5) (le_max_right N 5))
  exact (norm_tsum_le_tsum_norm hsum).trans
    ((Summable.tsum_le_tsum hle_t hsum hsum_rhs).trans htsum_le)

/-! ## Section 3: Sharp `Re(xi'(2)/xi(2)) ≤ 747 / 10000` & Hadamard Zero Sum `≤ 51 / 1000` -/

lemma xi_logDeriv_two_re_le_sharp :
    (deriv xi 2 / xi 2).re ≤ 747 / 10000 := by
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
  let S_p1 : Finset ℕ := {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31}
  let S_p2 : Finset ℕ := {32, 49, 64, 81, 121, 125, 128, 169, 243, 256}
  let S_i1 : Finset ℕ := {37, 41, 43, 47, 53}
  let S_i2 : Finset ℕ := {59, 61, 67, 71, 73, 79, 83, 89, 97}
  let S_i3 : Finset ℕ := {101, 103, 107, 109, 113, 127, 131, 137, 139, 149}
  let S_i4 : Finset ℕ := {151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199}
  let S_i5 : Finset ℕ := {211, 223, 227, 229, 233, 239, 241, 251}
  let S_all : Finset ℕ := S_p1 ∪ (S_p2 ∪ (S_i1 ∪ (S_i2 ∪ (S_i3 ∪ (S_i4 ∪ S_i5)))))
  have hS_all_le : ∑ n ∈ S_all, Λ n / (n : ℝ) ^ 2 ≤ ∑' n : ℕ, Λ n / (n : ℝ) ^ 2 :=
    hsum_r.sum_le_tsum S_all fun _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)
  have hS_split : ∑ n ∈ S_all, Λ n / (n : ℝ) ^ 2 =
      (∑ n ∈ S_p1, Λ n / (n : ℝ) ^ 2) + (∑ n ∈ S_p2, Λ n / (n : ℝ) ^ 2) +
      (∑ n ∈ S_i1, Λ n / (n : ℝ) ^ 2) + (∑ n ∈ S_i2, Λ n / (n : ℝ) ^ 2) +
      (∑ n ∈ S_i3, Λ n / (n : ℝ) ^ 2) + (∑ n ∈ S_i4, Λ n / (n : ℝ) ^ 2) +
      (∑ n ∈ S_i5, Λ n / (n : ℝ) ^ 2) := by
    dsimp [S_all]
    have hd : ∀ {A B : Finset ℕ}, (∀ a ∈ A, ∀ b ∈ B, a ≠ b) → Disjoint A B := fun h =>
      Finset.disjoint_left.mpr fun a ha hb => h a ha a hb rfl
    have hmax : ∀ {A B : Finset ℕ} (k : ℕ), (∀ a ∈ A, a ≤ k) → (∀ b ∈ B, k < b) → Disjoint A B :=
      fun _ hA hB => Finset.disjoint_left.mpr fun x hxA hxB => absurd (hA x hxA) (not_le.mpr (hB x hxB))
    have hdisj1 : Disjoint S_p1 (S_p2 ∪ (S_i1 ∪ (S_i2 ∪ (S_i3 ∪ (S_i4 ∪ S_i5))))) :=
      hmax 31 (by intro a ha; simp only [S_p1, Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by intro b hb; simp only [S_p2, S_i1, S_i2, S_i3, S_i4, S_i5, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hb; rcases hb with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide)
    have hdisj2 : Disjoint S_p2 (S_i1 ∪ (S_i2 ∪ (S_i3 ∪ (S_i4 ∪ S_i5)))) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 => by
        have hnp : ¬ x.Prime := by
          simp only [S_p2, Finset.mem_insert, Finset.mem_singleton] at hx1
          rcases hx1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
        have hp : x.Prime := by
          simp only [S_i1, S_i2, S_i3, S_i4, S_i5, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx2
          rcases hx2 with (rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num
        exact hnp hp
    have hdisj3 : Disjoint S_i1 (S_i2 ∪ (S_i3 ∪ (S_i4 ∪ S_i5))) :=
      hmax 53 (by intro a ha; simp only [S_i1, Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl <;> decide)
        (by intro b hb; simp only [S_i2, S_i3, S_i4, S_i5, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hb; rcases hb with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide)
    have hdisj4 : Disjoint S_i2 (S_i3 ∪ (S_i4 ∪ S_i5)) :=
      hmax 97 (by intro a ha; simp only [S_i2, Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by intro b hb; simp only [S_i3, S_i4, S_i5, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hb; rcases hb with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide)
    have hdisj5 : Disjoint S_i3 (S_i4 ∪ S_i5) :=
      hmax 149 (by intro a ha; simp only [S_i3, Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by intro b hb; simp only [S_i4, S_i5, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hb; rcases hb with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide)
    have hdisj6 : Disjoint S_i4 S_i5 :=
      hmax 199 (by intro a ha; simp only [S_i4, Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
        (by intro b hb; simp only [S_i5, Finset.mem_insert, Finset.mem_singleton] at hb; rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
    rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_union hdisj3,
      Finset.sum_union hdisj4, Finset.sum_union hdisj5, Finset.sum_union hdisj6]
    ring
  have hvp : ∀ (p k : ℕ), p.Prime → k ≠ 0 → Λ (p ^ k) = Real.log (p : ℝ) := fun p k hp hk => by
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk, ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hl2 : (693147 / 1000000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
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
  have hSp1 : (2699 / 5000 : ℝ) ≤ ∑ n ∈ S_p1, Λ n / (n : ℝ) ^ 2 := by
    dsimp [S_p1]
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
    norm_num; linarith
  have hSp2 : (9 / 4000 : ℝ) ≤ ∑ n ∈ S_p2, Λ n / (n : ℝ) ^ 2 := by
    dsimp [S_p2]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    rw [show (32 : ℕ) = 2 ^ 5 from rfl, hvp 2 5 (by decide) (by decide),
      show (49 : ℕ) = 7 ^ 2 from rfl, hvp 7 2 (by decide) (by decide),
      show (64 : ℕ) = 2 ^ 6 from rfl, hvp 2 6 (by decide) (by decide),
      show (81 : ℕ) = 3 ^ 4 from rfl, hvp 3 4 (by decide) (by decide),
      show (121 : ℕ) = 11 ^ 2 from rfl, hvp 11 2 (by decide) (by decide),
      show (125 : ℕ) = 5 ^ 3 from rfl, hvp 5 3 (by decide) (by decide),
      show (128 : ℕ) = 2 ^ 7 from rfl, hvp 2 7 (by decide) (by decide),
      show (169 : ℕ) = 13 ^ 2 from rfl, hvp 13 2 (by decide) (by decide),
      show (243 : ℕ) = 3 ^ 5 from rfl, hvp 3 5 (by decide) (by decide),
      show (256 : ℕ) = 2 ^ 8 from rfl, hvp 2 8 (by decide) (by decide)]
    norm_num; linarith
  have hint_prime : ∀ (S : Finset ℕ) (lo : ℕ) (c : ℝ),
      (0 < lo) → c ≤ Real.log (lo : ℝ) →
      (∀ p ∈ S, p.Prime ∧ lo ≤ p) →
      c * (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ≤ ∑ p ∈ S, Λ p / (p : ℝ) ^ 2 := by
    intro S lo c hlo hc hS
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rcases hS p hp with ⟨hpP, hlo_p⟩
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpP, mul_one_div]
    refine div_le_div_of_nonneg_right (hc.trans ?_) (sq_nonneg _)
    exact Real.log_le_log (Nat.cast_pos.mpr hlo) (by exact_mod_cast hlo_p)
  have hSi1 : (83 / 23 : ℝ) * (1337 / 500000) ≤ ∑ n ∈ S_i1, Λ n / (n : ℝ) ^ 2 := by
    have hl : (83 / 23 : ℝ) ≤ Real.log (37 : ℕ) := by
      push_cast; exact log_rat_ge_of_pow (by norm_num) (by norm_num) (by norm_num)
    have hs : (1337 / 500000 : ℝ) ≤ ∑ p ∈ S_i1, (1 : ℝ) / (p : ℝ) ^ 2 := by
      dsimp [S_i1]; repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; norm_num
    exact (mul_le_mul_of_nonneg_left hs (by norm_num)).trans
      (hint_prime S_i1 37 (83 / 23) (by decide) hl (by intro p hp; simp only [S_i1, Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num))
  have hSi2 : (53 / 13 : ℝ) * (851 / 500000) ≤ ∑ n ∈ S_i2, Λ n / (n : ℝ) ^ 2 := by
    have hl : (53 / 13 : ℝ) ≤ Real.log (59 : ℕ) := by
      push_cast; exact log_rat_ge_of_pow (by norm_num) (by norm_num) (by norm_num)
    have hs : (851 / 500000 : ℝ) ≤ ∑ p ∈ S_i2, (1 : ℝ) / (p : ℝ) ^ 2 := by
      dsimp [S_i2]; repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; norm_num
    exact (mul_le_mul_of_nonneg_left hs (by norm_num)).trans
      (hint_prime S_i2 59 (53 / 13) (by decide) hl (by intro p hp; simp only [S_i2, Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num))
  have hSi3 : (83 / 18 : ℝ) * (89 / 125000) ≤ ∑ n ∈ S_i3, Λ n / (n : ℝ) ^ 2 := by
    have hl : (83 / 18 : ℝ) ≤ Real.log (101 : ℕ) := by
      push_cast; exact log_rat_ge_of_pow (by norm_num) (by norm_num) (by norm_num)
    have hs : (89 / 125000 : ℝ) ≤ ∑ p ∈ S_i3, (1 : ℝ) / (p : ℝ) ^ 2 := by
      dsimp [S_i3]; repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; norm_num
    exact (mul_le_mul_of_nonneg_left hs (by norm_num)).trans
      (hint_prime S_i3 101 (83 / 18) (by decide) hl (by intro p hp; simp only [S_i3, Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num))
  have hSi4 : (5 : ℝ) * (179 / 500000) ≤ ∑ n ∈ S_i4, Λ n / (n : ℝ) ^ 2 := by
    have hl : (5 : ℝ) ≤ Real.log (151 : ℕ) := by
      have := log_rat_ge_of_pow (p := 5) (q := 1) (a := (151 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      simpa using this
    have hs : (179 / 500000 : ℝ) ≤ ∑ p ∈ S_i4, (1 : ℝ) / (p : ℝ) ^ 2 := by
      dsimp [S_i4]; repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; norm_num
    exact (mul_le_mul_of_nonneg_left hs (by norm_num)).trans
      (hint_prime S_i4 151 5 (by decide) hl (by intro p hp; simp only [S_i4, Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num))
  have hSi5 : (107 / 20 : ℝ) * (3 / 20000) ≤ ∑ n ∈ S_i5, Λ n / (n : ℝ) ^ 2 := by
    have hl : (107 / 20 : ℝ) ≤ Real.log (211 : ℕ) := by
      push_cast; exact log_rat_ge_of_pow (by norm_num) (by norm_num) (by norm_num)
    have hs : (3 / 20000 : ℝ) ≤ ∑ p ∈ S_i5, (1 : ℝ) / (p : ℝ) ^ 2 := by
      dsimp [S_i5]; repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; norm_num
    exact (mul_le_mul_of_nonneg_left hs (by norm_num)).trans
      (hint_prime S_i5 211 (107 / 20) (by decide) hl (by intro p hp; simp only [S_i5, Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num))
  have hL_ge : (5645 / 10000 : ℝ) ≤ (LSeries (fun n : ℕ => (Λ n : ℂ)) 2).re := by
    rw [hL_re]; linarith
  have hre_calc :
      (-LSeries (fun n : ℕ => (Λ n : ℂ)) 2 + 1 / (2 : ℂ) + 1 / ((2 : ℂ) - 1) +
        (-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * (-Real.eulerMascheroniConstant : ℂ))).re =
        3 / 2 - (LSeries (fun n : ℕ => (Λ n : ℂ)) 2).re -
          Real.log Real.pi / 2 - Real.eulerMascheroniConstant / 2 := by
    simp only [add_re, neg_re, div_ofNat_re, ofReal_re, mul_re, one_re,
      show ((2 : ℂ) - 1) = 1 by norm_num, div_one, neg_im, ofReal_im, neg_zero, mul_zero, sub_zero]
    ring
  rw [hre_calc]
  linarith [log_pi_ge_11447_10000, eulerMascheroniConstant_gt_577_1000]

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

private lemma log_sq_le_four_mul {y : ℝ} (hy : 1 ≤ y) :
    (Real.log y) ^ 2 ≤ 4 * y := by
  have hy_pos : 0 < y := by linarith
  have hs_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
  have hl1 : Real.log (Real.sqrt y) ≤ Real.sqrt y := by
    linarith [Real.log_le_sub_one_of_pos hs_pos]
  have hl_nn : 0 ≤ Real.log (Real.sqrt y) := Real.log_nonneg (Real.one_le_sqrt.mpr hy)
  have hly : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [Real.log_sqrt hy_pos.le]; ring
  rw [hly]
  have hsq : (Real.log (Real.sqrt y)) ^ 2 ≤ y := by
    calc (Real.log (Real.sqrt y)) ^ 2 ≤ (Real.sqrt y) ^ 2 := by nlinarith
      _ = y := Real.sq_sqrt hy_pos.le
  nlinarith

def R_had_hi : ℝ := 2000000001 / 2
def R_had_lo : ℝ := -1999999999 / 2

theorem exists_good_shift_height_xi_wide (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {M : ℕ} (hM : 4 ≤ M) :
    ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ (x y : ℝ), R_had_lo ≤ x → x ≤ R_had_hi → (y = T' ∨ y = -T') →
        xi ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
          ‖deriv xi ((x : ℂ) + (y : ℂ) * I) / xi ((x : ℂ) + (y : ℂ) * I)‖ ≤
            600000000 * (M : ℝ) ∧
          ((x : ℂ) + (y : ℂ) * I ≠ 0 ∧ (x : ℂ) + (y : ℂ) * I ≠ 1 ∧
            riemannZeta ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
            (-1 / 2 ≤ x → x ≤ 3 / 2 →
              ‖deriv riemannZeta ((x : ℂ) + (y : ℂ) * I) /
                  riemannZeta ((x : ℂ) + (y : ℂ) * I)‖ ≤ 20000000 * (M : ℝ))) := by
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
  have hlogM : (Real.log (1440 * ((M : ℝ) + 3) ^ 2)) ^ 2 ≤ 1500 * (M : ℝ) := by
    have h1 : 1440 * ((M : ℝ) + 3) ^ 2 ≤ (38 * ((M : ℝ) + 3)) ^ 2 := by nlinarith
    have h2 : Real.log (1440 * ((M : ℝ) + 3) ^ 2) ≤ 2 * Real.log (38 * ((M : ℝ) + 3)) := by
      have hl := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at hl; norm_num at hl; linarith
    have h3 : 0 ≤ Real.log (1440 * ((M : ℝ) + 3) ^ 2) := Real.log_nonneg (by nlinarith)
    have h4 := log_sq_le_four_mul (show (1 : ℝ) ≤ 38 * ((M : ℝ) + 3) by linarith)
    nlinarith
  have hright_xi : ∀ (u v : ℝ), 1 / 2 ≤ u → u ≤ R_had_hi → (v = T' ∨ v = -T') →
      ‖deriv xi ((u : ℂ) + (v : ℂ) * I) / xi ((u : ℂ) + (v : ℂ) * I)‖ ≤ 600000000 * (M : ℝ) := by
    intro u v hu1 hu2 hv
    set w : ℂ := (u : ℂ) + (v : ℂ) * I
    have hv_abs : |v| = T' := by
      rcases hv with rfl | rfl
      · exact abs_of_pos (lt_of_lt_of_le (by positivity) hT1)
      · rw [abs_neg, abs_of_pos (lt_of_lt_of_le (by positivity) hT1)]
    have hw_ne0 : w ≠ 0 := Complex.ne_zero_of_re_pos (by simp [w]; linarith)
    have hw_ne1 : w ≠ 1 := fun h1 => by
      have him := congrArg Complex.im h1; simp [w] at him; rw [him, abs_zero] at hv_abs; linarith
    have hz_pair : riemannZeta w ≠ 0 ∧ ‖deriv riemannZeta w / riemannZeta w‖ ≤ 18000000 * (M : ℝ) := by
      rcases le_or_gt u (3 / 2) with hu32 | hu32
      · obtain ⟨hz_ne, hz_bd⟩ := hgood u v (by linarith) hu32 hv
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
    have hdig_eq : (w / 2).digamma = (w / 2 + 1).digamma - (w / 2)⁻¹ := by linear_combination -hsh
    have hw2_inv : ‖(w / 2)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      have h1 : (1 : ℝ) ≤ ‖w / 2‖ := by
        have him := Complex.abs_im_le_norm (w / 2)
        have hwi : (w / 2).im = v / 2 := by simp [w]
        rw [hwi, abs_div, abs_two, hv_abs] at him; linarith
      exact (inv_le_one₀ (by linarith)).mpr h1
    have hw2p1_re : 1 ≤ (w / 2 + 1).re := by simp [w]; linarith
    have hw2p1_norm : ‖w / 2 + 1‖ ≤ (250000002 * (M : ℝ)) ^ 2 := by
      have hn1 : ‖w / 2 + 1‖ ≤ |u| / 2 + |v| / 2 + 1 := by
        have a1 := norm_add_le (w / 2) (1 : ℂ)
        have a2 : ‖w / 2‖ = ‖w‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
        have a3 : ‖w‖ ≤ |u| + |v| := by
          dsimp [w]; exact (norm_add_le _ _).trans_eq (by simp [Complex.norm_real])
        simp only [norm_one] at a1; linarith
      have hu_abs : |u| ≤ 2000000001 / 2 := abs_le.mpr ⟨by dsimp [R_had_hi] at hu2; linarith, hu2⟩
      dsimp [R_had_hi] at hu2; nlinarith
    have hsqrt_le : Real.sqrt ‖w / 2 + 1‖ ≤ 250000002 * (M : ℝ) :=
      (Real.sqrt_le_sqrt hw2p1_norm).trans_eq (Real.sqrt_sq (by positivity))
    have hdig_bd := norm_digamma_le_sqrt_of_one_le_re hw2p1_re
    have hG_bd : ‖-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * (w / 2).digamma‖ ≤
        570000000 * (M : ℝ) := by
      rw [hdig_eq]
      have t1 := norm_add_le (-(Real.log Real.pi : ℂ) / 2) (1 / 2 * ((w / 2 + 1).digamma - (w / 2)⁻¹))
      have t2 := norm_sub_le (w / 2 + 1).digamma (w / 2)⁻¹
      rw [norm_div, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_d4])),
        Complex.norm_ofNat, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at t1
      linarith [log_pi_le_7_5]
    have t1 := norm_add_le (deriv riemannZeta w / riemannZeta w + 1 / w + 1 / (w - 1))
      (-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * (w / 2).digamma)
    have t2 := norm_add_le (deriv riemannZeta w / riemannZeta w + 1 / w) (1 / (w - 1))
    have t3 := norm_add_le (deriv riemannZeta w / riemannZeta w) (1 / w)
    linarith [hz_pair.2]
  have hs_xi_bd : ‖deriv xi s / xi s‖ ≤ 600000000 * (M : ℝ) := by
    rcases le_or_gt (1 / 2 : ℝ) x with hxh | hxh
    · exact hright_xi x y hxh hx2 hy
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
    · have hg_ne_y : Gammaℝ s ≠ 0 := by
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
  refine ⟨hs_xi_ne0, hs_xi_bd, hs_ne0_pt, hs_ne1_pt, hs_zeta_ne0, fun hx_lo hx_hi => ?_⟩
  rcases le_or_gt (1 / 4 : ℝ) x with hx14 | hx14
  · exact ((hgood x y hx14 hx_hi hy).2).trans (by linarith)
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
    have hz1_M : ‖deriv riemannZeta (1 - s) / riemannZeta (1 - s)‖ ≤ 18000000 * (M : ℝ) :=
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
          rw [hwi, abs_div, abs_neg, abs_two, hy_abs] at him; linarith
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
          rw [hwi, abs_div, abs_two, hy_abs] at him; linarith
        exact (inv_le_one₀ (by linarith)).mpr h1
      have hinv2 : ‖(s / 2 + 1)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        have h1 : (1 : ℝ) ≤ ‖s / 2 + 1‖ := by
          have him := Complex.abs_im_le_norm (s / 2 + 1)
          have hwi : (s / 2 + 1).im = y / 2 := by simp [s]
          rw [hwi, abs_div, abs_two, hy_abs] at him; linarith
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

private lemma vert_diff_F_had_le {T' : ℝ} (hT' : 1000000000 ≤ T') :
    ‖(1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F_had ((R_had_lo : ℂ) + (y : ℂ) * I)) -
        (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', F_had ((R_had_hi : ℂ) + (y : ℂ) * I))‖ ≤
      6 / 10000 := by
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
    have hs_re : s.re = 2000000001 / 2 := by simp [s, line, R_had_hi]
    have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
    have hs1 : s ≠ 1 := fun h => by have hr := congrArg Complex.re h; rw [hs_re, one_re] at hr; norm_num at hr
    have hxi_ne : xi s ≠ 0 := by
      rw [xi_eq_mul_riemannZeta_of_re_gt_neg_two (by linarith) hs0 hs1]
      exact mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re (by linarith))
        (mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
          (Gammaℝ_ne_zero_of_re_gt_neg_two (by linarith) hs0))
    have hden_ne : (2 - s) * (s + 1) ≠ 0 :=
      mul_ne_zero (fun h => by have hr := congrArg Complex.re h; simp [hs_re] at hr; norm_num at hr)
        (fun h => by have hr := congrArg Complex.re h; simp [hs_re] at hr; norm_num at hr)
    have hanX : AnalyticAt ℂ xi s :=
      differentiable_xi.differentiableOn.analyticOnNhd isOpen_univ s (Set.mem_univ s)
    have hF_da : DifferentiableAt ℂ F_had s := by
      unfold F_had
      exact ((hanX.deriv.differentiableAt.fun_div hanX.differentiableAt hxi_ne).fun_neg).fun_mul
        ((differentiableAt_const (1 : ℂ)).fun_div
          (((differentiableAt_const (2 : ℂ)).fun_sub differentiableAt_id).fun_mul
            (differentiableAt_id.fun_add (differentiableAt_const (1 : ℂ)))) hden_ne)
    exact ContinuousAt.comp (f := line) (g := F_had) hF_da.continuousAt hline.continuousAt
  have hden_ge : ∀ y : ℝ,
      (999999998 : ℝ) ^ 2 + y ^ 2 ≤
        ‖(2 - ((R_had_hi : ℂ) + (y : ℂ) * I)) * (((R_had_hi : ℂ) + (y : ℂ) * I) + 1)‖ := by
    intro y
    set s : ℂ := (R_had_hi : ℂ) + (y : ℂ) * I
    rw [norm_mul]
    have h1 : (999999998 : ℝ) ^ 2 + y ^ 2 ≤ ‖2 - s‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (2 - s).re = 2 - 2000000001 / 2 := by simp [s, R_had_hi]
      have him : (2 - s).im = -y := by simp [s]
      rw [hre, him]
      have hc : (999999998 : ℝ) ^ 2 ≤ (2 - 2000000001 / 2 : ℝ) * (2 - 2000000001 / 2) := by norm_num
      calc (999999998 : ℝ) ^ 2 + y ^ 2
          ≤ (2 - 2000000001 / 2 : ℝ) * (2 - 2000000001 / 2) + y ^ 2 := by linarith
        _ = (2 - 2000000001 / 2 : ℝ) * (2 - 2000000001 / 2) + -y * -y := by ring
    have h2 : (999999998 : ℝ) ^ 2 + y ^ 2 ≤ ‖s + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (s + 1).re = 2000000001 / 2 + 1 := by simp [s, R_had_hi]
      have him : (s + 1).im = y := by simp [s]
      rw [hre, him]
      have hc : (999999998 : ℝ) ^ 2 ≤ (2000000001 / 2 + 1 : ℝ) * (2000000001 / 2 + 1) := by norm_num
      calc (999999998 : ℝ) ^ 2 + y ^ 2
          ≤ (2000000001 / 2 + 1 : ℝ) * (2000000001 / 2 + 1) + y ^ 2 := by linarith
        _ = (2000000001 / 2 + 1 : ℝ) * (2000000001 / 2 + 1) + y * y := by ring
    have hr1 : Real.sqrt ((999999998 : ℝ) ^ 2 + y ^ 2) ≤ ‖2 - s‖ :=
      (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (norm_nonneg _))
    have hr2 : Real.sqrt ((999999998 : ℝ) ^ 2 + y ^ 2) ≤ ‖s + 1‖ :=
      (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (norm_nonneg _))
    calc (999999998 : ℝ) ^ 2 + y ^ 2
        = Real.sqrt ((999999998 : ℝ) ^ 2 + y ^ 2) * Real.sqrt ((999999998 : ℝ) ^ 2 + y ^ 2) :=
          (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ ‖2 - s‖ * ‖s + 1‖ := mul_le_mul hr1 hr2 (Real.sqrt_nonneg _) (norm_nonneg _)
  have hnum_bd : ∀ y : ℝ,
      ‖deriv xi ((R_had_hi : ℂ) + (y : ℂ) * I) / xi ((R_had_hi : ℂ) + (y : ℂ) * I)‖ ≤
        11 + (9 / 4 : ℝ) * Real.sqrt (500000001 + |y|) := by
    intro y
    set s : ℂ := (R_had_hi : ℂ) + (y : ℂ) * I
    have hs_re : s.re = 2000000001 / 2 := by simp [s, R_had_hi]
    have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
    have hs1 : s ≠ 1 := fun h1 => by have hr := congrArg Complex.re h1; rw [hs_re, one_re] at hr; norm_num at hr
    have hz_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
    rw [xi_logDeriv_eq_of_re_gt_neg_two (by linarith) hs0 hs1 hz_ne,
      logDeriv_Gammaℝ_of_re_gt_neg_two (by linarith) hs0]
    have hz4 := norm_logDeriv_zeta_of_three_halves_le (s := s) (by simp [s, R_had_hi]; norm_num)
    have hp1 : ‖(1 : ℂ) / s‖ ≤ 1 := by
      rw [norm_div, norm_one]
      have hge : (1 : ℝ) ≤ ‖s‖ :=
        (show (1 : ℝ) ≤ s.re by simp [s, R_had_hi]; norm_num).trans (Complex.re_le_norm s)
      exact (div_le_one (by linarith)).mpr hge
    have hp2 : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one]
      have hge : (1 : ℝ) ≤ ‖s - 1‖ :=
        (show (1 : ℝ) ≤ (s - 1).re by simp [s, R_had_hi]; norm_num).trans (Complex.re_le_norm _)
      exact (div_le_one (by linarith)).mpr hge
    have hs2_re : 1 ≤ (s / 2).re := by simp [s, R_had_hi]; norm_num
    have hs2_norm : ‖s / 2‖ ≤ 500000001 + |y| := by
      rw [norm_div, Complex.norm_ofNat]
      have h1 : ‖s‖ ≤ R_had_hi + |y| := by
        dsimp [s]; exact (norm_add_le _ _).trans_eq (by simp [Complex.norm_real, R_had_hi])
      dsimp [R_had_hi] at h1; linarith [abs_nonneg y]
    have hdig : ‖(s / 2).digamma‖ ≤ 7 + (9 / 2 : ℝ) * Real.sqrt (500000001 + |y|) :=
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
  have hint_bd := intervalIntegral_even_split_at' (a := 999999998) (T' := T')
    (C_mid := 90000 / (999999998 : ℝ) ^ 2) (C_tail := 12) (p := -3 / 2)
    (by norm_num) (by linarith) (by norm_num) hg_cont (by norm_num)
    (fun y hy => by
      dsimp [g_norm, F_had]
      rw [norm_mul, norm_neg,
        show ‖(1 : ℂ) / ((2 - ((R_had_hi : ℂ) + (y : ℂ) * I)) * (((R_had_hi : ℂ) + (y : ℂ) * I) + 1))‖ =
          1 / ‖(2 - ((R_had_hi : ℂ) + (y : ℂ) * I)) * (((R_had_hi : ℂ) + (y : ℂ) * I) + 1)‖ by
            rw [norm_div, norm_one],
        ← div_eq_mul_one_div]
      have hsq : Real.sqrt (500000001 + |y|) ≤ 38730 := by
        refine (Real.sqrt_le_sqrt (show 500000001 + |y| ≤ (38730 : ℝ) ^ 2 by linarith)).trans_eq ?_
        exact Real.sqrt_sq (by norm_num)
      have hn : ‖deriv xi ((R_had_hi : ℂ) + (y : ℂ) * I) / xi ((R_had_hi : ℂ) + (y : ℂ) * I)‖ ≤ 90000 :=
        (hnum_bd y).trans (by linarith)
      have hd : (999999998 : ℝ) ^ 2 ≤
          ‖(2 - ((R_had_hi : ℂ) + (y : ℂ) * I)) * (((R_had_hi : ℂ) + (y : ℂ) * I) + 1)‖ :=
        (by nlinarith : (999999998 : ℝ) ^ 2 ≤ (999999998 : ℝ) ^ 2 + y ^ 2).trans (hden_ge y)
      exact div_le_div₀ (by norm_num) hn (by positivity) hd)
    (fun y hy _ => by
      have hy_pos : 0 < |y| := lt_of_lt_of_le (by norm_num) hy
      dsimp [g_norm, F_had]
      rw [norm_mul, norm_neg,
        show ‖(1 : ℂ) / ((2 - ((R_had_hi : ℂ) + (y : ℂ) * I)) * (((R_had_hi : ℂ) + (y : ℂ) * I) + 1))‖ =
          1 / ‖(2 - ((R_had_hi : ℂ) + (y : ℂ) * I)) * (((R_had_hi : ℂ) + (y : ℂ) * I) + 1)‖ by
            rw [norm_div, norm_one],
        ← div_eq_mul_one_div]
      have hsq : Real.sqrt (500000001 + |y|) ≤ 2 * |y| ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        have hle : 500000001 + |y| ≤ 4 * |y| := by linarith
        calc Real.sqrt (500000001 + |y|) ≤ Real.sqrt (4 * |y|) := Real.sqrt_le_sqrt hle
          _ = 2 * Real.sqrt |y| := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      have hy_half_ge : (30000 : ℝ) ≤ |y| ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hy_pos.le]; linarith
      have hn : ‖deriv xi ((R_had_hi : ℂ) + (y : ℂ) * I) / xi ((R_had_hi : ℂ) + (y : ℂ) * I)‖ ≤
          12 * |y| ^ (1 / 2 : ℝ) := (hnum_bd y).trans (by linarith)
      have hd : |y| ^ 2 ≤
          ‖(2 - ((R_had_hi : ℂ) + (y : ℂ) * I)) * (((R_had_hi : ℂ) + (y : ℂ) * I) + 1)‖ := by
        rw [sq_abs]
        exact (by nlinarith : y ^ 2 ≤ (999999998 : ℝ) ^ 2 + y ^ 2).trans (hden_ge y)
      have hdiv := div_le_div₀ (by positivity) hn (pow_pos hy_pos 2) hd
      have hrp : (12 * |y| ^ (1 / 2 : ℝ)) / |y| ^ 2 = 12 * |y| ^ (-3 / 2 : ℝ) := by
        rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_natCast |y|, ← Real.rpow_neg hy_pos.le,
          ← Real.rpow_add hy_pos]; congr 2; norm_num
      exact hdiv.trans_eq hrp)
  have ha_inv : (999999998 : ℝ) ^ ((-3 / 2 : ℝ) + 1) ≤ 1 / 30000 := by
    rw [show (-3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow]
    have hs : (30000 : ℝ) ≤ Real.sqrt 999999998 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 30000) hs
  have hint_num : ∫ y : ℝ in -T'..T', g_norm y ≤ 18 / 10000 := by
    have h1 : 2 * 999999998 * (90000 / (999999998 : ℝ) ^ 2) ≤ 2 / 10000 := by norm_num
    have h2 : 2 * 12 * ((999999998 : ℝ) ^ ((-3 / 2 : ℝ) + 1) / (-(-3 / 2 : ℝ) - 1)) ≤ 16 / 10000 := by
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
  have hm := mul_le_mul one_div_pi_le_had hn_int (norm_nonneg _) (by norm_num)
  linarith

/-- **Sharp Hadamard Critical-Line Zeta Zero Sum (`≤ 51 / 1000`)**:
under `RiemannZetaZerosOnLine`, every finite set `S` of nontrivial zeros of `riemannZeta`
satisfies `∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) / (9 / 4 + ρ.im ^ 2) ≤ 51 / 1000`. -/
theorem hadamard_zero_sum_94_le (hRH : CitedPremises.RiemannZetaZerosOnLine)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ ρ ≠ 1 ∧ riemannZeta ρ = 0) :
    ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) / (9 / 4 + ρ.im ^ 2) ≤ 51 / 1000 := by
  classical
  have hgood := fun (M : ℕ) (hM : 4 ≤ M) => exists_good_shift_height_xi_wide hRH hM
  let Tseq : ℕ → ℝ := fun M => if hM : 4 ≤ M then Classical.choose (hgood M hM) else (M : ℝ)
  set W_width : ℝ := R_had_hi - R_had_lo
  let seqR : ℕ → ℝ := fun M => 51 / 1000 + ((W_width * 600000000) / Real.pi) / (M : ℝ)
  have htend_seqR : Tendsto seqR atTop (𝓝 (51 / 1000 : ℝ)) := by
    have h0 : Tendsto (fun M : ℕ => ((W_width * 600000000) / Real.pi) / (M : ℝ)) atTop (𝓝 0) :=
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
  filter_upwards [Filter.eventually_ge_atTop (1000000000 : ℕ), hS_in] with M hM hS_M
  have hM4 : 4 ≤ M := by lia
  have hspec : (M : ℝ) ≤ Tseq M ∧ Tseq M ≤ (M : ℝ) + 1 ∧
      ∀ (x y : ℝ), R_had_lo ≤ x → x ≤ R_had_hi → (y = Tseq M ∨ y = -Tseq M) →
        xi ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
          ‖deriv xi ((x : ℂ) + (y : ℂ) * I) / xi ((x : ℂ) + (y : ℂ) * I)‖ ≤
            600000000 * (M : ℝ) ∧
          ((x : ℂ) + (y : ℂ) * I ≠ 0 ∧ (x : ℂ) + (y : ℂ) * I ≠ 1 ∧
            riemannZeta ((x : ℂ) + (y : ℂ) * I) ≠ 0 ∧
            (-1 / 2 ≤ x → x ≤ 3 / 2 →
              ‖deriv riemannZeta ((x : ℂ) + (y : ℂ) * I) /
                  riemannZeta ((x : ℂ) + (y : ℂ) * I)‖ ≤ 20000000 * (M : ℝ))) := by
    dsimp [Tseq]; simp only [hM4, ↓reduceDIte]; exact Classical.choose_spec (hgood M hM4)
  rcases hspec with ⟨hTM1, hTM2, hTM_hor⟩
  set T' : ℝ := Tseq M
  have hT'_big : (1000000000 : ℝ) ≤ T' := le_trans (by exact_mod_cast hM) hTM1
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
        have hs1 : s + 1 ≠ 0 := fun h => hs_nem1 (eq_neg_of_add_eq_zero_left h)
        have h2s : 2 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs_2)
        have hLHS : (1 / (s - (-1))) * Wm1 s = F_had s := by
          dsimp [Wm1, F_had]
          have : s - (-1 : ℂ) = s + 1 := by ring
          rw [this]; field_simp [hs1, h2s]
        have hRHS : (1 * Wm1 (-1)) / (s - (-1)) = res (-1) / (s - (-1)) := by
          congr 1; dsimp [Wm1, res]
          simp only [show (-1 : ℂ) ≠ 2 by norm_num, ↓reduceIte]
          have hfe := xi_neg_logDeriv_eq_one_sub (w := (-1 : ℂ))
          rw [show (1 : ℂ) - (-1) = 2 by norm_num] at hfe
          rw [hfe]; norm_num; ring
        rw [← hLHS, hs, hRHS]
      · rcases (xi_eq_zero_iff_crit hRH p).mp ((hS_iff p).mp hpZ).2.2.2.2 with ⟨hhalf, hp_ne1, _⟩
        have hp_re : 0 < p.re := by linarith
        have hanZ : AnalyticAt ℂ riemannZeta p := analyticAt_riemannZeta hp_ne1
        have hne_ev : ¬ ∀ᶠ s in 𝓝 p, riemannZeta s = 0 := by
          intro hev0
          have hconn : IsPreconnected ({z : ℂ | z ≠ 1}) :=
            (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
          have han_all : AnalyticOnNhd ℂ riemannZeta {z : ℂ | z ≠ 1} :=
            fun z hz => analyticAt_riemannZeta hz
          have h20 := han_all.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hp_ne1 hev0
            (show (2 : ℂ) ≠ 1 by norm_num)
          exact riemannZeta_ne_zero_of_one_lt_re (by norm_num : (1 : ℝ) < (2 : ℂ).re) h20
        obtain ⟨g₀, hg₀, hld⟩ := SmoothExplicitFormula.logDeriv_eq_order_div_add_analytic riemannZeta p hanZ hne_ev
        have hopen_pos : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
        have han_extra : AnalyticAt ℂ (fun s : ℂ => 1 / s + 1 / (s - 1) + deriv Gammaℝ s / Gammaℝ s) p := by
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
      have hp_eq : p = (1 / 2 : ℂ) + (p.im : ℂ) * I := by apply Complex.ext <;> simp [hhalf]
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
      ((W_width * 600000000) / Real.pi) / (M : ℝ) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by lia)
    have hside : ∀ yr : ℝ, (yr = T' ∨ yr = -T') →
        ‖∫ x : ℝ in R_had_lo..R_had_hi, F_had ((x : ℂ) + (yr : ℂ) * I)‖ ≤
          W_width * (600000000 / (M : ℝ)) := by
      intro yr hyr
      have hyr_abs : |yr| = T' := by
        rcases hyr with rfl | rfl
        · exact abs_of_pos (lt_of_lt_of_le (by positivity) hTM1)
        · rw [abs_neg, abs_of_pos (lt_of_lt_of_le (by positivity) hTM1)]
      have hpt : ∀ x ∈ Set.uIoc R_had_lo R_had_hi,
          ‖F_had ((x : ℂ) + (yr : ℂ) * I)‖ ≤ 600000000 / (M : ℝ) := by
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
        dsimp [F_had]; rw [norm_mul, norm_neg,
          show ‖(1 : ℂ) / ((2 - w) * (w + 1))‖ = 1 / ‖(2 - w) * (w + 1)‖ by rw [norm_div, norm_one],
          ← div_eq_mul_one_div]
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
        ≤ (1 / (2 * Real.pi)) * (W_width * (600000000 / (M : ℝ)) + W_width * (600000000 / (M : ℝ))) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = ((W_width * 600000000) / Real.pi) / (M : ℝ) := by field_simp [Real.pi_pos.ne']; ring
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
  have h23_re : ((2 / 3 : ℂ) * (deriv xi 2 / xi 2)).re ≤ 498 / 10000 := by
    have hre_mul : ((2 / 3 : ℂ) * (deriv xi 2 / xi 2)).re = (2 / 3 : ℝ) * (deriv xi 2 / xi 2).re := by
      rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    rw [hre_mul]; linarith [xi_logDeriv_two_re_le_sharp]
  have hv_re := (Complex.re_le_norm _).trans hvert_bd
  have hh_re := (Complex.re_le_norm _).trans hhor_bd
  dsimp [seqR]; linarith

end

end BuchstabSwitchingK2.FiniteSlabs
