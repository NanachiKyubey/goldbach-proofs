import Mathlib
import GRHCompact.Statements
import Goldbach.DoubleSieveTwistZeros

/-!
# Double sieve, module T, stage 5a: the three new sides and the primitive case

* `left_side_bound` (GRH): the integral over `Re w = 1/4` is `O(√u log²)`.
* `horizontal_side_bound`: each integral over `Im w = τ ± T`, `T ≥ u`, is `≤ 9 A` if `|L'/L| ≤ A` there.
* `twisted_prefix_primitive`: Lemma T for primitive characters.
-/

open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology
open GlobalTheory.Mem.An

namespace Goldbach.DSTwist

theorem four_mul_le_big {N : ℕ} [NeZero N] (τ : ℝ) {u : ℝ} (hu : 2 ≤ u) :
    4 * u ≤ 2 * N * u * (|τ| + 2) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hτ0 := abs_nonneg τ
  have h1 : (2 : ℝ) ≤ N * (|τ| + 2) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * u)]

theorem norm_integrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) {u : ℝ}
    (hu : 0 < u) (w : ℂ) :
    ‖integrand χ τ u w‖ =
      ‖deriv (LFunction χ) w / LFunction χ w‖ * u ^ w.re / ‖w - τ * I‖ := by
  have e : (w - τ * I).re = w.re := by simp
  rw [integrand, norm_div, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hu, e]

theorem integral_one_div_abs_add_half (a : ℝ) (ha : 0 ≤ a) :
    ∫ t in -a..a, 1 / (|t| + 1 / 2) = 2 * Real.log (2 * a + 1) := by
  have hc : Continuous fun t : ℝ => 1 / (|t| + 1 / 2) :=
    continuous_const.div (continuous_abs.add continuous_const) (fun t => by positivity)
  have h0 : ∫ t in (0 : ℝ)..a, 1 / (|t| + 1 / 2) = Real.log (2 * a + 1) := by
    rw [intervalIntegral.integral_congr (g := fun t => 1 / (t + 1 / 2)) (fun t ht => by
      rw [Set.uIcc_of_le ha] at ht; simp only [abs_of_nonneg ht.1])]
    rw [intervalIntegral.integral_comp_add_right (fun t => 1 / t),
      integral_one_div_of_pos (by norm_num) (by linarith)]
    congr 1; field_simp; ring
  have hneg : ∫ t in -a..0, 1 / (|t| + 1 / 2) = ∫ t in (0 : ℝ)..a, 1 / (|t| + 1 / 2) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := a)
      (fun t : ℝ => 1 / (|t| + 1 / 2))
    simp only [abs_neg, neg_zero] at this
    exact this.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), hneg, h0]
  ring

theorem rpow_one_add_inv_log_le (u : ℝ) (hu : 1 < u) : u ^ (1 + 1 / Real.log u) ≤ 3 * u := by
  have hl : 0 < Real.log u := Real.log_pos hu
  rw [Real.rpow_add (by linarith), Real.rpow_one, Real.rpow_def_of_pos (by linarith),
    mul_one_div_cancel hl.ne']
  have := Real.exp_one_lt_d9
  nlinarith

/-- GRH: the integral over the new vertical side `Re w = 1/4`. -/
theorem left_side_bound (hGRH : DirichletLZerosOnLine) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N), χ.IsPrimitive → ∀ τ u T : ℝ, 2 ≤ u → 0 ≤ T → T ≤ u + 1 →
    ‖∫ y : ℝ in (-T + τ)..(T + τ), integrand χ τ u (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      C * Real.sqrt u * Real.log (2 * N * u * (|τ| + 2)) ^ 2 := by
  obtain ⟨C₀, hC₀, H⟩ := logDeriv_quarter hGRH
  refine ⟨8 * C₀, by positivity, fun N _ χ hχ τ u T hu hT0 hTu => ?_⟩
  have hu0 : (0 : ℝ) < u := by linarith
  have hL2 := two_le_bigLog (N := N) (τ := τ) hu
  have hbig := four_mul_le_big (N := N) τ hu
  have hlogT : Real.log (2 * T + 1) ≤ Real.log (2 * N * u * (|τ| + 2)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlogT0 : 0 ≤ Real.log (2 * T + 1) := Real.log_nonneg (by linarith)
  have hlogy : ∀ y : ℝ, |y - τ| ≤ T →
      Real.log (N * (|y| + 2)) ≤ Real.log (2 * N * u * (|τ| + 2)) := fun y hy =>
    log_le_bigLog hu (abs_le_of_abs_sub_le (hy.trans hTu))
  set L := Real.log (2 * N * u * (|τ| + 2)) with hL
  have hL0 : 0 ≤ L := by linarith
  have hsqrt0 : (0 : ℝ) ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hu14 : u ^ (1 / 4 : ℝ) ≤ Real.sqrt u := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hg : Continuous fun y : ℝ => 4 * C₀ * L * Real.sqrt u * (1 / (|y - τ| + 1 / 2)) :=
    continuous_const.mul (continuous_const.div
      ((continuous_abs.comp (continuous_id.sub continuous_const)).add continuous_const)
      (fun y => by positivity))
  refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
    (Filter.Eventually.of_forall fun y hy => ?_) (hg.intervalIntegrable _ _)).trans ?_
  · have hy' : |y - τ| ≤ T := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨s, hs_def⟩ : ∃ s : ℂ, s = ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I := ⟨_, rfl⟩
    have hre : s.re = 1 / 4 := by rw [hs_def, re_add_mul_I]
    have him : s.im = y := by rw [hs_def, im_add_mul_I]
    rw [← hs_def, norm_integrand χ τ hu0, hre]
    obtain ⟨-, hA⟩ := H N χ hχ s hre
    rw [him] at hA
    have hA' : ‖deriv (LFunction χ) s / LFunction χ s‖ ≤ C₀ * L :=
      hA.trans (mul_le_mul_of_nonneg_left (hlogy y hy') hC₀.le)
    have hs1 : |y - τ| ≤ ‖s - τ * I‖ := by
      have h := Complex.abs_im_le_norm (s - τ * I)
      have e : (s - τ * I).im = y - τ := by simp [him]
      rwa [e] at h
    have hs2 : 1 / 4 ≤ ‖s - τ * I‖ := by
      have h := Complex.abs_re_le_norm (s - τ * I)
      have e : (s - τ * I).re = 1 / 4 := by simp [hre]
      rw [e, abs_of_pos (by norm_num)] at h
      exact h
    have hs0 : 0 < ‖s - τ * I‖ := by linarith
    have hden : (|y - τ| + 1 / 2) / 4 ≤ ‖s - τ * I‖ := by linarith
    have hden0 : 0 < (|y - τ| + 1 / 2) / 4 := by positivity
    have hnum0 : 0 ≤ C₀ * L * Real.sqrt u := by positivity
    calc ‖deriv (LFunction χ) s / LFunction χ s‖ * u ^ (1 / 4 : ℝ) / ‖s - τ * I‖
        ≤ C₀ * L * Real.sqrt u / ‖s - τ * I‖ :=
          div_le_div_of_nonneg_right
            (mul_le_mul hA' hu14 (Real.rpow_nonneg hu0.le _) (by positivity)) hs0.le
      _ ≤ C₀ * L * Real.sqrt u / ((|y - τ| + 1 / 2) / 4) :=
          div_le_div_of_nonneg_left hnum0 hden0 hden
      _ = 4 * C₀ * L * Real.sqrt u * (1 / (|y - τ| + 1 / 2)) := by
          field_simp
  · rw [intervalIntegral.integral_const_mul]
    have e : ∫ y in (-T + τ)..(T + τ), 1 / (|y - τ| + 1 / 2) = 2 * Real.log (2 * T + 1) := by
      have h := intervalIntegral.integral_comp_sub_right (a := -T + τ) (b := T + τ)
        (fun t : ℝ => 1 / (|t| + 1 / 2)) τ
      rw [h, add_sub_cancel_right, add_sub_cancel_right, integral_one_div_abs_add_half T hT0]
    rw [e]
    calc 4 * C₀ * L * Real.sqrt u * (2 * Real.log (2 * T + 1))
        = 8 * C₀ * Real.sqrt u * (L * Real.log (2 * T + 1)) := by ring
      _ ≤ 8 * C₀ * Real.sqrt u * (L * L) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogT hL0) (by positivity)
      _ = 8 * C₀ * Real.sqrt u * L ^ 2 := by ring

/-- A horizontal side `Im w = y`, `|y - τ| = T ≥ u`, with `|L'/L| ≤ A` on it. -/
theorem horizontal_side_bound {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {τ u T c A : ℝ}
    (hu : 2 ≤ u) (hT : u ≤ T) (hc : c = 1 + 1 / Real.log u) (hA : 0 ≤ A) (y : ℝ)
    (hy : |y - τ| = T)
    (hbound : ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 3 → |s.im - τ| = T →
      ‖deriv (LFunction χ) s / LFunction χ s‖ ≤ A) :
    ‖∫ x : ℝ in (1 / 4 : ℝ)..c, integrand χ τ u ((x : ℂ) + (y : ℂ) * I)‖ ≤ 9 * A := by
  have hu1 : 1 < u := by linarith
  have hu0 : 0 < u := by linarith
  have hlogu : 0 < Real.log u := Real.log_pos hu1
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogu2 : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) hu
  have hcu : u ^ c ≤ 3 * u := by
    rw [hc]
    exact rpow_one_add_inv_log_le u hu1
  have hinv : 1 / Real.log u ≤ 3 / 2 := by
    rw [div_le_iff₀ hlogu]
    linarith
  have hinv0 : 0 < 1 / Real.log u := by positivity
  have hc1 : 1 < c := by rw [hc]; linarith
  have hc3 : c ≤ 5 / 2 := by rw [hc]; linarith
  have hT0 : 0 < T := by linarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * A) fun x hx => ?_).trans ?_
  · rw [Set.uIoc_of_le (by linarith)] at hx
    obtain ⟨s, hs_def⟩ : ∃ s : ℂ, s = (x : ℂ) + (y : ℂ) * I := ⟨_, rfl⟩
    have hre : s.re = x := by rw [hs_def, re_add_mul_I]
    have him : s.im = y := by rw [hs_def, im_add_mul_I]
    rw [← hs_def, norm_integrand χ τ hu0, hre]
    have hA' := hbound s (by rw [hre]; linarith [hx.1]) (by rw [hre]; linarith [hx.2])
      (by rw [him]; exact hy)
    have hp : u ^ x ≤ 3 * u := (Real.rpow_le_rpow_of_exponent_le hu1.le hx.2).trans hcu
    have hs : T ≤ ‖s - τ * I‖ := by
      have h := Complex.abs_im_le_norm (s - τ * I)
      have e : (s - τ * I).im = y - τ := by simp [him]
      rw [e, hy] at h
      exact h
    have hp0 : 0 ≤ u ^ x := Real.rpow_nonneg hu0.le _
    have hs0 : 0 < ‖s - τ * I‖ := by linarith
    calc ‖deriv (LFunction χ) s / LFunction χ s‖ * u ^ x / ‖s - τ * I‖
        ≤ A * (3 * u) / ‖s - τ * I‖ :=
          div_le_div_of_nonneg_right (mul_le_mul hA' hp hp0 hA) hs0.le
      _ ≤ A * (3 * u) / T := div_le_div_of_nonneg_left (by positivity) hT0 hs
      _ ≤ 3 * A := by
          rw [div_le_iff₀ hT0]
          nlinarith [mul_le_mul_of_nonneg_left hT hA]
  · rw [abs_of_pos (by linarith : (0 : ℝ) < c - 1 / 4)]
    nlinarith [mul_nonneg hA (by linarith : (0 : ℝ) ≤ 3 - (c - 1 / 4))]

theorem norm_weight_one_le {τ u T : ℝ} (hu : 0 < u) (hT : u ≤ T) (hτ : T ≤ |τ|) :
    ‖weight τ u 1‖ ≤ 1 := by
  have e : ((1 : ℂ) - τ * I).re = 1 := by simp
  have e2 : ((1 : ℂ) - τ * I).im = -τ := by simp
  rw [weight, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu, e, Real.rpow_one]
  have h := Complex.abs_im_le_norm ((1 : ℂ) - τ * I)
  rw [e2, abs_neg] at h
  have hpos : 0 < ‖(1 : ℂ) - τ * I‖ := by linarith
  rw [div_le_one hpos]
  linarith

theorem assemble_norm {S κV M Zs R Main : ℂ} {a b c d : ℝ}
    (h1 : ‖S - κV‖ ≤ a) (hre : κV - M + Zs = R) (h2 : ‖R‖ ≤ b) (h3 : ‖Zs‖ ≤ c)
    (h4 : ‖M - Main‖ ≤ d) : ‖S - Main‖ ≤ a + b + c + d := by
  have e : S - Main = (S - κV) + R - Zs + (M - Main) := by
    rw [← hre]
    ring
  rw [e]
  have t1 := norm_add_le ((S - κV) + R - Zs) (M - Main)
  have t2 := norm_sub_le ((S - κV) + R) Zs
  have t3 := norm_add_le (S - κV) R
  linarith

open Classical in
/-- Lemma T for primitive characters. -/
theorem twisted_prefix_primitive (hGRH : DirichletLZerosOnLine) : ∃ K : ℝ, 0 < K ∧
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive → ∀ τ u : ℝ, 2 ≤ u →
    ‖(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, tw χ τ n) -
        (if χ = 1 then (u : ℂ) ^ (1 - τ * I) / (1 - τ * I) else 0)‖ ≤
      K * Real.sqrt u * Real.log (2 * N * u * (|τ| + 2)) ^ 2 := by
  obtain ⟨C₁, hC₁, HP⟩ := twisted_perron
  obtain ⟨C₂, hC₂, HV⟩ := left_side_bound hGRH
  obtain ⟨C₃, hC₃, HH⟩ := good_height
  obtain ⟨C₄, hC₄, HZ⟩ := zero_recip_sum
  refine ⟨2 * C₁ + C₂ + 18 * C₃ + C₄ + 1, by positivity, fun N _ χ hχ τ u hu => ?_⟩
  have hu0 : (0 : ℝ) < u := by linarith
  have hu1 : (1 : ℝ) < u := by linarith
  have hL2 := two_le_bigLog (N := N) (τ := τ) hu
  have hbig := four_mul_le_big (N := N) τ hu
  obtain ⟨T, hT1, hT2, hτT, hside⟩ := HH N χ hχ τ u hu
  have hT0 : 0 < T := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 + 1 / Real.log u := ⟨_, rfl⟩
  have hlogu : 0 < Real.log u := Real.log_pos hu1
  have hlogu2 : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) hu
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hinv : 1 / Real.log u ≤ 3 / 2 := by
    rw [div_le_iff₀ hlogu]
    linarith
  have hinv0 : 0 < 1 / Real.log u := by positivity
  have hc1 : 1 < c := by rw [hc]; linarith
  have hc3 : c ≤ 3 := by rw [hc]; linarith
  have hloguL : Real.log u ≤ Real.log (2 * N * u * (|τ| + 2)) :=
    Real.log_le_log hu0 (by linarith)
  -- the zeros in the rectangle
  have hfin := (ZeroWindow.finite_and_one_le_zmult N χ τ T).1
  have hZ : ∀ ρ, ρ ∈ hfin.toFinset ↔
      (0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - τ| ≤ T ∧ LFunction χ ρ = 0) :=
    fun ρ => hfin.mem_toFinset
  have hZre : ∀ ρ ∈ hfin.toFinset, ρ.re = 1 / 2 := fun ρ hρ => by
    obtain ⟨h0, h1, _, hL⟩ := (hZ ρ).1 hρ
    exact hGRH N χ ρ h0 h1 hL
  have hZall : ∀ ρ ∈ hfin.toFinset, ρ.re = 1 / 2 ∧ |ρ.im - τ| ≤ T ∧ LFunction χ ρ = 0 :=
    fun ρ hρ => ⟨hZre ρ hρ, ((hZ ρ).1 hρ).2.2.1, ((hZ ρ).1 hρ).2.2.2⟩
  -- the contour identity
  have hid := residue_identity hGRH N χ hχ τ u c T hu1 hc1 hT0 hτT
    (fun s h1 h2 h3 => (hside s h1 (h2.trans hc3) h3).1) hfin.toFinset hZ
  have hre := contour_rearrange _ _ _ _ _ _ hid
  -- Perron
  have hper := HP N χ τ u T (by linarith) hu
  rw [← hc] at hper
  have hshift : ∫ t in (-T)..T, integrand χ τ u ((c : ℂ) + ((t + τ : ℝ) : ℂ) * I) =
      ∫ y in (-T + τ)..(T + τ), integrand χ τ u ((c : ℂ) + (y : ℂ) * I) :=
    intervalIntegral.integral_comp_add_right
      (fun y : ℝ => integrand χ τ u ((c : ℂ) + (y : ℂ) * I)) τ
  rw [hshift] at hper
  -- the three new sides
  have hW := HV N χ hχ τ u T hu hT0.le hT2
  set L := Real.log (2 * N * u * (|τ| + 2)) with hL
  have hL0 : 0 ≤ L := by linarith
  have hA0 : 0 ≤ C₃ * L ^ 2 := by positivity
  have hH1 := horizontal_side_bound χ hu hT1 hc hA0 (-T + τ)
    (by rw [add_sub_cancel_right, abs_neg, abs_of_pos hT0])
    (fun s h1 h2 h3 => (hside s h1 h2 h3).2)
  have hH2 := horizontal_side_bound χ hu hT1 hc hA0 (T + τ)
    (by rw [add_sub_cancel_right, abs_of_pos hT0])
    (fun s h1 h2 h3 => (hside s h1 h2 h3).2)
  have hR := (norm_inv_two_pi_mul_le _ _ _).trans (add_le_add (add_le_add hW hH1) hH2)
  -- the zeros
  have hZs := (norm_zero_sum_le χ hu0 hfin.toFinset hZre).trans
    (mul_le_mul_of_nonneg_left (HZ N χ hχ τ u T hu hT0.le hT2 hfin.toFinset hZall)
      (Real.sqrt_nonneg u))
  -- the main term
  have hiff : χ = 1 ↔ N = 1 := by
    constructor
    · intro h
      have h1 : χ.conductor = N := hχ
      rw [h, DirichletCharacter.conductor_one] at h1
      exact h1.symm
    · intro h
      subst h
      exact DirichletCharacter.level_one χ
  have hM : ‖(if N = 1 ∧ |τ| < T then weight τ u 1 else 0) -
      (if χ = 1 then (u : ℂ) ^ (1 - τ * I) / (1 - τ * I) else 0)‖ ≤ 1 := by
    by_cases hN : N = 1
    · rw [if_pos (hiff.mpr hN)]
      by_cases hτ : |τ| < T
      · rw [if_pos ⟨hN, hτ⟩]
        have e : weight τ u 1 - (u : ℂ) ^ (1 - τ * I) / (1 - τ * I) = 0 := by
          rw [weight]
          ring
        rw [e, norm_zero]
        norm_num
      · rw [if_neg (fun h => hτ h.2), zero_sub, norm_neg]
        exact norm_weight_one_le hu0 hT1 (not_lt.mp hτ)
    · rw [if_neg (fun h => hN (hiff.mp h)), if_neg (fun h => hN h.1), sub_zero, norm_zero]
      norm_num
  refine (assemble_norm hper hre hR hZs hM).trans ?_
  -- arithmetic
  have hs1 : (1 : ℝ) ≤ Real.sqrt u := Real.one_le_sqrt.mpr (by linarith)
  have hs0 : (0 : ℝ) ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hlu0 : 0 ≤ Real.log u := hlogu.le
  have hP1 : 1 ≤ L ^ 2 := by nlinarith
  have hLP : L ≤ L ^ 2 := by nlinarith
  have hPQ : L ^ 2 ≤ Real.sqrt u * L ^ 2 := le_mul_of_one_le_left (sq_nonneg L) hs1
  have hlu2 : Real.log u ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlu0 hloguL 2
  have hfrac : u * Real.log u ^ 2 / T ≤ L ^ 2 := by
    rw [div_le_iff₀ hT0]
    nlinarith [mul_le_mul_of_nonneg_right hT1 (sq_nonneg (Real.log u)),
      mul_le_mul_of_nonneg_left hlu2 hT0.le]
  have ha : C₁ * (u * Real.log u ^ 2 / T + Real.log u) ≤ 2 * C₁ * (Real.sqrt u * L ^ 2) := by
    have h : u * Real.log u ^ 2 / T + Real.log u ≤ 2 * (Real.sqrt u * L ^ 2) := by linarith
    calc C₁ * (u * Real.log u ^ 2 / T + Real.log u) ≤ C₁ * (2 * (Real.sqrt u * L ^ 2)) :=
          mul_le_mul_of_nonneg_left h hC₁.le
      _ = 2 * C₁ * (Real.sqrt u * L ^ 2) := by ring
  have hb3 : C₃ * L ^ 2 ≤ C₃ * (Real.sqrt u * L ^ 2) := mul_le_mul_of_nonneg_left hPQ hC₃.le
  have hd : (1 : ℝ) ≤ Real.sqrt u * L ^ 2 := hP1.trans hPQ
  linarith

end Goldbach.DSTwist
