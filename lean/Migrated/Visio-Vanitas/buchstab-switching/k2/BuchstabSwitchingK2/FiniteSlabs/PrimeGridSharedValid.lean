import BuchstabSwitchingK2.FiniteSlabs.PrimeGridSoundness
import BuchstabSwitchingK2.FiniteSlabs.PrimeGridTailCheck
import BuchstabSwitchingK2.TailPureGRH.MertensAndEulerFromCesaro

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Pure-GRH Sharp Analytic Prime-Bin Bounds & Certified Tail Validity (`PrimeGridSharedValid.lean`)

Imports `BuchstabSwitchingK2.TailPureGRH.MertensAndEulerFromCesaro`
(`abs_cesaroPsi1_sub_half_sq_sharp_of_grh`, leading constant `3 / 10` directly from
`UpstreamGRHPremise` — zero Schoenfeld premise!) and proves:

1. **Elementary Taylor Enclosures** (`exp`, `log(1 + t)`) and exact `10^20`-scaled rational bounds
   for `exp 1`, `exp (1/2)`, `1 - exp (-1)`, `1 - exp (-1/2)`, `exp (-1/4)`, `exp (-1/8)`.
2. **Sharp Pure-GRH Chebyshev `ψ(x)` & `ϑ(x)` Bounds (`x ≥ e^{19}`)**:
   - `|Chebyshev.psi x - x| ≤ (112 / 100) * x ^ (3 / 4 : ℝ)` for `x ≥ Real.exp 19`;
   - `|Chebyshev.theta x - x| ≤ (32 / 25) * x ^ (3 / 4 : ℝ)` for `x ≥ Real.exp 19`
     (and `≤ (6 / 5) * x ^ (3 / 4 : ℝ)` for `x ≥ Real.exp 110`);
   - Sharp two-sided `oddPrimeBinCount` enclosure for all `19 ≤ lo ≤ hi`.
3. **Pure-GRH Double-IBP (Discrete Wronskian) Trapezoidal-Ramp & Sharp-Bin Enclosures (`19 ≤ u ≤ v`)**:
   - **Smooth `C¹` trapezoidal-ramp bound** with pure `O(1 / (δ · u · e^{u/2}))` decay
     (zero `e^{-u/4}` term on macroscopic log-ramps!);
   - **Sharp two-sided `oddPrimeBinInvMass` & `oddPrimeBinMass` enclosure** for ALL `19 ≤ u ≤ v`
     (no minimum bin width): `≤ (5 / 2) / (u * Real.exp (u / 4))`;
   - **Telescoped multi-bin `oddPrimeBinInvMass`, `oddPrimeBinMass`, & `oddPrimeBinSurvival`**
     bounds over arbitrary contiguous bin ranges `[j₁, j₂]` (`19 ≤ binLo stepInv j₁`), proving
     interior boundaries cancel identically (eliminating per-bin error amplification).
4. **Certified Pure-GRH Tail Validity for `SharedData` & `SharedDataExt`**:
   - `sharedGrid1_tail_valid_of_grh` (`j ∈ [111, 303]`, `193` bins, `u ≥ 110`);
   - `sharedGridExt1_tail_valid_of_grh` (`j ∈ [111, 1201]`, `1,091` bins, `u ≥ 110`);
   - `sharedGrid2_tail_valid_of_grh` (`j ∈ [237, 590]`, `354` bins, `u ≥ 118`);
   - General `primeBinValid_sharp_of_grh` (`19 ≤ binLo stepInv j`) constructor for `ceil_div`-clean
     pure-GRH prime grids across `[19, ∞)`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators
open BuchstabSwitchingK2.SmoothExplicitFormula
open BuchstabSwitchingK2.TailPureGRH

/-! ## Section 1: Elementary Taylor Enclosures (`exp`, `log(1 + t)`) & `M20` Constants -/

/-- Taylor lower bound `∑_{k=0}^{N-1} x^k / k! ≤ exp x` for `x ≥ 0`. -/
theorem sum_pow_div_fact_le_exp {x : ℝ} (hx : 0 ≤ x) :
    ∀ N : ℕ, ∑ k ∈ Finset.range N, x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x
  | 0 => by simp [(Real.exp_pos x).le]
  | N + 1 => by
    let F : ℝ → ℝ := fun t => Real.exp t - ∑ k ∈ Finset.range (N + 1), t ^ k / (Nat.factorial k : ℝ)
    have hderiv : ∀ t : ℝ, HasDerivAt F
        (Real.exp t - ∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ)) t := by
      intro t
      have hsum : HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range (N + 1), u ^ k / (Nat.factorial k : ℝ))
          (∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ)) t := by
        have h1 : HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range (N + 1), u ^ k / (Nat.factorial k : ℝ))
            (∑ k ∈ Finset.range (N + 1), ((k : ℝ) * t ^ (k - 1)) / (Nat.factorial k : ℝ)) t := by
          simpa using HasDerivAt.fun_sum (u := Finset.range (N + 1)) fun k _ =>
            (hasDerivAt_pow k t).div_const (Nat.factorial k : ℝ)
        refine h1.congr_deriv ?_
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        field_simp [hk1]
      exact (Real.hasDerivAt_exp t).sub hsum
    have hmono : MonotoneOn F (Set.Icc 0 x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).hasDerivWithinAt)
        (fun t ht => ?_)
      have ht0 : 0 ≤ t := (interior_subset ht).1
      linarith [sum_pow_div_fact_le_exp ht0 N]
    have h0 : F 0 ≤ F x := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    have hF0 : F 0 = 0 := by
      dsimp [F]
      rw [Real.exp_zero, Finset.sum_range_succ']
      simp
    dsimp [F] at h0 hF0
    linarith

/-- Taylor upper bound `exp x ≤ ∑_{k=0}^{N-1} x^k / k! + 3 * x^N / N!` for `0 ≤ x ≤ 1`. -/
theorem exp_le_sum_pow_div_fact_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ N : ℕ, Real.exp x ≤
      (∑ k ∈ Finset.range N, x ^ k / (Nat.factorial k : ℝ)) + 3 * x ^ N / (Nat.factorial N : ℝ)
  | 0 => by
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one]
    exact (Real.exp_le_exp.mpr hx1).trans (by linarith [Real.exp_one_lt_d9])
  | N + 1 => by
    let G : ℝ → ℝ := fun t =>
      (∑ k ∈ Finset.range (N + 1), t ^ k / (Nat.factorial k : ℝ)) +
        3 * t ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) - Real.exp t
    have hderiv : ∀ t : ℝ, HasDerivAt G
        ((∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ)) +
          3 * t ^ N / (Nat.factorial N : ℝ) - Real.exp t) t := by
      intro t
      have hsum : HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range (N + 1), u ^ k / (Nat.factorial k : ℝ))
          (∑ k ∈ Finset.range N, t ^ k / (Nat.factorial k : ℝ)) t := by
        have h1 : HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range (N + 1), u ^ k / (Nat.factorial k : ℝ))
            (∑ k ∈ Finset.range (N + 1), ((k : ℝ) * t ^ (k - 1)) / (Nat.factorial k : ℝ)) t := by
          simpa using HasDerivAt.fun_sum (u := Finset.range (N + 1)) fun k _ =>
            (hasDerivAt_pow k t).div_const (Nat.factorial k : ℝ)
        refine h1.congr_deriv ?_
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        field_simp [hk1]
      have hrem : HasDerivAt (fun u : ℝ => 3 * u ^ (N + 1) / (Nat.factorial (N + 1) : ℝ))
          (3 * t ^ N / (Nat.factorial N : ℝ)) t := by
        have h1 := ((hasDerivAt_pow (N + 1) t).const_mul (3 : ℝ)).div_const (Nat.factorial (N + 1) : ℝ)
        refine h1.congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
        field_simp [hN1]
      exact (hsum.add hrem).sub (Real.hasDerivAt_exp t)
    have hmono : MonotoneOn G (Set.Icc 0 x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).hasDerivWithinAt)
        (fun t ht => ?_)
      have ht' := interior_subset ht
      linarith [exp_le_sum_pow_div_fact_add ht'.1 (ht'.2.trans hx1) N]
    have h0 : G 0 ≤ G x := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    have hG0 : G 0 = 0 := by
      dsimp [G]
      rw [Real.exp_zero, Finset.sum_range_succ']
      simp
    dsimp [G] at h0 hG0
    linarith

/-- Degree-5 upper bound `log (1 + t) ≤ t - t^2/2 + t^3/3 - t^4/4 + t^5/5` for all `t ≥ 0`. -/
theorem log_one_add_le_deg5 {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5 := by
  let g : ℝ → ℝ := fun u => (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 + u ^ 5 / 5) - Real.log (1 + u)
  have hderiv : ∀ u ∈ Set.Icc 0 t, HasDerivAt g (u ^ 5 / (1 + u)) u := by
    intro u hu
    have hu1 : 0 < 1 + u := by linarith [hu.1]
    have hpoly : HasDerivAt (fun v : ℝ => v - v ^ 2 / 2 + v ^ 3 / 3 - v ^ 4 / 4 + v ^ 5 / 5)
        (1 - u + u ^ 2 - u ^ 3 + u ^ 4) u := by
      have d1 := hasDerivAt_id u
      have d2 := (hasDerivAt_pow 2 u).div_const (2 : ℝ)
      have d3 := (hasDerivAt_pow 3 u).div_const (3 : ℝ)
      have d4 := (hasDerivAt_pow 4 u).div_const (4 : ℝ)
      have d5 := (hasDerivAt_pow 5 u).div_const (5 : ℝ)
      refine ((((d1.sub d2).add d3).sub d4).add d5).congr_deriv ?_
      ring
    have hlog : HasDerivAt (fun v : ℝ => Real.log (1 + v)) (1 / (1 + u)) u := by
      have h1 := ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).log hu1.ne'
      refine h1.congr_deriv ?_
      simp [one_div]
    refine (hpoly.sub hlog).congr_deriv ?_
    field_simp [hu1.ne']
    ring
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu => ?_)
    have hu' := interior_subset hu
    exact div_nonneg (pow_nonneg hu'.1 5) (by linarith [hu'.1])
  have h0 : g 0 ≤ g t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hg0 : g 0 = 0 := by simp [g]
  dsimp [g] at h0 hg0
  linarith

-- `M20`, `E1_HI`, `E2_HI`, `ONE_M_EM1_HI`, `ONE_M_EM2_HI`, `EM4_1_HI`, `EM4_2_HI`
-- are imported from `BuchstabSwitchingK2.FiniteSlabs.PrimeGridTailCheck`.

private lemma exp_eighth_bounds :
    (113314845306682631680 : ℝ) / (M20 : ℝ) ≤ Real.exp (1 / 8 : ℝ) ∧
      Real.exp (1 / 8 : ℝ) ≤ (113314845306682631684 : ℝ) / (M20 : ℝ) := by
  have hlo := sum_pow_div_fact_le_exp (x := (1 / 8 : ℝ)) (by norm_num) 15
  have hhi := exp_le_sum_pow_div_fact_add (x := (1 / 8 : ℝ)) (by norm_num) (by norm_num) 15
  have hlo_num : (113314845306682631680 : ℝ) / (M20 : ℝ) ≤
      ∑ k ∈ Finset.range 15, (1 / 8 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    unfold M20; norm_num [Finset.sum_range_succ, Nat.factorial]
  have hhi_num : (∑ k ∈ Finset.range 15, (1 / 8 : ℝ) ^ k / (Nat.factorial k : ℝ)) +
      3 * (1 / 8 : ℝ) ^ 15 / (Nat.factorial 15 : ℝ) ≤
      (113314845306682631684 : ℝ) / (M20 : ℝ) := by
    unfold M20; norm_num [Finset.sum_range_succ, Nat.factorial]
  exact ⟨hlo_num.trans hlo, hhi.trans hhi_num⟩

private lemma exp_quarter_bounds :
    (128402541668774148400 : ℝ) / (M20 : ℝ) ≤ Real.exp (1 / 4 : ℝ) ∧
      Real.exp (1 / 4 : ℝ) ≤ (128402541668774148410 : ℝ) / (M20 : ℝ) := by
  rcases exp_eighth_bounds with ⟨hlo, hhi⟩
  have hsq : Real.exp (1 / 4 : ℝ) = Real.exp (1 / 8 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; norm_num
  rw [hsq]
  constructor
  · exact le_trans (by unfold M20; norm_num) (pow_le_pow_left₀ (by unfold M20; positivity) hlo 2)
  · exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le hhi 2) (by unfold M20; norm_num)

private lemma exp_half_bounds :
    (164872127070012814666 : ℝ) / (M20 : ℝ) ≤ Real.exp (1 / 2 : ℝ) ∧
      Real.exp (1 / 2 : ℝ) ≤ (E2_HI : ℝ) / (M20 : ℝ) := by
  rcases exp_quarter_bounds with ⟨hlo, hhi⟩
  have hsq : Real.exp (1 / 2 : ℝ) = Real.exp (1 / 4 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; norm_num
  rw [hsq]
  constructor
  · exact le_trans (by unfold M20; norm_num) (pow_le_pow_left₀ (by unfold M20; positivity) hlo 2)
  · exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le hhi 2) (by unfold E2_HI M20; norm_num)

private lemma exp_one_bounds :
    (271828182845904523473 : ℝ) / (M20 : ℝ) ≤ Real.exp 1 ∧
      Real.exp 1 ≤ (E1_HI : ℝ) / (M20 : ℝ) := by
  rcases exp_half_bounds with ⟨hlo, hhi⟩
  have hsq : Real.exp (1 : ℝ) = Real.exp (1 / 2 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; norm_num
  rw [hsq]
  constructor
  · exact le_trans (by unfold M20; norm_num) (pow_le_pow_left₀ (by unfold M20; positivity) hlo 2)
  · exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le hhi 2) (by unfold E1_HI E2_HI M20; norm_num)

theorem exp_one_le_E1_HI : Real.exp (1 : ℝ) ≤ (E1_HI : ℝ) / (M20 : ℝ) := exp_one_bounds.2
theorem exp_half_le_E2_HI : Real.exp (1 / 2 : ℝ) ≤ (E2_HI : ℝ) / (M20 : ℝ) := exp_half_bounds.2

theorem one_sub_exp_neg_one_le :
    1 - Real.exp (-1 : ℝ) ≤ (ONE_M_EM1_HI : ℝ) / (M20 : ℝ) := by
  have hhi := exp_one_bounds.2
  rw [Real.exp_neg]
  have hinv : ((E1_HI : ℝ) / (M20 : ℝ))⁻¹ ≤ (Real.exp 1)⁻¹ :=
    inv_anti₀ (Real.exp_pos 1) hhi
  have hnum : 1 - ((E1_HI : ℝ) / (M20 : ℝ))⁻¹ ≤ (ONE_M_EM1_HI : ℝ) / (M20 : ℝ) := by
    unfold E1_HI ONE_M_EM1_HI M20; norm_num
  linarith

theorem one_sub_exp_neg_half_le :
    1 - Real.exp (-(1 / 2 : ℝ)) ≤ (ONE_M_EM2_HI : ℝ) / (M20 : ℝ) := by
  have hhi := exp_half_bounds.2
  rw [Real.exp_neg]
  have hinv : ((E2_HI : ℝ) / (M20 : ℝ))⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ :=
    inv_anti₀ (Real.exp_pos _) hhi
  have hnum : 1 - ((E2_HI : ℝ) / (M20 : ℝ))⁻¹ ≤ (ONE_M_EM2_HI : ℝ) / (M20 : ℝ) := by
    unfold E2_HI ONE_M_EM2_HI M20; norm_num
  linarith

theorem exp_neg_quarter_le :
    Real.exp (-(1 / 4 : ℝ)) ≤ (EM4_1_HI : ℝ) / (M20 : ℝ) := by
  have hlo := exp_quarter_bounds.1
  rw [Real.exp_neg]
  have hinv : (Real.exp (1 / 4 : ℝ))⁻¹ ≤ ((128402541668774148400 : ℝ) / (M20 : ℝ))⁻¹ :=
    inv_anti₀ (by unfold M20; positivity) hlo
  exact hinv.trans (by unfold EM4_1_HI M20; norm_num)

theorem exp_neg_eighth_le :
    Real.exp (-(1 / 8 : ℝ)) ≤ (EM4_2_HI : ℝ) / (M20 : ℝ) := by
  have hlo := exp_eighth_bounds.1
  rw [Real.exp_neg]
  have hinv : (Real.exp (1 / 8 : ℝ))⁻¹ ≤ ((113314845306682631680 : ℝ) / (M20 : ℝ))⁻¹ :=
    inv_anti₀ (by unfold M20; positivity) hlo
  exact hinv.trans (by unfold EM4_2_HI M20; norm_num)

/-! ## Section 2: Sharp Pure-GRH Chebyshev `ψ(x)` & `ϑ(x)` Bounds (`x ≥ e^{19}`) -/

private lemma rpow_le_of_pow_le_sh {a b : ℝ} {n : ℕ} (hb : 0 ≤ b) (hn : n ≠ 0)
    (hpow : a ^ n ≤ b ^ n) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge hpow (pow_lt_pow_left₀ hlt hb hn)

theorem exp_19_gt_178482300 : (178482300 : ℝ) < Real.exp (19 : ℝ) := by
  have he1 : (271828182845 / 100000000000 : ℝ) ≤ Real.exp 1 :=
    le_trans (by unfold M20; norm_num) exp_one_bounds.1
  have he2 : (738905609888 / 100000000000 : ℝ) ≤ Real.exp 2 := by
    have h : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he1 2)
  have he4 : (5459815003239 / 100000000000 : ℝ) ≤ Real.exp 4 := by
    have h : Real.exp 4 = Real.exp 2 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he2 2)
  have he8 : (29809579869593 / 10000000000 : ℝ) ≤ Real.exp 8 := by
    have h : Real.exp 8 = Real.exp 4 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he4 2)
  have he16 : (88861105200 / 10000 : ℝ) ≤ Real.exp 16 := by
    have h : Real.exp 16 = Real.exp 8 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he8 2)
  have he18 : (65659969 : ℝ) ≤ Real.exp 18 := by
    have h : Real.exp 18 = Real.exp 16 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [h]; exact le_trans (by norm_num) (mul_le_mul he16 he2 (by norm_num) (Real.exp_pos _).le)
  have he19 : Real.exp 19 = Real.exp 18 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [he19]
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul he18 he1 (by norm_num) (Real.exp_pos _).le)

private lemma exp_11_le_60000 : Real.exp 11 ≤ (60000 : ℝ) := by
  have he1 : Real.exp 1 ≤ 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have he2 : Real.exp 2 ≤ 739 / 100 := by
    have h : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h]; exact (pow_le_pow_left₀ (Real.exp_pos _).le he1 2).trans (by norm_num)
  have he4 : Real.exp 4 ≤ 5462 / 100 := by
    have h : Real.exp 4 = Real.exp 2 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h]; exact (pow_le_pow_left₀ (Real.exp_pos _).le he2 2).trans (by norm_num)
  have he8 : Real.exp 8 ≤ 2984 := by
    have h : Real.exp 8 = Real.exp 4 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h]; exact (pow_le_pow_left₀ (Real.exp_pos _).le he4 2).trans (by norm_num)
  have he10 : Real.exp 10 ≤ 22052 := by
    have h : Real.exp 10 = Real.exp 8 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [h]; exact (mul_le_mul he8 he2 (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have h11 : Real.exp 11 = Real.exp 10 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h11]
  exact (mul_le_mul he10 he1 (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

private lemma exp_18_le_178000000 : Real.exp 18 ≤ (178000000 : ℝ) := by
  have he1 : Real.exp 1 ≤ 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have he2 : Real.exp 2 ≤ 739 / 100 := by
    have h : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h]; exact (pow_le_pow_left₀ (Real.exp_pos _).le he1 2).trans (by norm_num)
  have he4 : Real.exp 4 ≤ 5462 / 100 := by
    have h : Real.exp 4 = Real.exp 2 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h]; exact (pow_le_pow_left₀ (Real.exp_pos _).le he2 2).trans (by norm_num)
  have he8 : Real.exp 8 ≤ 2984 := by
    have h : Real.exp 8 = Real.exp 4 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h]; exact (pow_le_pow_left₀ (Real.exp_pos _).le he4 2).trans (by norm_num)
  have he16 : Real.exp 16 ≤ 8905000 := by
    have h : Real.exp 16 = Real.exp 8 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h]; exact (pow_le_pow_left₀ (Real.exp_pos _).le he8 2).trans (by norm_num)
  have h18 : Real.exp 18 = Real.exp 16 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
  rw [h18]
  exact (mul_le_mul he16 he2 (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

/-- Sharp pure-GRH Cesàro bound for `x ≥ 1.7 × 10^8` (`< 0.96 * e^{19}`):
    `|cesaroPsi1 x - (1 / 2) * x^2| ≤ (302 / 1000) * x ^ (3 / 2 : ℝ)`. -/
theorem abs_cesaroPsi1_sub_half_sq_sharp_17e7
    (hGRH : CitedPremises.UpstreamGRHPremise) {x : ℝ} (hx : (170000000 : ℝ) ≤ x) :
    |cesaroPsi1 x - (1 / 2) * x ^ 2| ≤ (302 / 1000 : ℝ) * x ^ (3 / 2 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hbase := abs_cesaroPsi1_sub_half_sq_sharp_of_grh hGRH hx_pos
  have hsqrt_ge : (13000 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx_pos.le]; norm_num; linarith
  have hx32 : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx_pos.le (by norm_num)]; norm_num
  rw [hx32] at hbase ⊢
  have h1 : 25 * x ≤ (193 / 100000 : ℝ) * (x * Real.sqrt x) := by nlinarith
  have h2 : 24 * Real.sqrt x ≤ (7 / 100000 : ℝ) * (x * Real.sqrt x) := by
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    nlinarith
  linarith

/-- **Sharp Pure-GRH Chebyshev `ψ(x)` Bound (`x ≥ Real.exp 19`)**:
    `|Chebyshev.psi x - x| ≤ (112 / 100) * x ^ (3 / 4 : ℝ)`. -/
theorem abs_chebyshev_psi_sub_le_sharp_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) {x : ℝ} (hx : Real.exp (19 : ℝ) ≤ x) :
    |Chebyshev.psi x - x| ≤ (112 / 100 : ℝ) * x ^ (3 / 4 : ℝ) := by
  have hx178 : (178482300 : ℝ) ≤ x := le_trans exp_19_gt_178482300.le hx
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx178
  set r : ℝ := x ^ (3 / 4 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hx_pos _
  set h : ℝ := (11 / 10 : ℝ) * r
  have hh_pos : 0 < h := by positivity
  have hr_le : r ≤ (1 / 115 : ℝ) * x := by
    refine rpow_le_of_pow_le_sh (n := 4) (by positivity) (by norm_num) ?_
    have hl : r ^ (4 : ℕ) = x ^ (3 : ℕ) := by
      dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hr4 : ((1 / 115 : ℝ) * x) ^ (4 : ℕ) = (1 / 115 : ℝ) ^ (4 : ℕ) * x ^ (4 : ℕ) := by ring
    rw [hl, hr4]
    have h1 : (1 : ℝ) ≤ (1 / 115 : ℝ) ^ (4 : ℕ) * x := by nlinarith
    have hx3 : 0 ≤ x ^ (3 : ℕ) := pow_nonneg hx_pos.le 3
    calc x ^ (3 : ℕ) = 1 * x ^ (3 : ℕ) := (one_mul _).symm
      _ ≤ ((1 / 115 : ℝ) ^ (4 : ℕ) * x) * x ^ (3 : ℕ) := mul_le_mul_of_nonneg_right h1 hx3
      _ = (1 / 115 : ℝ) ^ (4 : ℕ) * x ^ (4 : ℕ) := by ring
  have hh_le : h ≤ (1 / 100 : ℝ) * x := by dsimp [h]; linarith
  have hhx : h ≤ x := by linarith
  have hxm_ge : (170000000 : ℝ) ≤ x - h := by linarith
  have hxp_ge : (170000000 : ℝ) ≤ x + h := by linarith
  have hx_ge : (170000000 : ℝ) ≤ x := by linarith
  rcases cesaroPsi1_diff_bounds hh_pos.le hhx with ⟨hd_lo, hd_hi⟩
  have hb_x := abs_le.mp (abs_cesaroPsi1_sub_half_sq_sharp_17e7 hGRH hx_ge)
  have hb_xm := abs_le.mp (abs_cesaroPsi1_sub_half_sq_sharp_17e7 hGRH hxm_ge)
  have hb_xp := abs_le.mp (abs_cesaroPsi1_sub_half_sq_sharp_17e7 hGRH hxp_ge)
  have hr_sq : r * r = x ^ (3 / 2 : ℝ) := by
    dsimp [r]; rw [← Real.rpow_add hx_pos]; congr 1; norm_num
  have hxm_32 : (x - h) ^ (3 / 2 : ℝ) ≤ x ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have hxp_32 : (x + h) ^ (3 / 2 : ℝ) ≤ (1016 / 1000 : ℝ) * x ^ (3 / 2 : ℝ) := by
    have hc : (101 / 100 : ℝ) ^ (3 / 2 : ℝ) ≤ 1016 / 1000 := by
      refine rpow_le_of_pow_le_sh (n := 2) (by norm_num) (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (x + h) ^ (3 / 2 : ℝ)
        ≤ ((101 / 100 : ℝ) * x) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (101 / 100 : ℝ) ^ (3 / 2 : ℝ) * x ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) hx_pos.le
      _ ≤ (1016 / 1000 : ℝ) * x ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx_pos.le _)
  have hub_mul : h * (Chebyshev.psi x - x) ≤ h * ((112 / 100 : ℝ) * r) := by
    have h1 : h * Chebyshev.psi x ≤
        ((1 / 2) * (x + h) ^ 2 + (302 / 1000 : ℝ) * (x + h) ^ (3 / 2 : ℝ)) -
          ((1 / 2) * x ^ 2 - (302 / 1000 : ℝ) * x ^ (3 / 2 : ℝ)) := by linarith [hb_xp.2, hb_x.1]
    have h2 : ((1 / 2) * (x + h) ^ 2 + (302 / 1000 : ℝ) * (x + h) ^ (3 / 2 : ℝ)) -
        ((1 / 2) * x ^ 2 - (302 / 1000 : ℝ) * x ^ (3 / 2 : ℝ)) ≤
        h * x + (1 / 2) * h ^ 2 + (302 / 1000 : ℝ) * ((2016 / 1000 : ℝ) * (r * r)) := by
      rw [← hr_sq] at hxp_32 ⊢; linarith
    dsimp [h] at h1 h2 ⊢; nlinarith
  have hlb_mul : h * (-(112 / 100 : ℝ) * r) ≤ h * (Chebyshev.psi x - x) := by
    have h1 : ((1 / 2) * x ^ 2 - (302 / 1000 : ℝ) * x ^ (3 / 2 : ℝ)) -
        ((1 / 2) * (x - h) ^ 2 + (302 / 1000 : ℝ) * (x - h) ^ (3 / 2 : ℝ)) ≤
        h * Chebyshev.psi x := by linarith [hb_x.1, hb_xm.2]
    have h2 : h * x - (1 / 2) * h ^ 2 - (604 / 1000 : ℝ) * (r * r) ≤
        ((1 / 2) * x ^ 2 - (302 / 1000 : ℝ) * x ^ (3 / 2 : ℝ)) -
          ((1 / 2) * (x - h) ^ 2 + (302 / 1000 : ℝ) * (x - h) ^ (3 / 2 : ℝ)) := by
      rw [← hr_sq] at hxm_32 ⊢; linarith
    dsimp [h] at h1 h2 ⊢; nlinarith
  rw [abs_le]
  exact ⟨by simpa [neg_mul] using le_of_mul_le_mul_left hlb_mul hh_pos,
    le_of_mul_le_mul_left hub_mul hh_pos⟩

private lemma abs_theta_sub_psi_le_18_sqrt (x : ℝ) :
    |Chebyshev.theta x - Chebyshev.psi x| ≤ 18 * Real.sqrt x := by
  have htheta_eq : CitedPremises.smoothedThetaAll (fun _ => (1 : ℝ)) x = Chebyshev.theta x := by
    unfold CitedPremises.smoothedThetaAll Chebyshev.theta
    have hfilt : (Finset.range (Nat.floor x + 1)).filter Nat.Prime =
        (Finset.Ioc 0 (Nat.floor x)).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      exact ⟨fun ⟨hlt, hpr⟩ => ⟨⟨hpr.pos, Nat.lt_succ_iff.mp hlt⟩, hpr⟩,
        fun ⟨⟨_, hle⟩, hpr⟩ => ⟨Nat.lt_succ_iff.mpr hle, hpr⟩⟩
    rw [hfilt]; exact Finset.sum_congr rfl fun _ _ => mul_one _
  have hpsi_eq : smoothedPsiAll (fun _ => (1 : ℝ)) x = Chebyshev.psi x := by
    unfold smoothedPsiAll Chebyshev.psi
    refine Finset.sum_congr ?_ fun _ _ => mul_one _
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; lia
  have hdiff := abs_smoothedThetaAll_sub_psi_le (Φ := fun _ => (1 : ℝ)) (Φ_max := 1)
    (fun _ => zero_le_one) (fun _ => le_rfl) zero_le_one x
  simpa [htheta_eq, hpsi_eq, mul_one] using hdiff

/-- **Sharp Pure-GRH Chebyshev `ϑ(x)` Bound (`x ≥ Real.exp 19`)**:
    `|Chebyshev.theta x - x| ≤ (32 / 25) * x ^ (3 / 4 : ℝ)` (`1.28 * x^(3/4)`). -/
theorem abs_chebyshev_theta_sub_le_sharp_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) {x : ℝ} (hx : Real.exp (19 : ℝ) ≤ x) :
    |Chebyshev.theta x - x| ≤ (32 / 25 : ℝ) * x ^ (3 / 4 : ℝ) := by
  have hx178 : (178482300 : ℝ) ≤ x := le_trans exp_19_gt_178482300.le hx
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx178
  have hsqrt_le : Real.sqrt x ≤ (1 / 115 : ℝ) * x ^ (3 / 4 : ℝ) := by
    refine rpow_le_of_pow_le_sh (n := 4) (by positivity) (by norm_num) ?_
    have hl : (Real.sqrt x) ^ (4 : ℕ) = x ^ (2 : ℕ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hr : ((1 / 115 : ℝ) * x ^ (3 / 4 : ℝ)) ^ (4 : ℕ) =
        (1 / 115 : ℝ) ^ (4 : ℕ) * x ^ (3 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le]; norm_num
    rw [hl, hr]
    have h1 : (1 : ℝ) ≤ (1 / 115 : ℝ) ^ (4 : ℕ) * x := by nlinarith
    have hx2 : 0 ≤ x ^ (2 : ℕ) := sq_nonneg x
    calc x ^ (2 : ℕ) = 1 * x ^ (2 : ℕ) := (one_mul _).symm
      _ ≤ ((1 / 115 : ℝ) ^ (4 : ℕ) * x) * x ^ (2 : ℕ) := mul_le_mul_of_nonneg_right h1 hx2
      _ = (1 / 115 : ℝ) ^ (4 : ℕ) * x ^ (3 : ℕ) := by ring
  have hpsi := abs_chebyshev_psi_sub_le_sharp_of_grh hGRH hx
  have hdiff := abs_theta_sub_psi_le_18_sqrt x
  have htri : |Chebyshev.theta x - x| ≤
      |Chebyshev.theta x - Chebyshev.psi x| + |Chebyshev.psi x - x| := abs_sub_le _ _ _
  linarith [Real.rpow_nonneg hx_pos.le (3 / 4 : ℝ)]

/-- **Sharp Pure-GRH Chebyshev `ϑ(x)` Bound (`x ≥ Real.exp 110`)**:
    `|Chebyshev.theta x - x| ≤ (6 / 5) * x ^ (3 / 4 : ℝ)` (`1.20 * x^(3/4)`). -/
theorem abs_chebyshev_theta_sub_le_sharp_110_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) {x : ℝ} (hx : Real.exp (110 : ℝ) ≤ x) :
    |Chebyshev.theta x - x| ≤ (6 / 5 : ℝ) * x ^ (3 / 4 : ℝ) := by
  have hx19 : Real.exp (19 : ℝ) ≤ x := (Real.exp_le_exp.mpr (by norm_num)).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 110) hx
  have h1000 : (1000 : ℝ) ^ (4 : ℕ) ≤ x := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (1000 : ℝ) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (110 : ℕ) := by norm_num
    have he110 : (Real.exp 1) ^ (110 : ℕ) = Real.exp (110 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
    exact hpow.trans (((pow_le_pow_left₀ (by norm_num) he 110).trans_eq he110).trans hx)
  have hsqrt_le : Real.sqrt x ≤ (1 / 1000 : ℝ) * x ^ (3 / 4 : ℝ) := by
    refine rpow_le_of_pow_le_sh (n := 4) (by positivity) (by norm_num) ?_
    have hl : (Real.sqrt x) ^ (4 : ℕ) = x ^ (2 : ℕ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hr : ((1 / 1000 : ℝ) * x ^ (3 / 4 : ℝ)) ^ (4 : ℕ) =
        (1 / 1000 : ℝ) ^ (4 : ℕ) * x ^ (3 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le]; norm_num
    rw [hl, hr]
    have h1 : (1 : ℝ) ≤ (1 / 1000 : ℝ) ^ (4 : ℕ) * x := by nlinarith
    have hx2 : 0 ≤ x ^ (2 : ℕ) := sq_nonneg x
    calc x ^ (2 : ℕ) = 1 * x ^ (2 : ℕ) := (one_mul _).symm
      _ ≤ ((1 / 1000 : ℝ) ^ (4 : ℕ) * x) * x ^ (2 : ℕ) := mul_le_mul_of_nonneg_right h1 hx2
      _ = (1 / 1000 : ℝ) ^ (4 : ℕ) * x ^ (3 : ℕ) := by ring
  have hpsi := abs_chebyshev_psi_sub_le_sharp_of_grh hGRH hx19
  have hdiff := abs_theta_sub_psi_le_18_sqrt x
  have htri : |Chebyshev.theta x - x| ≤
      |Chebyshev.theta x - Chebyshev.psi x| + |Chebyshev.psi x - x| := abs_sub_le _ _ _
  linarith [Real.rpow_nonneg hx_pos.le (3 / 4 : ℝ)]

/-- **Sharp Pure-GRH Prime-Bin Count Enclosure (`19 ≤ lo ≤ hi`)** with constant `32 / 25`. -/
theorem oddPrimeBinCount_bounds_sharp_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) {lo hi : ℝ}
    (hlo : 19 ≤ lo) (hle : lo ≤ hi) :
    (Real.exp hi - Real.exp lo - (32 / 25 : ℝ) * Real.exp ((3 / 4 : ℝ) * hi) -
        (32 / 25 : ℝ) * Real.exp ((3 / 4 : ℝ) * lo)) / hi ≤ (oddPrimeBinCount lo hi : ℝ) ∧
      (oddPrimeBinCount lo hi : ℝ) ≤
        (Real.exp hi - Real.exp lo + (32 / 25 : ℝ) * Real.exp ((3 / 4 : ℝ) * hi) +
          (32 / 25 : ℝ) * Real.exp ((3 / 4 : ℝ) * lo)) / lo := by
  have hb_lo := abs_chebyshev_theta_sub_le_sharp_of_grh hGRH (Real.exp_le_exp.mpr hlo)
  have hb_hi := abs_chebyshev_theta_sub_le_sharp_of_grh hGRH (Real.exp_le_exp.mpr (hlo.trans hle))
  rw [← Real.exp_mul, mul_comm lo] at hb_lo
  rw [← Real.exp_mul, mul_comm hi] at hb_hi
  exact oddPrimeBinCount_bounds_of_theta (by linarith) hle hb_lo hb_hi

/-- **Sharp Pure-GRH Prime-Bin Count Upper Bound (`110 ≤ lo ≤ hi`)** with constant `6 / 5`. -/
theorem oddPrimeBinCount_le_sharp_110_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) {lo hi : ℝ}
    (hlo : 110 ≤ lo) (hle : lo ≤ hi) :
    (oddPrimeBinCount lo hi : ℝ) ≤
      (Real.exp hi - Real.exp lo + (6 / 5 : ℝ) * Real.exp ((3 / 4 : ℝ) * hi) +
        (6 / 5 : ℝ) * Real.exp ((3 / 4 : ℝ) * lo)) / lo := by
  have hb_lo := abs_chebyshev_theta_sub_le_sharp_110_of_grh hGRH (Real.exp_le_exp.mpr hlo)
  have hb_hi := abs_chebyshev_theta_sub_le_sharp_110_of_grh hGRH (Real.exp_le_exp.mpr (hlo.trans hle))
  rw [← Real.exp_mul, mul_comm lo] at hb_lo
  rw [← Real.exp_mul, mul_comm hi] at hb_hi
  exact (oddPrimeBinCount_bounds_of_theta (by linarith) hle hb_lo hb_hi).2

/-! ## Section 3: Pure-GRH Double-IBP Trapezoidal-Ramp & Sharp-Bin Reciprocal Bounds (`19 ≤ u ≤ v`) -/

private noncomputable def R_psi1_sh (m : ℕ) : ℝ :=
  cesaroPsi1 (m : ℝ) - (1 / 2 : ℝ) * (m : ℝ) ^ 2

private lemma cesaroPsi1_nat_succ_sub_sh (k : ℕ) :
    cesaroPsi1 ((k + 1 : ℕ) : ℝ) - cesaroPsi1 (k : ℝ) =
      ∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n := by
  unfold cesaroPsi1
  rw [Nat.floor_natCast, Nat.floor_natCast, Finset.sum_Icc_succ_top (by lia : 1 ≤ k + 1)]
  have htop : ArithmeticFunction.vonMangoldt (k + 1) * (((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) = 0 := by ring
  rw [htop, add_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  push_cast; ring

private lemma R_psi1_sh_second_diff {m : ℕ} (hm : 1 ≤ m) :
    R_psi1_sh (m + 1) - 2 * R_psi1_sh m + R_psi1_sh (m - 1) =
      ArithmeticFunction.vonMangoldt m - 1 := by
  have hd1 := cesaroPsi1_nat_succ_sub_sh m
  have hd2 := cesaroPsi1_nat_succ_sub_sh (m - 1)
  rw [show m - 1 + 1 = m by lia] at hd2
  have hpsi : cesaroPsi1 ((m + 1 : ℕ) : ℝ) - 2 * cesaroPsi1 (m : ℝ) +
      cesaroPsi1 ((m - 1 : ℕ) : ℝ) = ArithmeticFunction.vonMangoldt m := by
    have hdiff : (∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n) -
        (∑ n ∈ Finset.Icc 1 (m - 1), ArithmeticFunction.vonMangoldt n) =
        ArithmeticFunction.vonMangoldt m := by
      have hm_eq : m = (m - 1) + 1 := by lia
      conv_lhs => arg 1; rw [hm_eq, Finset.sum_Icc_succ_top (by lia)]
      rw [← hm_eq, add_sub_cancel_left]
    linarith
  dsimp [R_psi1_sh]
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  have hquad : (1 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 - 2 * ((1 / 2 : ℝ) * (m : ℝ) ^ 2) +
      (1 / 2 : ℝ) * ((m - 1 : ℕ) : ℝ) ^ 2 = 1 := by rw [hcast]; push_cast; ring
  linarith

/-- **Reusable Discrete Wronskian (Double-IBP) Identity**:
    for any sequence `ϕ : ℕ → ℝ` vanishing at `A₀ - 1, A₀, B₁, B₁ + 1`,
    `∑_{m ∈ [A₀, B₁]} ϕ m * Λ m = ∑_{m ∈ [A₀, B₁]} ϕ m + ∑_{m ∈ [A₀, B₁]} R_psi1 m * Δ²ϕ m`. -/
theorem discrete_wronskian_sum_gen {A₀ B₁ : ℕ} (hA₀ : 1 ≤ A₀) (hAB : A₀ ≤ B₁)
    (ϕ : ℕ → ℝ) (h0_prev : ϕ (A₀ - 1) = 0) (h0_lo : ϕ A₀ = 0)
    (h0_hi : ϕ B₁ = 0) (h0_next : ϕ (B₁ + 1) = 0) :
    ∑ m ∈ Finset.Icc A₀ B₁, ϕ m * ArithmeticFunction.vonMangoldt m =
      ∑ m ∈ Finset.Icc A₀ B₁, ϕ m +
        ∑ m ∈ Finset.Icc A₀ B₁, R_psi1_sh m * (ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1)) := by
  let W : ℕ → ℝ := fun k => ϕ k * R_psi1_sh (k + 1) - ϕ (k + 1) * R_psi1_sh k
  have hstep : ∀ m ∈ Finset.Icc A₀ B₁,
      W m - W (m - 1) =
        ϕ m * (R_psi1_sh (m + 1) - 2 * R_psi1_sh m + R_psi1_sh (m - 1)) -
          R_psi1_sh m * (ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1)) := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans hA₀ (Finset.mem_Icc.mp hm).1
    dsimp [W]; rw [show m - 1 + 1 = m by lia]; ring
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
      (ϕ m * (ArithmeticFunction.vonMangoldt m - 1) -
        R_psi1_sh m * (ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1))) = 0 := by
    calc ∑ m ∈ Finset.Icc A₀ B₁,
          (ϕ m * (ArithmeticFunction.vonMangoldt m - 1) -
            R_psi1_sh m * (ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1)))
        = ∑ m ∈ Finset.Icc A₀ B₁, (W m - W (m - 1)) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [hstep m hm, R_psi1_sh_second_diff (le_trans hA₀ (Finset.mem_Icc.mp hm).1)]
      _ = 0 := by rw [htel, hWB, hWA, sub_zero]
  rw [Finset.sum_sub_distrib] at hzero
  have hsub : ∑ m ∈ Finset.Icc A₀ B₁, ϕ m * (ArithmeticFunction.vonMangoldt m - 1) =
      (∑ m ∈ Finset.Icc A₀ B₁, ϕ m * ArithmeticFunction.vonMangoldt m) -
        ∑ m ∈ Finset.Icc A₀ B₁, ϕ m := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

/-- Piecewise-linear trapezoidal ramp `τ` rising linearly on `[A₀, A]`, equal to `1` on `[A, B]`,
    and falling linearly on `[B, B₁]`. -/
noncomputable def trapezoidWeight (A₀ A B B₁ : ℕ) (m : ℕ) : ℝ :=
  if m ≤ A₀ then 0
  else if m < A then ((m - A₀ : ℕ) : ℝ) / ((A - A₀ : ℕ) : ℝ)
  else if m ≤ B then 1
  else if m < B₁ then ((B₁ - m : ℕ) : ℝ) / ((B₁ - B : ℕ) : ℝ)
  else 0

private lemma trapezoidWeight_bounds {A₀ A B B₁ : ℕ} (h1 : A₀ < A) (_h2 : A ≤ B) (h3 : B < B₁)
    (m : ℕ) : 0 ≤ trapezoidWeight A₀ A B B₁ m ∧ trapezoidWeight A₀ A B B₁ m ≤ 1 := by
  unfold trapezoidWeight
  split_ifs with c1 c2 c3 c4
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨by positivity, (div_le_one (by exact_mod_cast (show 0 < A - A₀ by lia))).mpr ?_⟩
    exact_mod_cast (show m - A₀ ≤ A - A₀ by lia)
  · exact ⟨zero_le_one, le_rfl⟩
  · refine ⟨by positivity, (div_le_one (by exact_mod_cast (show 0 < B₁ - B by lia))).mpr ?_⟩
    exact_mod_cast (show B₁ - m ≤ B₁ - B by lia)
  · exact ⟨le_rfl, zero_le_one⟩

private lemma trapezoidWeight_eq_one {A₀ A B B₁ m : ℕ} (h1 : A₀ < A) (hmA : A ≤ m) (hmB : m ≤ B) :
    trapezoidWeight A₀ A B B₁ m = 1 := by
  unfold trapezoidWeight
  have c1 : ¬ m ≤ A₀ := by lia
  have c2 : ¬ m < A := by lia
  simp only [c1, c2, hmB, ↓reduceIte]

private lemma trapezoidWeight_zero_of_le {A₀ A B B₁ m : ℕ} (hm : m ≤ A₀) :
    trapezoidWeight A₀ A B B₁ m = 0 := by
  unfold trapezoidWeight; simp only [hm, ↓reduceIte]

private lemma trapezoidWeight_zero_of_ge {A₀ A B B₁ m : ℕ} (h1 : A₀ < A) (h2 : A ≤ B) (h3 : B < B₁)
    (hm : B₁ ≤ m) : trapezoidWeight A₀ A B B₁ m = 0 := by
  unfold trapezoidWeight
  have c1 : ¬ m ≤ A₀ := by lia
  have c2 : ¬ m < A := by lia
  have c3 : ¬ m ≤ B := by lia
  have c4 : ¬ m < B₁ := by lia
  simp only [c1, c2, c3, c4, ↓reduceIte]

private lemma trapezoidWeight_succ_sub {A₀ A B B₁ : ℕ} (h1 : A₀ < A) (h2 : A ≤ B) (h3 : B < B₁)
    (k : ℕ) :
    trapezoidWeight A₀ A B B₁ (k + 1) - trapezoidWeight A₀ A B B₁ k =
      (if A₀ ≤ k ∧ k < A then 1 / ((A - A₀ : ℕ) : ℝ) else 0) -
        (if B ≤ k ∧ k < B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0) := by
  have hH1 : ((A - A₀ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  have hH2 : ((B₁ - B : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  unfold trapezoidWeight
  by_cases cL : k < A₀
  · have h1' : k + 1 ≤ A₀ := by lia
    have h2' : k ≤ A₀ := by lia
    have h3' : ¬ (A₀ ≤ k ∧ k < A) := by lia
    have h4' : ¬ (B ≤ k ∧ k < B₁) := by lia
    simp only [h1', h2', h3', h4', ↓reduceIte, sub_self]
  · by_cases cR1 : k < A
    · have h1' : A₀ ≤ k ∧ k < A := ⟨by lia, cR1⟩
      have h2' : ¬ (B ≤ k ∧ k < B₁) := by lia
      have h3' : ¬ k + 1 ≤ A₀ := by lia
      simp only [h1', h2', h3', and_true, ↓reduceIte, sub_zero]
      by_cases cend : k + 1 = A
      · have h4' : ¬ k + 1 < A := by lia
        have h5' : k + 1 ≤ B := by lia
        simp only [h4', h5', ↓reduceIte]
        by_cases c0 : k = A₀
        · subst c0
          simp only [le_rfl, ↓reduceIte, sub_zero, show A - k = 1 by lia]; norm_num
        · have h6' : ¬ k ≤ A₀ := by lia
          simp only [h6', ↓reduceIte]
          have hnum : ((A - A₀ : ℕ) : ℝ) - ((k - A₀ : ℕ) : ℝ) = 1 := by
            have : (A - A₀ : ℕ) = (k - A₀) + 1 := by lia
            rw [this]; push_cast; ring
          rw [one_sub_div hH1, hnum]
      · have h4' : k + 1 < A := by lia
        simp only [h4', ↓reduceIte]
        by_cases c0 : k = A₀
        · subst c0
          simp only [le_rfl, ↓reduceIte, sub_zero, show k + 1 - k = 1 by lia]; norm_num
        · have h6' : ¬ k ≤ A₀ := by lia
          simp only [h6', ↓reduceIte]
          have hnum : ((k + 1 - A₀ : ℕ) : ℝ) - ((k - A₀ : ℕ) : ℝ) = 1 := by
            have : k + 1 - A₀ = (k - A₀) + 1 := by lia
            rw [this]; push_cast; ring
          rw [← sub_div, hnum]
    · by_cases cMid : k < B
      · have h1' : ¬ k + 1 ≤ A₀ := by lia
        have h2' : ¬ k + 1 < A := by lia
        have h3' : k + 1 ≤ B := by lia
        have h4' : ¬ k ≤ A₀ := by lia
        have h5' : k ≤ B := by lia
        have h7' : ¬ (B ≤ k ∧ k < B₁) := by lia
        simp only [h1', h2', h3', h4', cR1, h5', h7', and_false, ↓reduceIte, sub_self]
      · by_cases cR2 : k < B₁
        · have h2' : B ≤ k ∧ k < B₁ := ⟨by lia, cR2⟩
          have h3' : ¬ k + 1 ≤ A₀ := by lia
          have h4' : ¬ k + 1 < A := by lia
          have h5' : ¬ k + 1 ≤ B := by lia
          have h6' : ¬ k ≤ A₀ := by lia
          simp only [h2', h3', h4', h5', h6', cR1, and_true, and_false, ↓reduceIte, zero_sub]
          by_cases cend : k + 1 = B₁
          · have h7' : ¬ k + 1 < B₁ := by lia
            simp only [h7', ↓reduceIte]
            by_cases cb : k = B
            · subst cb
              simp only [le_rfl, ↓reduceIte, show B₁ - k = 1 by lia]; norm_num
            · have h8' : ¬ k ≤ B := by lia
              simp only [h8', ↓reduceIte, zero_sub]
              have hnum : ((B₁ - k : ℕ) : ℝ) = 1 := by
                have : B₁ - k = 1 := by lia
                rw [this]; simp
              rw [hnum]
          · have h7' : k + 1 < B₁ := by lia
            simp only [h7', ↓reduceIte]
            have hnum : ((B₁ - (k + 1) : ℕ) : ℝ) - ((B₁ - k : ℕ) : ℝ) = -1 := by
              have : B₁ - k = (B₁ - (k + 1)) + 1 := by lia
              rw [this]; push_cast; ring
            by_cases cb : k = B
            · subst cb
              simp only [le_rfl, ↓reduceIte]
              rw [div_sub_one hH2, hnum, neg_div]
            · have h8' : ¬ k ≤ B := by lia
              simp only [h8', ↓reduceIte]
              rw [← sub_div, hnum, neg_div]
        · have h1' : ¬ k + 1 ≤ A₀ := by lia
          have h2' : ¬ k + 1 < A := by lia
          have h3' : ¬ k + 1 ≤ B := by lia
          have h4' : ¬ k + 1 < B₁ := by lia
          have h5' : ¬ k ≤ A₀ := by lia
          have h6' : ¬ k ≤ B := by lia
          simp only [h1', h2', h3', h4', h5', cR1, h6', cR2, and_false, ↓reduceIte, sub_self]

private noncomputable def invNLogSh (t : ℝ) : ℝ := 1 / (t * Real.log t)

private lemma invNLogSh_antitoneOn : AntitoneOn invNLogSh (Set.Ioi 1) := by
  intro a ha b hb hab
  have ha0 : 0 < a := by linarith [Set.mem_Ioi.mp ha]
  have hlogA : 0 < Real.log a := Real.log_pos (Set.mem_Ioi.mp ha)
  have hmul : a * Real.log a ≤ b * Real.log b :=
    mul_le_mul hab (Real.log_le_log ha0 hab) hlogA.le (by linarith)
  exact one_div_le_one_div_of_le (mul_pos ha0 hlogA) hmul

private lemma invNLogSh_sub_le {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    invNLogSh a - invNLogSh b ≤ 2 * (b - a) / (a * b * Real.log a) := by
  have he1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hlogA_ge1 : 1 ≤ Real.log a := by simpa using Real.log_le_log (Real.exp_pos 1) ha
  have hlogB_ge1 : 1 ≤ Real.log b := hlogA_ge1.trans (Real.log_le_log ha0 hab)
  have hl_diff : Real.log b - Real.log a ≤ (b - a) / a := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [Real.log_div hb0.ne' ha0.ne'] at h1
    have h2 : b / a - 1 = (b - a) / a := by field_simp [ha0.ne']
    linarith
  unfold invNLogSh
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

private lemma invNLogSh_second_diff_le {m : ℕ} (hm : Real.exp 11 ≤ ((m - 1 : ℕ) : ℝ)) :
    |invNLogSh ((m + 1 : ℕ) : ℝ) - 2 * invNLogSh (m : ℝ) + invNLogSh ((m - 1 : ℕ) : ℝ)| ≤
      (5 / 2 : ℝ) / (((m - 1 : ℕ) : ℝ) ^ 3 * Real.log ((m - 1 : ℕ) : ℝ)) := by
  have he11 : (50000 : ℝ) < Real.exp 11 := by
    have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1 : (50000 : ℝ) < (2718 / 1000 : ℝ) ^ (11 : ℕ) := by norm_num
    have h2 : (Real.exp 1) ^ (11 : ℕ) = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
    exact lt_of_lt_of_le h1 ((pow_le_pow_left₀ (by norm_num) he 11).trans_eq h2)
  have hm1_ge : (50000 : ℝ) < ((m - 1 : ℕ) : ℝ) := lt_of_lt_of_le he11 hm
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have : ((m - 1 : ℕ) : ℝ) ≤ 0 := by exact_mod_cast (show m - 1 ≤ 0 by lia)
    linarith
  set x : ℝ := ((m - 1 : ℕ) : ℝ)
  have hx_pos : 0 < x := by linarith
  have hm_eq : (m : ℝ) = x + 1 := by dsimp [x]; rw [Nat.cast_sub (by lia)]; push_cast; ring
  have hm1_eq : ((m + 1 : ℕ) : ℝ) = x + 2 := by rw [Nat.cast_add, Nat.cast_one, hm_eq]; ring
  rw [hm_eq, hm1_eq]
  have hlogx_ge11 : 11 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 11) hm
  have hd : ∀ t : ℝ, x ≤ t →
      HasDerivAt invNLogSh (-(Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hlt : 0 < Real.log t := lt_of_lt_of_le (by norm_num) (hlogx_ge11.trans (Real.log_le_log hx_pos ht))
    have h1 : HasDerivAt (fun u : ℝ => u * Real.log u) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')
    refine ((h1.inv (mul_ne_zero ht0.ne' hlt.ne')).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => one_div _)).congr_deriv ?_
    field_simp [ht0.ne', hlt.ne']
  let g1 : ℝ → ℝ := fun t => -(Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)
  have hd2 : ∀ t : ℝ, x ≤ t →
      HasDerivAt g1 ((2 * (Real.log t) ^ 2 + 3 * Real.log t + 2) / (t ^ 3 * (Real.log t) ^ 3)) t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hlt : 0 < Real.log t := lt_of_lt_of_le (by norm_num) (hlogx_ge11.trans (Real.log_le_log hx_pos ht))
    have hn : HasDerivAt (fun u : ℝ => -(Real.log u + 1)) (-(t⁻¹)) t :=
      ((Real.hasDerivAt_log ht0.ne').add_const 1).neg
    have hd_den : HasDerivAt (fun u : ℝ => u ^ 2 * (Real.log u) ^ 2)
        (2 * t * (Real.log t) ^ 2 + t ^ 2 * (2 * Real.log t * t⁻¹)) t := by
      have ha : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hb : HasDerivAt (fun u : ℝ => (Real.log u) ^ 2) (2 * Real.log t * t⁻¹) t := by
        simpa [Function.comp_def] using (hasDerivAt_pow 2 (Real.log t)).comp t (Real.hasDerivAt_log ht0.ne')
      exact ha.mul hb
    refine (hn.div hd_den (mul_ne_zero (pow_ne_zero 2 ht0.ne') (pow_ne_zero 2 hlt.ne'))).congr_deriv ?_
    field_simp [ht0.ne', hlt.ne']; ring
  have hH_diff : ∀ t ∈ Set.Icc x (x + 1),
      HasDerivAt (fun u : ℝ => invNLogSh (u + 1) - invNLogSh u) (g1 (t + 1) - g1 t) t := by
    intro t ht
    have h1 : HasDerivAt (fun u : ℝ => invNLogSh (u + 1)) (g1 (t + 1)) t := by
      simpa [Function.comp_def, g1] using (hd (t + 1) (by linarith [ht.1])).comp t ((hasDerivAt_id t).add_const 1)
    have h2 : HasDerivAt invNLogSh (g1 t) t := hd t ht.1
    exact h1.sub h2
  obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => invNLogSh (u + 1) - invNLogSh u)
    (fun t => g1 (t + 1) - g1 t) (by linarith : x < x + 1)
    (fun t ht => (hH_diff t ht).continuousAt.continuousWithinAt)
    (fun t ht => hH_diff t (Set.Ioo_subset_Icc_self ht))
  have h2_eq : invNLogSh (x + 2) - 2 * invNLogSh (x + 1) + invNLogSh x = g1 (c + 1) - g1 c := by
    have h1 : (invNLogSh (x + 1 + 1) - invNLogSh (x + 1) - (invNLogSh (x + 1) - invNLogSh x)) /
        (x + 1 - x) = g1 (c + 1) - g1 c := hmc.symm
    have hden : x + 1 - x = 1 := by ring
    have hx2 : x + 1 + 1 = x + 2 := by ring
    rw [hden, div_one, hx2] at h1
    linarith
  obtain ⟨ξ, hξ, hmξ⟩ := exists_hasDerivAt_eq_slope g1
    (fun t => (2 * (Real.log t) ^ 2 + 3 * Real.log t + 2) / (t ^ 3 * (Real.log t) ^ 3))
    (by linarith : c < c + 1)
    (fun t ht => (hd2 t (by linarith [hc.1, ht.1])).continuousAt.continuousWithinAt)
    (fun t ht => hd2 t (by linarith [hc.1, ht.1]))
  have hξ_eq : g1 (c + 1) - g1 c =
      (2 * (Real.log ξ) ^ 2 + 3 * Real.log ξ + 2) / (ξ ^ 3 * (Real.log ξ) ^ 3) := by
    have hden : c + 1 - c = 1 := by ring
    rw [hden, div_one] at hmξ
    exact hmξ.symm
  rw [h2_eq, hξ_eq]
  have hξ_ge : x ≤ ξ := by linarith [hc.1, hξ.1]
  have hξ_pos : 0 < ξ := by linarith
  have hlogξ : 11 ≤ Real.log ξ := hlogx_ge11.trans (Real.log_le_log hx_pos hξ_ge)
  rw [abs_of_nonneg (by positivity)]
  have hnum : 2 * (Real.log ξ) ^ 2 + 3 * Real.log ξ + 2 ≤ (5 / 2 : ℝ) * (Real.log ξ) ^ 2 := by nlinarith
  calc (2 * (Real.log ξ) ^ 2 + 3 * Real.log ξ + 2) / (ξ ^ 3 * (Real.log ξ) ^ 3)
      ≤ ((5 / 2 : ℝ) * (Real.log ξ) ^ 2) / (ξ ^ 3 * (Real.log ξ) ^ 3) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (5 / 2 : ℝ) / (ξ ^ 3 * Real.log ξ) := by
        have hlt0 : Real.log ξ ≠ 0 := by linarith
        field_simp [hξ_pos.ne', hlt0]
    _ ≤ (5 / 2 : ℝ) / (x ^ 3 * Real.log x) := by
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        exact mul_le_mul (pow_le_pow_left₀ hx_pos.le hξ_ge 3)
          (Real.log_le_log hx_pos hξ_ge) (by linarith) (by positivity)

/-- **Pure-GRH Smooth `C¹` Trapezoidal-Ramp Double-IBP Theorem (ZERO `e^{-u/4}` term!)**:
    For any integer trapezoid `A₀ < A ≤ B < B₁` with `Real.exp 11 ≤ A₀ - 1`, letting
    `H₁ = A - A₀` and `H₂ = B₁ - B`, the von Mangoldt weighted trapezoidal sum matches the
    smooth main term `∑ τ(m) / (m log m)` with error **PURE `O(1 / (c₁ √A₀ log A₀) + 1 / (c₂ √B log B) + 1 / (√A₀ log A₀))`**
    (NO `e^{-u/4}` loss when `H₁ = c₁ A₀`, `H₂ = c₂ B`!). -/
private lemma abs_ind_step_le {a b m : ℕ} {c : ℝ} (hc : 0 ≤ c) (hab : a < b) (hm : 1 ≤ m) :
    |(if a ≤ m ∧ m < b then c else 0) - (if a ≤ m - 1 ∧ m - 1 < b then c else 0)| ≤
      (if m = a then c else 0) + (if m = b then c else 0) := by
  by_cases h1 : a ≤ m ∧ m < b <;> by_cases h2 : a ≤ m - 1 ∧ m - 1 < b
  · simp only [h1, h2, sub_self, abs_zero]
    exact add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)
  · have hma : m = a := by lia
    simp only [h1, h2, and_true, ↓reduceIte]
    rw [hma]
    simp only [hab.ne, ↓reduceIte, sub_zero, add_zero, abs_of_nonneg hc, le_refl]
  · have hmb : m = b := by lia
    simp only [h1, h2, and_true, ↓reduceIte]
    rw [hmb]
    simp only [hab.ne', ↓reduceIte, zero_sub, zero_add, abs_neg, abs_of_nonneg hc, le_refl]
  · simp only [h1, h2, ↓reduceIte, sub_self, abs_zero]
    exact add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)

private lemma trapezoid_cross_term_le
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {A₀ A B B₁ : ℕ} (h1 : A₀ < A) (h2 : A ≤ B) (h3 : B < B₁)
    (hA0_ge10 : 10 ≤ A₀) (hexp11 : Real.exp 11 ≤ ((A₀ - 1 : ℕ) : ℝ))
    (sh : ℕ) (hsh : sh ≤ 1) :
    let τ := trapezoidWeight A₀ A B B₁
    let Δτ : ℕ → ℝ := fun k => τ (k + 1) - τ k
    let Δg : ℕ → ℝ := fun k => invNLogSh ((k + 1 : ℕ) : ℝ) - invNLogSh (k : ℝ)
    let E₀ : ℝ := (3 / 10 : ℝ) / Real.sqrt (A₀ : ℝ) + 25 / (A₀ : ℝ) +
        24 / ((A₀ : ℝ) * Real.sqrt (A₀ : ℝ))
    let E_B : ℝ := (3 / 10 : ℝ) / Real.sqrt (B : ℝ) + 25 / (B : ℝ) +
        24 / ((B : ℝ) * Real.sqrt (B : ℝ))
    ∑ m ∈ Finset.Icc A₀ B₁, |R_psi1_sh m| * |Δτ (m - sh) * Δg (m - sh)| ≤
      (2 * ((A : ℝ) / (A₀ : ℝ)) * E₀) / Real.log ((A₀ - 1 : ℕ) : ℝ) +
        (2 * ((B₁ : ℝ) / (B : ℝ)) * E_B) / Real.log (B : ℝ) := by
  intro τ Δτ Δg E₀ E_B
  have hA0_pos : (0 : ℝ) < (A₀ : ℝ) := Nat.cast_pos.mpr (by lia)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by lia)
  have hH1_pos : (0 : ℝ) < ((A - A₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
  have hH2_pos : (0 : ℝ) < ((B₁ - B : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
  set L₀ : ℝ := Real.log ((A₀ - 1 : ℕ) : ℝ)
  have hL0_ge11 : 11 ≤ L₀ := by simpa [L₀] using Real.log_le_log (Real.exp_pos 11) hexp11
  have hL0_pos : 0 < L₀ := by linarith
  have hlogB_pos : 0 < Real.log (B : ℝ) :=
    lt_of_lt_of_le hL0_pos (Real.log_le_log (by exact_mod_cast (show 0 < A₀ - 1 by lia))
      (by exact_mod_cast (show A₀ - 1 ≤ B by lia)))
  have hR_bound : ∀ {c m : ℕ}, 1 ≤ c → c ≤ m →
      |R_psi1_sh m| ≤ ((3 / 10 : ℝ) / Real.sqrt (c : ℝ) + 25 / (c : ℝ) +
        24 / ((c : ℝ) * Real.sqrt (c : ℝ))) * (m : ℝ) ^ 2 := by
    intro c m hc hcm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by lia)
    have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
    have hcmR : (c : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcm
    have hsc : Real.sqrt (c : ℝ) ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hcmR
    have hsh' := abs_cesaroPsi1_sub_half_sq_sharp_of_grh hGRH hm_pos
    have hm32 : (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) * Real.sqrt (m : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hm_pos.le (by norm_num)]; norm_num
    have hsq_m : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    dsimp [R_psi1_sh]
    refine hsh'.trans ?_
    rw [hm32]
    have t1 : (3 / 10 : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) ≤
        ((3 / 10 : ℝ) / Real.sqrt (c : ℝ)) * (m : ℝ) ^ 2 := by
      have hr : ((3 / 10 : ℝ) / Real.sqrt (c : ℝ)) * (m : ℝ) ^ 2 =
          ((3 / 10 : ℝ) * (m : ℝ) ^ 2) / Real.sqrt (c : ℝ) := by ring
      rw [hr, le_div_iff₀ (Real.sqrt_pos.mpr hc_pos)]
      have hsc_m : (m : ℝ) * Real.sqrt (m : ℝ) * Real.sqrt (c : ℝ) ≤ (m : ℝ) ^ 2 := by
        calc (m : ℝ) * Real.sqrt (m : ℝ) * Real.sqrt (c : ℝ)
            ≤ (m : ℝ) * Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
              mul_le_mul_of_nonneg_left hsc (mul_nonneg hm_pos.le (Real.sqrt_nonneg _))
          _ = (m : ℝ) * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
          _ = (m : ℝ) ^ 2 := by rw [hsq_m, sq]
      linarith only [hsc_m]
    have t2 : 25 * (m : ℝ) ≤ (25 / (c : ℝ)) * (m : ℝ) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]; nlinarith
    have t3 : 24 * Real.sqrt (m : ℝ) ≤ (24 / ((c : ℝ) * Real.sqrt (c : ℝ))) * (m : ℝ) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc_pos (Real.sqrt_pos.mpr hc_pos))]
      have h1' : (c : ℝ) * Real.sqrt (c : ℝ) ≤ (m : ℝ) * Real.sqrt (m : ℝ) :=
        mul_le_mul hcmR hsc (Real.sqrt_nonneg _) hm_pos.le
      nlinarith [hsq_m, Real.sqrt_pos.mpr hm_pos]
    linarith
  have htel_sub : ∀ (L U : ℕ), A₀ ≤ L → L < U → U ≤ B₁ →
      ∑ m ∈ Finset.Icc A₀ B₁,
        (if L ≤ m - sh ∧ m - sh < U then
          invNLogSh ((m - sh : ℕ) : ℝ) - invNLogSh ((m - sh + 1 : ℕ) : ℝ) else 0) ≤
        invNLogSh (L : ℝ) - invNLogSh (U : ℝ) := by
    intro L U hL hLU hU
    rw [← Finset.sum_filter]
    have hbij : ∑ m ∈ (Finset.Icc A₀ B₁).filter (fun m => L ≤ m - sh ∧ m - sh < U),
          (invNLogSh ((m - sh : ℕ) : ℝ) - invNLogSh ((m - sh + 1 : ℕ) : ℝ)) ≤
        ∑ k ∈ Finset.Ico L U, (invNLogSh (k : ℝ) - invNLogSh ((k + 1 : ℕ) : ℝ)) := by
      have hsub : ((Finset.Icc A₀ B₁).filter (fun m => L ≤ m - sh ∧ m - sh < U)).image (fun m => m - sh) ⊆
          Finset.Ico L U := by
        intro k hk; rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
        exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hm).2
      have hinj : Set.InjOn (fun m : ℕ => m - sh)
          ((Finset.Icc A₀ B₁).filter (fun m => L ≤ m - sh ∧ m - sh < U)) := by
        intro m₁ hm₁ m₂ hm₂ heq
        have h1m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1).1
        have h2m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂).1).1
        lia
      rw [← Finset.sum_image (f := fun k : ℕ => invNLogSh (k : ℝ) - invNLogSh ((k + 1 : ℕ) : ℝ)) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => ?_
      have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by have := (Finset.mem_Ico.mp hk).1; lia)
      exact sub_nonneg.mpr (invNLogSh_antitoneOn (Set.mem_Ioi.mpr hk1)
        (Set.mem_Ioi.mpr (lt_trans hk1 (by exact_mod_cast Nat.lt_succ_self k)))
        (by exact_mod_cast Nat.le_succ k))
    refine hbij.trans_eq ?_
    rw [Finset.sum_Ico_eq_sum_range]
    have htele := Finset.sum_range_sub' (fun j : ℕ => invNLogSh ((L + j : ℕ) : ℝ)) (U - L)
    simp only [Nat.add_zero, Nat.add_sub_cancel' hLU.le, Nat.add_assoc] at htele ⊢
    exact htele
  have hhe1 : Real.exp 1 ≤ (A₀ : ℝ) := by
    have h1' : Real.exp 1 ≤ Real.exp 11 := Real.exp_le_exp.mpr (by norm_num)
    have h2' : ((A₀ - 1 : ℕ) : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast Nat.sub_le A₀ 1
    linarith
  have hd_L : invNLogSh (A₀ : ℝ) - invNLogSh (A : ℝ) ≤
      2 * ((A - A₀ : ℕ) : ℝ) / ((A₀ : ℝ) * (A : ℝ) * L₀) := by
    have h1' := invNLogSh_sub_le (b := (A : ℝ)) hhe1 (by exact_mod_cast h1.le)
    have hsub : (A : ℝ) - (A₀ : ℝ) = ((A - A₀ : ℕ) : ℝ) := by rw [Nat.cast_sub h1.le]
    rw [hsub] at h1'
    exact h1'.trans (div_le_div_of_nonneg_left (by positivity)
      (mul_pos (mul_pos hA0_pos (Nat.cast_pos.mpr (by lia))) hL0_pos)
      (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by exact_mod_cast (show 0 < A₀ - 1 by lia))
          (by exact_mod_cast Nat.sub_le A₀ 1)) (by positivity)))
  have hd_R : invNLogSh (B : ℝ) - invNLogSh (B₁ : ℝ) ≤
      2 * ((B₁ - B : ℕ) : ℝ) / ((B : ℝ) * (B₁ : ℝ) * Real.log (B : ℝ)) := by
    have h1' := invNLogSh_sub_le (a := (B : ℝ)) (b := (B₁ : ℝ))
      (hhe1.trans (by exact_mod_cast (show A₀ ≤ B by lia))) (by exact_mod_cast h3.le)
    have hsub : (B₁ : ℝ) - (B : ℝ) = ((B₁ - B : ℕ) : ℝ) := by rw [Nat.cast_sub h3.le]
    rwa [hsub] at h1'
  have hterm_le : ∀ m ∈ Finset.Icc A₀ B₁,
      |R_psi1_sh m| * |Δτ (m - sh) * Δg (m - sh)| ≤
        (if A₀ ≤ m - sh ∧ m - sh < A then
          (E₀ * (A : ℝ) ^ 2 / ((A - A₀ : ℕ) : ℝ)) *
            (invNLogSh ((m - sh : ℕ) : ℝ) - invNLogSh ((m - sh + 1 : ℕ) : ℝ)) else 0) +
        (if B ≤ m - sh ∧ m - sh < B₁ then
          (E_B * (B₁ : ℝ) ^ 2 / ((B₁ - B : ℕ) : ℝ)) *
            (invNLogSh ((m - sh : ℕ) : ℝ) - invNLogSh ((m - sh + 1 : ℕ) : ℝ)) else 0) := by
    intro m hm; rw [Finset.mem_Icc] at hm
    set k : ℕ := m - sh
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by dsimp [k]; lia)
    have hdg_nn : 0 ≤ invNLogSh (k : ℝ) - invNLogSh ((k + 1 : ℕ) : ℝ) :=
      sub_nonneg.mpr (invNLogSh_antitoneOn (Set.mem_Ioi.mpr hk1)
        (Set.mem_Ioi.mpr (lt_trans hk1 (by exact_mod_cast Nat.lt_succ_self k)))
        (by exact_mod_cast Nat.le_succ k))
    have hdτ : Δτ k = (if A₀ ≤ k ∧ k < A then 1 / ((A - A₀ : ℕ) : ℝ) else 0) -
        (if B ≤ k ∧ k < B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0) :=
      trapezoidWeight_succ_sub h1 h2 h3 k
    by_cases hkL : A₀ ≤ k ∧ k < A
    · have hkR : ¬ (B ≤ k ∧ k < B₁) := by lia
      simp only [hkL, hkR, ↓reduceIte, add_zero, hdτ, sub_zero]
      have hm_le_A : m ≤ A := by dsimp [k] at hkL; lia
      have hR_bd : |R_psi1_sh m| ≤ E₀ * (A : ℝ) ^ 2 :=
        (hR_bound (by lia) hm.1).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm_le_A) 2) (by positivity))
      dsimp [Δg]
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((A - A₀ : ℕ) : ℝ)),
        abs_sub_comm, abs_of_nonneg hdg_nn]
      calc |R_psi1_sh m| * (1 / ((A - A₀ : ℕ) : ℝ) * (invNLogSh (k : ℝ) - invNLogSh ((k + 1 : ℕ) : ℝ)))
          ≤ (E₀ * (A : ℝ) ^ 2) * (1 / ((A - A₀ : ℕ) : ℝ) * (invNLogSh (k : ℝ) - invNLogSh ((k + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hR_bd (by positivity)
        _ = _ := by ring
    · by_cases hkR : B ≤ k ∧ k < B₁
      · simp only [hkL, hkR, ↓reduceIte, zero_add, hdτ, zero_sub]
        have hm_ge_B : B ≤ m := by dsimp [k] at hkR; lia
        have hR_bd : |R_psi1_sh m| ≤ E_B * (B₁ : ℝ) ^ 2 :=
          (hR_bound (by lia) hm_ge_B).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm.2) 2) (by positivity))
        dsimp [Δg]
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((B₁ - B : ℕ) : ℝ)),
          abs_sub_comm, abs_of_nonneg hdg_nn]
        calc |R_psi1_sh m| * (1 / ((B₁ - B : ℕ) : ℝ) * (invNLogSh (k : ℝ) - invNLogSh ((k + 1 : ℕ) : ℝ)))
            ≤ (E_B * (B₁ : ℝ) ^ 2) * (1 / ((B₁ - B : ℕ) : ℝ) * (invNLogSh (k : ℝ) - invNLogSh ((k + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hR_bd (by positivity)
          _ = _ := by ring
      · simp only [hkL, hkR, ↓reduceIte, add_zero, hdτ, sub_self, zero_mul, abs_zero, mul_zero, le_refl]
  have hsum1 := (Finset.sum_le_sum hterm_le).trans_eq Finset.sum_add_distrib
  have hpartL : ∑ m ∈ Finset.Icc A₀ B₁,
      (if A₀ ≤ m - sh ∧ m - sh < A then
        (E₀ * (A : ℝ) ^ 2 / ((A - A₀ : ℕ) : ℝ)) *
          (invNLogSh ((m - sh : ℕ) : ℝ) - invNLogSh ((m - sh + 1 : ℕ) : ℝ)) else 0) ≤
      (2 * ((A : ℝ) / (A₀ : ℝ)) * E₀) / L₀ := by
    have hfac : ∑ m ∈ Finset.Icc A₀ B₁,
        (if A₀ ≤ m - sh ∧ m - sh < A then
          (E₀ * (A : ℝ) ^ 2 / ((A - A₀ : ℕ) : ℝ)) *
            (invNLogSh ((m - sh : ℕ) : ℝ) - invNLogSh ((m - sh + 1 : ℕ) : ℝ)) else 0) =
        (E₀ * (A : ℝ) ^ 2 / ((A - A₀ : ℕ) : ℝ)) *
          ∑ m ∈ Finset.Icc A₀ B₁,
            (if A₀ ≤ m - sh ∧ m - sh < A then
              invNLogSh ((m - sh : ℕ) : ℝ) - invNLogSh ((m - sh + 1 : ℕ) : ℝ) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hfac]
    refine (mul_le_mul_of_nonneg_left ((htel_sub A₀ A le_rfl h1 (by lia)).trans hd_L) (by positivity)).trans_eq ?_
    have hA_ne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    field_simp [hH1_pos.ne', hA0_pos.ne', hA_ne, hL0_pos.ne']
  have hpartR : ∑ m ∈ Finset.Icc A₀ B₁,
      (if B ≤ m - sh ∧ m - sh < B₁ then
        (E_B * (B₁ : ℝ) ^ 2 / ((B₁ - B : ℕ) : ℝ)) *
          (invNLogSh ((m - sh : ℕ) : ℝ) - invNLogSh ((m - sh + 1 : ℕ) : ℝ)) else 0) ≤
      (2 * ((B₁ : ℝ) / (B : ℝ)) * E_B) / Real.log (B : ℝ) := by
    have hfac : ∑ m ∈ Finset.Icc A₀ B₁,
        (if B ≤ m - sh ∧ m - sh < B₁ then
          (E_B * (B₁ : ℝ) ^ 2 / ((B₁ - B : ℕ) : ℝ)) *
            (invNLogSh ((m - sh : ℕ) : ℝ) - invNLogSh ((m - sh + 1 : ℕ) : ℝ)) else 0) =
        (E_B * (B₁ : ℝ) ^ 2 / ((B₁ - B : ℕ) : ℝ)) *
          ∑ m ∈ Finset.Icc A₀ B₁,
            (if B ≤ m - sh ∧ m - sh < B₁ then
              invNLogSh ((m - sh : ℕ) : ℝ) - invNLogSh ((m - sh + 1 : ℕ) : ℝ) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hfac]
    refine (mul_le_mul_of_nonneg_left ((htel_sub B B₁ (by lia) h3 le_rfl).trans hd_R) (by positivity)).trans_eq ?_
    have hB1_ne : (B₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    field_simp [hH2_pos.ne', hB_pos.ne', hB1_ne, hlogB_pos.ne']
  linarith

private lemma trapezoid_second_diff_term_le
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {A₀ A B B₁ : ℕ} (h1 : A₀ < A) (h2 : A ≤ B) (h3 : B < B₁)
    (hA0_ge10 : 10 ≤ A₀) (hexp11 : Real.exp 11 ≤ ((A₀ - 1 : ℕ) : ℝ)) :
    let τ := trapezoidWeight A₀ A B B₁
    ∑ m ∈ Finset.Icc A₀ B₁, |R_psi1_sh m| * τ m *
        |invNLogSh ((m + 1 : ℕ) : ℝ) - 2 * invNLogSh (m : ℝ) + invNLogSh ((m - 1 : ℕ) : ℝ)| ≤
      (6 * ((3 / 10 : ℝ) + 25 / Real.sqrt (A₀ : ℝ) + 24 / (A₀ : ℝ))) /
        (Real.sqrt ((A₀ - 2 : ℕ) : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ)) := by
  intro τ
  have hA0_pos : (0 : ℝ) < (A₀ : ℝ) := Nat.cast_pos.mpr (by lia)
  set L₀ : ℝ := Real.log ((A₀ - 1 : ℕ) : ℝ)
  have hL0_ge11 : 11 ≤ L₀ := by simpa [L₀] using Real.log_le_log (Real.exp_pos 11) hexp11
  have hL0_pos : 0 < L₀ := by linarith
  set C0 : ℝ := (3 / 10 : ℝ) + 25 / Real.sqrt (A₀ : ℝ) + 24 / (A₀ : ℝ)
  have hC0_pos : 0 < C0 := by dsimp [C0]; positivity
  have hstep : ∀ m ∈ Finset.Icc A₀ B₁,
      |R_psi1_sh m| * τ m *
        |invNLogSh ((m + 1 : ℕ) : ℝ) - 2 * invNLogSh (m : ℝ) + invNLogSh ((m - 1 : ℕ) : ℝ)| ≤
      (3 * C0 / L₀) * (2 / Real.sqrt ((m - 2 : ℕ) : ℝ) - 2 / Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
    intro m hm
    have hmA0 : A₀ ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by lia)
    have hm1_ge : Real.exp 11 ≤ ((m - 1 : ℕ) : ℝ) :=
      hexp11.trans (by exact_mod_cast (show A₀ - 1 ≤ m - 1 by lia))
    have hd2 := invNLogSh_second_diff_le hm1_ge
    have hτ_le1 : τ m ≤ 1 := (trapezoidWeight_bounds h1 h2 h3 m).2
    have hR_m : |R_psi1_sh m| ≤ C0 * (m : ℝ) ^ (3 / 2 : ℝ) := by
      have hsh := abs_cesaroPsi1_sub_half_sq_sharp_of_grh hGRH hm_pos
      have hm32 : (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) * Real.sqrt (m : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hm_pos.le (by norm_num)]; norm_num
      dsimp [R_psi1_sh]
      refine hsh.trans ?_
      rw [hm32]; dsimp [C0]
      have hsA : Real.sqrt (A₀ : ℝ) ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hmA0)
      have h25 : 25 * (m : ℝ) ≤ (25 / Real.sqrt (A₀ : ℝ)) * ((m : ℝ) * Real.sqrt (m : ℝ)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hA0_pos)]; nlinarith
      have h24 : 24 * Real.sqrt (m : ℝ) ≤ (24 / (A₀ : ℝ)) * ((m : ℝ) * Real.sqrt (m : ℝ)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hA0_pos]
        have hA0m : (A₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmA0
        nlinarith [Real.sqrt_pos.mpr hm_pos]
      linarith
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
    have hm2_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
    have hlog_ge : L₀ ≤ Real.log ((m - 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < A₀ - 1 by lia))
        (by exact_mod_cast (show A₀ - 1 ≤ m - 1 by lia))
    have hsq_diff : (1 : ℝ) / (((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ)) ≤
        2 / Real.sqrt ((m - 2 : ℕ) : ℝ) - 2 / Real.sqrt ((m - 1 : ℕ) : ℝ) := by
      set s1 := Real.sqrt ((m - 1 : ℕ) : ℝ)
      set s2 := Real.sqrt ((m - 2 : ℕ) : ℝ)
      have hs1 : 0 < s1 := Real.sqrt_pos.mpr hm1_pos
      have hs2 : 0 < s2 := Real.sqrt_pos.mpr hm2_pos
      have hle_s : s2 ≤ s1 := Real.sqrt_le_sqrt (by exact_mod_cast (show m - 2 ≤ m - 1 by lia))
      have hsq1 : s1 ^ 2 = ((m - 1 : ℕ) : ℝ) := Real.sq_sqrt hm1_pos.le
      have hsq2 : s2 ^ 2 = ((m - 2 : ℕ) : ℝ) := Real.sq_sqrt hm2_pos.le
      have hdiff_sq : s1 ^ 2 - s2 ^ 2 = 1 := by
        rw [hsq1, hsq2, Nat.cast_sub (by lia), Nat.cast_sub (by lia)]; push_cast; ring
      have hrat : 2 / s2 - 2 / s1 = 2 / (s2 * s1 * (s1 + s2)) := by
        field_simp [hs1.ne', hs2.ne', (show s1 + s2 ≠ 0 by linarith)]
        nlinarith [hdiff_sq]
      rw [hrat]
      have hden : s2 * s1 * (s1 + s2) ≤ 2 * (((m - 1 : ℕ) : ℝ) * s1) := by
        have h12 : s1 * s2 ≤ s1 ^ 2 := by nlinarith
        rw [← hsq1]; nlinarith [mul_nonneg hs1.le (sub_nonneg.mpr h12)]
      have h1' : 2 / (2 * (((m - 1 : ℕ) : ℝ) * s1)) ≤ 2 / (s2 * s1 * (s1 + s2)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      have h2' : 2 / (2 * (((m - 1 : ℕ) : ℝ) * s1)) = 1 / (((m - 1 : ℕ) : ℝ) * s1) := by ring
      linarith
    have hratio : (5 / 2 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) / ((m - 1 : ℕ) : ℝ) ^ 3 ≤
        3 / (((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
      have hm32 : (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) * Real.sqrt (m : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hm_pos.le (by norm_num)]; norm_num
      rw [hm32, div_le_div_iff₀ (by positivity) (by positivity)]
      have hm10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 10 ≤ m by lia)
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]
      have hcore : 5 * ((m : ℝ) * Real.sqrt (m : ℝ)) ≤ 6 * (((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
        refine rpow_le_of_pow_le_sh (n := 2) (by positivity) (by norm_num) ?_
        have h1s : (5 * ((m : ℝ) * Real.sqrt (m : ℝ))) ^ 2 = 25 * (m : ℝ) ^ 3 := by
          ring_nf; rw [Real.sq_sqrt hm_pos.le]; ring
        have h2s : (6 * (((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ))) ^ 2 =
            36 * ((m - 1 : ℕ) : ℝ) ^ 3 := by
          ring_nf; rw [Real.sq_sqrt hm1_pos.le]; ring
        rw [h1s, h2s, hcast]
        nlinarith [sq_nonneg ((m : ℝ) - 10)]
      have hsq1 : Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) :=
        Real.mul_self_sqrt hm1_pos.le
      have hmul := mul_le_mul_of_nonneg_right hcore
        (mul_nonneg hm1_pos.le (Real.sqrt_nonneg ((m - 1 : ℕ) : ℝ)))
      have hlhs : 5 * ((m : ℝ) * Real.sqrt (m : ℝ)) * (((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ)) =
          2 * ((5 / 2 : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) * (((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ))) := by ring
      have hrhs : 6 * (((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ)) *
          (((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ)) = 2 * (3 * ((m - 1 : ℕ) : ℝ) ^ 3) := by
        calc 6 * (((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ)) *
              (((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ))
            = 6 * ((m - 1 : ℕ) : ℝ) ^ 2 *
              (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ)) := by ring
          _ = 6 * ((m - 1 : ℕ) : ℝ) ^ 2 * ((m - 1 : ℕ) : ℝ) := by rw [hsq1]
          _ = 2 * (3 * ((m - 1 : ℕ) : ℝ) ^ 3) := by ring
      linarith
    calc |R_psi1_sh m| * τ m *
          |invNLogSh ((m + 1 : ℕ) : ℝ) - 2 * invNLogSh (m : ℝ) + invNLogSh ((m - 1 : ℕ) : ℝ)|
        ≤ (C0 * (m : ℝ) ^ (3 / 2 : ℝ)) * 1 *
            ((5 / 2 : ℝ) / (((m - 1 : ℕ) : ℝ) ^ 3 * Real.log ((m - 1 : ℕ) : ℝ))) := by
          have h12 : |R_psi1_sh m| * τ m ≤ C0 * (m : ℝ) ^ (3 / 2 : ℝ) * 1 :=
            mul_le_mul hR_m hτ_le1 (trapezoidWeight_bounds h1 h2 h3 m).1 (by positivity)
          exact mul_le_mul h12 hd2 (abs_nonneg _) (by positivity)
      _ ≤ (C0 / L₀) * ((5 / 2 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) / ((m - 1 : ℕ) : ℝ) ^ 3) := by
          have heq1 : (C0 * (m : ℝ) ^ (3 / 2 : ℝ)) * 1 *
              ((5 / 2 : ℝ) / (((m - 1 : ℕ) : ℝ) ^ 3 * Real.log ((m - 1 : ℕ) : ℝ))) =
              (C0 / Real.log ((m - 1 : ℕ) : ℝ)) *
                ((5 / 2 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) / ((m - 1 : ℕ) : ℝ) ^ 3) := by ring
          rw [heq1]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left hC0_pos.le hL0_pos hlog_ge) (by positivity)
      _ ≤ (C0 / L₀) * (3 / (((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (3 * C0 / L₀) * (1 / (((m - 1 : ℕ) : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ))) := by ring
      _ ≤ (3 * C0 / L₀) * (2 / Real.sqrt ((m - 2 : ℕ) : ℝ) - 2 / Real.sqrt ((m - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq_diff (by positivity)
  calc ∑ m ∈ Finset.Icc A₀ B₁, |R_psi1_sh m| * τ m *
          |invNLogSh ((m + 1 : ℕ) : ℝ) - 2 * invNLogSh (m : ℝ) + invNLogSh ((m - 1 : ℕ) : ℝ)|
      ≤ ∑ m ∈ Finset.Icc A₀ B₁,
          (3 * C0 / L₀) * (2 / Real.sqrt ((m - 2 : ℕ) : ℝ) - 2 / Real.sqrt ((m - 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hstep
    _ = (3 * C0 / L₀) * ∑ m ∈ Finset.Icc A₀ B₁,
          (2 / Real.sqrt ((m - 2 : ℕ) : ℝ) - 2 / Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum]
    _ = (3 * C0 / L₀) * (2 / Real.sqrt ((A₀ - 2 : ℕ) : ℝ) - 2 / Real.sqrt ((B₁ - 1 : ℕ) : ℝ)) := by
        congr 1
        have hbij : ∑ m ∈ Finset.Icc A₀ B₁,
              (2 / Real.sqrt ((m - 2 : ℕ) : ℝ) - 2 / Real.sqrt ((m - 1 : ℕ) : ℝ)) =
            ∑ k ∈ Finset.Ico (A₀ - 2) (B₁ - 1),
              (2 / Real.sqrt (k : ℝ) - 2 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun m _ => m - 2) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_Ico]; lia
          · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Icc] at hm₁ hm₂; lia
          · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨k + 2, Finset.mem_Icc.mpr (by lia), by lia⟩
          · intro m hm; rw [Finset.mem_Icc] at hm; rw [show m - 2 + 1 = m - 1 by lia]
        rw [hbij, Finset.sum_Ico_eq_sum_range]
        have htele := Finset.sum_range_sub' (fun j : ℕ => 2 / Real.sqrt ((A₀ - 2 + j : ℕ) : ℝ))
          ((B₁ - 1) - (A₀ - 2))
        simp only [Nat.add_zero, Nat.add_sub_cancel' (show A₀ - 2 ≤ B₁ - 1 by lia), Nat.add_assoc] at htele ⊢
        exact htele
    _ ≤ (3 * C0 / L₀) * (2 / Real.sqrt ((A₀ - 2 : ℕ) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : 0 ≤ 2 / Real.sqrt ((B₁ - 1 : ℕ) : ℝ) := by positivity
        linarith
    _ = (6 * C0) / (Real.sqrt ((A₀ - 2 : ℕ) : ℝ) * L₀) := by ring

theorem abs_sum_trapezoid_vonMangoldt_sub_main_le_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {A₀ A B B₁ : ℕ} (h1 : A₀ < A) (h2 : A ≤ B) (h3 : B < B₁)
    (hexp11 : Real.exp 11 ≤ ((A₀ - 1 : ℕ) : ℝ)) :
    let τ := trapezoidWeight A₀ A B B₁
    let E₀ : ℝ := (3 / 10 : ℝ) / Real.sqrt (A₀ : ℝ) + 25 / (A₀ : ℝ) +
        24 / ((A₀ : ℝ) * Real.sqrt (A₀ : ℝ))
    let E_B : ℝ := (3 / 10 : ℝ) / Real.sqrt (B : ℝ) + 25 / (B : ℝ) +
        24 / ((B : ℝ) * Real.sqrt (B : ℝ))
    |∑ m ∈ Finset.Icc A₀ B₁, τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) -
        ∑ m ∈ Finset.Icc A₀ B₁, τ m / ((m : ℝ) * Real.log (m : ℝ))| ≤
      E₀ * (((A₀ : ℝ) + (A : ℝ)) / (((A - A₀ : ℕ) : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ))) +
      E_B * (((B : ℝ) + (B₁ : ℝ)) / (((B₁ - B : ℕ) : ℝ) * Real.log (B : ℝ))) +
      (4 * ((A : ℝ) / (A₀ : ℝ)) * E₀) / Real.log ((A₀ - 1 : ℕ) : ℝ) +
      (4 * ((B₁ : ℝ) / (B : ℝ)) * E_B) / Real.log (B : ℝ) +
      (6 * ((3 / 10 : ℝ) + 25 / Real.sqrt (A₀ : ℝ) + 24 / (A₀ : ℝ))) /
        (Real.sqrt ((A₀ - 2 : ℕ) : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ)) := by
  intro τ E₀ E_B
  have he11 : (50000 : ℝ) < Real.exp 11 := by
    have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1' : (50000 : ℝ) < (2718 / 1000 : ℝ) ^ (11 : ℕ) := by norm_num
    have h2' : (Real.exp 1) ^ (11 : ℕ) = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
    exact lt_of_lt_of_le h1' ((pow_le_pow_left₀ (by norm_num) he 11).trans_eq h2')
  have hA0_ge10 : 10 ≤ A₀ := by
    by_contra hlt
    have : ((A₀ - 1 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast (show A₀ - 1 ≤ 9 by lia)
    linarith
  have hA0_pos : (0 : ℝ) < (A₀ : ℝ) := Nat.cast_pos.mpr (by lia)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by lia)
  have hH1_pos : (0 : ℝ) < ((A - A₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
  have hH2_pos : (0 : ℝ) < ((B₁ - B : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
  set L₀ : ℝ := Real.log ((A₀ - 1 : ℕ) : ℝ)
  have hL0_ge11 : 11 ≤ L₀ := by dsimp [L₀]; simpa using Real.log_le_log (Real.exp_pos 11) hexp11
  have hL0_pos : 0 < L₀ := by linarith
  have hlogB_pos : 0 < Real.log (B : ℝ) := by
    have hle : ((A₀ - 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show A₀ - 1 ≤ B by lia)
    exact lt_of_lt_of_le hL0_pos (Real.log_le_log (by exact_mod_cast (show 0 < A₀ - 1 by lia)) hle)
  let ϕ : ℕ → ℝ := fun m => τ m * invNLogSh (m : ℝ)
  have h0_prev : ϕ (A₀ - 1) = 0 := by dsimp [ϕ, τ]; rw [trapezoidWeight_zero_of_le (by lia), zero_mul]
  have h0_lo : ϕ A₀ = 0 := by dsimp [ϕ, τ]; rw [trapezoidWeight_zero_of_le le_rfl, zero_mul]
  have h0_hi : ϕ B₁ = 0 := by dsimp [ϕ, τ]; rw [trapezoidWeight_zero_of_ge h1 h2 h3 le_rfl, zero_mul]
  have h0_next : ϕ (B₁ + 1) = 0 := by dsimp [ϕ, τ]; rw [trapezoidWeight_zero_of_ge h1 h2 h3 (by lia), zero_mul]
  have hwron := discrete_wronskian_sum_gen (by lia) (by lia) ϕ h0_prev h0_lo h0_hi h0_next
  have hdiff_eq :
      (∑ m ∈ Finset.Icc A₀ B₁, τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)))) -
        (∑ m ∈ Finset.Icc A₀ B₁, τ m / ((m : ℝ) * Real.log (m : ℝ))) =
      ∑ m ∈ Finset.Icc A₀ B₁, R_psi1_sh m * (ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1)) := by
    have h1' : ∑ m ∈ Finset.Icc A₀ B₁, τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) =
        ∑ m ∈ Finset.Icc A₀ B₁, ϕ m * ArithmeticFunction.vonMangoldt m := by
      refine Finset.sum_congr rfl fun m _ => ?_; dsimp [ϕ, invNLogSh]; ring
    have h2' : ∑ m ∈ Finset.Icc A₀ B₁, τ m / ((m : ℝ) * Real.log (m : ℝ)) =
        ∑ m ∈ Finset.Icc A₀ B₁, ϕ m := by
      refine Finset.sum_congr rfl fun m _ => ?_; dsimp [ϕ, invNLogSh]; ring
    rw [h1', h2', hwron]; ring
  rw [hdiff_eq]
  have hR_bound : ∀ {c m : ℕ}, 1 ≤ c → c ≤ m →
      |R_psi1_sh m| ≤
        ((3 / 10 : ℝ) / Real.sqrt (c : ℝ) + 25 / (c : ℝ) + 24 / ((c : ℝ) * Real.sqrt (c : ℝ))) *
          (m : ℝ) ^ 2 := by
    intro c m hc hcm
    have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by lia)
    have hcmR : (c : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcm
    have hsharp := abs_cesaroPsi1_sub_half_sq_sharp_of_grh hGRH hm_pos
    have hm32 : (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) ^ 2 / Real.sqrt (m : ℝ) := by
      rw [eq_div_iff (Real.sqrt_pos.mpr hm_pos).ne', Real.sqrt_eq_rpow, ← Real.rpow_add hm_pos]
      norm_num
    have hbase : |R_psi1_sh m| ≤
        ((3 / 10 : ℝ) / Real.sqrt (m : ℝ) + 25 / (m : ℝ) + 24 / ((m : ℝ) * Real.sqrt (m : ℝ))) *
          (m : ℝ) ^ 2 := by
      dsimp [R_psi1_sh]
      refine hsharp.trans_eq ?_
      rw [hm32]
      have hsq_m : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      field_simp [hm_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']
      nlinarith [hsq_m]
    refine hbase.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have hs1 := Real.sqrt_le_sqrt hcmR
    have h1' : (3 / 10 : ℝ) / Real.sqrt (m : ℝ) ≤ (3 / 10 : ℝ) / Real.sqrt (c : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hc_pos) hs1
    have h2' : 25 / (m : ℝ) ≤ 25 / (c : ℝ) := div_le_div_of_nonneg_left (by norm_num) hc_pos hcmR
    have h3' : 24 / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤ 24 / ((c : ℝ) * Real.sqrt (c : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hc_pos (Real.sqrt_pos.mpr hc_pos))
        (mul_le_mul hcmR hs1 (Real.sqrt_nonneg _) hm_pos.le)
    linarith
  let Δτ : ℕ → ℝ := fun k => τ (k + 1) - τ k
  let Δg : ℕ → ℝ := fun k => invNLogSh ((k + 1 : ℕ) : ℝ) - invNLogSh (k : ℝ)
  have hleib : ∀ m ∈ Finset.Icc A₀ B₁,
      ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1) =
        (Δτ m - Δτ (m - 1)) * invNLogSh (m : ℝ) +
          Δτ m * Δg m + Δτ (m - 1) * Δg (m - 1) +
          τ m * (invNLogSh ((m + 1 : ℕ) : ℝ) - 2 * invNLogSh (m : ℝ) + invNLogSh ((m - 1 : ℕ) : ℝ)) := by
    intro m hm
    have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; lia
    dsimp [ϕ, Δτ, Δg]; rw [show m - 1 + 1 = m by lia]; ring
  have hsplit : |∑ m ∈ Finset.Icc A₀ B₁, R_psi1_sh m * (ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1))| ≤
      (∑ m ∈ Finset.Icc A₀ B₁, |R_psi1_sh m| * |Δτ m - Δτ (m - 1)| * invNLogSh (m : ℝ)) +
      (∑ m ∈ Finset.Icc A₀ B₁, |R_psi1_sh m| * |Δτ m * Δg m|) +
      (∑ m ∈ Finset.Icc A₀ B₁, |R_psi1_sh m| * |Δτ (m - 1) * Δg (m - 1)|) +
      (∑ m ∈ Finset.Icc A₀ B₁, |R_psi1_sh m| * τ m *
        |invNLogSh ((m + 1 : ℕ) : ℝ) - 2 * invNLogSh (m : ℝ) + invNLogSh ((m - 1 : ℕ) : ℝ)|) := by
    calc |∑ m ∈ Finset.Icc A₀ B₁, R_psi1_sh m * (ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1))|
        ≤ ∑ m ∈ Finset.Icc A₀ B₁, |R_psi1_sh m * (ϕ (m + 1) - 2 * ϕ m + ϕ (m - 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc A₀ B₁,
            (|R_psi1_sh m| * |Δτ m - Δτ (m - 1)| * invNLogSh (m : ℝ) +
              |R_psi1_sh m| * |Δτ m * Δg m| +
              |R_psi1_sh m| * |Δτ (m - 1) * Δg (m - 1)| +
              |R_psi1_sh m| * τ m *
                |invNLogSh ((m + 1 : ℕ) : ℝ) - 2 * invNLogSh (m : ℝ) + invNLogSh ((m - 1 : ℕ) : ℝ)|) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [hleib m hm, abs_mul]
          have hτ_nn : 0 ≤ τ m := (trapezoidWeight_bounds h1 h2 h3 m).1
          have hg_nn : 0 ≤ invNLogSh (m : ℝ) := by
            unfold invNLogSh
            have hm_ge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by have := (Finset.mem_Icc.mp hm).1; lia)
            exact div_nonneg zero_le_one (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
          have htri : |(Δτ m - Δτ (m - 1)) * invNLogSh (m : ℝ) +
              Δτ m * Δg m + Δτ (m - 1) * Δg (m - 1) +
              τ m * (invNLogSh ((m + 1 : ℕ) : ℝ) - 2 * invNLogSh (m : ℝ) + invNLogSh ((m - 1 : ℕ) : ℝ))| ≤
              |Δτ m - Δτ (m - 1)| * invNLogSh (m : ℝ) +
                |Δτ m * Δg m| + |Δτ (m - 1) * Δg (m - 1)| +
                τ m * |invNLogSh ((m + 1 : ℕ) : ℝ) - 2 * invNLogSh (m : ℝ) + invNLogSh ((m - 1 : ℕ) : ℝ)| := by
            have t1 := abs_add_le ((Δτ m - Δτ (m - 1)) * invNLogSh (m : ℝ) + Δτ m * Δg m + Δτ (m - 1) * Δg (m - 1))
              (τ m * (invNLogSh ((m + 1 : ℕ) : ℝ) - 2 * invNLogSh (m : ℝ) + invNLogSh ((m - 1 : ℕ) : ℝ)))
            have t2 := abs_add_le ((Δτ m - Δτ (m - 1)) * invNLogSh (m : ℝ) + Δτ m * Δg m) (Δτ (m - 1) * Δg (m - 1))
            have t3 := abs_add_le ((Δτ m - Δτ (m - 1)) * invNLogSh (m : ℝ)) (Δτ m * Δg m)
            rw [abs_mul, abs_of_nonneg hg_nn] at t3
            rw [abs_mul, abs_of_nonneg hτ_nn] at t1
            linarith
          have hm_le := mul_le_mul_of_nonneg_left htri (abs_nonneg (R_psi1_sh m))
          linarith
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hterm1 : ∑ m ∈ Finset.Icc A₀ B₁, |R_psi1_sh m| * |Δτ m - Δτ (m - 1)| * invNLogSh (m : ℝ) ≤
      E₀ * (((A₀ : ℝ) + (A : ℝ)) / (((A - A₀ : ℕ) : ℝ) * L₀)) +
        E_B * (((B : ℝ) + (B₁ : ℝ)) / (((B₁ - B : ℕ) : ℝ) * Real.log (B : ℝ))) := by
    have hkink : ∀ m ∈ Finset.Icc A₀ B₁,
        |Δτ m - Δτ (m - 1)| ≤
          (if m = A₀ then 1 / ((A - A₀ : ℕ) : ℝ) else 0) +
          (if m = A then 1 / ((A - A₀ : ℕ) : ℝ) else 0) +
          (if m = B then 1 / ((B₁ - B : ℕ) : ℝ) else 0) +
          (if m = B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0) := by
      intro m hm
      have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; lia
      have hd1 : Δτ m = (if A₀ ≤ m ∧ m < A then 1 / ((A - A₀ : ℕ) : ℝ) else 0) -
          (if B ≤ m ∧ m < B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0) :=
        trapezoidWeight_succ_sub h1 h2 h3 m
      have hd2 : Δτ (m - 1) = (if A₀ ≤ m - 1 ∧ m - 1 < A then 1 / ((A - A₀ : ℕ) : ℝ) else 0) -
          (if B ≤ m - 1 ∧ m - 1 < B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0) :=
        trapezoidWeight_succ_sub h1 h2 h3 (m - 1)
      rw [hd1, hd2]
      have hL_diff :
          |(if A₀ ≤ m ∧ m < A then (1 : ℝ) / ((A - A₀ : ℕ) : ℝ) else 0) -
            (if A₀ ≤ m - 1 ∧ m - 1 < A then 1 / ((A - A₀ : ℕ) : ℝ) else 0)| ≤
          (if m = A₀ then 1 / ((A - A₀ : ℕ) : ℝ) else 0) +
            (if m = A then 1 / ((A - A₀ : ℕ) : ℝ) else 0) :=
        abs_ind_step_le (by positivity) h1 hm1
      have hR_diff :
          |(if B ≤ m ∧ m < B₁ then (1 : ℝ) / ((B₁ - B : ℕ) : ℝ) else 0) -
            (if B ≤ m - 1 ∧ m - 1 < B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0)| ≤
          (if m = B then 1 / ((B₁ - B : ℕ) : ℝ) else 0) +
            (if m = B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0) :=
        abs_ind_step_le (by positivity) h3 hm1
      have hsub := abs_sub
        ((if A₀ ≤ m ∧ m < A then (1 : ℝ) / ((A - A₀ : ℕ) : ℝ) else 0) -
          (if A₀ ≤ m - 1 ∧ m - 1 < A then 1 / ((A - A₀ : ℕ) : ℝ) else 0))
        ((if B ≤ m ∧ m < B₁ then (1 : ℝ) / ((B₁ - B : ℕ) : ℝ) else 0) -
          (if B ≤ m - 1 ∧ m - 1 < B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0))
      have heq : ((if A₀ ≤ m ∧ m < A then (1 : ℝ) / ((A - A₀ : ℕ) : ℝ) else 0) -
          (if B ≤ m ∧ m < B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0)) -
          ((if A₀ ≤ m - 1 ∧ m - 1 < A then 1 / ((A - A₀ : ℕ) : ℝ) else 0) -
          (if B ≤ m - 1 ∧ m - 1 < B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0)) =
          ((if A₀ ≤ m ∧ m < A then (1 : ℝ) / ((A - A₀ : ℕ) : ℝ) else 0) -
          (if A₀ ≤ m - 1 ∧ m - 1 < A then 1 / ((A - A₀ : ℕ) : ℝ) else 0)) -
          ((if B ≤ m ∧ m < B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0) -
          (if B ≤ m - 1 ∧ m - 1 < B₁ then 1 / ((B₁ - B : ℕ) : ℝ) else 0)) := by ring
      rw [heq]; linarith
    have hle1 : ∑ m ∈ Finset.Icc A₀ B₁, |R_psi1_sh m| * |Δτ m - Δτ (m - 1)| * invNLogSh (m : ℝ) ≤
        |R_psi1_sh A₀| * (1 / ((A - A₀ : ℕ) : ℝ)) * invNLogSh (A₀ : ℝ) +
        |R_psi1_sh A| * (1 / ((A - A₀ : ℕ) : ℝ)) * invNLogSh (A : ℝ) +
        |R_psi1_sh B| * (1 / ((B₁ - B : ℕ) : ℝ)) * invNLogSh (B : ℝ) +
        |R_psi1_sh B₁| * (1 / ((B₁ - B : ℕ) : ℝ)) * invNLogSh (B₁ : ℝ) := by
      have h1' : ∑ m ∈ Finset.Icc A₀ B₁, |R_psi1_sh m| * |Δτ m - Δτ (m - 1)| * invNLogSh (m : ℝ) ≤
          ∑ m ∈ Finset.Icc A₀ B₁,
            ((if m = A₀ then |R_psi1_sh m| * (1 / ((A - A₀ : ℕ) : ℝ)) * invNLogSh (m : ℝ) else 0) +
             (if m = A then |R_psi1_sh m| * (1 / ((A - A₀ : ℕ) : ℝ)) * invNLogSh (m : ℝ) else 0) +
             (if m = B then |R_psi1_sh m| * (1 / ((B₁ - B : ℕ) : ℝ)) * invNLogSh (m : ℝ) else 0) +
             (if m = B₁ then |R_psi1_sh m| * (1 / ((B₁ - B : ℕ) : ℝ)) * invNLogSh (m : ℝ) else 0)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hg_nn : 0 ≤ invNLogSh (m : ℝ) := by
          unfold invNLogSh
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by have := (Finset.mem_Icc.mp hm).1; lia)
          exact div_nonneg zero_le_one (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
        have hkm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hkink m hm) (abs_nonneg (R_psi1_sh m))) hg_nn
        refine hkm.trans_eq ?_
        split_ifs <;> ring
      refine h1'.trans_eq ?_
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_Icc,
        le_rfl, (show A₀ ≤ B₁ by lia), (show A₀ ≤ A by lia), (show A ≤ B₁ by lia),
        (show A₀ ≤ B by lia), (show B ≤ B₁ by lia), and_self, ↓reduceIte]
    have hlog_ge : ∀ n : ℕ, A₀ ≤ n → L₀ ≤ Real.log (n : ℝ) := fun n hn =>
      Real.log_le_log (by exact_mod_cast (show 0 < A₀ - 1 by lia))
        (by exact_mod_cast (show A₀ - 1 ≤ n by lia))
    have hlog_geB : ∀ n : ℕ, B ≤ n → Real.log (B : ℝ) ≤ Real.log (n : ℝ) := fun n hn =>
      Real.log_le_log hB_pos (by exact_mod_cast hn)
    have hpt : ∀ (n : ℕ) (c : ℕ) (L : ℝ) (H : ℕ), 1 ≤ c → c ≤ n → 0 < L → L ≤ Real.log (n : ℝ) → 0 < H →
        |R_psi1_sh n| * (1 / (H : ℝ)) * invNLogSh (n : ℝ) ≤
          ((3 / 10 : ℝ) / Real.sqrt (c : ℝ) + 25 / (c : ℝ) + 24 / ((c : ℝ) * Real.sqrt (c : ℝ))) *
            ((n : ℝ) / ((H : ℝ) * L)) := by
      intro n c L H hc hcn hL hLn hH
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by lia)
      have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hL hLn
      have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
      have hR := hR_bound hc hcn
      calc |R_psi1_sh n| * (1 / (H : ℝ)) * invNLogSh (n : ℝ)
          ≤ (((3 / 10 : ℝ) / Real.sqrt (c : ℝ) + 25 / (c : ℝ) + 24 / ((c : ℝ) * Real.sqrt (c : ℝ))) *
              (n : ℝ) ^ 2) * (1 / (H : ℝ)) * (1 / ((n : ℝ) * Real.log (n : ℝ))) := by
            unfold invNLogSh
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR (by positivity)) (by positivity)
        _ = ((3 / 10 : ℝ) / Real.sqrt (c : ℝ) + 25 / (c : ℝ) + 24 / ((c : ℝ) * Real.sqrt (c : ℝ))) *
              ((n : ℝ) / ((H : ℝ) * Real.log (n : ℝ))) := by
            field_simp [hn_pos.ne', hlogn_pos.ne', hH_pos.ne']
        _ ≤ ((3 / 10 : ℝ) / Real.sqrt (c : ℝ) + 25 / (c : ℝ) + 24 / ((c : ℝ) * Real.sqrt (c : ℝ))) *
              ((n : ℝ) / ((H : ℝ) * L)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_left hn_pos.le (mul_pos hH_pos hL)
              (mul_le_mul_of_nonneg_left hLn hH_pos.le)
    have hA0_pt := hpt A₀ A₀ L₀ (A - A₀) (by lia) le_rfl hL0_pos (hlog_ge A₀ le_rfl) (by lia)
    have hA_pt := hpt A A₀ L₀ (A - A₀) (by lia) (by lia) hL0_pos (hlog_ge A (by lia)) (by lia)
    have hB_pt := hpt B B (Real.log (B : ℝ)) (B₁ - B) (by lia) le_rfl hlogB_pos le_rfl (by lia)
    have hB1_pt := hpt B₁ B (Real.log (B : ℝ)) (B₁ - B) (by lia) (by lia) hlogB_pos (hlog_geB B₁ (by lia)) (by lia)
    have heqL : E₀ * ((A₀ : ℝ) / (((A - A₀ : ℕ) : ℝ) * L₀)) + E₀ * ((A : ℝ) / (((A - A₀ : ℕ) : ℝ) * L₀)) =
        E₀ * (((A₀ : ℝ) + (A : ℝ)) / (((A - A₀ : ℕ) : ℝ) * L₀)) := by ring
    have heqR : E_B * ((B : ℝ) / (((B₁ - B : ℕ) : ℝ) * Real.log (B : ℝ))) +
        E_B * ((B₁ : ℝ) / (((B₁ - B : ℕ) : ℝ) * Real.log (B : ℝ))) =
        E_B * (((B : ℝ) + (B₁ : ℝ)) / (((B₁ - B : ℕ) : ℝ) * Real.log (B : ℝ))) := by ring
    linarith
  have hcross0 := trapezoid_cross_term_le hGRH h1 h2 h3 hA0_ge10 hexp11 0 (by lia)
  have hcross1 := trapezoid_cross_term_le hGRH h1 h2 h3 hA0_ge10 hexp11 1 le_rfl
  have hterm4 := trapezoid_second_diff_term_le hGRH h1 h2 h3 hA0_ge10 hexp11
  dsimp only at hcross0 hcross1 hterm4
  simp only [Nat.sub_zero] at hcross0
  have h2L : (2 * ((A : ℝ) / (A₀ : ℝ)) * E₀) / L₀ + (2 * ((A : ℝ) / (A₀ : ℝ)) * E₀) / L₀ =
      (4 * ((A : ℝ) / (A₀ : ℝ)) * E₀) / L₀ := by ring
  have h2R : (2 * ((B₁ : ℝ) / (B : ℝ)) * E_B) / Real.log (B : ℝ) +
      (2 * ((B₁ : ℝ) / (B : ℝ)) * E_B) / Real.log (B : ℝ) =
      (4 * ((B₁ : ℝ) / (B : ℝ)) * E_B) / Real.log (B : ℝ) := by ring
  dsimp only [τ, Δτ, Δg, E₀, E_B, L₀] at hsplit hterm1 hcross0 hcross1 hterm4 h2L h2R ⊢
  linarith [hsplit, hterm1, hcross0, hcross1, hterm4, h2L, h2R]

/-! ### Prime-Power Tail Bound & Sharp Two-Sided Reciprocal-Mass Enclosure (`19 ≤ u ≤ v`) -/

/-- Prime-power correction bound `∑_{m ∈ (A, B], ¬m.Prime} Λ(m) / (m log m) ≤ 126 / (√A * log A)`
    directly from `abs_theta_sub_psi_le_18_sqrt` + discrete Abel summation (`3 ≤ A ≤ B`). -/
theorem sum_nonprime_vonMangoldt_div_le {A B : ℕ} (hA : 3 ≤ A) (hAB : A ≤ B) :
    ∑ m ∈ (Finset.Ioc A B).filter (fun m => ¬ m.Prime),
      ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) ≤
      126 / (Real.sqrt (A : ℝ) * Real.log (A : ℝ)) := by
  let D : ℕ → ℝ := fun n => Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)
  have hD_step : ∀ m : ℕ, 1 ≤ m →
      D m - D (m - 1) = if ¬ m.Prime then ArithmeticFunction.vonMangoldt m else 0 := by
    intro m hm
    have hpsi : Chebyshev.psi (m : ℝ) - Chebyshev.psi ((m - 1 : ℕ) : ℝ) =
        ArithmeticFunction.vonMangoldt m := by
      unfold Chebyshev.psi
      rw [Nat.floor_natCast, Nat.floor_natCast]
      have hm_eq : m = (m - 1) + 1 := by lia
      conv_lhs => arg 1; rw [hm_eq, Finset.sum_Ioc_succ_top (by lia)]
      rw [← hm_eq, add_sub_cancel_left]
    have hth := chebyshev_theta_nat_sub hm
    dsimp [D]
    by_cases hp : m.Prime
    · simp only [hp, not_true_eq_false, ↓reduceIte] at hth ⊢
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp] at hpsi
      linarith
    · simp only [hp, not_false_eq_true, ↓reduceIte] at hth ⊢
      linarith
  have hD_nn : ∀ n : ℕ, 0 ≤ D n := by
    intro n; dsimp [D]
    unfold Chebyshev.psi Chebyshev.theta
    rw [Nat.floor_natCast]
    have h1 : ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, Real.log (p : ℝ) =
        ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, ArithmeticFunction.vonMangoldt p :=
      Finset.sum_congr rfl fun p hp => (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
    rw [h1]
    have hle : ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, ArithmeticFunction.vonMangoldt p ≤
        ∑ m ∈ Finset.Ioc 0 n, ArithmeticFunction.vonMangoldt m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset Nat.Prime (Finset.Ioc 0 n))
        fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    linarith
  have hD_le : ∀ n : ℕ, D n ≤ 18 * Real.sqrt (n : ℝ) := by
    intro n
    have h := abs_le.mp (abs_theta_sub_psi_le_18_sqrt (n : ℝ))
    dsimp [D]; linarith
  have hlhs : ∑ m ∈ (Finset.Ioc A B).filter (fun m => ¬ m.Prime),
        ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) =
      ∑ m ∈ Finset.Ioc A B, (D m - D (m - 1)) * invNLogSh (m : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; lia
    rw [hD_step m hm1]; unfold invNLogSh; split_ifs <;> ring
  rw [hlhs, abel_sum_Ioc D (fun n => invNLogSh (n : ℝ)) hAB]
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by lia)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by lia)
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by lia))
  have hlogB_pos : 0 < Real.log (B : ℝ) := lt_of_lt_of_le hlogA_pos (Real.log_le_log hA_pos (by exact_mod_cast hAB))
  have hhe1 : Real.exp 1 ≤ (A : ℝ) := by
    have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    linarith
  have hbd_B : D B * invNLogSh (B : ℝ) ≤ 18 / (Real.sqrt (A : ℝ) * Real.log (A : ℝ)) := by
    calc D B * invNLogSh (B : ℝ)
        ≤ (18 * Real.sqrt (B : ℝ)) * (1 / ((B : ℝ) * Real.log (B : ℝ))) := by
          unfold invNLogSh
          exact mul_le_mul_of_nonneg_right (hD_le B) (by positivity)
      _ = 18 / (Real.sqrt (B : ℝ) * Real.log (B : ℝ)) := by
          have hsqB : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) := Real.mul_self_sqrt hB_pos.le
          field_simp [hB_pos.ne', (Real.sqrt_pos.mpr hB_pos).ne', hlogB_pos.ne']
          nlinarith [hsqB]
      _ ≤ 18 / (Real.sqrt (A : ℝ) * Real.log (A : ℝ)) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          exact mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hAB))
            (Real.log_le_log hA_pos (by exact_mod_cast hAB)) hlogA_pos.le (Real.sqrt_nonneg _)
  have hbd_A : 0 ≤ D A * invNLogSh (A : ℝ) := mul_nonneg (hD_nn A) (by unfold invNLogSh; positivity)
  have hbd_sum : ∑ n ∈ Finset.Ico A B, D n * (invNLogSh (n : ℝ) - invNLogSh ((n + 1 : ℕ) : ℝ)) ≤
      108 / (Real.sqrt (A : ℝ) * Real.log (A : ℝ)) := by
    have hterm2 : ∀ n ∈ Finset.Ico A B,
        D n * (invNLogSh (n : ℝ) - invNLogSh ((n + 1 : ℕ) : ℝ)) ≤
          (36 / Real.log (A : ℝ)) * (3 / Real.sqrt (n : ℝ) - 3 / Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
      intro n hn
      have hnA : A ≤ n := (Finset.mem_Ico.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by lia)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
      have hsub := invNLogSh_sub_le (a := (n : ℝ)) (b := ((n + 1 : ℕ) : ℝ))
        (hhe1.trans (by exact_mod_cast hnA)) (by exact_mod_cast Nat.le_succ n)
      have hsub1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      rw [hsub1, mul_one] at hsub
      have hlogn : Real.log (A : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hA_pos (by exact_mod_cast hnA)
      have hsq_step : (1 : ℝ) / (Real.sqrt (n : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤
          3 / Real.sqrt (n : ℝ) - 3 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        set s1 := Real.sqrt ((n + 1 : ℕ) : ℝ)
        set s2 := Real.sqrt (n : ℝ)
        have hs1 : 0 < s1 := Real.sqrt_pos.mpr hn1_pos
        have hs2 : 0 < s2 := Real.sqrt_pos.mpr hn_pos
        have hle_s : s2 ≤ s1 := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
        have hdiff_sq : s1 ^ 2 - s2 ^ 2 = 1 := by
          rw [Real.sq_sqrt hn1_pos.le, Real.sq_sqrt hn_pos.le]; push_cast; ring
        have hrat : 3 / s2 - 3 / s1 = 3 / (s2 * s1 * (s1 + s2)) := by
          field_simp [hs1.ne', hs2.ne', (show s1 + s2 ≠ 0 by linarith)]; nlinarith [hdiff_sq]
        rw [hrat]
        have hden : s2 * s1 * (s1 + s2) ≤ 3 * (s2 * ((n + 1 : ℕ) : ℝ)) := by
          have hsq1 : s1 ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt hn1_pos.le
          have h12 : s1 * s2 ≤ s1 ^ 2 := by nlinarith
          nlinarith [mul_nonneg hs2.le (sub_nonneg.mpr h12)]
        have h1' : 3 / (3 * (s2 * ((n + 1 : ℕ) : ℝ))) ≤ 3 / (s2 * s1 * (s1 + s2)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
        have h2' : 3 / (3 * (s2 * ((n + 1 : ℕ) : ℝ))) = 1 / (s2 * ((n + 1 : ℕ) : ℝ)) := by ring
        linarith
      calc D n * (invNLogSh (n : ℝ) - invNLogSh ((n + 1 : ℕ) : ℝ))
          ≤ (18 * Real.sqrt (n : ℝ)) * (2 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ))) :=
            mul_le_mul (hD_le n) hsub
              (sub_nonneg.mpr (invNLogSh_antitoneOn (Set.mem_Ioi.mpr (by exact_mod_cast (show 1 < n by lia)))
                (Set.mem_Ioi.mpr (by exact_mod_cast (show 1 < n + 1 by lia)))
                (by exact_mod_cast Nat.le_succ n))) (by positivity)
        _ = (36 / Real.log (n : ℝ)) * (1 / (Real.sqrt (n : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
            have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
            have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlogA_pos hlogn
            field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne', hn1_pos.ne', hlogn_pos.ne']
            nlinarith [hsqn]
        _ ≤ (36 / Real.log (A : ℝ)) * (1 / (Real.sqrt (n : ℝ) * ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hlogA_pos hlogn) (by positivity)
        _ ≤ (36 / Real.log (A : ℝ)) * (3 / Real.sqrt (n : ℝ) - 3 / Real.sqrt ((n + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hsq_step (by positivity)
    calc ∑ n ∈ Finset.Ico A B, D n * (invNLogSh (n : ℝ) - invNLogSh ((n + 1 : ℕ) : ℝ))
        ≤ ∑ n ∈ Finset.Ico A B, (36 / Real.log (A : ℝ)) *
            (3 / Real.sqrt (n : ℝ) - 3 / Real.sqrt ((n + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm2
      _ = (36 / Real.log (A : ℝ)) * ∑ n ∈ Finset.Ico A B,
            (3 / Real.sqrt (n : ℝ) - 3 / Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = (36 / Real.log (A : ℝ)) * (3 / Real.sqrt (A : ℝ) - 3 / Real.sqrt (B : ℝ)) := by
          congr 1
          rw [Finset.sum_Ico_eq_sum_range]
          have htele := Finset.sum_range_sub' (fun j : ℕ => 3 / Real.sqrt ((A + j : ℕ) : ℝ)) (B - A)
          simp only [Nat.add_zero, Nat.add_sub_cancel' hAB, Nat.add_assoc] at htele ⊢
          exact htele
      _ ≤ (36 / Real.log (A : ℝ)) * (3 / Real.sqrt (A : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : 0 ≤ 3 / Real.sqrt (B : ℝ) := by positivity
          linarith
      _ = 108 / (Real.sqrt (A : ℝ) * Real.log (A : ℝ)) := by ring
  linarith [show (18 : ℝ) / (Real.sqrt (A : ℝ) * Real.log (A : ℝ)) +
    108 / (Real.sqrt (A : ℝ) * Real.log (A : ℝ)) = 126 / (Real.sqrt (A : ℝ) * Real.log (A : ℝ)) by ring]

/-- **Pure-GRH Smooth `C¹` Trapezoidal-Ramp Prime-Reciprocal Theorem (ZERO `e^{-u/4}` term!)**:
    Combines `abs_sum_trapezoid_vonMangoldt_sub_main_le_of_grh` with `sum_nonprime_vonMangoldt_div_le`
    to bound `|∑ τ(p)/p - ∑ τ(m)/(m log m)|` with **pure `O(1 / (δ · u · e^{u/2}))`** decay! -/
theorem abs_sum_trapezoid_prime_inv_sub_main_le_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {A₀ A B B₁ : ℕ} (h1 : A₀ < A) (h2 : A ≤ B) (h3 : B < B₁)
    (hexp11 : Real.exp 11 ≤ ((A₀ - 1 : ℕ) : ℝ)) :
    let τ := trapezoidWeight A₀ A B B₁
    let E₀ : ℝ := (3 / 10 : ℝ) / Real.sqrt (A₀ : ℝ) + 25 / (A₀ : ℝ) +
        24 / ((A₀ : ℝ) * Real.sqrt (A₀ : ℝ))
    let E_B : ℝ := (3 / 10 : ℝ) / Real.sqrt (B : ℝ) + 25 / (B : ℝ) +
        24 / ((B : ℝ) * Real.sqrt (B : ℝ))
    |∑ p ∈ (Finset.Icc A₀ B₁).filter Nat.Prime, τ p / (p : ℝ) -
        ∑ m ∈ Finset.Icc A₀ B₁, τ m / ((m : ℝ) * Real.log (m : ℝ))| ≤
      E₀ * (((A₀ : ℝ) + (A : ℝ)) / (((A - A₀ : ℕ) : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ))) +
      E_B * (((B : ℝ) + (B₁ : ℝ)) / (((B₁ - B : ℕ) : ℝ) * Real.log (B : ℝ))) +
      (4 * ((A : ℝ) / (A₀ : ℝ)) * E₀) / Real.log ((A₀ - 1 : ℕ) : ℝ) +
      (4 * ((B₁ : ℝ) / (B : ℝ)) * E_B) / Real.log (B : ℝ) +
      (6 * ((3 / 10 : ℝ) + 25 / Real.sqrt (A₀ : ℝ) + 24 / (A₀ : ℝ))) /
        (Real.sqrt ((A₀ - 2 : ℕ) : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ)) +
      126 / (Real.sqrt (A₀ : ℝ) * Real.log (A₀ : ℝ)) := by
  intro τ E₀ E_B
  have he11 : (50000 : ℝ) < Real.exp 11 := by
    have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1' : (50000 : ℝ) < (2718 / 1000 : ℝ) ^ (11 : ℕ) := by norm_num
    have h2' : (Real.exp 1) ^ (11 : ℕ) = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
    exact lt_of_lt_of_le h1' ((pow_le_pow_left₀ (by norm_num) he 11).trans_eq h2')
  have hA0_ge10 : 10 ≤ A₀ := by
    by_contra hlt
    have : ((A₀ - 1 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast (show A₀ - 1 ≤ 9 by lia)
    linarith
  have hv := abs_sum_trapezoid_vonMangoldt_sub_main_le_of_grh hGRH h1 h2 h3 hexp11
  have hsplit : ∑ m ∈ Finset.Icc A₀ B₁,
        τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) =
      (∑ p ∈ (Finset.Icc A₀ B₁).filter Nat.Prime, τ p / (p : ℝ)) +
      ∑ m ∈ (Finset.Icc A₀ B₁).filter (fun m => ¬ m.Prime),
        τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc A₀ B₁) Nat.Prime]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨_, hpr⟩
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
    have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
    field_simp [hlogp, hp0]
  have hpp_nn : 0 ≤ ∑ m ∈ (Finset.Icc A₀ B₁).filter (fun m => ¬ m.Prime),
      τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) := by
    refine Finset.sum_nonneg fun m hm => ?_
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; lia)
    exact mul_nonneg (trapezoidWeight_bounds h1 h2 h3 m).1
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))))
  have hpp_ub : ∑ m ∈ (Finset.Icc A₀ B₁).filter (fun m => ¬ m.Prime),
        τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) ≤
      126 / (Real.sqrt (A₀ : ℝ) * Real.log (A₀ : ℝ)) := by
    have h1' : ∑ m ∈ (Finset.Icc A₀ B₁).filter (fun m => ¬ m.Prime),
          τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) =
        ∑ m ∈ (Finset.Ioc A₀ B₁).filter (fun m => ¬ m.Prime),
          τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) := by
      refine (Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)).symm
      · intro m hm; rcases Finset.mem_filter.mp hm with ⟨hI, hnp⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp hI).1.le, (Finset.mem_Ioc.mp hI).2⟩, hnp⟩
      · intro m hm
        rcases Finset.mem_sdiff.mp hm with ⟨hm1, hm2⟩
        rcases Finset.mem_filter.mp hm1 with ⟨hI, hnp⟩
        have hmEq : m = A₀ := by
          by_contra hne
          exact hm2 (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; lia, (Finset.mem_Icc.mp hI).2⟩, hnp⟩)
        subst hmEq; dsimp [τ]; rw [trapezoidWeight_zero_of_le le_rfl, zero_mul]
    rw [h1']
    refine (Finset.sum_le_sum fun m hm => ?_).trans (sum_nonprime_vonMangoldt_div_le (by lia) (by lia))
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1; lia)
    have hnn : 0 ≤ ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)) :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
    calc τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)))
        ≤ 1 * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) :=
          mul_le_mul_of_nonneg_right (trapezoidWeight_bounds h1 h2 h3 m).2 hnn
      _ = _ := one_mul _
  have htri : |∑ p ∈ (Finset.Icc A₀ B₁).filter Nat.Prime, τ p / (p : ℝ) -
        ∑ m ∈ Finset.Icc A₀ B₁, τ m / ((m : ℝ) * Real.log (m : ℝ))| ≤
      |∑ m ∈ Finset.Icc A₀ B₁, τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) -
        ∑ m ∈ Finset.Icc A₀ B₁, τ m / ((m : ℝ) * Real.log (m : ℝ))| +
      ∑ m ∈ (Finset.Icc A₀ B₁).filter (fun m => ¬ m.Prime),
        τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) := by
    rw [hsplit]
    set P := ∑ p ∈ (Finset.Icc A₀ B₁).filter Nat.Prime, τ p / (p : ℝ)
    set Q := ∑ m ∈ (Finset.Icc A₀ B₁).filter (fun m => ¬ m.Prime),
      τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ)))
    set M := ∑ m ∈ Finset.Icc A₀ B₁, τ m / ((m : ℝ) * Real.log (m : ℝ))
    have h := abs_sub (P + Q - M) Q
    rw [show P + Q - M - Q = P - M by ring, abs_of_nonneg hpp_nn] at h
    exact h
  linarith

private lemma sum_Ioc_invNLogSh_ge_log_log {A B : ℕ} (hA : 3 ≤ A) (hAB : A ≤ B) :
    Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) - 1 / ((A : ℝ) * Real.log (A : ℝ)) ≤
      ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) := by
  have hAR : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hBR : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith)
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by linarith)
  let F : ℝ → ℝ := fun t => Real.log (Real.log t)
  have hderiv : ∀ t : ℝ, 2 ≤ t → HasDerivAt F (1 / (t * Real.log t)) t := by
    intro t ht
    have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith)
    have h1 := Real.hasDerivAt_log (show t ≠ 0 by linarith)
    have h2 := Real.hasDerivAt_log hlt_pos.ne'
    refine (h2.comp t h1).congr_deriv ?_
    field_simp [show t ≠ 0 by linarith, hlt_pos.ne']
  have hstep : ∀ n ∈ Finset.Ico A B,
      F ((n + 1 : ℕ) : ℝ) - F (n : ℝ) ≤ 1 / ((n : ℝ) * Real.log (n : ℝ)) := by
    intro n hn
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by have := (Finset.mem_Ico.mp hn).1; lia)
    obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope F (fun t => 1 / (t * Real.log t))
      (by push_cast; linarith : (n : ℝ) < ((n + 1 : ℕ) : ℝ))
      (fun t ht => (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht => hderiv t (by linarith [ht.1]))
    have hden : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    rw [hden, div_one] at hmc
    rw [← hmc]
    have hc_ge : (n : ℝ) ≤ c := hc.1.le
    exact one_div_le_one_div_of_le (mul_pos (by linarith) (Real.log_pos (by linarith)))
      (mul_le_mul hc_ge (Real.log_le_log (by linarith) hc_ge) (Real.log_pos (by linarith)).le (by linarith))
  have htele : Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) ≤
      ∑ n ∈ Finset.Ico A B, (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [Real.log_div hlogB_pos.ne' hlogA_pos.ne']
    have ht : F (B : ℝ) - F (A : ℝ) = ∑ n ∈ Finset.Ico A B, (F ((n + 1 : ℕ) : ℝ) - F (n : ℝ)) := by
      rw [Finset.sum_Ico_eq_sum_range]
      have := Finset.sum_range_sub (fun j : ℕ => F ((A + j : ℕ) : ℝ)) (B - A)
      simp only [Nat.add_zero, Nat.add_sub_cancel' hAB, Nat.add_assoc] at this ⊢
      exact this.symm
    dsimp [F] at ht
    rw [ht]
    exact Finset.sum_le_sum hstep
  have hshift : ∑ n ∈ Finset.Ico A B, (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) ≤
      (∑ n ∈ Finset.Ioc A B, (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) +
        1 / ((A : ℝ) * Real.log (A : ℝ)) := by
    rcases eq_or_lt_of_le hAB with rfl | hlt
    · simp; positivity
    · have hBeq : B = (B - 1) + 1 := by lia
      rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
      have hsub : Finset.Ico (A + 1) B = Finset.Ioc A (B - 1) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_Ioc]; lia
      rw [hsub]
      have hB_split : ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) =
          (∑ n ∈ Finset.Ioc A (B - 1), (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) +
            (1 : ℝ) / ((B : ℝ) * Real.log (B : ℝ)) := by
        conv_lhs => rw [hBeq]
        rw [Finset.sum_Ioc_succ_top (by lia : A ≤ B - 1), ← hBeq]
      have hB_nn : 0 ≤ (1 : ℝ) / ((B : ℝ) * Real.log (B : ℝ)) := by positivity
      linarith
  linarith

private lemma rpow_quarter_ge_115 {x : ℝ} (hx : (178000000 : ℝ) ≤ x) :
    (115 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
  refine rpow_le_of_pow_le_sh (n := 4) (by positivity) (by norm_num) ?_
  rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by linarith)]
  norm_num; linarith

private lemma rpow_three_quarters_ge_1500000 {x : ℝ} (hx : (178000000 : ℝ) ≤ x) :
    (1500000 : ℝ) ≤ x ^ (3 / 4 : ℝ) := by
  refine rpow_le_of_pow_le_sh (n := 4) (by positivity) (by norm_num) ?_
  rw [← Real.rpow_natCast (x ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by linarith)]
  norm_num
  have hx3 : (178000000 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
  linarith [show ((1500000 : ℝ) ^ 4) ≤ (178000000 : ℝ) ^ 3 by norm_num]

private lemma rpow_three_quarters_le_frac {x : ℝ} (hx : (178000000 : ℝ) ≤ x) :
    x ^ (3 / 4 : ℝ) ≤ (1 / 115 : ℝ) * x := by
  have hq := rpow_quarter_ge_115 hx
  have hmul : x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) = x := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  nlinarith [Real.rpow_pos_of_pos (show 0 < x by linarith) (3 / 4 : ℝ)]

private lemma grh_E_rel_le {x : ℝ} (hx : (175000000 : ℝ) ≤ x) :
    (3 / 10 : ℝ) / Real.sqrt x + 25 / x + 24 / (x * Real.sqrt x) ≤ (302 / 1000 : ℝ) / Real.sqrt x := by
  have hx_pos : 0 < x := by linarith
  have hs_ge : (13200 : ℝ) ≤ Real.sqrt x := by rw [Real.le_sqrt (by norm_num) hx_pos.le]; norm_num; linarith
  have hs_pos : 0 < Real.sqrt x := by linarith
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
  have h1' : 25 / x ≤ (19 / 10000 : ℝ) / Real.sqrt x := by rw [div_le_div_iff₀ hx_pos hs_pos]; nlinarith
  have h2' : 24 / (x * Real.sqrt x) ≤ (1 / 10000 : ℝ) / Real.sqrt x := by
    rw [div_le_div_iff₀ (mul_pos hx_pos hs_pos) hs_pos]; nlinarith
  linarith [show (3 / 10 : ℝ) / Real.sqrt x + (19 / 10000 : ℝ) / Real.sqrt x +
    (1 / 10000 : ℝ) / Real.sqrt x = (302 / 1000 : ℝ) / Real.sqrt x by ring]

private lemma sum_Ioc_invNLogSh_le_log_log {A B : ℕ} (hA : 3 ≤ A) (hAB : A ≤ B) :
    ∑ m ∈ Finset.Ioc A B, (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) ≤
      Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by lia)
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by lia))
  have hlogB_pos : 0 < Real.log (B : ℝ) := lt_of_lt_of_le hlogA_pos (Real.log_le_log hA_pos (by exact_mod_cast hAB))
  let F : ℝ → ℝ := fun t => Real.log (Real.log t)
  have hderiv : ∀ t : ℝ, 2 ≤ t → HasDerivAt F (1 / (t * Real.log t)) t := by
    intro t ht
    have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith)
    refine ((Real.hasDerivAt_log hlt_pos.ne').comp t (Real.hasDerivAt_log (show t ≠ 0 by linarith))).congr_deriv ?_
    field_simp [show t ≠ 0 by linarith, hlt_pos.ne']
  have hstep : ∀ n ∈ Finset.Ioc A B,
      1 / ((n : ℝ) * Real.log (n : ℝ)) ≤ F (n : ℝ) - F ((n - 1 : ℕ) : ℝ) := by
    intro n hn
    have hnA : A < n := (Finset.mem_Ioc.mp hn).1
    have hlt_n : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (show n - 1 < n by lia)
    have hn1_ge : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by lia)
    obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope F (fun t => 1 / (t * Real.log t)) hlt_n
      (fun t ht => (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht => hderiv t (by linarith [ht.1]))
    have hden : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
    rw [hden, div_one] at hmc
    rw [← hmc]
    have hc_le : c ≤ (n : ℝ) := hc.2.le
    have hc_pos : 0 < c := by linarith [hc.1]
    have hlc_pos : 0 < Real.log c := Real.log_pos (by linarith [hc.1])
    exact one_div_le_one_div_of_le (mul_pos hc_pos hlc_pos)
      (mul_le_mul hc_le (Real.log_le_log hc_pos hc_le) hlc_pos.le (by linarith))
  calc ∑ m ∈ Finset.Ioc A B, (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ))
      ≤ ∑ m ∈ Finset.Ioc A B, (F (m : ℝ) - F ((m - 1 : ℕ) : ℝ)) := Finset.sum_le_sum hstep
    _ = F (B : ℝ) - F (A : ℝ) := by
        have hbij : ∑ m ∈ Finset.Ioc A B, (F (m : ℝ) - F ((m - 1 : ℕ) : ℝ)) =
            ∑ k ∈ Finset.Ico A B, (F ((k + 1 : ℕ) : ℝ) - F (k : ℝ)) := by
          refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
          · intro m hm; rcases Finset.mem_Ioc.mp hm with ⟨h1, h2⟩; exact Finset.mem_Ico.mpr ⟨by lia, by lia⟩
          · intro m₁ hm₁ m₂ hm₂ heq; have h1 := (Finset.mem_Ioc.mp hm₁).1; have h2 := (Finset.mem_Ioc.mp hm₂).1; lia
          · intro k hk; rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩; exact ⟨k + 1, Finset.mem_Ioc.mpr ⟨by lia, by lia⟩, by lia⟩
          · intro m hm; have h1 := (Finset.mem_Ioc.mp hm).1; rw [Nat.sub_add_cancel (by lia)]
        rw [hbij, Finset.sum_Ico_eq_sum_range]
        have htele := Finset.sum_range_sub (fun j : ℕ => F ((A + j : ℕ) : ℝ)) (B - A)
        simp only [Nat.add_zero, Nat.add_sub_cancel' hAB, Nat.add_assoc] at htele ⊢
        exact htele
    _ = Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) := by dsimp [F]; rw [Real.log_div hlogB_pos.ne' hlogA_pos.ne']

private lemma sum_range_div_le_half {H : ℕ} (hH : 1 ≤ H) :
    ∑ j ∈ Finset.range H, ((j : ℝ) / (H : ℝ)) ≤ (H : ℝ) / 2 := by
  rw [← Finset.sum_div]
  have hgauss : ∑ j ∈ Finset.range H, (j : ℝ) = ((H : ℝ) * ((H : ℝ) - 1)) / 2 := by
    have hnat : 2 * (∑ j ∈ Finset.range H, j) = H * (H - 1) := by
      simpa [mul_comm] using Finset.sum_range_id_mul_two H
    have hR : (2 : ℝ) * ∑ j ∈ Finset.range H, (j : ℝ) = (H : ℝ) * ((H : ℝ) - 1) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hnat
      push_cast [Nat.cast_sub hH] at this
      exact this
    linarith
  rw [hgauss]
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

private lemma log_log_floor_sub_le {u : ℝ} (hu : 19 ≤ u) :
    |Real.log (Real.log ((Nat.floor (Real.exp u) : ℕ) : ℝ)) - Real.log u| ≤ 2 / (u * Real.exp u) := by
  set A : ℕ := Nat.floor (Real.exp u)
  have heu_gt : (178482300 : ℝ) < Real.exp u := lt_of_lt_of_le exp_19_gt_178482300 (Real.exp_le_exp.mpr hu)
  have hA_le : (A : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
  have hA_gt : Real.exp u - 1 < (A : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp u)]
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith)
  have h1 : Real.log (A : ℝ) ≤ u := by
    have := Real.log_le_log hA_pos hA_le; rwa [Real.log_exp] at this
  have h2 : Real.log (Real.log (A : ℝ)) ≤ Real.log u := Real.log_le_log hlogA_pos h1
  rw [abs_of_nonpos (by linarith)]
  have h3 : u - Real.log (A : ℝ) ≤ (10 / 9 : ℝ) / Real.exp u := by
    have hA9 : (9 / 10 : ℝ) * Real.exp u ≤ (A : ℝ) := by linarith
    have h4 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos u) hA_pos)
    rw [Real.log_div (Real.exp_pos u).ne' hA_pos.ne', Real.log_exp] at h4
    have h5 : Real.exp u / (A : ℝ) - 1 = (Real.exp u - (A : ℝ)) / (A : ℝ) := by field_simp [hA_pos.ne']
    have h6 : (Real.exp u - (A : ℝ)) / (A : ℝ) ≤ 1 / ((9 / 10 : ℝ) * Real.exp u) :=
      div_le_div₀ zero_le_one (by linarith) (by positivity) hA9
    linarith [show 1 / ((9 / 10 : ℝ) * Real.exp u) = (10 / 9 : ℝ) / Real.exp u by ring]
  have h4 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < u) hlogA_pos)
  rw [Real.log_div (by linarith) hlogA_pos.ne'] at h4
  have h5 : u / Real.log (A : ℝ) - 1 = (u - Real.log (A : ℝ)) / Real.log (A : ℝ) := by field_simp [hlogA_pos.ne']
  have hlogA9 : (9 / 10 : ℝ) * u ≤ Real.log (A : ℝ) := by
    have : (10 / 9 : ℝ) / Real.exp u ≤ 1 := by rw [div_le_one (Real.exp_pos u)]; linarith
    linarith
  have h6 : (u - Real.log (A : ℝ)) / Real.log (A : ℝ) ≤ ((10 / 9 : ℝ) / Real.exp u) / ((9 / 10 : ℝ) * u) :=
    div_le_div₀ (by positivity) h3 (by positivity) hlogA9
  have h7 : ((10 / 9 : ℝ) / Real.exp u) / ((9 / 10 : ℝ) * u) ≤ 2 / (u * Real.exp u) := by
    rw [show ((10 / 9 : ℝ) / Real.exp u) / ((9 / 10 : ℝ) * u) = (100 / 81 : ℝ) / (u * Real.exp u) by ring]
    exact div_le_div_of_nonneg_right (by norm_num) (mul_pos (by linarith) (Real.exp_pos u)).le
  linarith

set_option maxHeartbeats 600000 in
/-- Sharp pure-GRH upper bound on `∑_{p ∈ (A, B]} 1/p` for `A ≥ 178,000,000` (`e^{19} ≈ 1.7848e8`). -/
private lemma sum_primesIoc_inv_le_sharp_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) {A B : ℕ}
    (hA : 178000000 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ primesIoc A B, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) +
        (12 / 10 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) +
        (12 / 10 : ℝ) / ((B : ℝ) ^ (1 / 4 : ℝ) * Real.log (B : ℝ)) := by
  rcases eq_or_lt_of_le hAB with rfl | hlt
  · have hlogA : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by lia))
    simp only [primesIoc, Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty,
      div_self hlogA.ne', Real.log_one, zero_add]
    positivity
  set A1 : ℕ := A + 1
  have hA1_le_B : A1 ≤ B := by lia
  set H1 : ℕ := Nat.floor ((11 / 10 : ℝ) * (A1 : ℝ) ^ (3 / 4 : ℝ))
  set H2 : ℕ := Nat.floor ((11 / 10 : ℝ) * (B : ℝ) ^ (3 / 4 : ℝ))
  have hA_ge : (178000000 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hA1_ge : (178000001 : ℝ) ≤ (A1 : ℝ) := by exact_mod_cast (show 178000001 ≤ A1 by lia)
  have hB_ge : (178000001 : ℝ) ≤ (B : ℝ) := hA1_ge.trans (by exact_mod_cast hA1_le_B)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
  have hA1_pos : (0 : ℝ) < (A1 : ℝ) := by linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
  have hH1_bounds : (109 / 100 : ℝ) * (A1 : ℝ) ^ (3 / 4 : ℝ) ≤ (H1 : ℝ) ∧
      (H1 : ℝ) ≤ (11 / 10 : ℝ) * (A1 : ℝ) ^ (3 / 4 : ℝ) := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ (11 / 10 : ℝ) * (A1 : ℝ) ^ (3 / 4 : ℝ))
    have hlt := Nat.lt_floor_add_one ((11 / 10 : ℝ) * (A1 : ℝ) ^ (3 / 4 : ℝ))
    have h34 := rpow_three_quarters_ge_1500000 (by linarith : (178000000 : ℝ) ≤ (A1 : ℝ))
    exact ⟨by dsimp [H1]; linarith, by dsimp [H1]; exact hfl⟩
  have hH2_bounds : (109 / 100 : ℝ) * (B : ℝ) ^ (3 / 4 : ℝ) ≤ (H2 : ℝ) ∧
      (H2 : ℝ) ≤ (11 / 10 : ℝ) * (B : ℝ) ^ (3 / 4 : ℝ) := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ (11 / 10 : ℝ) * (B : ℝ) ^ (3 / 4 : ℝ))
    have hlt := Nat.lt_floor_add_one ((11 / 10 : ℝ) * (B : ℝ) ^ (3 / 4 : ℝ))
    have h34 := rpow_three_quarters_ge_1500000 (by linarith : (178000000 : ℝ) ≤ (B : ℝ))
    exact ⟨by dsimp [H2]; linarith, by dsimp [H2]; exact hfl⟩
  have hH1_pos : 1 ≤ H1 := by
    have h34 := rpow_three_quarters_ge_1500000 (by linarith : (178000000 : ℝ) ≤ (A1 : ℝ))
    exact_mod_cast (show (1 : ℝ) ≤ (H1 : ℝ) by linarith [hH1_bounds.1])
  have hH2_pos : 1 ≤ H2 := by
    have h34 := rpow_three_quarters_ge_1500000 (by linarith : (178000000 : ℝ) ≤ (B : ℝ))
    exact_mod_cast (show (1 : ℝ) ≤ (H2 : ℝ) by linarith [hH2_bounds.1])
  have hH1_le_frac : (H1 : ℝ) ≤ (1 / 100 : ℝ) * (A1 : ℝ) := by
    linarith [hH1_bounds.2, rpow_three_quarters_le_frac (by linarith : (178000000 : ℝ) ≤ (A1 : ℝ))]
  have hH2_le_frac : (H2 : ℝ) ≤ (1 / 100 : ℝ) * (B : ℝ) := by
    linarith [hH2_bounds.2, rpow_three_quarters_le_frac (by linarith : (178000000 : ℝ) ≤ (B : ℝ))]
  have hH1_lt : H1 < A1 := by exact_mod_cast (show (H1 : ℝ) < (A1 : ℝ) by linarith)
  set A₀ : ℕ := A1 - H1
  set B₁ : ℕ := B + H2
  have hA0_lt : A₀ < A1 := by dsimp [A₀]; lia
  have hB_lt : B < B₁ := by dsimp [B₁]; lia
  have hA0_sub : A1 - A₀ = H1 := by dsimp [A₀]; lia
  have hB1_sub : B₁ - B = H2 := by dsimp [B₁]; lia
  have hA0_ge99 : (99 / 100 : ℝ) * (A1 : ℝ) ≤ (A₀ : ℝ) := by
    dsimp [A₀]; rw [Nat.cast_sub hH1_lt.le]; linarith
  have hA0_ge17e7 : (175000000 : ℝ) ≤ (A₀ : ℝ) := by linarith
  have hA0_pos : (0 : ℝ) < (A₀ : ℝ) := by linarith
  have hA0_ge10 : 10 ≤ A₀ := by exact_mod_cast (show (10 : ℝ) ≤ (A₀ : ℝ) by linarith)
  have hexp11 : Real.exp 11 ≤ ((A₀ - 1 : ℕ) : ℝ) := by
    have he11 := exp_11_le_60000
    rw [Nat.cast_sub (by lia), Nat.cast_one]; linarith only [he11, hA0_ge17e7]
  -- Step 1: Prime sum ≤ trapezoid von Mangoldt sum
  let τ := trapezoidWeight A₀ A1 B B₁
  have hprime_le_trap : ∑ p ∈ primesIoc A B, (1 : ℝ) / (p : ℝ) ≤
      ∑ m ∈ Finset.Icc A₀ B₁, τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) := by
    have hsub : primesIoc A B ⊆ Finset.Icc A₀ B₁ := by
      intro p hp; rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1 with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨by lia, by lia⟩
    calc ∑ p ∈ primesIoc A B, (1 : ℝ) / (p : ℝ)
        = ∑ p ∈ primesIoc A B, τ p * (ArithmeticFunction.vonMangoldt p / ((p : ℝ) * Real.log (p : ℝ))) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
          rcases Finset.mem_Ioc.mp hI with ⟨hpA, hpB⟩
          have hτ1 : τ p = 1 := trapezoidWeight_eq_one hA0_lt (by lia) hpB
          rw [hτ1, one_mul, ArithmeticFunction.vonMangoldt_apply_prime hpr]
          have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
          have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
          field_simp [hlp, hp0]
      _ ≤ ∑ m ∈ Finset.Icc A₀ B₁, τ m * (ArithmeticFunction.vonMangoldt m / ((m : ℝ) * Real.log (m : ℝ))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_
          have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by have := (Finset.mem_Icc.mp hm).1; lia)
          exact mul_nonneg (trapezoidWeight_bounds hA0_lt hA1_le_B hB_lt m).1
            (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))))
  -- Step 2: Bound the main term `∑ τ(m) / (m log m)` by `log(log B / log A) + ramp overshoots`
  have hmain_le : ∑ m ∈ Finset.Icc A₀ B₁, τ m / ((m : ℝ) * Real.log (m : ℝ)) ≤
      Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) +
        ((H1 : ℝ) / (2 * (A₀ : ℝ))) / Real.log ((A₀ - 1 : ℕ) : ℝ) +
        ((H2 : ℝ) / (2 * (B : ℝ))) / Real.log (B : ℝ) +
        1 / ((A₀ : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ)) := by
    have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith)
    have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by linarith)
    have hlogA0m1_pos : 0 < Real.log ((A₀ - 1 : ℕ) : ℝ) :=
      Real.log_pos (by rw [Nat.cast_sub (by lia), Nat.cast_one]; linarith)
    -- Split `Finset.Icc A₀ B₁` into left ramp `Ioo A₀ A1`, middle `Icc A1 B = Ioc A B`, right ramp `Ioo B B₁`
    have hpart : ∑ m ∈ Finset.Icc A₀ B₁, τ m / ((m : ℝ) * Real.log (m : ℝ)) =
        (∑ m ∈ Finset.Ioo A₀ A1, τ m / ((m : ℝ) * Real.log (m : ℝ))) +
        (∑ m ∈ Finset.Ioc A B, (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ))) +
        (∑ m ∈ Finset.Ioo B B₁, τ m / ((m : ℝ) * Real.log (m : ℝ))) := by
      have h1' : Finset.Icc A₀ B₁ = {A₀} ∪ (Finset.Ioo A₀ A1 ∪ (Finset.Ioc A B ∪ (Finset.Ioo B B₁ ∪ {B₁}))) := by
        ext m; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioo, Finset.mem_Ioc,
          Finset.mem_singleton]; lia
      rw [h1']
      rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro m hm; simp only [Finset.mem_singleton] at hm; subst hm; simp only [Finset.mem_union, Finset.mem_Ioo, Finset.mem_Ioc, Finset.mem_singleton]; lia)]
      rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro m hm; simp only [Finset.mem_Ioo] at hm; simp only [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Ioo, Finset.mem_singleton]; lia)]
      rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro m hm; simp only [Finset.mem_Ioc] at hm; simp only [Finset.mem_union, Finset.mem_Ioo, Finset.mem_singleton]; lia)]
      rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro m hm; simp only [Finset.mem_Ioo] at hm; simp only [Finset.mem_singleton]; lia)]
      have h0A : τ A₀ / ((A₀ : ℝ) * Real.log (A₀ : ℝ)) = 0 := by dsimp [τ]; rw [trapezoidWeight_zero_of_le le_rfl, zero_div]
      have h0B : τ B₁ / ((B₁ : ℝ) * Real.log (B₁ : ℝ)) = 0 := by dsimp [τ]; rw [trapezoidWeight_zero_of_ge hA0_lt hA1_le_B hB_lt le_rfl, zero_div]
      have hmid : ∑ m ∈ Finset.Ioc A B, τ m / ((m : ℝ) * Real.log (m : ℝ)) =
          ∑ m ∈ Finset.Ioc A B, (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        dsimp [τ]
        rw [trapezoidWeight_eq_one hA0_lt (by have := (Finset.mem_Ioc.mp hm).1; lia) (Finset.mem_Ioc.mp hm).2]
      simp only [Finset.sum_singleton, h0A, h0B, zero_add, add_zero, hmid]
      ring
    rw [hpart]
    -- Middle sum `∑_{m ∈ Ioc A B} 1/(m log m) ≤ log(log B / log A)`:
    have hmid_ub : ∑ m ∈ Finset.Ioc A B, (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) ≤
        Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) :=
      sum_Ioc_invNLogSh_le_log_log (by lia) hAB
    -- Left ramp sum: `∑_{m ∈ Ioo A₀ A1} τ(m)/(m log m) ≤ H1 / (2 A₀ log(A₀ - 1))`
    have hL_ub : ∑ m ∈ Finset.Ioo A₀ A1, τ m / ((m : ℝ) * Real.log (m : ℝ)) ≤
        ((H1 : ℝ) / (2 * (A₀ : ℝ))) / Real.log ((A₀ - 1 : ℕ) : ℝ) := by
      have h1' : ∑ m ∈ Finset.Ioo A₀ A1, τ m / ((m : ℝ) * Real.log (m : ℝ)) ≤
          (1 / ((A₀ : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ))) * ∑ m ∈ Finset.Ioo A₀ A1, τ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm => ?_
        have hmA0 : A₀ < m := (Finset.mem_Ioo.mp hm).1
        have hτ_nn : 0 ≤ τ m := (trapezoidWeight_bounds hA0_lt hA1_le_B hB_lt m).1
        have hinv : 1 / ((m : ℝ) * Real.log (m : ℝ)) ≤ 1 / ((A₀ : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos hA0_pos hlogA0m1_pos)
            (mul_le_mul (by exact_mod_cast hmA0.le)
              (Real.log_le_log (by exact_mod_cast (show 0 < A₀ - 1 by lia))
                (by exact_mod_cast (show A₀ - 1 ≤ m by lia))) hlogA0m1_pos.le (by positivity))
        calc τ m / ((m : ℝ) * Real.log (m : ℝ))
            = (1 / ((m : ℝ) * Real.log (m : ℝ))) * τ m := by ring
          _ ≤ (1 / ((A₀ : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ))) * τ m :=
              mul_le_mul_of_nonneg_right hinv hτ_nn
      have hsum_τ : ∑ m ∈ Finset.Ioo A₀ A1, τ m ≤ (H1 : ℝ) / 2 := by
        have hbij : ∑ m ∈ Finset.Ioo A₀ A1, τ m = ∑ j ∈ Finset.range H1, ((j : ℝ) / (H1 : ℝ)) := by
          have h1'' : ∑ j ∈ Finset.range H1, ((j : ℝ) / (H1 : ℝ)) =
              ∑ j ∈ Finset.Ioo 0 H1, ((j : ℝ) / (H1 : ℝ)) := by
            have hsub : Finset.Ioo 0 H1 ⊆ Finset.range H1 := fun j hj => Finset.mem_range.mpr (Finset.mem_Ioo.mp hj).2
            refine (Finset.sum_subset_zero_on_sdiff hsub (fun j hj => ?_) (fun _ _ => rfl)).symm
            rcases Finset.mem_sdiff.mp hj with ⟨h1j, h2j⟩
            have hj0 : j = 0 := by by_contra hne; exact h2j (Finset.mem_Ioo.mpr ⟨by lia, Finset.mem_range.mp h1j⟩)
            subst hj0; simp
          rw [h1'']
          refine Finset.sum_bij (fun m _ => m - A₀) ?_ ?_ ?_ ?_
          · intro m hm; rcases Finset.mem_Ioo.mp hm with ⟨h1m, h2m⟩; exact Finset.mem_Ioo.mpr ⟨by lia, by lia⟩
          · intro m₁ hm₁ m₂ hm₂ heq; have h1m := (Finset.mem_Ioo.mp hm₁).1; have h2m := (Finset.mem_Ioo.mp hm₂).1; lia
          · intro j hj; rcases Finset.mem_Ioo.mp hj with ⟨h1j, h2j⟩; exact ⟨A₀ + j, Finset.mem_Ioo.mpr ⟨by lia, by lia⟩, by lia⟩
          · intro m hm; rcases Finset.mem_Ioo.mp hm with ⟨h1m, h2m⟩
            dsimp [τ]; unfold trapezoidWeight
            simp only [show ¬ m ≤ A₀ by lia, h2m, ↓reduceIte, hA0_sub]
        rw [hbij]; exact sum_range_div_le_half hH1_pos
      calc ∑ m ∈ Finset.Ioo A₀ A1, τ m / ((m : ℝ) * Real.log (m : ℝ))
          ≤ (1 / ((A₀ : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ))) * ((H1 : ℝ) / 2) :=
            h1'.trans (mul_le_mul_of_nonneg_left hsum_τ (by positivity))
        _ = ((H1 : ℝ) / (2 * (A₀ : ℝ))) / Real.log ((A₀ - 1 : ℕ) : ℝ) := by ring
    -- Right ramp sum: `∑_{m ∈ Ioo B B₁} τ(m)/(m log m) ≤ H2 / (2 * B * log B)`
    have hR_ub : ∑ m ∈ Finset.Ioo B B₁, τ m / ((m : ℝ) * Real.log (m : ℝ)) ≤
        ((H2 : ℝ) / (2 * (B : ℝ))) / Real.log (B : ℝ) := by
      have h1' : ∑ m ∈ Finset.Ioo B B₁, τ m / ((m : ℝ) * Real.log (m : ℝ)) ≤
          (1 / ((B : ℝ) * Real.log (B : ℝ))) * ∑ m ∈ Finset.Ioo B B₁, τ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm => ?_
        have hmB : B < m := (Finset.mem_Ioo.mp hm).1
        have hτ_nn : 0 ≤ τ m := (trapezoidWeight_bounds hA0_lt hA1_le_B hB_lt m).1
        have hinv : 1 / ((m : ℝ) * Real.log (m : ℝ)) ≤ 1 / ((B : ℝ) * Real.log (B : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos hB_pos hlogB_pos)
            (mul_le_mul (by exact_mod_cast hmB.le)
              (Real.log_le_log hB_pos (by exact_mod_cast hmB.le)) hlogB_pos.le (by positivity))
        calc τ m / ((m : ℝ) * Real.log (m : ℝ))
            = (1 / ((m : ℝ) * Real.log (m : ℝ))) * τ m := by ring
          _ ≤ (1 / ((B : ℝ) * Real.log (B : ℝ))) * τ m :=
              mul_le_mul_of_nonneg_right hinv hτ_nn
      have hsum_τ : ∑ m ∈ Finset.Ioo B B₁, τ m ≤ (H2 : ℝ) / 2 := by
        have hbij : ∑ m ∈ Finset.Ioo B B₁, τ m = ∑ j ∈ Finset.range H2, ((j : ℝ) / (H2 : ℝ)) := by
          have h1'' : ∑ j ∈ Finset.range H2, ((j : ℝ) / (H2 : ℝ)) =
              ∑ j ∈ Finset.Ioo 0 H2, ((j : ℝ) / (H2 : ℝ)) := by
            have hsub : Finset.Ioo 0 H2 ⊆ Finset.range H2 := fun j hj => Finset.mem_range.mpr (Finset.mem_Ioo.mp hj).2
            refine (Finset.sum_subset_zero_on_sdiff hsub (fun j hj => ?_) (fun _ _ => rfl)).symm
            rcases Finset.mem_sdiff.mp hj with ⟨h1j, h2j⟩
            have hj0 : j = 0 := by by_contra hne; exact h2j (Finset.mem_Ioo.mpr ⟨by lia, Finset.mem_range.mp h1j⟩)
            subst hj0; simp
          rw [h1'']
          refine Finset.sum_bij (fun m _ => B₁ - m) ?_ ?_ ?_ ?_
          · intro m hm; rcases Finset.mem_Ioo.mp hm with ⟨h1m, h2m⟩; exact Finset.mem_Ioo.mpr ⟨by lia, by lia⟩
          · intro m₁ hm₁ m₂ hm₂ heq; have h1m := (Finset.mem_Ioo.mp hm₁).2; have h2m := (Finset.mem_Ioo.mp hm₂).2; lia
          · intro j hj; rcases Finset.mem_Ioo.mp hj with ⟨h1j, h2j⟩; exact ⟨B₁ - j, Finset.mem_Ioo.mpr ⟨by lia, by lia⟩, by lia⟩
          · intro m hm; rcases Finset.mem_Ioo.mp hm with ⟨h1m, h2m⟩
            dsimp [τ]; unfold trapezoidWeight
            simp only [show ¬ m ≤ A₀ by lia, show ¬ m < A1 by lia, show ¬ m ≤ B by lia, h2m, ↓reduceIte, hB1_sub]
        rw [hbij]; exact sum_range_div_le_half hH2_pos
      calc ∑ m ∈ Finset.Ioo B B₁, τ m / ((m : ℝ) * Real.log (m : ℝ))
          ≤ (1 / ((B : ℝ) * Real.log (B : ℝ))) * ((H2 : ℝ) / 2) :=
            h1'.trans (mul_le_mul_of_nonneg_left hsum_τ (by positivity))
        _ = ((H2 : ℝ) / (2 * (B : ℝ))) / Real.log (B : ℝ) := by ring
    have hpos_extra : 0 ≤ 1 / ((A₀ : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ)) := by positivity
    linarith
  -- Step 3: Combine with `abs_sum_trapezoid_vonMangoldt_sub_main_le_of_grh` and bound each term!
  have htrap := (abs_le.mp (abs_sum_trapezoid_vonMangoldt_sub_main_le_of_grh hGRH hA0_lt hA1_le_B hB_lt hexp11)).2
  have hlogA_ge18 : (18 : ℝ) ≤ Real.log (A : ℝ) := by
    simpa using Real.log_le_log (Real.exp_pos 18) (exp_18_le_178000000.trans hA_ge)
  have hlogB_ge18 : (18 : ℝ) ≤ Real.log (B : ℝ) := hlogA_ge18.trans (Real.log_le_log hA_pos (by exact_mod_cast hAB))
  have hlogA0m1_ge : (998 / 1000 : ℝ) * Real.log (A : ℝ) ≤ Real.log ((A₀ - 1 : ℕ) : ℝ) := by
    have hratio : (98 / 100 : ℝ) * (A : ℝ) ≤ ((A₀ - 1 : ℕ) : ℝ) := by
      have hA1_eq : (A1 : ℝ) = (A : ℝ) + 1 := by dsimp [A1]; push_cast; ring
      rw [Nat.cast_sub (by lia), Nat.cast_one]; linarith
    have hl := Real.log_le_log (by positivity) hratio
    rw [Real.log_mul (by norm_num) hA_pos.ne'] at hl
    have hlog98 : -(21 / 1000 : ℝ) ≤ Real.log (98 / 100 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 / 98 by norm_num)
      have hneg : Real.log (98 / 100 : ℝ) = -Real.log (100 / 98 : ℝ) := by rw [← Real.log_inv]; norm_num
      linarith
    linarith
  have hL0_pos : 0 < Real.log ((A₀ - 1 : ℕ) : ℝ) := by linarith
  have hA1_rpow : (A1 : ℝ) ^ (3 / 4 : ℝ) ≤ (1001 / 1000 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ) := by
    have h1' : (A1 : ℝ) ≤ (1001 / 1000 : ℝ) * (A : ℝ) := by
      have hA1_eq : (A1 : ℝ) = (A : ℝ) + 1 := by dsimp [A1]; push_cast; ring
      linarith
    have h2' := Real.rpow_le_rpow hA1_pos.le h1' (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [Real.mul_rpow (by norm_num) hA_pos.le] at h2'
    have h3' : (1001 / 1000 : ℝ) ^ (3 / 4 : ℝ) ≤ 1001 / 1000 := by
      refine rpow_le_of_pow_le_sh (n := 4) (by norm_num) (by norm_num) ?_
      rw [← Real.rpow_natCast ((1001 / 1000 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]; norm_num
    exact h2'.trans (mul_le_mul_of_nonneg_right h3' (Real.rpow_nonneg hA_pos.le _))
  have hE0_le : (3 / 10 : ℝ) / Real.sqrt (A₀ : ℝ) + 25 / (A₀ : ℝ) + 24 / ((A₀ : ℝ) * Real.sqrt (A₀ : ℝ)) ≤
      (304 / 1000 : ℝ) / Real.sqrt (A : ℝ) := by
    have h1' := grh_E_rel_le hA0_ge17e7
    have hs_ratio : (994 / 1000 : ℝ) * Real.sqrt (A : ℝ) ≤ Real.sqrt (A₀ : ℝ) := by
      have h99 : (99 / 100 : ℝ) * (A : ℝ) ≤ (A₀ : ℝ) := by
        have hA1_eq : (A1 : ℝ) = (A : ℝ) + 1 := by dsimp [A1]; push_cast; ring
        linarith
      have hsq := Real.sqrt_le_sqrt h99
      rw [Real.sqrt_mul (by norm_num)] at hsq
      have hc : (994 / 1000 : ℝ) ≤ Real.sqrt (99 / 100 : ℝ) := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      exact (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)).trans hsq
    calc (3 / 10 : ℝ) / Real.sqrt (A₀ : ℝ) + 25 / (A₀ : ℝ) + 24 / ((A₀ : ℝ) * Real.sqrt (A₀ : ℝ))
        ≤ (302 / 1000 : ℝ) / Real.sqrt (A₀ : ℝ) := h1'
      _ ≤ (302 / 1000 : ℝ) / ((994 / 1000 : ℝ) * Real.sqrt (A : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hs_ratio
      _ ≤ (304 / 1000 : ℝ) / Real.sqrt (A : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hA_pos)]
          linarith only [Real.sqrt_pos.mpr hA_pos]
  have hEB_le : (3 / 10 : ℝ) / Real.sqrt (B : ℝ) + 25 / (B : ℝ) + 24 / ((B : ℝ) * Real.sqrt (B : ℝ)) ≤
      (302 / 1000 : ℝ) / Real.sqrt (B : ℝ) := grh_E_rel_le (by linarith)
  have hAq_mul : (A : ℝ) ^ (1 / 4 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ) = (A : ℝ) := by
    rw [← Real.rpow_add hA_pos]; norm_num
  have hBq_mul : (B : ℝ) ^ (1 / 4 : ℝ) * (B : ℝ) ^ (3 / 4 : ℝ) = (B : ℝ) := by
    rw [← Real.rpow_add hB_pos]; norm_num
  have hAq_sqrt : (A : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (A : ℝ) = (A : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hA_pos]; norm_num
  have hBq_sqrt : (B : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB_pos]; norm_num
  set DA : ℝ := (A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)
  set DB : ℝ := (B : ℝ) ^ (1 / 4 : ℝ) * Real.log (B : ℝ)
  have hDA_pos : 0 < DA := mul_pos (Real.rpow_pos_of_pos hA_pos _) (by linarith)
  have hDB_pos : 0 < DB := mul_pos (Real.rpow_pos_of_pos hB_pos _) (by linarith)
  -- Bound each of the 8 terms on A and B:
  have ht1 : ((H1 : ℝ) / (2 * (A₀ : ℝ))) / Real.log ((A₀ - 1 : ℕ) : ℝ) ≤ (56 / 100 : ℝ) / DA := by
    rw [div_div, div_le_div_iff₀ (by positivity) hDA_pos]
    have hnum : (H1 : ℝ) * (A : ℝ) ^ (1 / 4 : ℝ) ≤ (1102 / 1000 : ℝ) * (A : ℝ) := by
      have h1' : (H1 : ℝ) ≤ (11 / 10 : ℝ) * ((1001 / 1000 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ)) :=
        hH1_bounds.2.trans (mul_le_mul_of_nonneg_left hA1_rpow (by norm_num))
      have h2' := mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hA_pos.le (1 / 4 : ℝ))
      have hcomm : (11 / 10 : ℝ) * ((1001 / 1000 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ)) * (A : ℝ) ^ (1 / 4 : ℝ) =
          (11011 / 10000 : ℝ) * ((A : ℝ) ^ (1 / 4 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ)) := by ring
      rw [hcomm, hAq_mul] at h2'; linarith
    have hden : (99 / 100 : ℝ) * (A : ℝ) ≤ (A₀ : ℝ) := by
      have hA1_eq : (A1 : ℝ) = (A : ℝ) + 1 := by dsimp [A1]; push_cast; ring
      linarith
    have hprod_den : (99 / 100 : ℝ) * (998 / 1000 : ℝ) * ((A : ℝ) * Real.log (A : ℝ)) ≤
        (A₀ : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ) := by
      have hm := mul_le_mul hden hlogA0m1_ge (by positivity) hA0_pos.le
      linarith
    dsimp [DA]
    have hmulL : (H1 : ℝ) * ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) =
        ((H1 : ℝ) * (A : ℝ) ^ (1 / 4 : ℝ)) * Real.log (A : ℝ) := by ring
    rw [hmulL]
    have hlogA_pos' : (0 : ℝ) < Real.log (A : ℝ) := by linarith only [hlogA_ge18]
    nlinarith only [hnum, hprod_den, hlogA_pos']
  have ht2 : ((H2 : ℝ) / (2 * (B : ℝ))) / Real.log (B : ℝ) ≤ (55 / 100 : ℝ) / DB := by
    rw [div_div, div_le_div_iff₀ (by positivity) hDB_pos]
    dsimp [DB]
    have h1' := mul_le_mul_of_nonneg_right hH2_bounds.2 (Real.rpow_nonneg hB_pos.le (1 / 4 : ℝ))
    have hcomm : (11 / 10 : ℝ) * (B : ℝ) ^ (3 / 4 : ℝ) * (B : ℝ) ^ (1 / 4 : ℝ) =
        (11 / 10 : ℝ) * ((B : ℝ) ^ (1 / 4 : ℝ) * (B : ℝ) ^ (3 / 4 : ℝ)) := by ring
    rw [hcomm, hBq_mul] at h1'
    have hlogB_pos' : (0 : ℝ) < Real.log (B : ℝ) := by linarith only [hlogB_ge18]
    nlinarith only [h1', hlogB_pos']
  have ht3 : 1 / ((A₀ : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ)) ≤ (1 / 100 : ℝ) / DA := by
    rw [div_le_div_iff₀ (by positivity) hDA_pos]
    have hq_le : (A : ℝ) ^ (1 / 4 : ℝ) ≤ (1 / 1000 : ℝ) * (A : ℝ) := by
      have h34 := rpow_three_quarters_ge_1500000 hA_ge
      nlinarith only [h34, hAq_mul, Real.rpow_pos_of_pos hA_pos (1 / 4 : ℝ)]
    have hden : (99 / 100 : ℝ) * (998 / 1000 : ℝ) * ((A : ℝ) * Real.log (A : ℝ)) ≤
        (A₀ : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ) := by
      have h99 : (99 / 100 : ℝ) * (A : ℝ) ≤ (A₀ : ℝ) := by
        have hA1_eq : (A1 : ℝ) = (A : ℝ) + 1 := by dsimp [A1]; push_cast; ring
        linarith
      linarith [mul_le_mul h99 hlogA0m1_ge (by positivity) hA0_pos.le]
    have hlogA_pos' : (0 : ℝ) < Real.log (A : ℝ) := by linarith only [hlogA_ge18]
    dsimp [DA]; nlinarith only [hq_le, hden, hlogA_pos']
  have ht4 : ((3 / 10 : ℝ) / Real.sqrt (A₀ : ℝ) + 25 / (A₀ : ℝ) + 24 / ((A₀ : ℝ) * Real.sqrt (A₀ : ℝ))) *
      (((A₀ : ℝ) + (A1 : ℝ)) / (((A1 - A₀ : ℕ) : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ))) ≤ (57 / 100 : ℝ) / DA := by
    rw [hA0_sub]
    have hsumA : (A₀ : ℝ) + (A1 : ℝ) ≤ (2001 / 1000 : ℝ) * (A : ℝ) := by
      have hA1_eq : (A1 : ℝ) = (A : ℝ) + 1 := by dsimp [A1]; push_cast; ring
      have hA0_le : (A₀ : ℝ) ≤ (A1 : ℝ) := by exact_mod_cast hA0_lt.le
      linarith
    have hH1_loA : (109 / 100 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ) ≤ (H1 : ℝ) :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA_pos.le (by exact_mod_cast (show A ≤ A1 by lia)) (by norm_num))
        (by norm_num)).trans hH1_bounds.1
    have hprod_ge : (109 / 100 : ℝ) * (998 / 1000 : ℝ) * ((A : ℝ) ^ (3 / 4 : ℝ) * Real.log (A : ℝ)) ≤
        (H1 : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ) := by
      linarith [mul_le_mul hH1_loA hlogA0m1_ge (by positivity) (Nat.cast_nonneg H1)]
    have hfrac : ((A₀ : ℝ) + (A1 : ℝ)) / ((H1 : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ)) ≤
        ((2001 / 1000 : ℝ) * (A : ℝ)) / ((109 / 100 : ℝ) * (998 / 1000 : ℝ) * ((A : ℝ) ^ (3 / 4 : ℝ) * Real.log (A : ℝ))) :=
      div_le_div₀ (by positivity) hsumA (by positivity) hprod_ge
    calc _ ≤ ((304 / 1000 : ℝ) / Real.sqrt (A : ℝ)) *
            (((2001 / 1000 : ℝ) * (A : ℝ)) / ((109 / 100 : ℝ) * (998 / 1000 : ℝ) * ((A : ℝ) ^ (3 / 4 : ℝ) * Real.log (A : ℝ)))) :=
          mul_le_mul hE0_le hfrac (by positivity) (by positivity)
      _ = ((304 / 1000 : ℝ) * (2001 / 1000 : ℝ) / ((109 / 100 : ℝ) * (998 / 1000 : ℝ))) / DA := by
          dsimp [DA]
          have hA_mul : (A : ℝ) * (A : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (A : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hA_pos.le (by norm_num), ← Real.rpow_add hA_pos]; norm_num
          have hs_ne : Real.sqrt (A : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
          have hq_ne : (A : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hA_pos _).ne'
          have h3_ne : (A : ℝ) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hA_pos _).ne'
          have hl_ne : Real.log (A : ℝ) ≠ 0 := by linarith
          field_simp [hs_ne, hq_ne, h3_ne, hl_ne]
          exact hA_mul
      _ ≤ (57 / 100 : ℝ) / DA := div_le_div_of_nonneg_right (by norm_num) hDA_pos.le
  have ht5 : ((3 / 10 : ℝ) / Real.sqrt (B : ℝ) + 25 / (B : ℝ) + 24 / ((B : ℝ) * Real.sqrt (B : ℝ))) *
      (((B : ℝ) + (B₁ : ℝ)) / (((B₁ - B : ℕ) : ℝ) * Real.log (B : ℝ))) ≤ (57 / 100 : ℝ) / DB := by
    rw [hB1_sub]
    have hsumB : (B : ℝ) + (B₁ : ℝ) ≤ (201 / 100 : ℝ) * (B : ℝ) := by
      have hB1_eq : (B₁ : ℝ) = (B : ℝ) + (H2 : ℝ) := by dsimp [B₁]; push_cast; ring
      linarith
    have hfrac : ((B : ℝ) + (B₁ : ℝ)) / ((H2 : ℝ) * Real.log (B : ℝ)) ≤
        ((201 / 100 : ℝ) * (B : ℝ)) / ((109 / 100 : ℝ) * (B : ℝ) ^ (3 / 4 : ℝ) * Real.log (B : ℝ)) :=
      div_le_div₀ (by positivity) hsumB (by positivity)
        (mul_le_mul_of_nonneg_right hH2_bounds.1 (by linarith))
    calc _ ≤ ((302 / 1000 : ℝ) / Real.sqrt (B : ℝ)) *
            (((201 / 100 : ℝ) * (B : ℝ)) / ((109 / 100 : ℝ) * (B : ℝ) ^ (3 / 4 : ℝ) * Real.log (B : ℝ))) :=
          mul_le_mul hEB_le hfrac (by positivity) (by positivity)
      _ = ((302 / 1000 : ℝ) * (201 / 100 : ℝ) / (109 / 100 : ℝ)) / DB := by
          dsimp [DB]
          have hB_mul : (B : ℝ) * (B : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (B : ℝ) * (B : ℝ) ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hB_pos.le (by norm_num), ← Real.rpow_add hB_pos]; norm_num
          have hs_ne : Real.sqrt (B : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
          have hq_ne : (B : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hB_pos _).ne'
          have h3_ne : (B : ℝ) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hB_pos _).ne'
          have hl_ne : Real.log (B : ℝ) ≠ 0 := by linarith
          field_simp [hs_ne, hq_ne, h3_ne, hl_ne]
          exact hB_mul
      _ ≤ (57 / 100 : ℝ) / DB := div_le_div_of_nonneg_right (by norm_num) hDB_pos.le
  have ht6 : (4 * ((A1 : ℝ) / (A₀ : ℝ)) *
      ((3 / 10 : ℝ) / Real.sqrt (A₀ : ℝ) + 25 / (A₀ : ℝ) + 24 / ((A₀ : ℝ) * Real.sqrt (A₀ : ℝ)))) /
      Real.log ((A₀ - 1 : ℕ) : ℝ) ≤ (2 / 100 : ℝ) / DA := by
    have hrat : (A1 : ℝ) / (A₀ : ℝ) ≤ 102 / 100 := by rw [div_le_iff₀ hA0_pos]; linarith
    have hqA := rpow_quarter_ge_115 hA_ge
    have hsqA : Real.sqrt (A : ℝ) = (A : ℝ) ^ (1 / 4 : ℝ) * (A : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hA_pos]; norm_num
    have hnum : 4 * ((A1 : ℝ) / (A₀ : ℝ)) *
        ((3 / 10 : ℝ) / Real.sqrt (A₀ : ℝ) + 25 / (A₀ : ℝ) + 24 / ((A₀ : ℝ) * Real.sqrt (A₀ : ℝ))) ≤
        (13 / 10 : ℝ) / Real.sqrt (A : ℝ) := by
      calc _ ≤ 4 * (102 / 100 : ℝ) * ((304 / 1000 : ℝ) / Real.sqrt (A : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrat (by norm_num)) hE0_le (by positivity) (by norm_num)
        _ = (4 * (102 / 100) * (304 / 1000) : ℝ) / Real.sqrt (A : ℝ) := by ring
        _ ≤ (13 / 10 : ℝ) / Real.sqrt (A : ℝ) := div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    calc _ ≤ ((13 / 10 : ℝ) / Real.sqrt (A : ℝ)) / ((998 / 1000 : ℝ) * Real.log (A : ℝ)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hlogA0m1_ge
      _ ≤ (2 / 100 : ℝ) / DA := by
          rw [div_div, div_le_div_iff₀ (by positivity) hDA_pos]
          have hlogA_pos' : (0 : ℝ) < Real.log (A : ℝ) := by linarith only [hlogA_ge18]
          have hql : (0 : ℝ) < (A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) :=
            mul_pos (Real.rpow_pos_of_pos hA_pos (1 / 4 : ℝ)) hlogA_pos'
          dsimp [DA]; rw [hsqA]
          nlinarith only [hqA, hql]
  have ht7 : (4 * ((B₁ : ℝ) / (B : ℝ)) *
      ((3 / 10 : ℝ) / Real.sqrt (B : ℝ) + 25 / (B : ℝ) + 24 / ((B : ℝ) * Real.sqrt (B : ℝ)))) /
      Real.log (B : ℝ) ≤ (2 / 100 : ℝ) / DB := by
    have hrat : (B₁ : ℝ) / (B : ℝ) ≤ 102 / 100 := by
      have hB1_eq : (B₁ : ℝ) = (B : ℝ) + (H2 : ℝ) := by dsimp [B₁]; push_cast; ring
      rw [div_le_iff₀ hB_pos]; linarith
    have hqB := rpow_quarter_ge_115 (by linarith : (178000000 : ℝ) ≤ (B : ℝ))
    have hsqB : Real.sqrt (B : ℝ) = (B : ℝ) ^ (1 / 4 : ℝ) * (B : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB_pos]; norm_num
    have hnum : 4 * ((B₁ : ℝ) / (B : ℝ)) *
        ((3 / 10 : ℝ) / Real.sqrt (B : ℝ) + 25 / (B : ℝ) + 24 / ((B : ℝ) * Real.sqrt (B : ℝ))) ≤
        (13 / 10 : ℝ) / Real.sqrt (B : ℝ) := by
      calc _ ≤ 4 * (102 / 100 : ℝ) * ((302 / 1000 : ℝ) / Real.sqrt (B : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrat (by norm_num)) hEB_le (by positivity) (by norm_num)
        _ = (4 * (102 / 100) * (302 / 1000) : ℝ) / Real.sqrt (B : ℝ) := by ring
        _ ≤ (13 / 10 : ℝ) / Real.sqrt (B : ℝ) := div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    calc _ ≤ ((13 / 10 : ℝ) / Real.sqrt (B : ℝ)) / Real.log (B : ℝ) :=
          div_le_div_of_nonneg_right hnum (by linarith)
      _ ≤ (2 / 100 : ℝ) / DB := by
          rw [div_div, div_le_div_iff₀ (by positivity) hDB_pos]
          have hlogB_pos' : (0 : ℝ) < Real.log (B : ℝ) := by linarith only [hlogB_ge18]
          have hql : (0 : ℝ) < (B : ℝ) ^ (1 / 4 : ℝ) * Real.log (B : ℝ) :=
            mul_pos (Real.rpow_pos_of_pos hB_pos (1 / 4 : ℝ)) hlogB_pos'
          dsimp [DB]; rw [hsqB]
          nlinarith only [hqB, hql]
  have ht8 : (6 * ((3 / 10 : ℝ) + 25 / Real.sqrt (A₀ : ℝ) + 24 / (A₀ : ℝ))) /
      (Real.sqrt ((A₀ - 2 : ℕ) : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ)) ≤ (4 / 100 : ℝ) / DA := by
    have hC_le : 6 * ((3 / 10 : ℝ) + 25 / Real.sqrt (A₀ : ℝ) + 24 / (A₀ : ℝ)) ≤ 182 / 100 := by
      have hs : (13200 : ℝ) ≤ Real.sqrt (A₀ : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hA0_pos.le]; linarith only [hA0_ge17e7]
      have h1' : 25 / Real.sqrt (A₀ : ℝ) ≤ 2 / 1000 := by rw [div_le_iff₀ (by linarith)]; linarith
      have h2' : 24 / (A₀ : ℝ) ≤ 1 / 1000 := by rw [div_le_iff₀ hA0_pos]; linarith
      linarith
    have hs2_ge : (98 / 100 : ℝ) * Real.sqrt (A : ℝ) ≤ Real.sqrt ((A₀ - 2 : ℕ) : ℝ) := by
      have h97 : (97 / 100 : ℝ) * (A : ℝ) ≤ ((A₀ - 2 : ℕ) : ℝ) := by
        have hA1_eq : (A1 : ℝ) = (A : ℝ) + 1 := by dsimp [A1]; push_cast; ring
        rw [Nat.cast_sub (by lia)]; push_cast; linarith
      have hsq := Real.sqrt_le_sqrt h97
      rw [Real.sqrt_mul (by norm_num)] at hsq
      have hc : (98 / 100 : ℝ) ≤ Real.sqrt (97 / 100 : ℝ) := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      exact (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)).trans hsq
    have hqA := rpow_quarter_ge_115 hA_ge
    have hsqA : Real.sqrt (A : ℝ) = (A : ℝ) ^ (1 / 4 : ℝ) * (A : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hA_pos]; norm_num
    have hden_ge : (98 / 100 : ℝ) * (998 / 1000 : ℝ) * (Real.sqrt (A : ℝ) * Real.log (A : ℝ)) ≤
        Real.sqrt ((A₀ - 2 : ℕ) : ℝ) * Real.log ((A₀ - 1 : ℕ) : ℝ) := by
      linarith [mul_le_mul hs2_ge hlogA0m1_ge (by positivity) (Real.sqrt_nonneg _)]
    calc _ ≤ (182 / 100 : ℝ) / ((98 / 100 : ℝ) * (998 / 1000 : ℝ) * (Real.sqrt (A : ℝ) * Real.log (A : ℝ))) :=
          div_le_div₀ (by norm_num) hC_le (by positivity) hden_ge
      _ ≤ (4 / 100 : ℝ) / DA := by
          rw [div_le_div_iff₀ (by positivity) hDA_pos]
          have hlogA_pos' : (0 : ℝ) < Real.log (A : ℝ) := by linarith only [hlogA_ge18]
          have hql : (0 : ℝ) < (A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) :=
            mul_pos (Real.rpow_pos_of_pos hA_pos (1 / 4 : ℝ)) hlogA_pos'
          dsimp [DA]; rw [hsqA]
          nlinarith only [hqA, hql]
  have hsumA_tot : (56 / 100 : ℝ) / DA + (1 / 100 : ℝ) / DA + (57 / 100 : ℝ) / DA +
      (2 / 100 : ℝ) / DA + (4 / 100 : ℝ) / DA = (12 / 10 : ℝ) / DA := by ring
  have hsumB_tot : (55 / 100 : ℝ) / DB + (57 / 100 : ℝ) / DB + (2 / 100 : ℝ) / DB ≤ (12 / 10 : ℝ) / DB := by
    rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hDB_pos.le
  linarith only [hprime_le_trap, hmain_le, htrap, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, hsumA_tot, hsumB_tot]

set_option maxHeartbeats 600000 in
/-- Sharp pure-GRH lower bound on `∑_{p ∈ (A, C]} 1/p` for wide intervals (`2 * A ≤ C`, `A ≥ 178,000,000`). -/
private lemma sum_primesIoc_inv_ge_wide_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) {A C : ℕ}
    (hA : 178000000 ≤ A) (hAC : 2 * A ≤ C) :
    Real.log (Real.log (C : ℝ) / Real.log (A : ℝ)) -
        (29 / 10 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) -
        (18 / 10 : ℝ) / ((C : ℝ) ^ (1 / 4 : ℝ) * Real.log (C : ℝ)) ≤
      ∑ p ∈ primesIoc A C, (1 : ℝ) / (p : ℝ) := by
  set H1 : ℕ := Nat.floor ((11 / 10 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ))
  set H2 : ℕ := Nat.floor ((11 / 10 : ℝ) * (C : ℝ) ^ (3 / 4 : ℝ))
  have hA_ge : (178000000 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hC_ge : (356000000 : ℝ) ≤ (C : ℝ) := by exact_mod_cast (show 356000000 ≤ C by lia)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
  have hC_pos : (0 : ℝ) < (C : ℝ) := by linarith
  have hH1_bounds : (109 / 100 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ) ≤ (H1 : ℝ) ∧
      (H1 : ℝ) ≤ (11 / 10 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ) := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ (11 / 10 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ))
    have hlt := Nat.lt_floor_add_one ((11 / 10 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ))
    have h34 := rpow_three_quarters_ge_1500000 hA_ge
    exact ⟨by dsimp [H1]; linarith, by dsimp [H1]; exact hfl⟩
  have hH2_bounds : (109 / 100 : ℝ) * (C : ℝ) ^ (3 / 4 : ℝ) ≤ (H2 : ℝ) ∧
      (H2 : ℝ) ≤ (11 / 10 : ℝ) * (C : ℝ) ^ (3 / 4 : ℝ) := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ (11 / 10 : ℝ) * (C : ℝ) ^ (3 / 4 : ℝ))
    have hlt := Nat.lt_floor_add_one ((11 / 10 : ℝ) * (C : ℝ) ^ (3 / 4 : ℝ))
    have h34 := rpow_three_quarters_ge_1500000 (by linarith : (178000000 : ℝ) ≤ (C : ℝ))
    exact ⟨by dsimp [H2]; linarith, by dsimp [H2]; exact hfl⟩
  have hH1_pos : 1 ≤ H1 := by
    have h34 := rpow_three_quarters_ge_1500000 hA_ge
    exact_mod_cast (show (1 : ℝ) ≤ (H1 : ℝ) by linarith [hH1_bounds.1])
  have hH2_pos : 1 ≤ H2 := by
    have h34 := rpow_three_quarters_ge_1500000 (by linarith : (178000000 : ℝ) ≤ (C : ℝ))
    exact_mod_cast (show (1 : ℝ) ≤ (H2 : ℝ) by linarith [hH2_bounds.1])
  have hH1_le_frac : (H1 : ℝ) ≤ (1 / 100 : ℝ) * (A : ℝ) := by linarith [hH1_bounds.2, rpow_three_quarters_le_frac hA_ge]
  have hH2_le_frac : (H2 : ℝ) ≤ (1 / 100 : ℝ) * (C : ℝ) := by linarith [hH2_bounds.2, rpow_three_quarters_le_frac (by linarith : (178000000 : ℝ) ≤ (C : ℝ))]
  set A₁ : ℕ := A + H1
  set C₀ : ℕ := C - H2
  have h1 : A < A₁ := by dsimp [A₁]; lia
  have h3 : C₀ < C := by
    have : (H2 : ℝ) < (C : ℝ) := by linarith
    have : H2 < C := by exact_mod_cast this
    dsimp [C₀]; lia
  have hC0_ge99 : (99 / 100 : ℝ) * (C : ℝ) ≤ (C₀ : ℝ) := by
    dsimp [C₀]; rw [Nat.cast_sub (by exact_mod_cast (show (H2 : ℝ) ≤ (C : ℝ) by linarith))]; linarith
  have hC0_pos : (0 : ℝ) < (C₀ : ℝ) := by linarith
  have h2 : A₁ ≤ C₀ := by
    have hAC_R : 2 * (A : ℝ) ≤ (C : ℝ) := by exact_mod_cast hAC
    have hA1_R : (A₁ : ℝ) ≤ (101 / 100 : ℝ) * (A : ℝ) := by dsimp [A₁]; push_cast; linarith
    exact_mod_cast (show (A₁ : ℝ) ≤ (C₀ : ℝ) by linarith)
  have hexp11 : Real.exp 11 ≤ ((A - 1 : ℕ) : ℝ) := by
    have he11 := exp_11_le_60000
    rw [Nat.cast_sub (by lia), Nat.cast_one]; linarith only [he11, hA_ge]
  let τ := trapezoidWeight A A₁ C₀ C
  have htrap_le_prime : ∑ p ∈ (Finset.Icc A C).filter Nat.Prime, τ p / (p : ℝ) ≤
      ∑ p ∈ primesIoc A C, (1 : ℝ) / (p : ℝ) := by
    have h1' : ∑ p ∈ (Finset.Icc A C).filter Nat.Prime, τ p / (p : ℝ) =
        ∑ p ∈ primesIoc A C, τ p / (p : ℝ) := by
      refine (Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)).symm
      · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp hI).1.le, (Finset.mem_Ioc.mp hI).2⟩, hpr⟩
      · intro p hp
        rcases Finset.mem_sdiff.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_filter.mp hp1 with ⟨hI, hpr⟩
        have hpA : p = A := by
          by_contra hne
          exact hp2 (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; lia, (Finset.mem_Icc.mp hI).2⟩, hpr⟩)
        subst hpA; dsimp [τ]; rw [trapezoidWeight_zero_of_le le_rfl, zero_div]
    rw [h1']
    refine Finset.sum_le_sum fun p _ => div_le_div_of_nonneg_right (trapezoidWeight_bounds h1 h2 h3 p).2 (Nat.cast_nonneg p)
  have hlogA_ge18 : (18 : ℝ) ≤ Real.log (A : ℝ) := by
    simpa using Real.log_le_log (Real.exp_pos 18) (exp_18_le_178000000.trans hA_ge)
  have hlogC_ge18 : (18 : ℝ) ≤ Real.log (C : ℝ) := hlogA_ge18.trans (Real.log_le_log hA_pos (by exact_mod_cast (show A ≤ C by lia)))
  have hlogA_pos : 0 < Real.log (A : ℝ) := by linarith
  have hlogC_pos : 0 < Real.log (C : ℝ) := by linarith
  have hlogAm1_ge : (998 / 1000 : ℝ) * Real.log (A : ℝ) ≤ Real.log ((A - 1 : ℕ) : ℝ) := by
    have hratio : (98 / 100 : ℝ) * (A : ℝ) ≤ ((A - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by lia), Nat.cast_one]; linarith
    have hl := Real.log_le_log (by positivity) hratio
    rw [Real.log_mul (by norm_num) hA_pos.ne'] at hl
    have hlog98 : -(21 / 1000 : ℝ) ≤ Real.log (98 / 100 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 / 98 by norm_num)
      have hneg : Real.log (98 / 100 : ℝ) = -Real.log (100 / 98 : ℝ) := by rw [← Real.log_inv]; norm_num
      linarith
    linarith
  have hlogC0_ge : (998 / 1000 : ℝ) * Real.log (C : ℝ) ≤ Real.log (C₀ : ℝ) := by
    have hl := Real.log_le_log (by positivity) hC0_ge99
    rw [Real.log_mul (by norm_num) hC_pos.ne'] at hl
    have hlog99 : -(11 / 1000 : ℝ) ≤ Real.log (99 / 100 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 / 99 by norm_num)
      have hneg : Real.log (99 / 100 : ℝ) = -Real.log (100 / 99 : ℝ) := by rw [← Real.log_inv]; norm_num
      linarith
    linarith
  have hlogC0_pos : 0 < Real.log (C₀ : ℝ) := by linarith
  have hmain_ge : Real.log (Real.log (C : ℝ) / Real.log (A : ℝ)) -
      ((H1 : ℝ) / (A : ℝ)) / Real.log (A : ℝ) -
      ((H2 : ℝ) / (C₀ : ℝ)) / Real.log (C₀ : ℝ) -
      1 / ((A : ℝ) * Real.log (A : ℝ)) ≤
      ∑ m ∈ Finset.Icc A C, τ m / ((m : ℝ) * Real.log (m : ℝ)) := by
    have hge_ioc := sum_Ioc_invNLogSh_ge_log_log (by lia : 3 ≤ A) (by lia : A ≤ C)
    have htau_eq_ioc : ∑ m ∈ Finset.Icc A C, τ m / ((m : ℝ) * Real.log (m : ℝ)) =
        ∑ m ∈ Finset.Ioc A C, τ m / ((m : ℝ) * Real.log (m : ℝ)) := by
      refine (Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)).symm
      · intro m hm; rcases Finset.mem_Ioc.mp hm with ⟨h1m, h2m⟩; exact Finset.mem_Icc.mpr ⟨h1m.le, h2m⟩
      · intro m hm; rcases Finset.mem_sdiff.mp hm with ⟨h1m, h2m⟩
        have hmA : m = A := by
          by_contra hne; exact h2m (Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp h1m).1; lia, (Finset.mem_Icc.mp h1m).2⟩)
        subst hmA; dsimp [τ]; rw [trapezoidWeight_zero_of_le le_rfl, zero_div]
    rw [htau_eq_ioc]
    have hgap : ∑ m ∈ Finset.Ioc A C, (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) -
        ∑ m ∈ Finset.Ioc A C, τ m / ((m : ℝ) * Real.log (m : ℝ)) ≤
        ((H1 : ℝ) / (A : ℝ)) / Real.log (A : ℝ) + ((H2 : ℝ) / (C₀ : ℝ)) / Real.log (C₀ : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ m ∈ Finset.Ioc A C,
          (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) - τ m / ((m : ℝ) * Real.log (m : ℝ)) ≤
          (if m ≤ A₁ then 1 / ((A : ℝ) * Real.log (A : ℝ)) else 0) +
          (if C₀ < m then 1 / ((C₀ : ℝ) * Real.log (C₀ : ℝ)) else 0) := by
        intro m hm
        rcases Finset.mem_Ioc.mp hm with ⟨hmA, hmC⟩
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by lia)
        have hτ_nn : 0 ≤ τ m := (trapezoidWeight_bounds h1 h2 h3 m).1
        by_cases cL : m ≤ A₁
        · have h1' : (1 - τ m) / ((m : ℝ) * Real.log (m : ℝ)) ≤ 1 / ((A : ℝ) * Real.log (A : ℝ)) := by
            calc (1 - τ m) / ((m : ℝ) * Real.log (m : ℝ))
                ≤ 1 / ((m : ℝ) * Real.log (m : ℝ)) := div_le_div_of_nonneg_right (by linarith) (by positivity)
              _ ≤ 1 / ((A : ℝ) * Real.log (A : ℝ)) :=
                  one_div_le_one_div_of_le (mul_pos hA_pos hlogA_pos)
                    (mul_le_mul (by exact_mod_cast hmA.le) (Real.log_le_log hA_pos (by exact_mod_cast hmA.le)) hlogA_pos.le hm_pos.le)
          rw [← sub_div]; simp only [cL, ↓reduceIte]
          have : 0 ≤ (if C₀ < m then (1 : ℝ) / ((C₀ : ℝ) * Real.log (C₀ : ℝ)) else 0) := by split_ifs <;> positivity
          linarith
        · by_cases cR : C₀ < m
          · have h1' : (1 - τ m) / ((m : ℝ) * Real.log (m : ℝ)) ≤ 1 / ((C₀ : ℝ) * Real.log (C₀ : ℝ)) := by
              calc (1 - τ m) / ((m : ℝ) * Real.log (m : ℝ))
                  ≤ 1 / ((m : ℝ) * Real.log (m : ℝ)) := div_le_div_of_nonneg_right (by linarith) (by positivity)
                _ ≤ 1 / ((C₀ : ℝ) * Real.log (C₀ : ℝ)) :=
                    one_div_le_one_div_of_le (mul_pos hC0_pos hlogC0_pos)
                      (mul_le_mul (by exact_mod_cast cR.le) (Real.log_le_log hC0_pos (by exact_mod_cast cR.le)) hlogC0_pos.le hm_pos.le)
            rw [← sub_div]; simp only [cL, cR, ↓reduceIte, zero_add]; exact h1'
          · have hτ1 : τ m = 1 := trapezoidWeight_eq_one h1 (by lia) (by lia)
            rw [hτ1, sub_self]; simp only [cL, cR, ↓reduceIte, add_zero, le_rfl]
      calc ∑ m ∈ Finset.Ioc A C, ((1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ)) - τ m / ((m : ℝ) * Real.log (m : ℝ)))
          ≤ ∑ m ∈ Finset.Ioc A C, ((if m ≤ A₁ then 1 / ((A : ℝ) * Real.log (A : ℝ)) else 0) +
              (if C₀ < m then 1 / ((C₀ : ℝ) * Real.log (C₀ : ℝ)) else 0)) := Finset.sum_le_sum hterm
        _ = (∑ m ∈ (Finset.Ioc A C).filter (· ≤ A₁), (1 : ℝ) / ((A : ℝ) * Real.log (A : ℝ))) +
            (∑ m ∈ (Finset.Ioc A C).filter (C₀ < ·), (1 : ℝ) / ((C₀ : ℝ) * Real.log (C₀ : ℝ))) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
        _ ≤ ((H1 : ℝ) / (A : ℝ)) / Real.log (A : ℝ) + ((H2 : ℝ) / (C₀ : ℝ)) / Real.log (C₀ : ℝ) := by
            have hL_f : (Finset.Ioc A C).filter (· ≤ A₁) = Finset.Ioc A A₁ := by
              ext m; simp only [Finset.mem_filter, Finset.mem_Ioc]; lia
            have hR_f : (Finset.Ioc A C).filter (C₀ < ·) = Finset.Ioc C₀ C := by
              ext m; simp only [Finset.mem_filter, Finset.mem_Ioc]; lia
            rw [hL_f, hR_f, Finset.sum_const, Finset.sum_const, Nat.card_Ioc, Nat.card_Ioc]
            have hs1 : A₁ - A = H1 := by dsimp [A₁]; lia
            have hs2 : C - C₀ = H2 := by dsimp [C₀]; lia
            rw [hs1, hs2, nsmul_eq_mul, nsmul_eq_mul]; ring_nf; exact le_rfl
    linarith
  have herr := (abs_le.mp (abs_sum_trapezoid_prime_inv_sub_main_le_of_grh hGRH h1 h2 h3 hexp11)).1
  have hEA_le := grh_E_rel_le (by linarith : (175000000 : ℝ) ≤ (A : ℝ))
  have hEC0_le : (3 / 10 : ℝ) / Real.sqrt (C₀ : ℝ) + 25 / (C₀ : ℝ) + 24 / ((C₀ : ℝ) * Real.sqrt (C₀ : ℝ)) ≤
      (304 / 1000 : ℝ) / Real.sqrt (C : ℝ) := by
    have h1' := grh_E_rel_le (by linarith : (175000000 : ℝ) ≤ (C₀ : ℝ))
    have hs_ratio : (994 / 1000 : ℝ) * Real.sqrt (C : ℝ) ≤ Real.sqrt (C₀ : ℝ) := by
      have hsq := Real.sqrt_le_sqrt hC0_ge99
      rw [Real.sqrt_mul (by norm_num)] at hsq
      have hc : (994 / 1000 : ℝ) ≤ Real.sqrt (99 / 100 : ℝ) := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      exact (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)).trans hsq
    calc _ ≤ (302 / 1000 : ℝ) / Real.sqrt (C₀ : ℝ) := h1'
      _ ≤ (302 / 1000 : ℝ) / ((994 / 1000 : ℝ) * Real.sqrt (C : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hs_ratio
      _ ≤ (304 / 1000 : ℝ) / Real.sqrt (C : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hC_pos)]
          linarith only [Real.sqrt_pos.mpr hC_pos]
  set DA : ℝ := (A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)
  set DC : ℝ := (C : ℝ) ^ (1 / 4 : ℝ) * Real.log (C : ℝ)
  have hDA_pos : 0 < DA := mul_pos (Real.rpow_pos_of_pos hA_pos _) hlogA_pos
  have hDC_pos : 0 < DC := mul_pos (Real.rpow_pos_of_pos hC_pos _) hlogC_pos
  have hAq_mul : (A : ℝ) ^ (1 / 4 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ) = (A : ℝ) := by rw [← Real.rpow_add hA_pos]; norm_num
  have hCq_mul : (C : ℝ) ^ (1 / 4 : ℝ) * (C : ℝ) ^ (3 / 4 : ℝ) = (C : ℝ) := by rw [← Real.rpow_add hC_pos]; norm_num
  have hsqA : Real.sqrt (A : ℝ) = (A : ℝ) ^ (1 / 4 : ℝ) * (A : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hA_pos]; norm_num
  have hsqC : Real.sqrt (C : ℝ) = (C : ℝ) ^ (1 / 4 : ℝ) * (C : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hC_pos]; norm_num
  have hqA := rpow_quarter_ge_115 hA_ge
  have hqC := rpow_quarter_ge_115 (by linarith : (178000000 : ℝ) ≤ (C : ℝ))
  -- Term bounds on A (sum ≤ 2.9 / DA):
  have hl1 : ((H1 : ℝ) / (A : ℝ)) / Real.log (A : ℝ) ≤ (11 / 10 : ℝ) / DA := by
    rw [div_div, div_le_div_iff₀ (by positivity) hDA_pos]
    dsimp [DA]
    have h1' := mul_le_mul_of_nonneg_right hH1_bounds.2 (Real.rpow_nonneg hA_pos.le (1 / 4 : ℝ))
    have hc : (11 / 10 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ) * (A : ℝ) ^ (1 / 4 : ℝ) = (11 / 10 : ℝ) * ((A : ℝ) ^ (1 / 4 : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ)) := by ring
    rw [hc, hAq_mul] at h1'; nlinarith only [h1', hlogA_pos]
  have hl2 : 1 / ((A : ℝ) * Real.log (A : ℝ)) ≤ (1 / 100 : ℝ) / DA := by
    rw [div_le_div_iff₀ (by positivity) hDA_pos]
    have hq_le : (A : ℝ) ^ (1 / 4 : ℝ) ≤ (1 / 1000 : ℝ) * (A : ℝ) := by
      have h34 := rpow_three_quarters_ge_1500000 hA_ge
      nlinarith only [h34, hAq_mul, Real.rpow_pos_of_pos hA_pos (1 / 4 : ℝ)]
    dsimp [DA]; nlinarith only [hq_le, hlogA_pos]
  have hl3 : ((3 / 10 : ℝ) / Real.sqrt (A : ℝ) + 25 / (A : ℝ) + 24 / ((A : ℝ) * Real.sqrt (A : ℝ))) *
      (((A : ℝ) + (A₁ : ℝ)) / (((A₁ - A : ℕ) : ℝ) * Real.log ((A - 1 : ℕ) : ℝ))) ≤ (57 / 100 : ℝ) / DA := by
    rw [show A₁ - A = H1 by dsimp [A₁]; lia]
    have hsumA : (A : ℝ) + (A₁ : ℝ) ≤ (201 / 100 : ℝ) * (A : ℝ) := by dsimp [A₁]; push_cast; linarith
    have hprod : (109 / 100 : ℝ) * (998 / 1000 : ℝ) * ((A : ℝ) ^ (3 / 4 : ℝ) * Real.log (A : ℝ)) ≤
        (H1 : ℝ) * Real.log ((A - 1 : ℕ) : ℝ) := by
      linarith [mul_le_mul hH1_bounds.1 hlogAm1_ge (by positivity) (Nat.cast_nonneg H1)]
    have hfrac : ((A : ℝ) + (A₁ : ℝ)) / ((H1 : ℝ) * Real.log ((A - 1 : ℕ) : ℝ)) ≤
        ((201 / 100 : ℝ) * (A : ℝ)) / ((109 / 100 : ℝ) * (998 / 1000 : ℝ) * ((A : ℝ) ^ (3 / 4 : ℝ) * Real.log (A : ℝ))) :=
      div_le_div₀ (by positivity) hsumA (by positivity) hprod
    calc _ ≤ ((302 / 1000 : ℝ) / Real.sqrt (A : ℝ)) *
            (((201 / 100 : ℝ) * (A : ℝ)) / ((109 / 100 : ℝ) * (998 / 1000 : ℝ) * ((A : ℝ) ^ (3 / 4 : ℝ) * Real.log (A : ℝ)))) :=
          mul_le_mul hEA_le hfrac (by positivity) (by positivity)
      _ = ((302 / 1000 : ℝ) * (201 / 100 : ℝ) / ((109 / 100 : ℝ) * (998 / 1000 : ℝ))) / DA := by
          dsimp [DA]
          have hA_mul : (A : ℝ) * (A : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (A : ℝ) * (A : ℝ) ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hA_pos.le (by norm_num), ← Real.rpow_add hA_pos]; norm_num
          field_simp [(Real.sqrt_pos.mpr hA_pos).ne', (Real.rpow_pos_of_pos hA_pos (1 / 4 : ℝ)).ne',
            (Real.rpow_pos_of_pos hA_pos (3 / 4 : ℝ)).ne', hlogA_pos.ne']
          exact hA_mul
      _ ≤ (57 / 100 : ℝ) / DA := div_le_div_of_nonneg_right (by norm_num) hDA_pos.le
  have hl4 : (4 * ((A₁ : ℝ) / (A : ℝ)) *
      ((3 / 10 : ℝ) / Real.sqrt (A : ℝ) + 25 / (A : ℝ) + 24 / ((A : ℝ) * Real.sqrt (A : ℝ)))) /
      Real.log ((A - 1 : ℕ) : ℝ) ≤ (2 / 100 : ℝ) / DA := by
    have hrat : (A₁ : ℝ) / (A : ℝ) ≤ 102 / 100 := by dsimp [A₁]; push_cast; rw [div_le_iff₀ hA_pos]; linarith
    have hnum : 4 * ((A₁ : ℝ) / (A : ℝ)) *
        ((3 / 10 : ℝ) / Real.sqrt (A : ℝ) + 25 / (A : ℝ) + 24 / ((A : ℝ) * Real.sqrt (A : ℝ))) ≤
        (13 / 10 : ℝ) / Real.sqrt (A : ℝ) := by
      calc _ ≤ 4 * (102 / 100 : ℝ) * ((302 / 1000 : ℝ) / Real.sqrt (A : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrat (by norm_num)) hEA_le (by positivity) (by norm_num)
        _ = (4 * (102 / 100) * (302 / 1000) : ℝ) / Real.sqrt (A : ℝ) := by ring
        _ ≤ (13 / 10 : ℝ) / Real.sqrt (A : ℝ) := div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    calc _ ≤ ((13 / 10 : ℝ) / Real.sqrt (A : ℝ)) / ((998 / 1000 : ℝ) * Real.log (A : ℝ)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hlogAm1_ge
      _ ≤ (2 / 100 : ℝ) / DA := by
          rw [div_div, div_le_div_iff₀ (by positivity) hDA_pos]; dsimp [DA]; rw [hsqA]
          have hql : (0 : ℝ) < (A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) :=
            mul_pos (Real.rpow_pos_of_pos hA_pos (1 / 4 : ℝ)) hlogA_pos
          nlinarith only [hqA, hql]
  have hl5 : (6 * ((3 / 10 : ℝ) + 25 / Real.sqrt (A : ℝ) + 24 / (A : ℝ))) /
      (Real.sqrt ((A - 2 : ℕ) : ℝ) * Real.log ((A - 1 : ℕ) : ℝ)) ≤ (4 / 100 : ℝ) / DA := by
    have hC_le : 6 * ((3 / 10 : ℝ) + 25 / Real.sqrt (A : ℝ) + 24 / (A : ℝ)) ≤ 182 / 100 := by
      have hs : (13200 : ℝ) ≤ Real.sqrt (A : ℝ) := by rw [Real.le_sqrt (by norm_num) hA_pos.le]; linarith only [hA_ge]
      have h1' : 25 / Real.sqrt (A : ℝ) ≤ 2 / 1000 := by rw [div_le_iff₀ (by linarith)]; linarith
      have h2' : 24 / (A : ℝ) ≤ 1 / 1000 := by rw [div_le_iff₀ hA_pos]; linarith
      linarith
    have hs2 : (98 / 100 : ℝ) * Real.sqrt (A : ℝ) ≤ Real.sqrt ((A - 2 : ℕ) : ℝ) := by
      have h97 : (97 / 100 : ℝ) * (A : ℝ) ≤ ((A - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub (by lia)]; push_cast; linarith
      have hsq := Real.sqrt_le_sqrt h97; rw [Real.sqrt_mul (by norm_num)] at hsq
      have hc : (98 / 100 : ℝ) ≤ Real.sqrt (97 / 100 : ℝ) := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      exact (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)).trans hsq
    have hden_ge : (98 / 100 : ℝ) * (998 / 1000 : ℝ) * (Real.sqrt (A : ℝ) * Real.log (A : ℝ)) ≤
        Real.sqrt ((A - 2 : ℕ) : ℝ) * Real.log ((A - 1 : ℕ) : ℝ) := by
      linarith [mul_le_mul hs2 hlogAm1_ge (by positivity) (Real.sqrt_nonneg _)]
    calc _ ≤ (182 / 100 : ℝ) / ((98 / 100 : ℝ) * (998 / 1000 : ℝ) * (Real.sqrt (A : ℝ) * Real.log (A : ℝ))) :=
          div_le_div₀ (by norm_num) hC_le (by positivity) hden_ge
      _ ≤ (4 / 100 : ℝ) / DA := by
          rw [div_le_div_iff₀ (by positivity) hDA_pos]; dsimp [DA]; rw [hsqA]
          have hql : (0 : ℝ) < (A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) :=
            mul_pos (Real.rpow_pos_of_pos hA_pos (1 / 4 : ℝ)) hlogA_pos
          nlinarith only [hqA, hql]
  have hl6 : 126 / (Real.sqrt (A : ℝ) * Real.log (A : ℝ)) ≤ (116 / 100 : ℝ) / DA := by
    rw [div_le_div_iff₀ (by positivity) hDA_pos]; dsimp [DA]; rw [hsqA]
    have hql : (0 : ℝ) < (A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos hA_pos (1 / 4 : ℝ)) hlogA_pos
    nlinarith only [hqA, hql]
  -- Term bounds on C (sum ≤ 1.8 / DC):
  have hr1 : ((H2 : ℝ) / (C₀ : ℝ)) / Real.log (C₀ : ℝ) ≤ (115 / 100 : ℝ) / DC := by
    rw [div_div, div_le_div_iff₀ (by positivity) hDC_pos]
    have hprod_den : (99 / 100 : ℝ) * (998 / 1000 : ℝ) * ((C : ℝ) * Real.log (C : ℝ)) ≤
        (C₀ : ℝ) * Real.log (C₀ : ℝ) := by linarith [mul_le_mul hC0_ge99 hlogC0_ge (by positivity) hC0_pos.le]
    have h1' := mul_le_mul_of_nonneg_right hH2_bounds.2 (Real.rpow_nonneg hC_pos.le (1 / 4 : ℝ))
    have hc : (11 / 10 : ℝ) * (C : ℝ) ^ (3 / 4 : ℝ) * (C : ℝ) ^ (1 / 4 : ℝ) =
        (11 / 10 : ℝ) * ((C : ℝ) ^ (1 / 4 : ℝ) * (C : ℝ) ^ (3 / 4 : ℝ)) := by ring
    rw [hc, hCq_mul] at h1'
    dsimp [DC]
    have hmulL : (H2 : ℝ) * ((C : ℝ) ^ (1 / 4 : ℝ) * Real.log (C : ℝ)) =
        ((H2 : ℝ) * (C : ℝ) ^ (1 / 4 : ℝ)) * Real.log (C : ℝ) := by ring
    rw [hmulL]; nlinarith only [h1', hprod_den, hlogC_pos]
  have hr2 : ((3 / 10 : ℝ) / Real.sqrt (C₀ : ℝ) + 25 / (C₀ : ℝ) + 24 / ((C₀ : ℝ) * Real.sqrt (C₀ : ℝ))) *
      (((C₀ : ℝ) + (C : ℝ)) / (((C - C₀ : ℕ) : ℝ) * Real.log (C₀ : ℝ))) ≤ (60 / 100 : ℝ) / DC := by
    rw [show C - C₀ = H2 by dsimp [C₀]; lia]
    have hsumC : (C₀ : ℝ) + (C : ℝ) ≤ 2 * (C : ℝ) := by
      have : (C₀ : ℝ) ≤ (C : ℝ) := by exact_mod_cast h3.le
      linarith
    have hprod : (109 / 100 : ℝ) * (998 / 1000 : ℝ) * ((C : ℝ) ^ (3 / 4 : ℝ) * Real.log (C : ℝ)) ≤
        (H2 : ℝ) * Real.log (C₀ : ℝ) := by
      linarith [mul_le_mul hH2_bounds.1 hlogC0_ge (by positivity) (Nat.cast_nonneg H2)]
    have hfrac : ((C₀ : ℝ) + (C : ℝ)) / ((H2 : ℝ) * Real.log (C₀ : ℝ)) ≤
        (2 * (C : ℝ)) / ((109 / 100 : ℝ) * (998 / 1000 : ℝ) * ((C : ℝ) ^ (3 / 4 : ℝ) * Real.log (C : ℝ))) :=
      div_le_div₀ (by positivity) hsumC (by positivity) hprod
    calc _ ≤ ((304 / 1000 : ℝ) / Real.sqrt (C : ℝ)) *
            ((2 * (C : ℝ)) / ((109 / 100 : ℝ) * (998 / 1000 : ℝ) * ((C : ℝ) ^ (3 / 4 : ℝ) * Real.log (C : ℝ)))) :=
          mul_le_mul hEC0_le hfrac (by positivity) (by positivity)
      _ = ((304 / 1000 : ℝ) * 2 / ((109 / 100 : ℝ) * (998 / 1000 : ℝ))) / DC := by
          dsimp [DC]
          have hC_mul : (C : ℝ) * (C : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (C : ℝ) * (C : ℝ) ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hC_pos.le (by norm_num), ← Real.rpow_add hC_pos]; norm_num
          field_simp [(Real.sqrt_pos.mpr hC_pos).ne', (Real.rpow_pos_of_pos hC_pos (1 / 4 : ℝ)).ne',
            (Real.rpow_pos_of_pos hC_pos (3 / 4 : ℝ)).ne', hlogC_pos.ne']
          exact hC_mul
      _ ≤ (60 / 100 : ℝ) / DC := div_le_div_of_nonneg_right (by norm_num) hDC_pos.le
  have hr3 : (4 * ((C : ℝ) / (C₀ : ℝ)) *
      ((3 / 10 : ℝ) / Real.sqrt (C₀ : ℝ) + 25 / (C₀ : ℝ) + 24 / ((C₀ : ℝ) * Real.sqrt (C₀ : ℝ)))) /
      Real.log (C₀ : ℝ) ≤ (5 / 100 : ℝ) / DC := by
    have hrat : (C : ℝ) / (C₀ : ℝ) ≤ 102 / 100 := by rw [div_le_iff₀ hC0_pos]; linarith
    have hnum : 4 * ((C : ℝ) / (C₀ : ℝ)) *
        ((3 / 10 : ℝ) / Real.sqrt (C₀ : ℝ) + 25 / (C₀ : ℝ) + 24 / ((C₀ : ℝ) * Real.sqrt (C₀ : ℝ))) ≤
        (13 / 10 : ℝ) / Real.sqrt (C : ℝ) := by
      calc _ ≤ 4 * (102 / 100 : ℝ) * ((304 / 1000 : ℝ) / Real.sqrt (C : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrat (by norm_num)) hEC0_le (by positivity) (by norm_num)
        _ = (4 * (102 / 100) * (304 / 1000) : ℝ) / Real.sqrt (C : ℝ) := by ring
        _ ≤ (13 / 10 : ℝ) / Real.sqrt (C : ℝ) := div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    calc _ ≤ ((13 / 10 : ℝ) / Real.sqrt (C : ℝ)) / ((998 / 1000 : ℝ) * Real.log (C : ℝ)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hlogC0_ge
      _ ≤ (5 / 100 : ℝ) / DC := by
          rw [div_div, div_le_div_iff₀ (by positivity) hDC_pos]; dsimp [DC]; rw [hsqC]
          have hql : (0 : ℝ) < (C : ℝ) ^ (1 / 4 : ℝ) * Real.log (C : ℝ) :=
            mul_pos (Real.rpow_pos_of_pos hC_pos (1 / 4 : ℝ)) hlogC_pos
          nlinarith only [hqC, hql]
  have hsumL : (11 / 10 : ℝ) / DA + (1 / 100 : ℝ) / DA + (57 / 100 : ℝ) / DA +
      (2 / 100 : ℝ) / DA + (4 / 100 : ℝ) / DA + (116 / 100 : ℝ) / DA = (29 / 10 : ℝ) / DA := by ring
  have hsumR : (115 / 100 : ℝ) / DC + (60 / 100 : ℝ) / DC + (5 / 100 : ℝ) / DC = (18 / 10 : ℝ) / DC := by ring
  linarith only [htrap_le_prime, hmain_ge, herr, hl1, hl2, hl3, hl4, hl5, hl6, hr1, hr2, hr3, hsumL, hsumR]

/-- **Sharp Two-Sided Pure-GRH Prime-Reciprocal & Shifted-Mass Enclosure (`19 ≤ u ≤ v`, ANY bin width)**:
    - Upper bound (zero prime-power loss): `≤ log(v / u) + (5 / 2) / (u * exp(u / 4))`;
    - Lower bound (via `[A, B²] \ [B, B²]`): `≥ log(v / u) - (9 / 2) / (u * exp(u / 4))`. -/
theorem oddPrimeBinMass_bounds_sharp_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) {u v : ℝ} (hu : 19 ≤ u) (huv : u ≤ v) :
    (Real.log (v / u) - (9 / 2 : ℝ) / (u * Real.exp (u / 4)) ≤ oddPrimeBinInvMass u v ∧
      oddPrimeBinInvMass u v ≤ Real.log (v / u) + (5 / 2 : ℝ) / (u * Real.exp (u / 4))) ∧
    (Real.log (v / u) - (9 / 2 : ℝ) / (u * Real.exp (u / 4)) ≤ oddPrimeBinMass u v ∧
      oddPrimeBinMass u v ≤ Real.log (v / u) + (5 / 2 : ℝ) / (u * Real.exp (u / 4))) := by
  set A : ℕ := Nat.floor (Real.exp u)
  set B : ℕ := Nat.floor (Real.exp v)
  have heu_gt : (178482300 : ℝ) < Real.exp u := lt_of_lt_of_le exp_19_gt_178482300 (Real.exp_le_exp.mpr hu)
  have hA_le : (A : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
  have hA_gt : Real.exp u - 1 < (A : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp u)]
  have hA_ge : 178000000 ≤ A := by exact_mod_cast (show (178000000 : ℝ) ≤ (A : ℝ) by linarith)
  have hAB : A ≤ B := Nat.floor_mono (Real.exp_le_exp.mpr huv)
  have hB_ge : 178000000 ≤ B := hA_ge.trans hAB
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by lia)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by lia)
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by lia))
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by lia))
  have hinv_eq : oddPrimeBinInvMass u v = ∑ p ∈ primesIoc A B, (1 : ℝ) / (p : ℝ) := by
    unfold oddPrimeBinInvMass; rw [oddPrimesInBin_eq_primesInBin_of_ge_one (by linarith)]; rfl
  -- Compare `A^(1/4) * log A` against `u * exp(u / 4)`:
  have hDA_ge : (99 / 100 : ℝ) * (u * Real.exp (u / 4)) ≤ (A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) := by
    have hA99 : (999 / 1000 : ℝ) * Real.exp u ≤ (A : ℝ) := by linarith
    have hlog_ge : (995 / 1000 : ℝ) * u ≤ Real.log (A : ℝ) := by
      have hl := Real.log_le_log (by positivity) hA99
      rw [Real.log_mul (by norm_num) (Real.exp_pos u).ne', Real.log_exp] at hl
      have h999 : -(1 / 100 : ℝ) ≤ Real.log (999 / 1000 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1000 / 999 by norm_num)
        have hneg : Real.log (999 / 1000 : ℝ) = -Real.log (1000 / 999 : ℝ) := by rw [← Real.log_inv]; norm_num
        linarith
      linarith
    have hq_ge : (999 / 1000 : ℝ) * Real.exp (u / 4) ≤ (A : ℝ) ^ (1 / 4 : ℝ) := by
      have hr := Real.rpow_le_rpow (by positivity) hA99 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [Real.mul_rpow (by norm_num) (Real.exp_pos u).le, ← Real.exp_mul,
        show u * (1 / 4 : ℝ) = u / 4 by ring] at hr
      have hc : (999 / 1000 : ℝ) ≤ (999 / 1000 : ℝ) ^ (1 / 4 : ℝ) := by
        refine rpow_le_of_pow_le_sh (n := 4) (by positivity) (by norm_num) ?_
        rw [← Real.rpow_natCast ((999 / 1000 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]; norm_num
      exact (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans hr
    have hm := mul_le_mul hq_ge hlog_ge (by positivity) (Real.rpow_nonneg hA_pos.le _)
    nlinarith only [hm, hu, Real.exp_pos (u / 4)]
  have hDB_ge_DA : (A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ) ≤ (B : ℝ) ^ (1 / 4 : ℝ) * Real.log (B : ℝ) :=
    mul_le_mul (Real.rpow_le_rpow hA_pos.le (by exact_mod_cast hAB) (by norm_num))
      (Real.log_le_log hA_pos (by exact_mod_cast hAB)) hlogA_pos.le (Real.rpow_nonneg hB_pos.le _)
  -- Log-log floor rounding `|log(log B / log A) - log(v / u)| ≤ 1 / (100 * u * exp(u / 4))`:
  have hll_round : |Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) - Real.log (v / u)| ≤
      (1 / 100 : ℝ) / (u * Real.exp (u / 4)) := by
    have hfl_u : |Real.log (Real.log (A : ℝ)) - Real.log u| ≤ 2 / (u * Real.exp u) :=
      log_log_floor_sub_le hu
    have hfl_v : |Real.log (Real.log (B : ℝ)) - Real.log v| ≤ 2 / (v * Real.exp v) :=
      log_log_floor_sub_le (hu.trans huv)
    rw [Real.log_div hlogB_pos.ne' hlogA_pos.ne', Real.log_div (by linarith) (by linarith)]
    have heq : Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) - (Real.log v - Real.log u) =
        (Real.log (Real.log (B : ℝ)) - Real.log v) - (Real.log (Real.log (A : ℝ)) - Real.log u) := by ring
    rw [heq]
    have htri := abs_sub (Real.log (Real.log (B : ℝ)) - Real.log v) (Real.log (Real.log (A : ℝ)) - Real.log u)
    have hvu : 2 / (v * Real.exp v) ≤ 2 / (u * Real.exp u) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul huv (Real.exp_le_exp.mpr huv) (Real.exp_pos u).le (by linarith))
    have hexp34 : (1000 : ℝ) * Real.exp (u / 4) ≤ Real.exp u := by
      have hmul : Real.exp ((3 / 4 : ℝ) * u) * Real.exp (u / 4) = Real.exp u := by rw [← Real.exp_add]; congr 1; ring
      have h34 : (1000 : ℝ) ≤ Real.exp ((3 / 4 : ℝ) * u) := by
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h10 : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
        have he10 : (Real.exp 1) ^ (10 : ℕ) = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
        exact h10.trans (((pow_le_pow_left₀ (by norm_num) he 10).trans_eq he10).trans (Real.exp_le_exp.mpr (by linarith)))
      nlinarith only [hmul, h34, Real.exp_pos (u / 4)]
    have h4 : 4 / (u * Real.exp u) ≤ (1 / 100 : ℝ) / (u * Real.exp (u / 4)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h4' : 4 * Real.exp (u / 4) ≤ (1 / 100 : ℝ) * Real.exp u := by
        linarith only [hexp34, Real.exp_pos (u / 4)]
      have hm := mul_le_mul_of_nonneg_left h4' (show (0 : ℝ) ≤ u by linarith only [hu])
      linarith only [hm]
    linarith [show 2 / (u * Real.exp u) + 2 / (u * Real.exp u) = 4 / (u * Real.exp u) by ring]
  -- Upper bound on `oddPrimeBinInvMass u v`:
  have hinv_ub : oddPrimeBinInvMass u v ≤ Real.log (v / u) + (245 / 100 : ℝ) / (u * Real.exp (u / 4)) := by
    rw [hinv_eq]
    have hub := sum_primesIoc_inv_le_sharp_of_grh hGRH hA_ge hAB
    have h1' : (12 / 10 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) +
        (12 / 10 : ℝ) / ((B : ℝ) ^ (1 / 4 : ℝ) * Real.log (B : ℝ)) ≤
        (244 / 100 : ℝ) / (u * Real.exp (u / 4)) := by
      have hA_b : (12 / 10 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) ≤
          (122 / 100 : ℝ) / (u * Real.exp (u / 4)) := by
        calc _ ≤ (12 / 10 : ℝ) / ((99 / 100 : ℝ) * (u * Real.exp (u / 4))) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hDA_ge
          _ ≤ (122 / 100 : ℝ) / (u * Real.exp (u / 4)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              linarith only [mul_pos (show 0 < u by linarith only [hu]) (Real.exp_pos (u / 4))]
      have hB_b : (12 / 10 : ℝ) / ((B : ℝ) ^ (1 / 4 : ℝ) * Real.log (B : ℝ)) ≤
          (12 / 10 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hDB_ge_DA
      linarith [show (122 / 100 : ℝ) / (u * Real.exp (u / 4)) + (122 / 100 : ℝ) / (u * Real.exp (u / 4)) =
        (244 / 100 : ℝ) / (u * Real.exp (u / 4)) by ring]
    have hll := (abs_le.mp hll_round).2
    have hsum : (244 / 100 : ℝ) / (u * Real.exp (u / 4)) + (1 / 100 : ℝ) / (u * Real.exp (u / 4)) =
        (245 / 100 : ℝ) / (u * Real.exp (u / 4)) := by ring
    linarith
  -- Lower bound on `oddPrimeBinInvMass u v` via `C = B * B`:
  have hinv_lb : Real.log (v / u) - (9 / 2 : ℝ) / (u * Real.exp (u / 4)) ≤ oddPrimeBinInvMass u v := by
    rw [hinv_eq]
    set C : ℕ := B * B
    have hBC : B ≤ C := Nat.le_mul_self B
    have h2A_C : 2 * A ≤ C := by
      have : 2 * B ≤ B * B := Nat.mul_le_mul_right B (by lia)
      lia
    have hsplit : ∑ p ∈ primesIoc A C, (1 : ℝ) / (p : ℝ) =
        (∑ p ∈ primesIoc A B, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ primesIoc B C, (1 : ℝ) / (p : ℝ) := by
      have hdisj : Disjoint (primesIoc A B) (primesIoc B C) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2
        have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
        lia
      have hunion : primesIoc A B ∪ primesIoc B C = primesIoc A C := by
        ext p; simp only [primesIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
          · exact ⟨⟨h1, h2.trans hBC⟩, hp⟩
          · exact ⟨⟨by lia, h2⟩, hp⟩
        · rintro ⟨⟨h1, h2⟩, hp⟩
          by_cases hle : p ≤ B
          · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
          · exact Or.inr ⟨⟨by lia, h2⟩, hp⟩
      rw [← hunion, Finset.sum_union hdisj]
    have hlo_AC := sum_primesIoc_inv_ge_wide_of_grh hGRH hA_ge h2A_C
    have hhi_BC := sum_primesIoc_inv_le_sharp_of_grh hGRH hB_ge hBC
    have hlogC_pos : 0 < Real.log (C : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < C by lia))
    have hlog_sub : Real.log (Real.log (C : ℝ) / Real.log (A : ℝ)) - Real.log (Real.log (C : ℝ) / Real.log (B : ℝ)) =
        Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) := by
      rw [Real.log_div hlogC_pos.ne' hlogA_pos.ne', Real.log_div hlogC_pos.ne' hlogB_pos.ne',
        Real.log_div hlogB_pos.ne' hlogA_pos.ne']; ring
    -- `C = B^2` ⇒ `C^(1/4) = √B ≥ 115 * B^(1/4) ≥ 115 * A^(1/4)`, so `3 / DC ≤ 0.03 / DA`!
    have hDC_ge : 100 * ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) ≤ (C : ℝ) ^ (1 / 4 : ℝ) * Real.log (C : ℝ) := by
      have hC_eq : (C : ℝ) = (B : ℝ) * (B : ℝ) := by dsimp [C]; push_cast; ring
      have hCq : (C : ℝ) ^ (1 / 4 : ℝ) = (B : ℝ) ^ (1 / 4 : ℝ) * (B : ℝ) ^ (1 / 4 : ℝ) := by
        rw [hC_eq, Real.mul_rpow hB_pos.le hB_pos.le]
      have hBq : (115 : ℝ) ≤ (B : ℝ) ^ (1 / 4 : ℝ) :=
        rpow_quarter_ge_115 (by exact_mod_cast hB_ge)
      have hC_q_ge : 100 * (A : ℝ) ^ (1 / 4 : ℝ) ≤ (C : ℝ) ^ (1 / 4 : ℝ) := by
        have hABq : (A : ℝ) ^ (1 / 4 : ℝ) ≤ (B : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hA_pos.le (by exact_mod_cast hAB) (by norm_num)
        rw [hCq]; nlinarith only [hBq, hABq, Real.rpow_pos_of_pos hB_pos (1 / 4 : ℝ)]
      have hlogAC : Real.log (A : ℝ) ≤ Real.log (C : ℝ) := Real.log_le_log hA_pos (by exact_mod_cast (show A ≤ C by lia))
      have hm := mul_le_mul hC_q_ge hlogAC hlogA_pos.le (Real.rpow_nonneg (Nat.cast_nonneg C) _)
      linarith
    have htot_err : (29 / 10 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) +
        (18 / 10 : ℝ) / ((C : ℝ) ^ (1 / 4 : ℝ) * Real.log (C : ℝ)) +
        (12 / 10 : ℝ) / ((B : ℝ) ^ (1 / 4 : ℝ) * Real.log (B : ℝ)) +
        (12 / 10 : ℝ) / ((C : ℝ) ^ (1 / 4 : ℝ) * Real.log (C : ℝ)) ≤
        (445 / 100 : ℝ) / (u * Real.exp (u / 4)) := by
      have hB_le : (12 / 10 : ℝ) / ((B : ℝ) ^ (1 / 4 : ℝ) * Real.log (B : ℝ)) ≤
          (12 / 10 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hDB_ge_DA
      have hC_le : (3 : ℝ) / ((C : ℝ) ^ (1 / 4 : ℝ) * Real.log (C : ℝ)) ≤
          (3 / 100 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) := by
        calc (3 : ℝ) / ((C : ℝ) ^ (1 / 4 : ℝ) * Real.log (C : ℝ))
            ≤ (3 : ℝ) / (100 * ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ))) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hDC_ge
          _ = (3 / 100 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) := by ring
      have hC_sum : (18 / 10 : ℝ) / ((C : ℝ) ^ (1 / 4 : ℝ) * Real.log (C : ℝ)) +
          (12 / 10 : ℝ) / ((C : ℝ) ^ (1 / 4 : ℝ) * Real.log (C : ℝ)) =
          (3 : ℝ) / ((C : ℝ) ^ (1 / 4 : ℝ) * Real.log (C : ℝ)) := by ring
      have hA_sum : (29 / 10 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) +
          (12 / 10 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) +
          (3 / 100 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) =
          (413 / 100 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) := by ring
      have hA_conv : (413 / 100 : ℝ) / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) ≤
          (445 / 100 : ℝ) / (u * Real.exp (u / 4)) := by
        calc _ ≤ (413 / 100 : ℝ) / ((99 / 100 : ℝ) * (u * Real.exp (u / 4))) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hDA_ge
          _ ≤ (445 / 100 : ℝ) / (u * Real.exp (u / 4)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              linarith only [mul_pos (show 0 < u by linarith only [hu]) (Real.exp_pos (u / 4))]
      linarith
    have hll := (abs_le.mp hll_round).1
    have h45 : (445 / 100 : ℝ) / (u * Real.exp (u / 4)) + (1 / 100 : ℝ) / (u * Real.exp (u / 4)) ≤
        (9 / 2 : ℝ) / (u * Real.exp (u / 4)) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  -- Transfer from `oddPrimeBinInvMass` (`1/p`) to `oddPrimeBinMass` (`1/(p-1)`) via `sqMass ≤ 1/A ≤ 0.05 / (u e^{u/4})`:
  have hsq_le : oddPrimeBinSquareMass u v ≤ (5 / 100 : ℝ) / (u * Real.exp (u / 4)) := by
    have h1 := oddPrimeBinSquareMass_le_inv_floor (by linarith) huv
    have h2 : 1 / (A : ℝ) - 1 / (B : ℝ) ≤ 1 / (A : ℝ) := by
      have : 0 ≤ 1 / (B : ℝ) := by positivity
      linarith
    have hden : 20 * (u * Real.exp (u / 4)) ≤ (A : ℝ) := by
      have hu_le : u ≤ 4 * Real.exp (u / 4) := by linarith [Real.add_one_le_exp (u / 4)]
      have heu2 : 100 * Real.exp (u / 2) ≤ (99 / 100 : ℝ) * Real.exp u := by
        have he95 : (1000 : ℝ) ≤ Real.exp (u / 2) := by
          have he3 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h9p : (1000 : ℝ) ≤ (2718 / 1000 : ℝ) ^ (9 : ℕ) := by norm_num
          have he9 : (Real.exp 1) ^ (9 : ℕ) = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
          exact h9p.trans (((pow_le_pow_left₀ (by norm_num) he3 9).trans_eq he9).trans (Real.exp_le_exp.mpr (by linarith only [hu])))
        have hsq : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by rw [← Real.exp_add]; congr 1; ring
        nlinarith only [he95, hsq, Real.exp_pos (u / 2)]
      have hsq4 : Real.exp (u / 4) * Real.exp (u / 4) = Real.exp (u / 2) := by rw [← Real.exp_add]; congr 1; ring
      have hA99 : (99 / 100 : ℝ) * Real.exp u ≤ (A : ℝ) := by linarith only [hA_gt, heu_gt]
      nlinarith only [hu_le, heu2, hsq4, hA99, Real.exp_pos (u / 4)]
    calc oddPrimeBinSquareMass u v ≤ 1 / (A : ℝ) := h1.trans h2
      _ ≤ 1 / (20 * (u * Real.exp (u / 4))) := one_div_le_one_div_of_le (by positivity) hden
      _ = (5 / 100 : ℝ) / (u * Real.exp (u / 4)) := by ring
  have hmass_eq : oddPrimeBinMass u v = oddPrimeBinInvMass u v + oddPrimeBinSquareMass u v := by
    linarith [oddPrimeBinMass_sub_invMass_eq_squareMass u v]
  have hsq_nn := oddPrimeBinSquareMass_nonneg u v
  have h245 : (245 / 100 : ℝ) / (u * Real.exp (u / 4)) + (5 / 100 : ℝ) / (u * Real.exp (u / 4)) =
      (5 / 2 : ℝ) / (u * Real.exp (u / 4)) := by ring
  refine ⟨⟨hinv_lb, ?_⟩, ⟨by linarith, by linarith⟩⟩
  have : (245 / 100 : ℝ) / (u * Real.exp (u / 4)) ≤ (5 / 2 : ℝ) / (u * Real.exp (u / 4)) :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith

/-- **Sharp Pure-GRH Two-Sided Survival Enclosure (`19 ≤ u ≤ v`)**:
    encloses `∏_{p ∈ (e^u, e^v]} (1 - 1/(p-1))` using `(5/2)` upper and `(9/2)` lower mass bounds! -/
theorem oddPrimeBinSurvival_bounds_sharp_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) {u v : ℝ} (hu : 19 ≤ u) (huv : u ≤ v) :
    let errHi := (5 / 2 : ℝ) / (u * Real.exp (u / 4))
    let errLo := (9 / 2 : ℝ) / (u * Real.exp (u / 4))
    let m := 1 / (Real.exp u - 1)
    Real.exp (-((Real.log (v / u) + errHi) / (1 - m))) ≤ oddPrimeBinSurvival u v ∧
      oddPrimeBinSurvival u v ≤ Real.exp (-(Real.log (v / u) - errLo)) := by
  intro errHi errLo m
  have hmass := (oddPrimeBinMass_bounds_sharp_of_grh hGRH hu huv).2
  have hexp_u : (2 : ℝ) < Real.exp u :=
    lt_of_lt_of_le (show (2 : ℝ) < Real.exp 1 by linarith [Real.exp_one_gt_d9]) (Real.exp_le_exp.mpr (by linarith))
  have h1m_pos : 0 < 1 - m := by
    dsimp [m]; have : 1 / (Real.exp u - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith); linarith
  constructor
  · have hlo := oddPrimeBinSurvival_ge_of_exp_lo (hi := v) (by linarith : 1 ≤ u)
    have hdiv : oddPrimeBinMass u v / (1 - m) ≤ (Real.log (v / u) + errHi) / (1 - m) :=
      div_le_div_of_nonneg_right hmass.2 h1m_pos.le
    exact (Real.exp_le_exp.mpr (neg_le_neg hdiv)).trans hlo
  · exact (oddPrimeBinSurvival_le_exp_neg_mass u v).trans (Real.exp_le_exp.mpr (by linarith [hmass.1]))

/-! ### Telescoped Multi-Bin Pure-GRH Bounds (`u ∈ [19, ∞)`, ZERO Per-Bin Amplification!) -/

private lemma oddPrimesInBin_union_eq {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    oddPrimesInBin a b ∪ oddPrimesInBin b c = oddPrimesInBin a c ∧
      Disjoint (oddPrimesInBin a b) (oddPrimesInBin b c) := by
  have hdisj : Disjoint (oddPrimesInBin a b) (oddPrimesInBin b c) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have h1 := (mem_oddPrimesInBin_iff.mp hp1).2.1
    have h2 := (mem_oddPrimesInBin_iff.mp hp2).1
    linarith
  refine ⟨?_, hdisj⟩
  ext p; simp only [Finset.mem_union, mem_oddPrimesInBin_iff]
  constructor
  · rintro (⟨h1, h2, hpr, hp2⟩ | ⟨h1, h2, hpr, hp2⟩)
    · exact ⟨h1, h2.trans (Real.exp_le_exp.mpr hbc), hpr, hp2⟩
    · exact ⟨lt_of_le_of_lt (Real.exp_le_exp.mpr hab) h1, h2, hpr, hp2⟩
  · rintro ⟨h1, h2, hpr, hp2⟩
    by_cases hle : (p : ℝ) ≤ Real.exp b
    · exact Or.inl ⟨h1, hle, hpr, hp2⟩
    · exact Or.inr ⟨lt_of_not_ge hle, h2, hpr, hp2⟩

/-- Exact telescoping of `oddPrimeBinInvMass` across any contiguous bin range `[j₁, j₂]`. -/
theorem sum_oddPrimeBinInvMass_Icc_eq {stepInv j₁ j₂ : ℕ} (hj1 : 1 ≤ j₁) (hle : j₁ ≤ j₂) :
    ∑ j ∈ Finset.Icc j₁ j₂, oddPrimeBinInvMass (binLo stepInv j) (binHi stepInv j) =
      oddPrimeBinInvMass (binLo stepInv j₁) (binHi stepInv j₂) := by
  induction j₂, hle using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by lia), ih, binLo_succ]
    have hab : binLo stepInv j₁ ≤ binHi stepInv k := by
      unfold binLo binHi
      exact div_le_div_of_nonneg_right (by exact_mod_cast (show j₁ - 1 ≤ k by lia)) (Nat.cast_nonneg _)
    have hbc : binHi stepInv k ≤ binHi stepInv (k + 1) := by
      unfold binHi
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg _)
    rcases oddPrimesInBin_union_eq hab hbc with ⟨hu, hd⟩
    unfold oddPrimeBinInvMass
    rw [← hu, Finset.sum_union hd]

/-- Exact telescoping of `oddPrimeBinMass` across any contiguous bin range `[j₁, j₂]`. -/
theorem sum_oddPrimeBinMass_Icc_eq {stepInv j₁ j₂ : ℕ} (hj1 : 1 ≤ j₁) (hle : j₁ ≤ j₂) :
    ∑ j ∈ Finset.Icc j₁ j₂, oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) =
      oddPrimeBinMass (binLo stepInv j₁) (binHi stepInv j₂) := by
  induction j₂, hle using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by lia), ih, binLo_succ]
    have hab : binLo stepInv j₁ ≤ binHi stepInv k := by
      unfold binLo binHi
      exact div_le_div_of_nonneg_right (by exact_mod_cast (show j₁ - 1 ≤ k by lia)) (Nat.cast_nonneg _)
    have hbc : binHi stepInv k ≤ binHi stepInv (k + 1) := by
      unfold binHi
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg _)
    rcases oddPrimesInBin_union_eq hab hbc with ⟨hu, hd⟩
    unfold oddPrimeBinMass
    rw [← hu, Finset.sum_union hd]

/-- Exact telescoping of `oddPrimeBinSurvival` across any contiguous bin range `[j₁, j₂]`. -/
theorem prod_oddPrimeBinSurvival_Icc_eq {stepInv j₁ j₂ : ℕ} (hj1 : 1 ≤ j₁) (hle : j₁ ≤ j₂) :
    ∏ j ∈ Finset.Icc j₁ j₂, oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) =
      oddPrimeBinSurvival (binLo stepInv j₁) (binHi stepInv j₂) := by
  induction j₂, hle using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.prod_Icc_succ_top (by lia), ih, binLo_succ]
    have hab : binLo stepInv j₁ ≤ binHi stepInv k := by
      unfold binLo binHi
      exact div_le_div_of_nonneg_right (by exact_mod_cast (show j₁ - 1 ≤ k by lia)) (Nat.cast_nonneg _)
    have hbc : binHi stepInv k ≤ binHi stepInv (k + 1) := by
      unfold binHi
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg _)
    rcases oddPrimesInBin_union_eq hab hbc with ⟨hu, hd⟩
    unfold oddPrimeBinSurvival
    rw [← hu, Finset.prod_union hd]

/-- **Telescoped Multi-Bin Pure-GRH Harmonic & Shifted-Mass Bounds (`19 ≤ binLo s j₁`)**:
    summing across arbitrarily many sub-bins `[j₁, j₂]` incurs only a **single** boundary error
    `(5/2) / (u e^{u/4})` upper / `(9/2) / (u e^{u/4})` lower — ZERO per-bin inflation! -/
theorem sum_oddPrimeBinMass_Icc_bounds_sharp_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) {stepInv j₁ j₂ : ℕ}
    (hj1 : 1 ≤ j₁) (hle : j₁ ≤ j₂) (hlo : 19 ≤ binLo stepInv j₁) :
    let u := binLo stepInv j₁
    let v := binHi stepInv j₂
    (Real.log (v / u) - (9 / 2 : ℝ) / (u * Real.exp (u / 4)) ≤
        ∑ j ∈ Finset.Icc j₁ j₂, oddPrimeBinInvMass (binLo stepInv j) (binHi stepInv j) ∧
      ∑ j ∈ Finset.Icc j₁ j₂, oddPrimeBinInvMass (binLo stepInv j) (binHi stepInv j) ≤
        Real.log (v / u) + (5 / 2 : ℝ) / (u * Real.exp (u / 4))) ∧
    (Real.log (v / u) - (9 / 2 : ℝ) / (u * Real.exp (u / 4)) ≤
        ∑ j ∈ Finset.Icc j₁ j₂, oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ∧
      ∑ j ∈ Finset.Icc j₁ j₂, oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ≤
        Real.log (v / u) + (5 / 2 : ℝ) / (u * Real.exp (u / 4))) := by
  rw [sum_oddPrimeBinInvMass_Icc_eq hj1 hle, sum_oddPrimeBinMass_Icc_eq hj1 hle]
  have huv : binLo stepInv j₁ ≤ binHi stepInv j₂ := by
    unfold binLo binHi
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show j₁ - 1 ≤ j₂ by lia)) (Nat.cast_nonneg _)
  exact oddPrimeBinMass_bounds_sharp_of_grh hGRH hlo huv

/-- **General Pure-GRH `PrimeBinValid` Constructor (`19 ≤ binLo stepInv j`)**:
    directly certifies any `ceil_div`-clean `PrimeBinData` box on `u ≥ 19` from `UpstreamGRHPremise`! -/
theorem primeBinValid_sharp_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {stepInv j : ℕ} {box : PrimeBinData}
    (hlo : 19 ≤ binLo stepInv j)
    (hcnt0 : 0 ≤ box.countSci.mant)
    (hcnt : (Real.exp (binHi stepInv j) - Real.exp (binLo stepInv j) +
        (32 / 25 : ℝ) * Real.exp ((3 / 4 : ℝ) * binHi stepInv j) +
        (32 / 25 : ℝ) * Real.exp ((3 / 4 : ℝ) * binLo stepInv j)) / binLo stepInv j ≤ box.countSci.val)
    (hmass : Real.log (binHi stepInv j / binLo stepInv j) +
        (5 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4)) ≤ (box.massHi : ℝ) / (SCALE : ℝ))
    (hsq : ((box.massHi : ℝ) / (SCALE : ℝ)) * Real.exp (-binLo stepInv j) ≤
        (box.squareMassHi : ℝ) / (SCALE : ℝ))
    (hs0 : 0 ≤ box.survivalLo)
    (hsLo : (box.survivalLo : ℝ) / (SCALE : ℝ) ≤
        Real.exp (-((Real.log (binHi stepInv j / binLo stepInv j) +
          (5 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4))) /
          (1 - 1 / (Real.exp (binLo stepInv j) - 1)))))
    (hsHi : Real.exp (-(Real.log (binHi stepInv j / binLo stepInv j) -
          (9 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4)))) ≤
        (box.survivalHi : ℝ) / (SCALE : ℝ)) :
    PrimeBinValid stepInv j box := by
  have hle : binLo stepInv j ≤ binHi stepInv j := binLo_le_binHi stepInv j
  have hcnt_ok : SciHi.MemUpper (oddPrimeBinCount (binLo stepInv j) (binHi stepInv j) : ℝ) box.countSci :=
    ⟨hcnt0, (oddPrimeBinCount_bounds_sharp_of_grh hGRH hlo hle).2.trans hcnt⟩
  have hm_ok : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ≤ (box.massHi : ℝ) / (SCALE : ℝ) :=
    (oddPrimeBinMass_bounds_sharp_of_grh hGRH hlo hle).2.2.trans hmass
  have hsq_ok : oddPrimeBinSquareMass (binLo stepInv j) (binHi stepInv j) ≤
      (box.squareMassHi : ℝ) / (SCALE : ℝ) :=
    (oddPrimeBinSquareMass_le_mass_mul_exp_neg _ _).trans
      ((mul_le_mul_of_nonneg_right hm_ok (Real.exp_pos _).le).trans hsq)
  have hsurv := oddPrimeBinSurvival_bounds_sharp_of_grh hGRH hlo hle
  refine ⟨hcnt_ok, hm_ok, hsq_ok, hs0, ⟨hsLo.trans hsurv.1, hsurv.2.trans hsHi⟩⟩

/-! ## Section 4: Certified Pure-GRH Tail Validity (`sharedGrid1`, `sharedGridExt1`, `sharedGrid2`) -/

-- `ceilDivN`, `normSci20`, `checkGrhTailBox`, `checkGrhTailChunk`, `checkGrhTailChunk_add`,
-- `checkGrhTailRange`, and the chunked kernel proofs `check_sharedGrid1_tail`,
-- `check_sharedGridExt1_tail`, `check_sharedGrid2_tail` are imported from `PrimeGridTailCheck`.

private lemma nat_div_real_le (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma le_ceilDivN_real (a b : ℕ) (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((ceilDivN a b : ℕ) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  unfold ceilDivN
  have h1 : a ≤ ((a + b - 1) / b) * b := by
    have hmod := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm] at hmod
    lia
  exact_mod_cast h1

/-- Soundness of `checkGrhTailBox` for any bin `j` with `110 ≤ (j - 1) / stepInv`. -/
private theorem primeBinValid_of_checkGrhTailBox
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {stepInv j mant qErr omHi : ℕ} {e10 : ℤ} {box : PrimeBinData}
    (hs : 0 < stepInv) (hlo : 110 ≤ binLo stepInv j)
    (hExp : Real.exp (binHi stepInv j) ≤ (mant : ℝ) * (10 : ℝ) ^ e10)
    (hOm : 1 - Real.exp (-(1 / (stepInv : ℝ))) ≤ (omHi : ℝ) / (M20 : ℝ))
    (hQ : (12 / 5 : ℝ) * Real.exp (-(binHi stepInv j / 4)) ≤ (qErr : ℝ) / (M20 : ℝ))
    (hchk : checkGrhTailBox stepInv j mant qErr omHi e10 box = true) :
    PrimeBinValid stepInv j box := by
  unfold checkGrhTailBox at hchk
  simp only [Bool.and_eq_true, bleInt_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hokCnt, hokMass⟩, ⟨hokSq1, hokSq2⟩⟩, hokS0⟩, hokSLo⟩, hokSHi⟩
  have hj_gt1 : 1 < j := by
    have h1 : (110 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) / (stepInv : ℝ) := hlo
    have h2 : (110 : ℝ) * (stepInv : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := (le_div_iff₀ (Nat.cast_pos.mpr hs)).mp h1
    have h3 : (110 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ (stepInv : ℝ) := by exact_mod_cast hs
      nlinarith only [h2, this]
    have h4 : 110 ≤ j - 1 := by exact_mod_cast h3
    lia
  have hle : binLo stepInv j ≤ binHi stepInv j := binLo_le_binHi stepInv j
  have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
  have hM20_pos : (0 : ℝ) < (M20 : ℝ) := by unfold M20; norm_num
  have hS_pos : (0 : ℝ) < (SCALE : ℝ) := SCALE_real_pos
  have hlo_pos : 0 < binLo stepInv j := by linarith
  have hhi_sub_lo : binHi stepInv j - binLo stepInv j = 1 / (stepInv : ℝ) := by
    unfold binLo binHi; rw [← sub_div, Nat.cast_sub (by lia), Nat.cast_one]; ring
  -- Useful exponential estimates at `u = binLo stepInv j ≥ 110`:
  have hexp_q : (870000000000 : ℝ) ≤ Real.exp (binLo stepInv j / 4) := by
    have he275 : (870000000000 : ℝ) ≤ Real.exp (110 / 4 : ℝ) := by
      have he1 : (27182 / 10000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he2 : (7388 / 1000 : ℝ) ≤ Real.exp 2 := by
        have h : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
        rw [h]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he1 2)
      have he4 : (5458 / 100 : ℝ) ≤ Real.exp 4 := by
        have h : Real.exp 4 = Real.exp 2 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
        rw [h]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he2 2)
      have he8 : (2978 : ℝ) ≤ Real.exp 8 := by
        have h : Real.exp 8 = Real.exp 4 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
        rw [h]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he4 2)
      have he16 : (8868000 : ℝ) ≤ Real.exp 16 := by
        have h : Real.exp 16 = Real.exp 8 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
        rw [h]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he8 2)
      have he24 : (26408904000 : ℝ) ≤ Real.exp 24 := by
        have h : Real.exp 24 = Real.exp 16 * Real.exp 8 := by rw [← Real.exp_add]; norm_num
        rw [h]; exact le_trans (by norm_num) (mul_le_mul he16 he8 (by norm_num) (Real.exp_pos _).le)
      have he26 : (195108982752 : ℝ) ≤ Real.exp 26 := by
        have h : Real.exp 26 = Real.exp 24 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
        rw [h]; exact le_trans (by norm_num) (mul_le_mul he24 he2 (by norm_num) (Real.exp_pos _).le)
      have he27 : (530300000000 : ℝ) ≤ Real.exp 27 := by
        have h : Real.exp 27 = Real.exp 26 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [h]; exact le_trans (by norm_num) (mul_le_mul he26 he1 (by norm_num) (Real.exp_pos _).le)
      have hehalf : (1648 / 1000 : ℝ) ≤ Real.exp (1 / 2 : ℝ) :=
        le_trans (by unfold M20; norm_num) exp_half_bounds.1
      have hsplit : Real.exp (110 / 4 : ℝ) = Real.exp 27 * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]; congr 1; norm_num
      rw [hsplit]
      exact le_trans (by norm_num) (mul_le_mul he27 hehalf (by norm_num) (Real.exp_pos _).le)
    exact he275.trans (Real.exp_le_exp.mpr (by linarith))
  have herr_hi_le : (5 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4)) ≤ (3 : ℝ) / (10 : ℝ) ^ (14 : ℕ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (110 : ℝ) * 870000000000 ≤ binLo stepInv j * Real.exp (binLo stepInv j / 4) :=
      mul_le_mul hlo hexp_q (by norm_num) (by linarith)
    linarith
  have herr_lo_le : (9 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4)) ≤ (5 : ℝ) / (10 : ℝ) ^ (14 : ℕ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (110 : ℝ) * 870000000000 ≤ binLo stepInv j * Real.exp (binLo stepInv j / 4) :=
      mul_le_mul hlo hexp_q (by norm_num) (by linarith)
    linarith
  have hexp_110 : (10 : ℝ) ^ (40 : ℕ) ≤ Real.exp (binLo stepInv j) := by
    have h2 : (870000000000 : ℝ) ^ (4 : ℕ) ≤ Real.exp (binLo stepInv j) := by
      have hq4 : Real.exp (binLo stepInv j) = Real.exp (binLo stepInv j / 4) ^ (4 : ℕ) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hq4]; exact pow_le_pow_left₀ (by norm_num) hexp_q 4
    exact le_trans (by norm_num) h2
  -- 1. Count bound
  have hcnt0 : 0 ≤ box.countSci.mant := by
    by_cases hb0 : 0 ≤ box.countSci.mant
    · exact hb0
    · simp [hb0] at hokCnt
  have hcnt_ok : SciHi.MemUpper (oddPrimeBinCount (binLo stepInv j) (binHi stepInv j) : ℝ) box.countSci := by
    refine ⟨hcnt0, (oddPrimeBinCount_le_sharp_110_of_grh hGRH hlo hle).trans ?_⟩
    simp only [hcnt0, ↓reduceIte] at hokCnt
    -- Factor out `exp(binHi)` from numerator:
    have hnum_le : Real.exp (binHi stepInv j) - Real.exp (binLo stepInv j) +
        (6 / 5 : ℝ) * Real.exp ((3 / 4 : ℝ) * binHi stepInv j) +
        (6 / 5 : ℝ) * Real.exp ((3 / 4 : ℝ) * binLo stepInv j) ≤
        Real.exp (binHi stepInv j) * ((1 - Real.exp (-(1 / (stepInv : ℝ)))) +
          (12 / 5 : ℝ) * Real.exp (-(binHi stepInv j / 4))) := by
      have hsub1 : Real.exp (binLo stepInv j) = Real.exp (binHi stepInv j) * Real.exp (-(1 / (stepInv : ℝ))) := by
        rw [← Real.exp_add]; congr 1; linarith [hhi_sub_lo]
      have h34_hi : Real.exp ((3 / 4 : ℝ) * binHi stepInv j) =
          Real.exp (binHi stepInv j) * Real.exp (-(binHi stepInv j / 4)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h34_lo : Real.exp ((3 / 4 : ℝ) * binLo stepInv j) ≤ Real.exp ((3 / 4 : ℝ) * binHi stepInv j) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [hsub1, h34_hi] at *; linarith
    have hfac_le : (1 - Real.exp (-(1 / (stepInv : ℝ)))) +
        (12 / 5 : ℝ) * Real.exp (-(binHi stepInv j / 4)) ≤ ((omHi + qErr : ℕ) : ℝ) / (M20 : ℝ) := by
      push_cast; rw [add_div]; linarith
    have h10_pos : (0 : ℝ) < (10 : ℝ) := by norm_num
    have hmant_eq : (box.countSci.mant.toNat : ℝ) = (box.countSci.mant : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hcnt0
    have hcheckR : ((mant * (omHi + qErr) * stepInv : ℕ) : ℝ) * (10 : ℝ) ^ e10 ≤
        (box.countSci.mant : ℝ) * (M20 : ℝ) * ((j - 1 : ℕ) : ℝ) * (10 : ℝ) ^ box.countSci.exp10 := by
      split_ifs at hokCnt with hle_e
      · rw [Nat.ble_eq] at hokCnt
        have hR : ((mant * (omHi + qErr) * stepInv : ℕ) : ℝ) ≤
            (box.countSci.mant.toNat : ℝ) * (M20 : ℝ) * ((j - 1 : ℕ) : ℝ) * (10 : ℝ) ^ (box.countSci.exp10 - e10).toNat := by
          exact_mod_cast hokCnt
        rw [hmant_eq] at hR
        have hmul := mul_le_mul_of_nonneg_right hR (zpow_pos h10_pos e10).le
        have hpow : (10 : ℝ) ^ (box.countSci.exp10 - e10).toNat * (10 : ℝ) ^ e10 = (10 : ℝ) ^ box.countSci.exp10 := by
          rw [← zpow_natCast, ← zpow_add₀ h10_pos.ne', Int.toNat_of_nonneg (sub_nonneg.mpr hle_e), sub_add_cancel]
        calc ((mant * (omHi + qErr) * stepInv : ℕ) : ℝ) * (10 : ℝ) ^ e10
            ≤ ((box.countSci.mant : ℝ) * (M20 : ℝ) * ((j - 1 : ℕ) : ℝ) *
                (10 : ℝ) ^ (box.countSci.exp10 - e10).toNat) * (10 : ℝ) ^ e10 := hmul
          _ = (box.countSci.mant : ℝ) * (M20 : ℝ) * ((j - 1 : ℕ) : ℝ) *
                ((10 : ℝ) ^ (box.countSci.exp10 - e10).toNat * (10 : ℝ) ^ e10) := by ring
          _ = _ := by rw [hpow]
      · rw [Nat.ble_eq] at hokCnt
        have hR : ((mant * (omHi + qErr) * stepInv : ℕ) : ℝ) * (10 : ℝ) ^ (e10 - box.countSci.exp10).toNat ≤
            (box.countSci.mant.toNat : ℝ) * (M20 : ℝ) * ((j - 1 : ℕ) : ℝ) := by
          exact_mod_cast hokCnt
        rw [hmant_eq] at hR
        have hmul := mul_le_mul_of_nonneg_right hR (zpow_pos h10_pos box.countSci.exp10).le
        have hge : box.countSci.exp10 ≤ e10 := by lia
        have hpow : (10 : ℝ) ^ (e10 - box.countSci.exp10).toNat * (10 : ℝ) ^ box.countSci.exp10 = (10 : ℝ) ^ e10 := by
          rw [← zpow_natCast, ← zpow_add₀ h10_pos.ne', Int.toNat_of_nonneg (sub_nonneg.mpr hge), sub_add_cancel]
        calc ((mant * (omHi + qErr) * stepInv : ℕ) : ℝ) * (10 : ℝ) ^ e10
            = ((mant * (omHi + qErr) * stepInv : ℕ) : ℝ) *
                ((10 : ℝ) ^ (e10 - box.countSci.exp10).toNat * (10 : ℝ) ^ box.countSci.exp10) := by rw [hpow]
          _ = (((mant * (omHi + qErr) * stepInv : ℕ) : ℝ) * (10 : ℝ) ^ (e10 - box.countSci.exp10).toNat) *
                (10 : ℝ) ^ box.countSci.exp10 := by ring
          _ ≤ _ := hmul
    have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
    calc (Real.exp (binHi stepInv j) - Real.exp (binLo stepInv j) +
            (6 / 5 : ℝ) * Real.exp ((3 / 4 : ℝ) * binHi stepInv j) +
            (6 / 5 : ℝ) * Real.exp ((3 / 4 : ℝ) * binLo stepInv j)) / binLo stepInv j
        ≤ (Real.exp (binHi stepInv j) * (((omHi + qErr : ℕ) : ℝ) / (M20 : ℝ))) / binLo stepInv j := by
          refine div_le_div_of_nonneg_right ?_ hlo_pos.le
          exact hnum_le.trans (mul_le_mul_of_nonneg_left hfac_le (Real.exp_pos _).le)
      _ ≤ (((mant : ℝ) * (10 : ℝ) ^ e10) * (((omHi + qErr : ℕ) : ℝ) / (M20 : ℝ))) / binLo stepInv j :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hExp (by positivity)) hlo_pos.le
      _ = (((mant * (omHi + qErr) * stepInv : ℕ) : ℝ) * (10 : ℝ) ^ e10) / ((M20 : ℝ) * ((j - 1 : ℕ) : ℝ)) := by
          unfold binLo; push_cast; field_simp [hsR.ne', hM20_pos.ne', hj1_pos.ne']
      _ ≤ ((box.countSci.mant : ℝ) * (M20 : ℝ) * ((j - 1 : ℕ) : ℝ) * (10 : ℝ) ^ box.countSci.exp10) /
            ((M20 : ℝ) * ((j - 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hcheckR (by positivity)
      _ = box.countSci.val := by unfold SciHi.val; field_simp [hM20_pos.ne', hj1_pos.ne']
  -- 2. Mass bound via degree-5 Taylor of `log(1 + 1/(j - 1))`
  have hlog_eq : binHi stepInv j / binLo stepInv j = 1 + 1 / ((j - 1 : ℕ) : ℝ) := by
    unfold binHi binLo
    have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
    have hj_cast : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub (by lia), Nat.cast_one]; ring
    rw [div_div_div_cancel_right₀ hsR.ne', hj_cast]; field_simp [hj1_pos.ne']
  have hmass_ok : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) ≤ (box.massHi : ℝ) / (SCALE : ℝ) := by
    have hm_sh := (oddPrimeBinMass_bounds_sharp_of_grh hGRH (by linarith : 19 ≤ binLo stepInv j) hle).2.2
    have hlog_ub : Real.log (binHi stepInv j / binLo stepInv j) ≤
        let M18 : ℕ := 1000000000000000000
        let k : ℕ := j - 1
        (((ceilDivN M18 k : ℤ) - (M18 / (2 * k * k) : ℕ) + (ceilDivN M18 (3 * k * k * k) : ℤ) -
          (M18 / (4 * k * k * k * k) : ℕ) + (ceilDivN M18 (5 * k * k * k * k * k) : ℤ) : ℤ) : ℝ) / (M18 : ℝ) := by
      set k : ℕ := j - 1
      set M18 : ℕ := 1000000000000000000
      have hk_pos : 0 < k := by dsimp [k]; lia
      have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      have hM18_pos : (0 : ℝ) < (M18 : ℝ) := by dsimp [M18]; norm_num
      rw [hlog_eq]
      have ht := log_one_add_le_deg5 (t := 1 / (k : ℝ)) (by positivity)
      have h1 := le_ceilDivN_real M18 k hk_pos
      have h2 := nat_div_real_le M18 (2 * k * k) (by positivity)
      have h3 := le_ceilDivN_real M18 (3 * k * k * k) (by positivity)
      have h4 := nat_div_real_le M18 (4 * k * k * k * k) (by positivity)
      have h5 := le_ceilDivN_real M18 (5 * k * k * k * k * k) (by positivity)
      rw [le_div_iff₀ hM18_pos]
      have hpow : (1 / (k : ℝ) - (1 / (k : ℝ)) ^ 2 / 2 + (1 / (k : ℝ)) ^ 3 / 3 -
          (1 / (k : ℝ)) ^ 4 / 4 + (1 / (k : ℝ)) ^ 5 / 5) * (M18 : ℝ) =
          (M18 : ℝ) / (k : ℝ) - (M18 : ℝ) / ((2 * k * k : ℕ) : ℝ) +
          (M18 : ℝ) / ((3 * k * k * k : ℕ) : ℝ) - (M18 : ℝ) / ((4 * k * k * k * k : ℕ) : ℝ) +
          (M18 : ℝ) / ((5 * k * k * k * k * k : ℕ) : ℝ) := by
        push_cast; field_simp [hkR.ne']
      simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
      have hmul := mul_le_mul_of_nonneg_right ht hM18_pos.le
      linarith only [hmul, hpow, h1, h2, h3, h4, h5]
    set M18 : ℕ := 1000000000000000000
    set k : ℕ := j - 1
    set mHi18 : ℤ := (ceilDivN M18 k : ℤ) - (M18 / (2 * k * k) : ℕ) +
      (ceilDivN M18 (3 * k * k * k) : ℤ) - (M18 / (4 * k * k * k * k) : ℕ) +
      (ceilDivN M18 (5 * k * k * k * k * k) : ℤ) + 30000
    have hM18_eq : (M18 : ℝ) = (SCALE : ℝ) * (100000000 : ℝ) := by unfold SCALE; norm_num [M18]
    have h30k : (3 : ℝ) / (10 : ℝ) ^ (14 : ℕ) = (30000 : ℝ) / (M18 : ℝ) := by norm_num [M18]
    have hcomb : Real.log (binHi stepInv j / binLo stepInv j) + (3 : ℝ) / (10 : ℝ) ^ (14 : ℕ) ≤
        (mHi18 : ℝ) / (M18 : ℝ) := by
      have : (mHi18 : ℝ) / (M18 : ℝ) =
          (((ceilDivN M18 k : ℤ) - (M18 / (2 * k * k) : ℕ) + (ceilDivN M18 (3 * k * k * k) : ℤ) -
            (M18 / (4 * k * k * k * k) : ℕ) + (ceilDivN M18 (5 * k * k * k * k * k) : ℤ) : ℤ) : ℝ) / (M18 : ℝ) +
          (30000 : ℝ) / (M18 : ℝ) := by dsimp [mHi18]; push_cast; ring
      linarith
    have hcd := le_ceilDiv_real mHi18 (show (0 : ℤ) < 100000000 by decide)
    have hbox : ((ceilDiv mHi18 100000000 : ℤ) : ℝ) ≤ (box.massHi : ℝ) := by exact_mod_cast hokMass
    have hdiv : (mHi18 : ℝ) / (M18 : ℝ) ≤ (box.massHi : ℝ) / (SCALE : ℝ) := by
      rw [hM18_eq, div_mul_eq_div_div, div_right_comm]
      exact div_le_div_of_nonneg_right (hcd.trans hbox) hS_pos.le
    linarith
  -- 3. Square mass bound
  have hsq_ok : oddPrimeBinSquareMass (binLo stepInv j) (binHi stepInv j) ≤
      (box.squareMassHi : ℝ) / (SCALE : ℝ) := by
    have h1 := oddPrimeBinSquareMass_le_mass_mul_exp_neg (binLo stepInv j) (binHi stepInv j)
    have h2 : (box.massHi : ℝ) / (SCALE : ℝ) ≤ 1 := by
      rw [div_le_one hS_pos]; unfold SCALE; exact_mod_cast hokSq2
    have h3 : Real.exp (-binLo stepInv j) ≤ 1 / (SCALE : ℝ) := by
      rw [Real.exp_neg, ← one_div]
      refine one_div_le_one_div_of_le hS_pos ?_
      have : (SCALE : ℝ) ≤ (10 : ℝ) ^ (40 : ℕ) := by unfold SCALE; norm_num
      exact this.trans hexp_110
    have h4 : (1 : ℝ) / (SCALE : ℝ) ≤ (box.squareMassHi : ℝ) / (SCALE : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hokSq1) hS_pos.le
    have h5 : oddPrimeBinMass (binLo stepInv j) (binHi stepInv j) * Real.exp (-binLo stepInv j) ≤
        1 * (1 / (SCALE : ℝ)) :=
      mul_le_mul (hmass_ok.trans h2) h3 (Real.exp_pos _).le zero_le_one
    linarith
  -- 4. Survival bounds via `exp(-log(b/a)) = (j - 1) / j`
  have hsurv := oddPrimeBinSurvival_bounds_sharp_of_grh hGRH (by linarith : 19 ≤ binLo stepInv j) hle
  have hexp_log : Real.exp (-Real.log (binHi stepInv j / binLo stepInv j)) =
      ((j - 1 : ℕ) : ℝ) / (j : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (div_pos (by linarith) hlo_pos), inv_div]
    unfold binLo binHi; rw [div_div_div_cancel_right₀ hsR.ne']
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by lia)
  have hsLo_ok : (box.survivalLo : ℝ) / (SCALE : ℝ) ≤ oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) := by
    have h1 : (box.survivalLo : ℝ) / (SCALE : ℝ) ≤
        (((j - 1 : ℕ) : ℝ) / (j : ℝ)) * (1 - (4 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) := by
      have hR : (box.survivalLo : ℝ) * (j : ℝ) * (100000000000000 : ℝ) ≤
          ((j - 1 : ℕ) : ℝ) * (99999999999996 : ℝ) * (SCALE : ℝ) := by exact_mod_cast hokSLo
      rw [div_le_iff₀ hS_pos]
      have heq : (((j - 1 : ℕ) : ℝ) / (j : ℝ)) * (1 - (4 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) * (SCALE : ℝ) =
          (((j - 1 : ℕ) : ℝ) * (99999999999996 : ℝ) * (SCALE : ℝ)) / ((j : ℝ) * (100000000000000 : ℝ)) := by
        field_simp [hj_pos.ne']; ring
      rw [heq, le_div_iff₀ (by positivity)]
      linarith
    -- Show `((j - 1)/j) * (1 - 4e-14) ≤ exp(-((log(b/a) + errHi) / (1 - m)))`:
    have hm_le : 1 / (Real.exp (binLo stepInv j) - 1) ≤ (1 : ℝ) / (10 : ℝ) ^ (30 : ℕ) := by
      refine one_div_le_one_div_of_le (by positivity) ?_; linarith only [hexp_110]
    have hm_nn : 0 ≤ 1 / (Real.exp (binLo stepInv j) - 1) :=
      div_nonneg zero_le_one (by linarith only [hexp_110])
    have hlog_le1 : Real.log (binHi stepInv j / binLo stepInv j) ≤ 1 := by
      rw [hlog_eq]
      have h1' := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((j - 1 : ℕ) : ℝ) by positivity)
      have : 1 / ((j - 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr (by lia))).mpr (by exact_mod_cast (show 1 ≤ j - 1 by lia))
      linarith only [h1', this]
    have hdiv_le : (Real.log (binHi stepInv j / binLo stepInv j) +
        (5 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4))) /
        (1 - 1 / (Real.exp (binLo stepInv j) - 1)) ≤
        Real.log (binHi stepInv j / binLo stepInv j) + (4 : ℝ) / (10 : ℝ) ^ (14 : ℕ) := by
      have h1m : 0 < 1 - 1 / (Real.exp (binLo stepInv j) - 1) := by linarith only [hm_le]
      rw [div_le_iff₀ h1m]
      have hlog_nn : 0 ≤ Real.log (binHi stepInv j / binLo stepInv j) :=
        Real.log_nonneg ((one_le_div hlo_pos).mpr hle)
      nlinarith only [herr_hi_le, hm_le, hm_nn, hlog_le1, hlog_nn]
    have hexp_step : (((j - 1 : ℕ) : ℝ) / (j : ℝ)) * (1 - (4 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) ≤
        Real.exp (-((Real.log (binHi stepInv j / binLo stepInv j) +
          (5 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4))) /
          (1 - 1 / (Real.exp (binLo stepInv j) - 1)))) := by
      have h2 : 1 - (4 : ℝ) / (10 : ℝ) ^ (14 : ℕ) ≤ Real.exp (-((4 : ℝ) / (10 : ℝ) ^ (14 : ℕ))) := by
        linarith [Real.add_one_le_exp (-((4 : ℝ) / (10 : ℝ) ^ (14 : ℕ)))]
      calc (((j - 1 : ℕ) : ℝ) / (j : ℝ)) * (1 - (4 : ℝ) / (10 : ℝ) ^ (14 : ℕ))
          ≤ Real.exp (-Real.log (binHi stepInv j / binLo stepInv j)) *
              Real.exp (-((4 : ℝ) / (10 : ℝ) ^ (14 : ℕ))) := by
            rw [hexp_log]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.exp (-(Real.log (binHi stepInv j / binLo stepInv j) + (4 : ℝ) / (10 : ℝ) ^ (14 : ℕ))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg hdiv_le)
    exact (h1.trans hexp_step).trans hsurv.1
  have hsHi_ok : oddPrimeBinSurvival (binLo stepInv j) (binHi stepInv j) ≤ (box.survivalHi : ℝ) / (SCALE : ℝ) := by
    have h1 : (((j - 1 : ℕ) : ℝ) / (j : ℝ)) * (1 + (6 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) ≤
        (box.survivalHi : ℝ) / (SCALE : ℝ) := by
      have hR : ((j - 1 : ℕ) : ℝ) * (100000000000006 : ℝ) * (SCALE : ℝ) ≤
          (box.survivalHi : ℝ) * (j : ℝ) * (100000000000000 : ℝ) := by exact_mod_cast hokSHi
      rw [le_div_iff₀ hS_pos]
      have heq : (((j - 1 : ℕ) : ℝ) / (j : ℝ)) * (1 + (6 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) * (SCALE : ℝ) =
          (((j - 1 : ℕ) : ℝ) * (100000000000006 : ℝ) * (SCALE : ℝ)) / ((j : ℝ) * (100000000000000 : ℝ)) := by
        field_simp [hj_pos.ne']; ring
      rw [heq, div_le_iff₀ (by positivity)]
      linarith
    have hexp5 : Real.exp ((5 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) ≤ 1 + (6 : ℝ) / (10 : ℝ) ^ (14 : ℕ) := by
      have h := exp_le_sum_pow_div_fact_add (x := (5 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) (by positivity) (by norm_num) 2
      norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith
    have hexp_step : Real.exp (-(Real.log (binHi stepInv j / binLo stepInv j) -
          (9 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4)))) ≤
        (((j - 1 : ℕ) : ℝ) / (j : ℝ)) * (1 + (6 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) := by
      calc Real.exp (-(Real.log (binHi stepInv j / binLo stepInv j) -
              (9 / 2 : ℝ) / (binLo stepInv j * Real.exp (binLo stepInv j / 4))))
          ≤ Real.exp (-Real.log (binHi stepInv j / binLo stepInv j) + (5 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) :=
            Real.exp_le_exp.mpr (by linarith [herr_lo_le])
        _ = Real.exp (-Real.log (binHi stepInv j / binLo stepInv j)) * Real.exp ((5 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) :=
            Real.exp_add _ _
        _ ≤ (((j - 1 : ℕ) : ℝ) / (j : ℝ)) * (1 + (6 : ℝ) / (10 : ℝ) ^ (14 : ℕ)) := by
            rw [hexp_log]; exact mul_le_mul_of_nonneg_left hexp5 (by positivity)
    exact (hsurv.2.trans hexp_step).trans h1
  exact ⟨hcnt_ok, hmass_ok, hsq_ok, hokS0, ⟨hsLo_ok, hsHi_ok⟩⟩

private lemma normSci20_ge (m : ℕ) (e : ℤ) :
    (m : ℝ) * (10 : ℝ) ^ e ≤ ((normSci20 m e).1 : ℝ) * (10 : ℝ) ^ (normSci20 m e).2 := by
  unfold normSci20
  split_ifs
  · have hcd := le_ceilDivN_real m 10 (by decide)
    have h10 : (10 : ℝ) ^ (e + 1) = (10 : ℝ) * (10 : ℝ) ^ e := by
      rw [zpow_add_one₀ (by norm_num), mul_comm]
    dsimp only
    rw [h10]
    have hmul := mul_le_mul_of_nonneg_right hcd (by positivity : 0 ≤ (10 : ℝ) * (10 : ℝ) ^ e)
    have hsimp : ((m : ℝ) / (10 : ℝ)) * ((10 : ℝ) * (10 : ℝ) ^ e) = (m : ℝ) * (10 : ℝ) ^ e := by ring
    linarith
  · exact le_rfl

private lemma checkGrhTailChunk_valid
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {stepInv jStart eHi omHi em4Hi : ℕ} {bins : BinTab}
    (hs : 0 < stepInv)
    (h110 : 110 * stepInv + 1 ≤ jStart)
    (heHi : Real.exp (1 / (stepInv : ℝ)) ≤ (eHi : ℝ) / (M20 : ℝ))
    (hOm : 1 - Real.exp (-(1 / (stepInv : ℝ))) ≤ (omHi : ℝ) / (M20 : ℝ))
    (hem4 : Real.exp (-(1 / (4 * (stepInv : ℝ)))) ≤ (em4Hi : ℝ) / (M20 : ℝ))
    (fuel j mant : ℕ) (e10 : ℤ) (qErr : ℕ) (res : ℕ × ℤ × ℕ)
    (hj1 : 1 ≤ j)
    (hExp : Real.exp (((j - 1 : ℕ) : ℝ) / (stepInv : ℝ)) ≤ (mant : ℝ) * (10 : ℝ) ^ e10)
    (hQ : (12 / 5 : ℝ) * Real.exp (-(((j - 1 : ℕ) : ℝ) / (4 * (stepInv : ℝ)))) ≤ (qErr : ℝ) / (M20 : ℝ))
    (hchk : checkGrhTailChunk stepInv jStart eHi omHi em4Hi bins fuel j mant e10 qErr = some res)
    (k : ℕ) (hkStart : jStart ≤ k) (hjk : j ≤ k) (hlt : k < j + fuel) :
    ∃ box : PrimeBinData, bins.get k = some box ∧ PrimeBinValid stepInv k box := by
  induction fuel generalizing j mant e10 qErr with
  | zero => lia
  | succ fuel ih =>
    rcases checkGrhTailChunk_succ hchk with ⟨m', e', q', hstep, hrest⟩
    rcases checkGrhTailStep_eq_some hstep with ⟨hns, hq_eq, hbox_of_ge⟩
    have hM20_pos : (0 : ℝ) < (M20 : ℝ) := by unfold M20; norm_num
    have hM20_nat : 0 < M20 := by decide
    have hsR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hs
    set rawM : ℕ := ceilDivN (mant * eHi) M20
    have hExp_raw : Real.exp ((j : ℝ) / (stepInv : ℝ)) ≤ (rawM : ℝ) * (10 : ℝ) ^ e10 := by
      have h1 : Real.exp ((j : ℝ) / (stepInv : ℝ)) =
          Real.exp (((j - 1 : ℕ) : ℝ) / (stepInv : ℝ)) * Real.exp (1 / (stepInv : ℝ)) := by
        rw [← Real.exp_add]; congr 1; rw [Nat.cast_sub hj1, Nat.cast_one]; ring
      have h2 : Real.exp ((j : ℝ) / (stepInv : ℝ)) ≤ ((mant : ℝ) * (10 : ℝ) ^ e10) * ((eHi : ℝ) / (M20 : ℝ)) := by
        rw [h1]; exact mul_le_mul hExp heHi (Real.exp_pos _).le (by positivity)
      have h3 := le_ceilDivN_real (mant * eHi) M20 hM20_nat
      push_cast at h3
      have h4 : ((mant : ℝ) * (10 : ℝ) ^ e10) * ((eHi : ℝ) / (M20 : ℝ)) =
          (((mant : ℝ) * (eHi : ℝ)) / (M20 : ℝ)) * (10 : ℝ) ^ e10 := by ring
      rw [h4] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right h3 (zpow_pos (by norm_num : (0 : ℝ) < 10) _).le)
    have hExp' : Real.exp ((j : ℝ) / (stepInv : ℝ)) ≤ (m' : ℝ) * (10 : ℝ) ^ e' := by
      have hge := normSci20_ge rawM e10
      have hm1 : (normSci20 rawM e10).1 = m' := congrArg Prod.fst hns
      have he1 : (normSci20 rawM e10).2 = e' := congrArg Prod.snd hns
      rw [hm1, he1] at hge
      exact hExp_raw.trans hge
    have hQ' : (12 / 5 : ℝ) * Real.exp (-((j : ℝ) / (4 * (stepInv : ℝ)))) ≤ (q' : ℝ) / (M20 : ℝ) := by
      rw [← hq_eq]
      have h1 : (12 / 5 : ℝ) * Real.exp (-((j : ℝ) / (4 * (stepInv : ℝ)))) =
          ((12 / 5 : ℝ) * Real.exp (-(((j - 1 : ℕ) : ℝ) / (4 * (stepInv : ℝ))))) *
            Real.exp (-(1 / (4 * (stepInv : ℝ)))) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; rw [Nat.cast_sub hj1, Nat.cast_one]; ring
      have h2 : (12 / 5 : ℝ) * Real.exp (-((j : ℝ) / (4 * (stepInv : ℝ)))) ≤
          ((qErr : ℝ) / (M20 : ℝ)) * ((em4Hi : ℝ) / (M20 : ℝ)) := by
        rw [h1]; exact mul_le_mul hQ hem4 (Real.exp_pos _).le (by positivity)
      have h3 := le_ceilDivN_real (qErr * em4Hi) M20 hM20_nat
      push_cast at h3
      have h4 : ((qErr : ℝ) / (M20 : ℝ)) * ((em4Hi : ℝ) / (M20 : ℝ)) =
          (((qErr : ℝ) * (em4Hi : ℝ)) / (M20 : ℝ)) / (M20 : ℝ) := by ring
      rw [h4] at h2
      exact h2.trans (div_le_div_of_nonneg_right h3 hM20_pos.le)
    rcases eq_or_lt_of_le hjk with rfl | hlt_jk
    · rcases hbox_of_ge hkStart with ⟨box, hget, hokBox⟩
      have hlo_j : 110 ≤ binLo stepInv j := by
        unfold binLo; rw [le_div_iff₀ hsR]
        have : 110 * stepInv ≤ j - 1 := by lia
        exact_mod_cast this
      have hQ_bin : (12 / 5 : ℝ) * Real.exp (-(binHi stepInv j / 4)) ≤ (q' : ℝ) / (M20 : ℝ) := by
        refine Eq.trans_le ?_ hQ'
        unfold binHi; congr 2; ring
      exact ⟨box, hget, primeBinValid_of_checkGrhTailBox hGRH hs hlo_j hExp' hOm hQ_bin hokBox⟩
    · exact ih (j + 1) m' e' q' (by lia) (by rwa [Nat.add_sub_cancel]) (by rwa [Nat.add_sub_cancel])
        hrest (by lia) (by lia)

/-- **Master Soundness Theorem for `checkGrhTailRange`**:
    certifies `PrimeGridValidOn grid jStart jEnd` directly from `UpstreamGRHPremise`! -/
theorem primeGridValidOn_of_checkGrhTailRange
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {grid : SharedPrimeGrid} {stepInv jStart jEnd eHi omHi em4Hi : ℕ}
    (hstep : grid.stepInv = stepInv)
    (hs : 0 < stepInv)
    (h110 : 110 * stepInv + 1 ≤ jStart)
    (heHi : Real.exp (1 / (stepInv : ℝ)) ≤ (eHi : ℝ) / (M20 : ℝ))
    (hOm : 1 - Real.exp (-(1 / (stepInv : ℝ))) ≤ (omHi : ℝ) / (M20 : ℝ))
    (hem4 : Real.exp (-(1 / (4 * (stepInv : ℝ)))) ≤ (em4Hi : ℝ) / (M20 : ℝ))
    (hchk : checkGrhTailRange stepInv jStart jEnd eHi omHi em4Hi grid.bins = true) :
    PrimeGridValidOn grid jStart jEnd := by
  refine ⟨by rwa [hstep], fun j hj1 hj2 => ?_⟩
  unfold checkGrhTailRange at hchk
  rcases Option.isSome_iff_exists.mp hchk with ⟨res, hres⟩
  have h0_exp : Real.exp (((1 - 1 : ℕ) : ℝ) / (stepInv : ℝ)) ≤ (M20 : ℝ) * (10 : ℝ) ^ (-20 : ℤ) := by
    simp only [Nat.sub_self, Nat.cast_zero, zero_div, Real.exp_zero]
    unfold M20; norm_num
  have h0_q : (12 / 5 : ℝ) * Real.exp (-(((1 - 1 : ℕ) : ℝ) / (4 * (stepInv : ℝ)))) ≤
      ((24 * 10000000000000000000 : ℕ) : ℝ) / (M20 : ℝ) := by
    simp only [Nat.sub_self, Nat.cast_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    unfold M20; norm_num
  have hres' := checkGrhTailChunk_valid hGRH hs h110 heHi hOm hem4 jEnd 1 M20 (-20)
    (24 * 10000000000000000000) res le_rfl h0_exp h0_q hres j hj1 (by lia) (by lia)
  rwa [hstep]

/-- **Certified Pure-GRH Tail Validity for `sharedGrid1` (`j ∈ [111, 303]`, `193` bins, `u ≥ 110`)**. -/
theorem sharedGrid1_tail_valid_of_grh (hGRH : CitedPremises.UpstreamGRHPremise) :
    PrimeGridValidOn SharedDataInternal.sharedGrid1 111 303 :=
  primeGridValidOn_of_checkGrhTailRange hGRH
    (stepInv := 1) (eHi := E1_HI) (omHi := ONE_M_EM1_HI) (em4Hi := EM4_1_HI)
    rfl (by decide) (by decide)
    (by simpa using exp_one_le_E1_HI)
    (by simpa using one_sub_exp_neg_one_le)
    (by simpa using exp_neg_quarter_le)
    check_sharedGrid1_tail

/-- **Certified Pure-GRH Tail Validity for `sharedGridExt1` (`j ∈ [111, 1201]`, `1,091` bins, `u ≥ 110`)**. -/
theorem sharedGridExt1_tail_valid_of_grh (hGRH : CitedPremises.UpstreamGRHPremise) :
    PrimeGridValidOn sharedGridExt1 111 1201 :=
  primeGridValidOn_of_checkGrhTailRange hGRH
    (stepInv := 1) (eHi := E1_HI) (omHi := ONE_M_EM1_HI) (em4Hi := EM4_1_HI)
    rfl (by decide) (by decide)
    (by simpa using exp_one_le_E1_HI)
    (by simpa using one_sub_exp_neg_one_le)
    (by simpa using exp_neg_quarter_le)
    check_sharedGridExt1_tail

/-- **Certified Pure-GRH Tail Validity for `sharedGrid2` (`j ∈ [237, 590]`, `354` bins, `u ≥ 118`)**. -/
theorem sharedGrid2_tail_valid_of_grh (hGRH : CitedPremises.UpstreamGRHPremise) :
    PrimeGridValidOn SharedDataInternal.sharedGrid2 237 590 :=
  primeGridValidOn_of_checkGrhTailRange hGRH
    (stepInv := 2) (eHi := E2_HI) (omHi := ONE_M_EM2_HI) (em4Hi := EM4_2_HI)
    rfl (by decide) (by decide)
    (by simpa using exp_half_le_E2_HI)
    (by simpa using one_sub_exp_neg_half_le)
    (by rw [show (4 : ℝ) * ((2 : ℕ) : ℝ) = 8 by norm_num]; exact exp_neg_eighth_le)
    check_sharedGrid2_tail

end BuchstabSwitchingK2.FiniteSlabs


