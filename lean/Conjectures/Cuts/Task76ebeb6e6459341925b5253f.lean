import Mathlib
import Conjectures.Cuts.Task474580c269b155c270797611
import Conjectures.Cuts.Task24217a10f3a81339c35d7d37
import Conjectures.Cuts.Taskace6e0920f991fa2ec0ca46e

/-!
Finite-horizon thin prime reservoir for all sliding windows (X, X + H] with sqrt X <= H <= X.
Proves L-goldbach-cut-76ebeb6e6459341925b5253f (final premise of L-goldbach-thin-prime-reservoir).
References verified community modules:
- Conjectures.Cuts.Task474580c269b155c270797611
- Conjectures.Cuts.Task24217a10f3a81339c35d7d37
- Conjectures.Cuts.Taskace6e0920f991fa2ec0ca46e
-/

namespace ThinReservoirProof

noncomputable def singularFactor (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

def squareEvenWindow (k : ℕ) : Finset ℕ :=
  (Finset.Ioc (k ^ 2) ((k + 1) ^ 2)).filter Even

def candPrimes (k n : ℕ) : Finset ℕ :=
  (Finset.Icc k (k ^ 2 / 2)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))

noncomputable def rawWeight (p : ℕ) : ℝ :=
  Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) / (p : ℝ)

noncomputable def dyadicGoodSet (c0 : ℝ) (k : ℕ) : Finset ℕ :=
  (squareEvenWindow k).filter fun n =>
    c0 * Real.log (Real.log (k : ℝ)) ≤ ∑ p ∈ candPrimes k n, rawWeight p

section Part1Sec
namespace Part1
open Finset Filter MeasureTheory
open scoped BigOperators Topology Interval

/-! ### Section 1: Elementary Real and Integral Helpers -/

section Helpers

private lemma norm_Ve_le_mul_rpow {X y h : ℝ} {ρ : ℂ}
    (hX : 0 < X) (hy : X / 2 ≤ y) (hh : 0 ≤ h)
    (hρ0 : 0 < ρ.re) (hρ1 : ρ.re ≤ 1) :
    ‖V1e.Ve y h ρ‖ ≤ 2 * h * X ^ (ρ.re - 1) := by
  have hXh : 0 < X / 2 := by positivity
  rw [V1e.Vmc y h ρ hρ0]
  have hb : ∀ u ∈ Set.uIoc y (y + h), ‖(u : ℂ) ^ (ρ - 1)‖ ≤ (X / 2) ^ (ρ.re - 1) := by
    intro u hu
    rw [Set.uIoc_of_le (by linarith : y ≤ y + h)] at hu
    have hXu : X / 2 ≤ u := hy.trans hu.1.le
    have hup : 0 < u := hXh.trans_le hXu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hup]
    simp only [Complex.sub_re, Complex.one_re]
    exact Real.rpow_le_rpow_of_nonpos hXh hXu (by linarith)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hlen : |y + h - y| = h := by
    rw [add_sub_cancel_left, abs_of_nonneg hh]
  rw [hlen] at hint
  have hdiv : (X / 2) ^ (ρ.re - 1) ≤ 2 * X ^ (ρ.re - 1) := by
    rw [Real.div_rpow hX.le (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : (2 : ℝ) ^ (ρ.re - 1) ≥ (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
    rw [Real.rpow_neg_one] at h2
    have h2p : 0 < (2 : ℝ) ^ (ρ.re - 1) := Real.rpow_pos_of_pos (by norm_num) _
    rw [div_le_iff₀ h2p]
    have hXp : 0 ≤ X ^ (ρ.re - 1) := Real.rpow_nonneg hX.le _
    calc X ^ (ρ.re - 1) = 2 * X ^ (ρ.re - 1) * (2 : ℝ)⁻¹ := by ring
      _ ≤ 2 * X ^ (ρ.re - 1) * (2 : ℝ) ^ (ρ.re - 1) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  calc ‖∫ u in y..y + h, (u : ℂ) ^ (ρ - 1)‖
      ≤ (X / 2) ^ (ρ.re - 1) * h := hint
    _ ≤ (2 * X ^ (ρ.re - 1)) * h := mul_le_mul_of_nonneg_right hdiv hh
    _ = 2 * h * X ^ (ρ.re - 1) := by ring

private lemma norm_V3q_le_of_bound {f : ℝ → ℂ} {y δ M : ℝ}
    (hδ : 0 < δ)
    (hf : ∀ u ∈ Set.Icc (y - δ) y, ‖f u‖ ≤ M) :
    ‖V6i.V3q f δ y‖ ≤ M := by
  unfold V6i.V3q
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  have hb : ∀ u ∈ Set.uIoc (y - δ) y, ‖f u‖ ≤ M := by
    intro u hu
    rw [Set.uIoc_of_le (by linarith : y - δ ≤ y)] at hu
    exact hf u ⟨hu.1.le, hu.2⟩
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hlen : |y - (y - δ)| = δ := by
    rw [show y - (y - δ) = δ by ring, abs_of_pos hδ]
  rw [hlen] at hint
  calc δ⁻¹ * ‖∫ u in y - δ..y, f u‖
      ≤ δ⁻¹ * (M * δ) := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = M := by field_simp

private lemma rpow_sqrt_two_mul_sub_two {X β : ℝ} (hX : 0 < X) :
    (Real.sqrt X) ^ (2 * β - 2) = X ^ (β - 1) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX.le]
  congr 1
  ring

private lemma interval_cs_nonneg {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t)
    (hfc : Continuous f) (hgc : Continuous g) :
    (∫ t in a..b, f t * g t) ≤
      Real.sqrt (∫ t in a..b, (f t) ^ 2) * Real.sqrt (∫ t in a..b, (g t) ^ 2) := by
  set I1 := ∫ t in a..b, (f t) ^ 2
  set I2 := ∫ t in a..b, (g t) ^ 2
  set J := ∫ t in a..b, f t * g t
  have hI1 : 0 ≤ I1 := intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg (f t))
  have hI2 : 0 ≤ I2 := intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg (g t))
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg hab (fun t _ => mul_nonneg (hf0 t) (hg0 t))
  have hsq : J ^ 2 ≤ I1 * I2 := by
    by_cases hI2z : I2 = 0
    · have hquad : ∀ s : ℝ, 0 ≤ I1 + 2 * s * J + s ^ 2 * I2 := by
        intro s
        have hnn : 0 ≤ ∫ t in a..b, (f t + s * g t) ^ 2 :=
          intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
        have hexp : (∫ t in a..b, (f t + s * g t) ^ 2) = I1 + 2 * s * J + s ^ 2 * I2 := by
          have h1 : ∀ t, (f t + s * g t) ^ 2 = (f t) ^ 2 + (2 * s) * (f t * g t) + s ^ 2 * (g t) ^ 2 := by
            intro t; ring
          simp_rw [h1]
          have hi1 : IntervalIntegrable (fun t => (f t) ^ 2) volume a b :=
            (hfc.pow 2).intervalIntegrable a b
          have hi2 : IntervalIntegrable (fun t => 2 * s * (f t * g t)) volume a b :=
            ((hfc.mul hgc).const_mul _).intervalIntegrable a b
          have hi3 : IntervalIntegrable (fun t => s ^ 2 * (g t) ^ 2) volume a b :=
            ((hgc.pow 2).const_mul _).intervalIntegrable a b
          rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
              intervalIntegral.integral_add hi1 hi2,
              intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const_mul]
        linarith
      rw [hI2z, mul_zero]
      by_contra hpos
      push Not at hpos
      have hJpos : 0 < J := by nlinarith
      have hbad := hquad (-(I1 + 1) / (2 * J))
      rw [hI2z, mul_zero, add_zero] at hbad
      have hcalc : 2 * (-(I1 + 1) / (2 * J)) * J = -(I1 + 1) := by field_simp
      linarith
    · have hI2p : 0 < I2 := lt_of_le_of_ne hI2 (Ne.symm hI2z)
      have hnn : 0 ≤ ∫ t in a..b, (I2 * f t - J * g t) ^ 2 :=
        intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
      have h1 : ∀ t, (I2 * f t - J * g t) ^ 2 =
          I2 ^ 2 * (f t) ^ 2 - (2 * I2 * J) * (f t * g t) + J ^ 2 * (g t) ^ 2 := by
        intro t; ring
      simp_rw [h1] at hnn
      have hi1 : IntervalIntegrable (fun t => I2 ^ 2 * (f t) ^ 2) volume a b :=
        ((hfc.pow 2).const_mul _).intervalIntegrable a b
      have hi2 : IntervalIntegrable (fun t => (2 * I2 * J) * (f t * g t)) volume a b :=
        ((hfc.mul hgc).const_mul _).intervalIntegrable a b
      have hi3 : IntervalIntegrable (fun t => J ^ 2 * (g t) ^ 2) volume a b :=
        ((hgc.pow 2).const_mul _).intervalIntegrable a b
      rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
          intervalIntegral.integral_sub hi1 hi2,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul] at hnn
      nlinarith
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hJ, Real.sqrt_mul hI1] at h1
  exact h1

end Helpers

/-! ### Section 2: Pointwise Short-Interval Prime-in-AP Bound -/

section PointwiseShortAP

open OAI.Ostmann
open scoped Classical

private lemma eventually_log_pow_le_rpow (C : ℝ) (hC : 0 ≤ C) (k : ℕ) (α : ℝ) (hα : 0 < α) :
    ∀ᶠ X : ℝ in atTop, C * (Real.log X) ^ k ≤ X ^ α := by
  have hlo := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hα).bound (show (0 : ℝ) < 1 / (C + 1) by positivity)
  filter_upwards [hlo, eventually_ge_atTop (1 : ℝ)] with X hX hX1
  have hL0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hXp : 0 ≤ X ^ α := Real.rpow_nonneg (by linarith) _
  have hX' : (Real.log X) ^ k ≤ (1 / (C + 1)) * X ^ α := by
    simpa only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hL0 k),
      Real.norm_of_nonneg hXp] using hX
  have hmul := mul_le_mul_of_nonneg_left hX' hC
  have hfrac : C * (1 / (C + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by linarith)]
    linarith
  calc C * (Real.log X) ^ k
      ≤ C * ((1 / (C + 1)) * X ^ α) := hmul
    _ = (C * (1 / (C + 1))) * X ^ α := by ring
    _ ≤ 1 * X ^ α := mul_le_mul_of_nonneg_right hfrac hXp
    _ = X ^ α := one_mul _

/-- Pointwise bound for the principal character short-interval prime error `V42 h y`
    for `y ∈ [X, 2*X]` and `h ∈ [X^(15/16), X]`. -/
private theorem pointwise_principal_short (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ (X y : ℝ) (h : ℕ),
      X₀ ≤ X → y ∈ Set.Icc X (2 * X) →
      X ^ (15 / 16 : ℝ) ≤ (h : ℝ) → (h : ℝ) ≤ X →
      ‖V7e.V42 h y‖ ≤ C * (h : ℝ) / (Real.log X) ^ A := by
  obtain ⟨D, hD, hV10s⟩ := V86.V10s
  obtain ⟨Cw, hCw, Xw, hWeight⟩ := ThinWeights.full_principal_log_weight A
  obtain ⟨Xz, hZgap⟩ := Vqx.Vwg A
  have hlog_ge : ∀ᶠ X : ℝ in atTop, 2 ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually_ge_atTop 2
  have hsqrt_ge : ∀ᶠ X : ℝ in atTop, max Xw Xz ≤ Real.sqrt X :=
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (max Xw Xz)
  have hpow1 : ∀ᶠ X : ℝ in atTop, (Real.log X) ^ (A + 1) ≤ X ^ (1 / 16 : ℝ) := by
    simpa only [one_mul] using eventually_log_pow_le_rpow 1 (by norm_num) (A + 1) (1 / 16) (by norm_num)
  have hpow2 : ∀ᶠ X : ℝ in atTop, (2 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
    have h := eventually_log_pow_le_rpow 2 (by norm_num) 0 (1 / 8) (by norm_num)
    filter_upwards [h] with X hX
    simpa only [pow_zero, mul_one] using hX
  have hpow3 : ∀ᶠ X : ℝ in atTop, (2 : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
    have h := eventually_log_pow_le_rpow 2 (by norm_num) 0 (1 / 4) (by norm_num)
    filter_upwards [h] with X hX
    simpa only [pow_zero, mul_one] using hX
  have hev : ∀ᶠ X : ℝ in atTop,
      4 ≤ X ∧ 2 ≤ Real.log X ∧ max Xw Xz ≤ Real.sqrt X ∧
      (Real.log X) ^ (A + 1) ≤ X ^ (1 / 16 : ℝ) ∧
      (2 : ℝ) ≤ X ^ (1 / 8 : ℝ) ∧ (2 : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
    filter_upwards [eventually_ge_atTop (4 : ℝ), hlog_ge, hsqrt_ge, hpow1, hpow2, hpow3]
      with X h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨3 * D + 2 * Cw * 2 ^ A, by positivity, X₀, ?_⟩
  intro X y h hX hy hhlo hhhi
  obtain ⟨hX4, hlog2, hsqrtX, hsave, h2_18, h2_14⟩ := hX₀ X hX
  have hXp : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hLp : 0 < Real.log X := by linarith
  let δ : ℝ := X ^ (7 / 8 : ℝ)
  let U : ℝ := X ^ (1 / 4 : ℝ)
  have hδ1 : 1 ≤ δ := Real.one_le_rpow hX1 (by norm_num)
  have hδp : 0 < δ := by linarith
  have hδX : δ ≤ X / 2 := by
    have hmul : 2 * δ ≤ X := by
      calc 2 * X ^ (7 / 8 : ℝ)
          ≤ X ^ (1 / 8 : ℝ) * X ^ (7 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right h2_18 (Real.rpow_nonneg hXp.le _)
        _ = X ^ ((1 / 8 : ℝ) + 7 / 8) := (Real.rpow_add hXp _ _).symm
        _ = X := by norm_num
    linarith
  have hU2 : 2 ≤ U := h2_14
  have hUp : 0 < U := by linarith
  have hrem := hV10s X y δ U h hX4 hy hhhi hδ1 hδX hU2
  -- Bound the three remainder terms by h / (log X)^A each
  have hX_split : X ^ (7 / 8 : ℝ) * X ^ (1 / 16 : ℝ) = X ^ (15 / 16 : ℝ) := by
    rw [← Real.rpow_add hXp]; norm_num
  have hterm1 : δ * Real.log X ≤ (h : ℝ) / (Real.log X) ^ A := by
    rw [le_div_iff₀ (pow_pos hLp A)]
    calc δ * Real.log X * (Real.log X) ^ A
        = X ^ (7 / 8 : ℝ) * (Real.log X) ^ (A + 1) := by rw [pow_succ]; ring
      _ ≤ X ^ (7 / 8 : ℝ) * X ^ (1 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_left hsave (Real.rpow_nonneg hXp.le _)
      _ = X ^ (15 / 16 : ℝ) := hX_split
      _ ≤ (h : ℝ) := hhlo
  have hterm2 : Real.sqrt X * Real.log X / δ ≤ (h : ℝ) / (Real.log X) ^ A := by
    have hsqrt_le : Real.sqrt X / δ ≤ δ := by
      rw [div_le_iff₀ hδp, Real.sqrt_eq_rpow, ← Real.rpow_add hXp]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    calc Real.sqrt X * Real.log X / δ
        = (Real.sqrt X / δ) * Real.log X := by ring
      _ ≤ δ * Real.log X := mul_le_mul_of_nonneg_right hsqrt_le hLp.le
      _ ≤ (h : ℝ) / (Real.log X) ^ A := hterm1
  have hterm3 : X ^ 2 * Real.log U / (δ * U) ≤ (h : ℝ) / (Real.log X) ^ A := by
    have hlogU : Real.log U ≤ Real.log X := by
      dsimp [U]
      rw [Real.log_rpow hXp]
      nlinarith
    have hpow_eq : X ^ 2 / (δ * U) = δ := by
      dsimp [δ, U]
      rw [← Real.rpow_add hXp]
      have h2eq : X ^ 2 = X ^ (2 : ℝ) := (Real.rpow_two X).symm
      rw [h2eq, ← Real.rpow_sub hXp]
      congr 1; norm_num
    calc X ^ 2 * Real.log U / (δ * U)
        = (X ^ 2 / (δ * U)) * Real.log U := by ring
      _ = δ * Real.log U := by rw [hpow_eq]
      _ ≤ δ * Real.log X := mul_le_mul_of_nonneg_left hlogU hδp.le
      _ ≤ (h : ℝ) / (Real.log X) ^ A := hterm1
  -- Bound the zero-sum average V3q
  let X' : ℝ := Real.sqrt X
  have hX'p : 0 < X' := Real.sqrt_pos.mpr hXp
  have hX'w : Xw ≤ X' := (le_max_left _ _).trans hsqrtX
  have hX'z : Xz ≤ X' := (le_max_right _ _).trans hsqrtX
  have hlogX' : Real.log X' = Real.log X / 2 := by
    dsimp [X']
    rw [Real.log_sqrt hXp.le]
  have hscale' : 1 / (1 / U) ≤ X' ^ (5 / 9 : ℝ) := by
    rw [one_div_one_div]
    dsimp [U, X']
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXp.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hlogT' : Real.log U ≤ 2 * Real.log X' := by
    rw [hlogX']
    dsimp [U]
    rw [Real.log_rpow hXp]
    linarith
  have hU_le_sq : U ≤ X' ^ 2 := by
    dsimp [U, X']
    rw [Real.sq_sqrt hXp.le]
    exact Real.rpow_le_self_of_one_le hX1 (by norm_num)
  have hzeros_sum : (∑ c ∈ Vx.V3b U, X ^ (c.val.1.re - 1)) ≤
      Cw * (2 : ℝ) ^ A / (Real.log X) ^ A := by
    have hre_eq : (∑ c ∈ Vx.V3b U, X ^ (c.val.1.re - 1)) =
        ∑ c ∈ Vx.V3b U, X' ^ (2 * c.val.1.re - 2) := by
      apply Finset.sum_congr rfl
      intro c _
      exact (rpow_sqrt_two_mul_sub_two hXp).symm
    rw [hre_eq]
    have hwt := hWeight X' U (1 / U) hX'w hU2 (by positivity) hscale' hlogT' (Vx.V3b U)
      (fun c hc => (Vx.V5l U c).mp hc)
      (fun c hc => ⟨c.property.1.1.le,
        hZgap X' hX'z c (((Vx.V5l U c).mp hc).trans hU_le_sq)⟩)
    have hmax : max (1 : ℝ) ((1 / U) * U) = 1 := by
      rw [one_div_mul_cancel hUp.ne', max_self]
    rw [hmax, one_pow, mul_one, hlogX', div_pow] at hwt
    exact hwt.trans_eq (by field_simp)
  have havg : ‖V6i.V3q (fun u => ∑ c ∈ Vx.V3b U, V1e.Ve u (h : ℝ) c.val.1) δ y‖ ≤
      2 * Cw * (2 : ℝ) ^ A * (h : ℝ) / (Real.log X) ^ A := by
    apply norm_V3q_le_of_bound hδp
    intro u hu
    have hu_lo : X / 2 ≤ u := by linarith [hy.1, hu.1, hδX]
    calc ‖∑ c ∈ Vx.V3b U, V1e.Ve u (h : ℝ) c.val.1‖
        ≤ ∑ c ∈ Vx.V3b U, ‖V1e.Ve u (h : ℝ) c.val.1‖ := norm_sum_le _ _
      _ ≤ ∑ c ∈ Vx.V3b U, (2 * (h : ℝ) * X ^ (c.val.1.re - 1)) := by
          apply Finset.sum_le_sum
          intro c _
          exact norm_Ve_le_mul_rpow hXp hu_lo (Nat.cast_nonneg h)
            c.property.1.1 c.property.1.2.1.le
      _ = 2 * (h : ℝ) * ∑ c ∈ Vx.V3b U, X ^ (c.val.1.re - 1) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * (h : ℝ) * (Cw * (2 : ℝ) ^ A / (Real.log X) ^ A) :=
          mul_le_mul_of_nonneg_left hzeros_sum (by positivity)
      _ = 2 * Cw * (2 : ℝ) ^ A * (h : ℝ) / (Real.log X) ^ A := by ring
  -- Combine by triangle inequality
  have htri : ‖V7e.V42 h y‖ ≤
      ‖V7e.V42 h y + V6i.V3q (fun u => ∑ c ∈ Vx.V3b U, V1e.Ve u (h : ℝ) c.val.1) δ y‖ +
      ‖V6i.V3q (fun u => ∑ c ∈ Vx.V3b U, V1e.Ve u (h : ℝ) c.val.1) δ y‖ := by
    have hsub := norm_sub_le
      (V7e.V42 h y + V6i.V3q (fun u => ∑ c ∈ Vx.V3b U, V1e.Ve u (h : ℝ) c.val.1) δ y)
      (V6i.V3q (fun u => ∑ c ∈ Vx.V3b U, V1e.Ve u (h : ℝ) c.val.1) δ y)
    simpa only [add_sub_cancel_right] using hsub
  have hrem_sum : D * (δ * Real.log X + Real.sqrt X * Real.log X / δ +
      X ^ 2 * Real.log U / (δ * U)) ≤ 3 * D * (h : ℝ) / (Real.log X) ^ A := by
    have hsum3 : δ * Real.log X + Real.sqrt X * Real.log X / δ +
        X ^ 2 * Real.log U / (δ * U) ≤ 3 * ((h : ℝ) / (Real.log X) ^ A) := by
      linarith
    calc D * (δ * Real.log X + Real.sqrt X * Real.log X / δ + X ^ 2 * Real.log U / (δ * U))
        ≤ D * (3 * ((h : ℝ) / (Real.log X) ^ A)) := mul_le_mul_of_nonneg_left hsum3 hD.le
      _ = 3 * D * (h : ℝ) / (Real.log X) ^ A := by ring
  calc ‖V7e.V42 h y‖
      ≤ 3 * D * (h : ℝ) / (Real.log X) ^ A + 2 * Cw * (2 : ℝ) ^ A * (h : ℝ) / (Real.log X) ^ A := by
        linarith
    _ = (3 * D + 2 * Cw * (2 : ℝ) ^ A) * (h : ℝ) / (Real.log X) ^ A := by ring

/-- Pointwise bound for any nonprincipal primitive character short-interval prime error `V4q χ h y`
    for `y ∈ [X, 2*X]`, `h ∈ [X^(15/16), X]`, and `χ.modulus ≤ Q ≤ (Real.log X)^J`. -/
private theorem pointwise_char_short (J A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ (Q : ℕ), 1 ≤ Q → ∀ (X y : ℝ) (h : ℕ),
      X₀ ≤ X → y ∈ Set.Icc X (2 * X) →
      X ^ (15 / 16 : ℝ) ≤ (h : ℝ) → (h : ℝ) ≤ X →
      (Q : ℝ) ≤ (Real.log X) ^ J →
      ∀ χ : PrimitiveComplexCharacter, χ.modulus ≤ Q →
      ‖V7e.V4q χ h y‖ ≤ C * (h : ℝ) / (Real.log X) ^ A := by
  obtain ⟨D, hD, hV10t⟩ := BeaumontPolylogBoundary.largeModulus_V10t
  obtain ⟨Cw, hCw, Xw, hWeight⟩ := ThinWeights.full_char_weight A
  obtain ⟨Xz, hZgap⟩ := GoldbachPolylogZeroFree.actual_all_zero_gap_polylog A (J + 1)
  have hlog_ge : ∀ᶠ X : ℝ in atTop, max (2 : ℝ) ((2 : ℝ) ^ (J + 1)) ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have hsqrt_ge : ∀ᶠ X : ℝ in atTop, max Xw Xz ≤ Real.sqrt X :=
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (max Xw Xz)
  have hpow1 : ∀ᶠ X : ℝ in atTop, (Real.log X) ^ (2 * J + A + 2) ≤ X ^ (1 / 16 : ℝ) := by
    simpa only [one_mul] using eventually_log_pow_le_rpow 1 (by norm_num) (2 * J + A + 2) (1 / 16) (by norm_num)
  have hpow_q : ∀ᶠ X : ℝ in atTop, (Real.log X) ^ (2 * J) ≤ X ^ (1 / 36 : ℝ) := by
    simpa only [one_mul] using eventually_log_pow_le_rpow 1 (by norm_num) (2 * J) (1 / 36) (by norm_num)
  have hpow2 : ∀ᶠ X : ℝ in atTop, (2 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
    have h := eventually_log_pow_le_rpow 2 (by norm_num) 0 (1 / 8) (by norm_num)
    filter_upwards [h] with X hX
    simpa only [pow_zero, mul_one] using hX
  have hpow3 : ∀ᶠ X : ℝ in atTop, (2 : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
    have h := eventually_log_pow_le_rpow 2 (by norm_num) 0 (1 / 4) (by norm_num)
    filter_upwards [h] with X hX
    simpa only [pow_zero, mul_one] using hX
  have hev : ∀ᶠ X : ℝ in atTop,
      4 ≤ X ∧ max (2 : ℝ) ((2 : ℝ) ^ (J + 1)) ≤ Real.log X ∧ max Xw Xz ≤ Real.sqrt X ∧
      (Real.log X) ^ (2 * J + A + 2) ≤ X ^ (1 / 16 : ℝ) ∧
      (Real.log X) ^ (2 * J) ≤ X ^ (1 / 36 : ℝ) ∧
      (2 : ℝ) ≤ X ^ (1 / 8 : ℝ) ∧ (2 : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
    filter_upwards [eventually_ge_atTop (4 : ℝ), hlog_ge, hsqrt_ge, hpow1, hpow_q, hpow2, hpow3]
      with X h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨3 * D + 2 * Cw * 2 ^ A, by positivity, X₀, ?_⟩
  intro Q hQ X y h hX hy hhlo hhhi hQJ χ hχ
  obtain ⟨hX4, hlog_max, hsqrtX, hsave, hqsave, h2_18, h2_14⟩ := hX₀ X hX
  have hXp : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hlog2 : 2 ≤ Real.log X := (le_max_left _ _).trans hlog_max
  have hlogJ : (2 : ℝ) ^ (J + 1) ≤ Real.log X := (le_max_right _ _).trans hlog_max
  have hLp : 0 < Real.log X := by linarith
  have hL1 : 1 ≤ Real.log X := by linarith
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQsq : (Q : ℝ) ^ 2 ≤ (Real.log X) ^ (2 * J) := by
    calc (Q : ℝ) ^ 2 ≤ ((Real.log X) ^ J) ^ 2 := pow_le_pow_left₀ (by positivity) hQJ 2
      _ = (Real.log X) ^ (2 * J) := by rw [← pow_mul, mul_comm J 2]
  have hQsq_rpow : (Q : ℝ) ^ 2 ≤ X ^ (1 / 36 : ℝ) := hQsq.trans hqsave
  have hQX : (Q : ℝ) ≤ X := by
    have h1 : (Q : ℝ) ≤ (Q : ℝ) ^ 2 := le_self_pow₀ hQr (by decide)
    exact h1.trans (hQsq_rpow.trans (Real.rpow_le_self_of_one_le hX1 (by norm_num)))
  let δ : ℝ := X ^ (7 / 8 : ℝ)
  let U : ℝ := X ^ (1 / 4 : ℝ)
  have hδ1 : 1 ≤ δ := Real.one_le_rpow hX1 (by norm_num)
  have hδp : 0 < δ := by linarith
  have hδX : δ ≤ X / 2 := by
    have hmul : 2 * δ ≤ X := by
      calc 2 * X ^ (7 / 8 : ℝ)
          ≤ X ^ (1 / 8 : ℝ) * X ^ (7 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right h2_18 (Real.rpow_nonneg hXp.le _)
        _ = X ^ ((1 / 8 : ℝ) + 7 / 8) := (Real.rpow_add hXp _ _).symm
        _ = X := by norm_num
    linarith
  have hU2 : 2 ≤ U := h2_14
  have hUp : 0 < U := by linarith
  have hrem := hV10t Q hQ X y δ U h hX4 hy hhhi hδ1 hδX hU2 hQX χ hχ
  have hX_split : X ^ (7 / 8 : ℝ) * X ^ (1 / 16 : ℝ) = X ^ (15 / 16 : ℝ) := by
    rw [← Real.rpow_add hXp]; norm_num
  have hsave1 : (Real.log X) ^ (A + 1) ≤ X ^ (1 / 16 : ℝ) :=
    (pow_le_pow_right₀ hL1 (by omega : A + 1 ≤ 2 * J + A + 2)).trans hsave
  have hterm1 : δ * Real.log X ≤ (h : ℝ) / (Real.log X) ^ A := by
    rw [le_div_iff₀ (pow_pos hLp A)]
    calc δ * Real.log X * (Real.log X) ^ A
        = X ^ (7 / 8 : ℝ) * (Real.log X) ^ (A + 1) := by rw [pow_succ]; ring
      _ ≤ X ^ (7 / 8 : ℝ) * X ^ (1 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_left hsave1 (Real.rpow_nonneg hXp.le _)
      _ = X ^ (15 / 16 : ℝ) := hX_split
      _ ≤ (h : ℝ) := hhlo
  have hterm2 : Real.sqrt X * Real.log X / δ ≤ (h : ℝ) / (Real.log X) ^ A := by
    have hsqrt_le : Real.sqrt X / δ ≤ δ := by
      rw [div_le_iff₀ hδp, Real.sqrt_eq_rpow, ← Real.rpow_add hXp]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    calc Real.sqrt X * Real.log X / δ
        = (Real.sqrt X / δ) * Real.log X := by ring
      _ ≤ δ * Real.log X := mul_le_mul_of_nonneg_right hsqrt_le hLp.le
      _ ≤ (h : ℝ) / (Real.log X) ^ A := hterm1
  have hQU_le_X : (Q : ℝ) * U ≤ X := by
    have hQ1 : (Q : ℝ) ≤ X ^ (1 / 36 : ℝ) :=
      (le_self_pow₀ hQr (by decide : 2 ≠ 0)).trans hQsq_rpow
    calc (Q : ℝ) * U ≤ X ^ (1 / 36 : ℝ) * X ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hQ1 hUp.le
      _ = X ^ ((1 / 36 : ℝ) + 1 / 4) := (Real.rpow_add hXp _ _).symm
      _ ≤ X := Real.rpow_le_self_of_one_le hX1 (by norm_num)
  have hterm3 : (Q : ℝ) ^ 2 * X ^ 2 * Real.log ((Q : ℝ) * U) / (δ * U) ≤
      (h : ℝ) / (Real.log X) ^ A := by
    have hlogQU : Real.log ((Q : ℝ) * U) ≤ Real.log X :=
      Real.log_le_log (by positivity) hQU_le_X
    have hpow_eq : X ^ 2 / (δ * U) = δ := by
      dsimp [δ, U]
      rw [← Real.rpow_add hXp]
      have h2eq : X ^ 2 = X ^ (2 : ℝ) := (Real.rpow_two X).symm
      rw [h2eq, ← Real.rpow_sub hXp]
      congr 1; norm_num
    have hlogQU_nn : 0 ≤ Real.log ((Q : ℝ) * U) := Real.log_nonneg (by nlinarith)
    rw [le_div_iff₀ (pow_pos hLp A)]
    calc (Q : ℝ) ^ 2 * X ^ 2 * Real.log ((Q : ℝ) * U) / (δ * U) * (Real.log X) ^ A
        = (Q : ℝ) ^ 2 * (X ^ 2 / (δ * U)) * Real.log ((Q : ℝ) * U) * (Real.log X) ^ A := by ring
      _ = δ * ((Q : ℝ) ^ 2 * Real.log ((Q : ℝ) * U) * (Real.log X) ^ A) := by rw [hpow_eq]; ring
      _ ≤ δ * ((Real.log X) ^ (2 * J) * Real.log X * (Real.log X) ^ A) := by
          gcongr
      _ = X ^ (7 / 8 : ℝ) * (Real.log X) ^ (2 * J + A + 1) := by
          rw [pow_add, pow_add, pow_one]; ring
      _ ≤ X ^ (7 / 8 : ℝ) * (Real.log X) ^ (2 * J + A + 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (Real.rpow_nonneg hXp.le _)
      _ ≤ X ^ (7 / 8 : ℝ) * X ^ (1 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_left hsave (Real.rpow_nonneg hXp.le _)
      _ = X ^ (15 / 16 : ℝ) := hX_split
      _ ≤ (h : ℝ) := hhlo
  -- Bound the zero-sum average V3q using ThinWeights.full_char_weight at X' = √X
  let X' : ℝ := Real.sqrt X
  have hX'p : 0 < X' := Real.sqrt_pos.mpr hXp
  have hX'w : Xw ≤ X' := (le_max_left _ _).trans hsqrtX
  have hX'z : Xz ≤ X' := (le_max_right _ _).trans hsqrtX
  have hlogX' : Real.log X' = Real.log X / 2 := by
    dsimp [X']; rw [Real.log_sqrt hXp.le]
  have hscale' : (Q : ℝ) ^ 2 / (1 / U) ≤ X' ^ (5 / 9 : ℝ) := by
    rw [div_div_eq_mul_div, div_one]
    dsimp [U, X']
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXp.le]
    calc (Q : ℝ) ^ 2 * X ^ (1 / 4 : ℝ)
        ≤ X ^ (1 / 36 : ℝ) * X ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hQsq_rpow (Real.rpow_nonneg hXp.le _)
      _ = X ^ ((1 / 36 : ℝ) + 1 / 4) := (Real.rpow_add hXp _ _).symm
      _ ≤ X ^ ((1 / 2 : ℝ) * (5 / 9 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hlogQT' : Real.log ((Q : ℝ) * U) ≤ 2 * Real.log X' := by
    rw [hlogX']
    have h1 := Real.log_le_log (by positivity) hQU_le_X
    linarith
  have hU_le_sq : U ≤ X' ^ 2 := by
    dsimp [U, X']
    rw [Real.sq_sqrt hXp.le]
    exact Real.rpow_le_self_of_one_le hX1 (by norm_num)
  have hχ_logX' : (χ.modulus : ℝ) ≤ (Real.log X') ^ (J + 1) := by
    have hχQ : (χ.modulus : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hχ
    have hstep : (Real.log X) ^ J ≤ (Real.log X') ^ (J + 1) := by
      rw [hlogX', div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (J + 1))]
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left hlogJ (by positivity)
    exact (hχQ.trans hQJ).trans hstep
  have hfilter_eq :
      ((V1 χ).V14 U).filter (fun i => 0 ≤ ((V1 χ).zeros i).re ∧
        ((V1 χ).zeros i).re ≤ 1 - V1l.V2j A X') = (V1 χ).V14 U := by
    rw [Finset.filter_eq_self]
    intro i hi
    refine ⟨((V1 χ).in_strip i).1.le, ?_⟩
    have hγ := ((V1 χ).V2r U i).mp hi
    exact hZgap X' hX'z χ hχ_logX' i (hγ.trans hU_le_sq)
  have hzeros_sum : (∑ i ∈ (V1 χ).V14 U, X ^ (((V1 χ).zeros i).re - 1)) ≤
      Cw * (2 : ℝ) ^ A / (Real.log X) ^ A := by
    have hre_eq : (∑ i ∈ (V1 χ).V14 U, X ^ (((V1 χ).zeros i).re - 1)) =
        ∑ i ∈ (V1 χ).V14 U, X' ^ (2 * ((V1 χ).zeros i).re - 2) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (rpow_sqrt_two_mul_sub_two hXp).symm
    rw [hre_eq]
    have hwt := hWeight Q hQ X' U (1 / U) hX'w hU2 (by positivity) hscale' hlogQT' {χ}
      (by intro ψ hψ; simp only [Finset.mem_singleton] at hψ; subst hψ; exact hχ)
    rw [Finset.sum_singleton, hfilter_eq] at hwt
    have hmax : max (1 : ℝ) ((1 / U) * U) = 1 := by
      rw [one_div_mul_cancel hUp.ne', max_self]
    rw [hmax, one_pow, mul_one, hlogX', div_pow] at hwt
    exact hwt.trans_eq (by field_simp)
  have havg : ‖V6i.V3q (fun u => ∑ i ∈ (V1 χ).V14 U, V1e.Ve u (h : ℝ) ((V1 χ).zeros i)) δ y‖ ≤
      2 * Cw * (2 : ℝ) ^ A * (h : ℝ) / (Real.log X) ^ A := by
    apply norm_V3q_le_of_bound hδp
    intro u hu
    have hu_lo : X / 2 ≤ u := by linarith [hy.1, hu.1, hδX]
    calc ‖∑ i ∈ (V1 χ).V14 U, V1e.Ve u (h : ℝ) ((V1 χ).zeros i)‖
        ≤ ∑ i ∈ (V1 χ).V14 U, ‖V1e.Ve u (h : ℝ) ((V1 χ).zeros i)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ (V1 χ).V14 U, (2 * (h : ℝ) * X ^ (((V1 χ).zeros i).re - 1)) := by
          apply Finset.sum_le_sum
          intro i _
          exact norm_Ve_le_mul_rpow hXp hu_lo (Nat.cast_nonneg h)
            ((V1 χ).in_strip i).1 ((V1 χ).in_strip i).2.le
      _ = 2 * (h : ℝ) * ∑ i ∈ (V1 χ).V14 U, X ^ (((V1 χ).zeros i).re - 1) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * (h : ℝ) * (Cw * (2 : ℝ) ^ A / (Real.log X) ^ A) :=
          mul_le_mul_of_nonneg_left hzeros_sum (by positivity)
      _ = 2 * Cw * (2 : ℝ) ^ A * (h : ℝ) / (Real.log X) ^ A := by ring
  have htri : ‖V7e.V4q χ h y‖ ≤
      ‖V7e.V4q χ h y + V6i.V3q (fun u => ∑ i ∈ (V1 χ).V14 U, V1e.Ve u (h : ℝ) ((V1 χ).zeros i)) δ y‖ +
      ‖V6i.V3q (fun u => ∑ i ∈ (V1 χ).V14 U, V1e.Ve u (h : ℝ) ((V1 χ).zeros i)) δ y‖ := by
    have hsub := norm_sub_le
      (V7e.V4q χ h y + V6i.V3q (fun u => ∑ i ∈ (V1 χ).V14 U, V1e.Ve u (h : ℝ) ((V1 χ).zeros i)) δ y)
      (V6i.V3q (fun u => ∑ i ∈ (V1 χ).V14 U, V1e.Ve u (h : ℝ) ((V1 χ).zeros i)) δ y)
    simpa only [add_sub_cancel_right] using hsub
  have hrem_sum : D * (δ * Real.log X + Real.sqrt X * Real.log X / δ +
      (Q : ℝ) ^ 2 * X ^ 2 * Real.log ((Q : ℝ) * U) / (δ * U)) ≤
      3 * D * (h : ℝ) / (Real.log X) ^ A := by
    have hsum3 : δ * Real.log X + Real.sqrt X * Real.log X / δ +
        (Q : ℝ) ^ 2 * X ^ 2 * Real.log ((Q : ℝ) * U) / (δ * U) ≤
        3 * ((h : ℝ) / (Real.log X) ^ A) := by
      linarith
    calc D * (δ * Real.log X + Real.sqrt X * Real.log X / δ +
          (Q : ℝ) ^ 2 * X ^ 2 * Real.log ((Q : ℝ) * U) / (δ * U))
        ≤ D * (3 * ((h : ℝ) / (Real.log X) ^ A)) := mul_le_mul_of_nonneg_left hsum3 hD.le
      _ = 3 * D * (h : ℝ) / (Real.log X) ^ A := by ring
  calc ‖V7e.V4q χ h y‖
      ≤ 3 * D * (h : ℝ) / (Real.log X) ^ A + 2 * Cw * (2 : ℝ) ^ A * (h : ℝ) / (Real.log X) ^ A := by
        linarith
    _ = (3 * D + 2 * Cw * (2 : ℝ) ^ A) * (h : ℝ) / (Real.log X) ^ A := by ring

/-- Full pointwise short-interval prime-in-AP discrepancy bound for `V3z.V6v`. -/
private theorem pointwise_short_AP (J A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ (X r h q : ℕ) [NeZero q],
      X₀ ≤ X → X ≤ r → r ≤ 2 * X →
      (X : ℝ) ^ (15 / 16 : ℝ) ≤ (h : ℝ) → h ≤ X →
      (q : ℝ) ≤ (Real.log (X : ℝ)) ^ J →
      V3z.V6v q (Finset.Ioc r (r + h)) ≤ C * (h : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨C1, hC1, X1, hprin⟩ := pointwise_principal_short A
  obtain ⟨C2, hC2, X2, hchar⟩ := pointwise_char_short J A
  have hsqrt_save : ∀ᶠ X : ℝ in atTop,
      (16 : ℝ) * (Real.log X) ^ (A + 1) ≤ X ^ (7 / 16 : ℝ) :=
    eventually_log_pow_le_rpow 16 (by norm_num) (A + 1) (7 / 16) (by norm_num)
  have hq_save : ∀ᶠ X : ℝ in atTop,
      (Real.log X) ^ (J + A) ≤ X ^ (15 / 16 : ℝ) := by
    simpa only [one_mul] using eventually_log_pow_le_rpow 1 (by norm_num) (J + A) (15 / 16) (by norm_num)
  have hev : ∀ᶠ X : ℝ in atTop,
      max X1 X2 ≤ X ∧ 4 ≤ X ∧ 2 ≤ Real.log X ∧
      (16 : ℝ) * (Real.log X) ^ (A + 1) ≤ X ^ (7 / 16 : ℝ) ∧
      (Real.log X) ^ (J + A) ≤ X ^ (15 / 16 : ℝ) := by
    filter_upwards [eventually_ge_atTop (max X1 X2), eventually_ge_atTop (4 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 2, hsqrt_save, hq_save]
      with X h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨X3, hX3⟩ := eventually_atTop.mp hev
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt X3
  refine ⟨max C1 C2 + 2, by positivity, max N₀ 4, ?_⟩
  intro X r h q _ hX hr1 hr2 hhlo hhhi hqJ
  have hXR : X3 ≤ (X : ℝ) := hN₀.le.trans (by exact_mod_cast (le_max_left N₀ 4).trans hX)
  obtain ⟨hX12, hX4, hlog2, hsqrt_sv, hq_sv⟩ := hX3 (X : ℝ) hXR
  have hX1' : X1 ≤ (X : ℝ) := (le_max_left _ _).trans hX12
  have hX2' : X2 ≤ (X : ℝ) := (le_max_right _ _).trans hX12
  have hXp : 0 < (X : ℝ) := by linarith
  have hX1nat : 1 ≤ X := by omega
  have hLp : 0 < Real.log (X : ℝ) := by linarith
  have hL1 : 1 ≤ Real.log (X : ℝ) := by linarith
  have hqpos : 1 ≤ q := NeZero.pos q
  have hφpos : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqpos
  have hr_mem : (r : ℝ) ∈ Set.Icc (X : ℝ) (2 * (X : ℝ)) := by
    exact ⟨by exact_mod_cast hr1, by exact_mod_cast hr2⟩
  have hhR : (h : ℝ) ≤ (X : ℝ) := by exact_mod_cast hhhi
  -- Pointwise chain: V6v ≤ V8m + ∑ V7j ≤ V8t / φ(q) + ∑ (¬coprime) Λ + ∑ V7j
  have h1 := V5d.V1r7 q (Finset.Ioc r (r + h))
  have h2 := Vel.V19w (q := q) (Finset.Ioc r (r + h))
  have hsub : Finset.Ioc r (r + h) ⊆ Finset.range (3 * X + 1) := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    rw [Finset.mem_range]
    omega
  have hV7j : (∑ k ∈ Finset.Ioc r (r + h), V5d.V7j k) ≤
      2 * Real.sqrt ((3 * X : ℕ) : ℝ) * Real.log ((3 * X : ℕ) : ℝ) :=
    V5d.V1cp (3 * X) (by omega) (Finset.Ioc r (r + h)) hsub
  have hncop : (∑ k ∈ (Finset.Ioc r (r + h)).filter (fun k => ¬k.Coprime q),
      ArithmeticFunction.vonMangoldt k) ≤
      Real.log (q : ℝ) + 2 * Real.sqrt ((3 * X : ℕ) : ℝ) * Real.log ((3 * X : ℕ) : ℝ) :=
    Vel.V1ne (q := q) (3 * X) (by omega) (Finset.Ioc r (r + h)) hsub
  -- Identify V9a h (r : ℝ) = Ioc r (r + h)
  have hV9a : V2h.V9a h (r : ℝ) = Finset.Ioc r (r + h) := by
    simp [V2h.V9a]
  -- Bound V8t q (Ioc r (r + h))
  have hV8t : Vel.V8t q (Finset.Ioc r (r + h)) ≤
      (q.totient : ℝ) * (max C1 C2 * (h : ℝ) / (Real.log (X : ℝ)) ^ A) := by
    rw [← Vel.V116]
    have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
      simpa only [Nat.card_eq_fintype_card] using
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    calc (∑ χ : DirichletCharacter ℂ q,
          ‖Vel.V3n (Finset.Ioc r (r + h)) (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
            χ.primitiveCharacter‖)
        ≤ ∑ _χ : DirichletCharacter ℂ q, (max C1 C2 * (h : ℝ) / (Real.log (X : ℝ)) ^ A) := by
          apply Finset.sum_le_sum
          intro χ _
          rw [← hV9a]
          by_cases hχ : χ = 1
          · subst hχ
            rw [V7e.V1jt]
            exact (hprin (X : ℝ) (r : ℝ) h hX1' hr_mem hhlo hhR).trans
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg h))
                (by positivity))
          · rw [V7e.V1ju χ hχ]
            have hmod := V7e.V18g χ hχ
            exact (hchar q hqpos (X : ℝ) (r : ℝ) h hX2' hr_mem hhlo hhR hqJ
              (V7e.Vni χ hχ) hmod).trans
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg h))
                (by positivity))
      _ = (q.totient : ℝ) * (max C1 C2 * (h : ℝ) / (Real.log (X : ℝ)) ^ A) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hV8t_div : Vel.V8t q (Finset.Ioc r (r + h)) / (q.totient : ℝ) ≤
      max C1 C2 * (h : ℝ) / (Real.log (X : ℝ)) ^ A := by
    rw [div_le_iff₀ hφpos]
    linarith
  -- Bound 4 * √(3*X) * log(3*X) + log q ≤ 2 * h / (log X)^A
  have hsqrt3 : Real.sqrt ((3 * X : ℕ) : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]
    have h3 : Real.sqrt (3 : ℝ) ≤ 2 := by
      rw [Real.sqrt_le_iff]; norm_num
    exact mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
  have hlog3 : Real.log ((3 * X : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hXp.ne']
    have h3 : Real.log (3 : ℝ) ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hprime_pow_err : 4 * Real.sqrt ((3 * X : ℕ) : ℝ) * Real.log ((3 * X : ℕ) : ℝ) ≤
      (h : ℝ) / (Real.log (X : ℝ)) ^ A := by
    rw [le_div_iff₀ (pow_pos hLp A)]
    calc 4 * Real.sqrt ((3 * X : ℕ) : ℝ) * Real.log ((3 * X : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ A
        ≤ 4 * (2 * Real.sqrt (X : ℝ)) * (2 * Real.log (X : ℝ)) * (Real.log (X : ℝ)) ^ A := by
          gcongr
      _ = Real.sqrt (X : ℝ) * (16 * (Real.log (X : ℝ)) ^ (A + 1)) := by rw [pow_succ]; ring
      _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (7 / 16 : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          exact mul_le_mul_of_nonneg_left hsqrt_sv (Real.rpow_nonneg hXp.le _)
      _ = (X : ℝ) ^ (15 / 16 : ℝ) := by rw [← Real.rpow_add hXp]; norm_num
      _ ≤ (h : ℝ) := hhlo
  have hlogq_err : Real.log (q : ℝ) ≤ (h : ℝ) / (Real.log (X : ℝ)) ^ A := by
    have hq_le : Real.log (q : ℝ) ≤ (q : ℝ) :=
      (Real.log_le_sub_one_of_pos (by exact_mod_cast hqpos)).trans (by linarith)
    rw [le_div_iff₀ (pow_pos hLp A)]
    calc Real.log (q : ℝ) * (Real.log (X : ℝ)) ^ A
        ≤ (q : ℝ) * (Real.log (X : ℝ)) ^ A := mul_le_mul_of_nonneg_right hq_le (by positivity)
      _ ≤ (Real.log (X : ℝ)) ^ J * (Real.log (X : ℝ)) ^ A :=
          mul_le_mul_of_nonneg_right hqJ (by positivity)
      _ = (Real.log (X : ℝ)) ^ (J + A) := (pow_add _ _ _).symm
      _ ≤ (X : ℝ) ^ (15 / 16 : ℝ) := hq_sv
      _ ≤ (h : ℝ) := hhlo
  calc V3z.V6v q (Finset.Ioc r (r + h))
      ≤ Vel.V8t q (Finset.Ioc r (r + h)) / (q.totient : ℝ) +
        (Real.log (q : ℝ) + 4 * Real.sqrt ((3 * X : ℕ) : ℝ) * Real.log ((3 * X : ℕ) : ℝ)) := by
        linarith
    _ ≤ max C1 C2 * (h : ℝ) / (Real.log (X : ℝ)) ^ A +
        ((h : ℝ) / (Real.log (X : ℝ)) ^ A + (h : ℝ) / (Real.log (X : ℝ)) ^ A) := by
        linarith
    _ = (max C1 C2 + 2) * (h : ℝ) / (Real.log (X : ℝ)) ^ A := by ring

/-- For sufficiently large `k`, every `n ∈ squareEvenWindow k`, and every `Y` with
    `(k^2)^(15/16) ≤ Y ≤ k^2 / 4`, the physical Ramanujan model mass with cutoff
    `Q0 = (logScale Y)^28` satisfies `Y / 6 ≤ modelMass (Ico Y (2*Y)) (realWeight Q0) n`. -/
private theorem dyadic_modelMass_floor :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → ∀ n ∈ squareEvenWindow k, ∀ Y : ℕ,
      ((k ^ 2 : ℕ) : ℝ) ^ (15 / 16 : ℝ) ≤ (Y : ℝ) → Y ≤ k ^ 2 / 4 →
      let Q0 := (GoldbachBeaumontParameters.logScale Y) ^ 28
      (Y : ℝ) / 6 ≤ ThinWindowMinor.modelMass (Finset.Ico Y (2 * Y))
        (ThinWindowModel.realWeight Q0) n := by
  obtain ⟨C, hC, X₀, hAP⟩ := pointwise_short_AP 29 97
  have hev_log : ∀ᶠ k : ℕ in atTop,
      max (6 * C) ((4 : ℝ) ^ 28) ≤ Real.log ((k ^ 2 / 2 : ℕ) : ℝ) ∧
      (Real.log ((k ^ 2 / 2 : ℕ) : ℝ)) ^ 29 ≤ ((k ^ 2 / 2 : ℕ) : ℝ) := by
    have ht : Tendsto (fun k : ℕ => ((k ^ 2 / 2 : ℕ) : ℝ)) atTop atTop := by
      apply tendsto_atTop.mpr
      intro b
      obtain ⟨M, hM⟩ := exists_nat_gt b
      filter_upwards [eventually_ge_atTop (max M 2)] with k hk
      have hMle : M ≤ k := (le_max_left _ _).trans hk
      have h2le : 2 ≤ k := (le_max_right _ _).trans hk
      have hsq : 2 * M ≤ k ^ 2 := by nlinarith
      have hdiv : M ≤ k ^ 2 / 2 := by omega
      exact hM.le.trans (by exact_mod_cast hdiv)
    have h1 := ht.eventually (Real.tendsto_log_atTop.eventually_ge_atTop (max (6 * C) ((4 : ℝ) ^ 28)))
    have h2 := ht.eventually (eventually_log_pow_le_rpow 1 (by norm_num) 29 1 (by norm_num))
    filter_upwards [h1, h2] with k hk1 hk2
    refine ⟨hk1, ?_⟩
    simpa only [one_mul, Real.rpow_one] using hk2
  have hev_pow : ∀ᶠ k : ℕ in atTop,
      (2 * (k : ℝ) + 4) ≤ ((k ^ 2 : ℕ) : ℝ) ^ (15 / 16 : ℝ) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_log_pow_le_rpow 6 (by norm_num) 0 (7 / 8) (by norm_num))
    filter_upwards [h, eventually_ge_atTop (4 : ℕ)] with k hk hk4
    have hkr : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    have hkp : 0 < (k : ℝ) := by linarith
    have hk6 : (6 : ℝ) ≤ (k : ℝ) ^ (7 / 8 : ℝ) := by simpa only [pow_zero, mul_one] using hk
    have hmul : (6 : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ (15 / 8 : ℝ) := by
      calc (6 : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ (7 / 8 : ℝ) * (k : ℝ) :=
            mul_le_mul_of_nonneg_right hk6 hkp.le
        _ = (k : ℝ) ^ (7 / 8 : ℝ) * (k : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (k : ℝ) ^ ((7 / 8 : ℝ) + 1) := (Real.rpow_add hkp _ _).symm
        _ = (k : ℝ) ^ (15 / 8 : ℝ) := by norm_num
    have heq : ((k ^ 2 : ℕ) : ℝ) ^ (15 / 16 : ℝ) = (k : ℝ) ^ (15 / 8 : ℝ) := by
      push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkp.le]
      norm_num
    rw [heq]
    linarith
  have hev : ∀ᶠ k : ℕ in atTop,
      X₀ ≤ k ^ 2 / 2 ∧ 100 ≤ k ∧
      max (6 * C) ((4 : ℝ) ^ 28) ≤ Real.log ((k ^ 2 / 2 : ℕ) : ℝ) ∧
      (Real.log ((k ^ 2 / 2 : ℕ) : ℝ)) ^ 29 ≤ ((k ^ 2 / 2 : ℕ) : ℝ) ∧
      (2 * (k : ℝ) + 4) ≤ ((k ^ 2 : ℕ) : ℝ) ^ (15 / 16 : ℝ) := by
    filter_upwards [eventually_ge_atTop (max (2 * X₀ + 10) 100), hev_log, hev_pow]
      with k hk hlog hpow
    have hX0 : X₀ ≤ k ^ 2 / 2 := by
      have hk1 : 2 * X₀ + 10 ≤ k := (le_max_left _ _).trans hk
      have hk2 : 100 ≤ k := (le_max_right _ _).trans hk
      have hsq : 2 * X₀ ≤ k ^ 2 := by nlinarith
      omega
    exact ⟨hX0, (le_max_right _ _).trans hk, hlog.1, hlog.2, hpow⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
  refine ⟨K₀, ?_⟩
  intro k hk n hn Y hYlo hYhi
  obtain ⟨hX0, hk100, hlog_max, hlog_le_X, hpow_gap⟩ := hK₀ k hk
  obtain ⟨hnIoc, heven⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ioc.mp hnIoc
  set Xh := k ^ 2 / 2
  set Q0 := (GoldbachBeaumontParameters.logScale Y) ^ 28
  have hY_big : 2 * k + 4 ≤ Y := by
    have hR : (2 * (k : ℝ) + 4) ≤ (Y : ℝ) := hpow_gap.trans hYlo
    exact_mod_cast hR
  have h2Y_le_n : 2 * Y ≤ n := by omega
  have hr_lo : Xh ≤ n - 2 * Y := by omega
  have hr_hi : n - 2 * Y ≤ 2 * Xh := by
    have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    omega
  have hY_le_Xh : Y ≤ Xh := by omega
  have hXh_le_k2 : (Xh : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.div_le_self (k ^ 2) 2
  have hY_rpow_Xh : (Xh : ℝ) ^ (15 / 16 : ℝ) ≤ (Y : ℝ) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg Xh) hXh_le_k2 (by norm_num)).trans hYlo
  -- Bound Q0 ≤ (Real.log Xh)^29
  have hY4 : 4 ≤ Y := by omega
  have hlogScale_le : (GoldbachBeaumontParameters.logScale Y : ℝ) ≤ 4 * Real.log (Xh : ℝ) := by
    have h1 := GoldbachBeaumontParameters.logScale_le_four_log hY4
    have h2 : Real.log (Y : ℝ) ≤ Real.log (Xh : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hY_le_Xh)
    linarith
  have hlogXh_ge : max (6 * C) ((4 : ℝ) ^ 28) ≤ Real.log (Xh : ℝ) := hlog_max
  have hlogXh_4 : (4 : ℝ) ^ 28 ≤ Real.log (Xh : ℝ) := (le_max_right _ _).trans hlogXh_ge
  have hlogXh_C : 6 * C ≤ Real.log (Xh : ℝ) := (le_max_left _ _).trans hlogXh_ge
  have hlogXh_pos : 0 < Real.log (Xh : ℝ) := by linarith
  have hlogXh_1 : 1 ≤ Real.log (Xh : ℝ) := by
    have : (1 : ℝ) ≤ (4 : ℝ) ^ 28 := by norm_num
    linarith
  have hQ0_le_log : (Q0 : ℝ) ≤ (Real.log (Xh : ℝ)) ^ 29 := by
    dsimp [Q0]
    push_cast
    calc (GoldbachBeaumontParameters.logScale Y : ℝ) ^ 28
        ≤ (4 * Real.log (Xh : ℝ)) ^ 28 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hlogScale_le 28
      _ = (4 : ℝ) ^ 28 * (Real.log (Xh : ℝ)) ^ 28 := by rw [mul_pow]
      _ ≤ Real.log (Xh : ℝ) * (Real.log (Xh : ℝ)) ^ 28 :=
          mul_le_mul_of_nonneg_right hlogXh_4 (by positivity)
      _ = (Real.log (Xh : ℝ)) ^ 29 := by rw [← pow_succ']
  have hQ0_le_r : Q0 ≤ n - 2 * Y := by
    have h1 : (Q0 : ℝ) ≤ (Xh : ℝ) := hQ0_le_log.trans hlog_le_X
    have h2 : Q0 ≤ Xh := by exact_mod_cast h1
    omega
  have hQ0_pos : 1 ≤ Q0 := one_le_pow₀ (GoldbachBeaumontParameters.logScale_pos Y)
  -- Apply ThinWindowModel.physical_row_identity and model_floor_with_errors
  dsimp only
  rw [ThinWindowModel.physical_row_identity h2Y_le_n hQ0_le_r]
  have hfloor := ThinWindowModel.model_floor_with_errors hQ0_pos heven (Y : ℝ) (Nat.cast_nonneg Y)
    (fun q b => ThinBoundary.primeClassMass q b n Y)
  -- Bound the error sum by Y / 6
  have herr : (∑ q ∈ Finset.Icc 1 Q0, (q.totient : ℝ) *
      ∑ b ∈ ThinWindowModel.units q,
        |ThinBoundary.primeClassMass q b n Y - (Y : ℝ) / (q.totient : ℝ)|) ≤ (Y : ℝ) / 6 := by
    have hrow : ∀ q ∈ Finset.Icc 1 Q0,
        (q.totient : ℝ) * ∑ b ∈ ThinWindowModel.units q,
          |ThinBoundary.primeClassMass q b n Y - (Y : ℝ) / (q.totient : ℝ)| ≤
        (Q0 : ℝ) ^ 2 * (C * (Y : ℝ) / (Real.log (Xh : ℝ)) ^ 97) := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hqQ : q ≤ Q0 := (Finset.mem_Icc.mp hq).2
      let _ : NeZero q := ⟨by omega⟩
      have hqlog : (q : ℝ) ≤ (Real.log (Xh : ℝ)) ^ 29 :=
        (show (q : ℝ) ≤ Q0 by exact_mod_cast hqQ).trans hQ0_le_log
      have hall := ThinBoundary.allClassError (q := q) h2Y_le_n
      have hap := hAP Xh (n - 2 * Y) Y q hX0 hr_lo hr_hi hY_rpow_Xh hY_le_Xh hqlog
      have hq2 : (q : ℝ) ^ 2 ≤ (Q0 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg q) (by exact_mod_cast hqQ) 2
      have hv0 := V3z.Vtd q (Finset.Ioc (n - 2 * Y) (n - 2 * Y + Y))
      calc (q.totient : ℝ) * ∑ b ∈ ThinWindowModel.units q,
              |ThinBoundary.primeClassMass q b n Y - (Y : ℝ) / (q.totient : ℝ)|
          ≤ (q : ℝ) ^ 2 * V3z.V6v q (Finset.Ioc (n - 2 * Y) (n - 2 * Y + Y)) := hall
        _ ≤ (Q0 : ℝ) ^ 2 * (C * (Y : ℝ) / (Real.log (Xh : ℝ)) ^ 97) :=
            mul_le_mul hq2 hap hv0 (by positivity)
    calc (∑ q ∈ Finset.Icc 1 Q0, (q.totient : ℝ) *
            ∑ b ∈ ThinWindowModel.units q,
              |ThinBoundary.primeClassMass q b n Y - (Y : ℝ) / (q.totient : ℝ)|)
        ≤ ∑ _q ∈ Finset.Icc 1 Q0, (Q0 : ℝ) ^ 2 * (C * (Y : ℝ) / (Real.log (Xh : ℝ)) ^ 97) :=
          Finset.sum_le_sum hrow
      _ = (Q0 : ℝ) ^ 3 * (C * (Y : ℝ) / (Real.log (Xh : ℝ)) ^ 97) := by
          simp [Nat.card_Icc]; ring
      _ ≤ ((Real.log (Xh : ℝ)) ^ 29) ^ 3 * (C * (Y : ℝ) / (Real.log (Xh : ℝ)) ^ 97) := by
          gcongr
      _ = (C / (Real.log (Xh : ℝ)) ^ 10) * (Y : ℝ) := by
          have hpow97 : (Real.log (Xh : ℝ)) ^ 97 = ((Real.log (Xh : ℝ)) ^ 29) ^ 3 * (Real.log (Xh : ℝ)) ^ 10 := by
            rw [← pow_mul, ← pow_add]
          rw [hpow97]
          field_simp
      _ ≤ (1 / 6) * (Y : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg Y)
          rw [div_le_div_iff₀ (pow_pos hlogXh_pos 10) (by norm_num)]
          calc C * 6 = 6 * C := by ring
            _ ≤ Real.log (Xh : ℝ) := hlogXh_C
            _ ≤ (Real.log (Xh : ℝ)) ^ 10 := le_self_pow₀ hlogXh_1 (by omega)
            _ = 1 * (Real.log (Xh : ℝ)) ^ 10 := (one_mul _).symm
      _ = (Y : ℝ) / 6 := by ring
  linarith

end PointwiseShortAP

/-! ### Section 3: Cell-Local Minor-Arc and Major-Arc Energy for S1 - M1 -/

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 2000000 in
section

open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc GoldbachBeaumontParameters
open Conjectures.Cuts.Task474580c269b155c270797611_aux

private noncomputable def dyadicS1 (Y : ℕ) (t : ℝ) : ℂ :=
  BulkCircle.S (Y - 1) (Y - 1) t

private noncomputable def dyadicM1 (Y Q : ℕ) (t : ℝ) : ℂ :=
  ThinWindowMinor.poly (Finset.Ico Y (2 * Y)) (ThinWindowModel.realWeight Q) t

private def dyadicMajArcs (Y : ℕ) : Set ℝ :=
  GoldbachBlockGeometry.arcs (majCutM 10 Y) (Y - 1)

private lemma continuous_dyadicS1 (Y : ℕ) : Continuous (dyadicS1 Y) := by
  unfold dyadicS1 BulkCircle.S primeSum phase
  fun_prop

private lemma continuous_dyadicM1 (Y Q : ℕ) : Continuous (dyadicM1 Y Q) := by
  unfold dyadicM1 ThinWindowMinor.poly phase
  fun_prop

private lemma measurableSet_dyadicMajArcs (Y : ℕ) : MeasurableSet (dyadicMajArcs Y) :=
  GoldbachEstermann.measurable_block_arcs _ _

private lemma model_window_eq (Y : ℕ) (hY : 1 ≤ Y) (u : ℝ) :
    ThinWindowModel.dirichletWindow (Finset.Ico Y (2 * Y)) u =
      BulkCircle.U (Y - 1) (Y - 1) u := by
  rw [BulkCircle.shifted_kernel]
  have h1 : ((Y - 1 : ℕ) : ℝ) + 1 = (Y : ℝ) := by exact_mod_cast (by omega : Y - 1 + 1 = Y)
  have h2 : (Y - 1) + 1 = Y := by omega
  rw [h1]
  unfold ThinWindowModel.dirichletWindow kernel
  rw [Finset.sum_Ico_eq_sum_range, h2, show 2 * Y - Y = Y by omega, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← BulkCircle.phase_add]
  push_cast
  congr 1
  ring

private lemma dyadicM1_eq_sum_centers (Y Q : ℕ) (hY : 1 ≤ Y) (t : ℝ) :
    dyadicM1 Y Q t =
      ∑ s ∈ ThinKernel.centers Q, ThinKernel.modelTerm (Y - 1) (Y - 1) t s := by
  change ThinWindowModel.transform (Finset.Ico Y (2 * Y)) (ThinWindowModel.realWeight Q) t = _
  rw [ThinWindowModel.transform_weight,
      ThinKernel.sum_centers Q (fun q a => ThinKernel.modelTerm (Y - 1) (Y - 1) t (q, a))]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro a _
  rw [model_window_eq Y hY]
  rfl

private lemma integerDistance_add_one (x : ℝ) :
    OAI.Problem337.RealPhase.integerDistance (x + 1) =
      OAI.Problem337.RealPhase.integerDistance x := by
  unfold OAI.Problem337.RealPhase.integerDistance
  have hr : round (x + 1) = round x + 1 := by
    simpa only [Int.cast_one] using round_add_intCast x 1
  rw [hr]
  push_cast
  ring_nf

private lemma integerDistance_le_abs (x : ℝ) :
    OAI.Problem337.RealPhase.integerDistance x ≤ |x| := by
  simpa only [OAI.Problem337.RealPhase.integerDistance, Int.cast_zero, sub_zero] using
    round_le x 0

private lemma integerDistance_triangle (x y : ℝ) :
    OAI.Problem337.RealPhase.integerDistance (x + y) ≤
      OAI.Problem337.RealPhase.integerDistance x + OAI.Problem337.RealPhase.integerDistance y := by
  unfold OAI.Problem337.RealPhase.integerDistance
  have h1 := round_le (x + y) (round x + round y)
  push_cast at h1
  have h2 : x + y - ((round x : ℝ) + (round y : ℝ)) = (x - round x) + (y - round y) := by ring
  rw [h2] at h1
  exact h1.trans (abs_add_le _ _)

private lemma norm_U_sq_eq_grh (L D : ℕ) (x : ℝ) :
    ‖BulkCircle.U L D x‖ ^ 2 = ‖GoldbachGRHKernel.kernel D x‖ ^ 2 := by
  rw [BulkCircle.shifted_kernel, norm_mul, BulkCircle.norm_phase, one_mul,
      BeaumontLowModel.kernel_eq_old]

private lemma kernel_shift_full_integral (L D : ℕ) (c : ℝ) :
    (∫ t in (0 : ℝ)..1, ‖BulkCircle.U L D (t - c)‖ ^ 2) = (D : ℝ) + 1 := by
  simp_rw [norm_U_sq_eq_grh]
  rw [intervalIntegral.integral_comp_sub_right (fun x => ‖GoldbachGRHKernel.kernel D x‖ ^ 2) c]
  have hp : Function.Periodic (fun x : ℝ => ‖GoldbachGRHKernel.kernel D x‖ ^ 2) 1 := by
    intro x
    simp only [GoldbachGRHKernel.kernel_periodic D x]
  have hper := hp.intervalIntegral_add_eq (0 - c) (-(1 / 2 : ℝ))
  have h1 : (0 - c) + 1 = 1 - c := by ring
  have h2 : (-(1 / 2 : ℝ)) + 1 = 1 / 2 := by norm_num
  rw [h1, h2] at hper
  rw [hper, intervalIntegral.integral_of_le (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2),
      ← integral_Icc_eq_integral_Ioc]
  exact BeaumontLowModel.centered_kernel_mass D

private lemma kernel_shift_tail_integral (L D : ℕ) (c r : ℝ) (hr : 0 < r) (hrhalf : r ≤ 1 / 2)
    (W : Set ℝ) (hW : MeasurableSet W)
    (hcut : ∀ t ∈ W ∩ Set.Icc (0 : ℝ) 1, r < OAI.Problem337.RealPhase.integerDistance (t - c)) :
    (∫ t in (0 : ℝ)..1, W.indicator (fun t => ‖BulkCircle.U L D (t - c)‖ ^ 2) t) ≤
      1 / (2 * r) := by
  let S : Set ℝ := {x : ℝ | r < OAI.Problem337.RealPhase.integerDistance x}
  have hS_meas : MeasurableSet S := by
    have hcont : Measurable (fun x : ℝ => OAI.Problem337.RealPhase.integerDistance x) := by
      unfold OAI.Problem337.RealPhase.integerDistance
      have hround : Measurable (fun x : ℝ => (round x : ℝ)) := by
        have hfract : Measurable (Int.fract : ℝ → ℝ) := by
          change Measurable (fun x : ℝ => x - (⌊x⌋ : ℝ))
          exact measurable_id.sub ((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp Int.measurable_floor)
        have hm : Measurable (round : ℝ → ℤ) := by
          unfold round
          exact Measurable.ite
            (measurableSet_lt (measurable_const.mul hfract) measurable_const)
            Int.measurable_floor Int.measurable_ceil
        exact (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp hm
      exact (measurable_id.sub hround).abs
    exact measurableSet_lt measurable_const hcont
  let F : ℝ → ℝ := S.indicator (fun x => ‖GoldbachGRHKernel.kernel D x‖ ^ 2)
  have hF_per : Function.Periodic F 1 := by
    intro x
    change S.indicator (fun y => ‖GoldbachGRHKernel.kernel D y‖ ^ 2) (x + 1) =
      S.indicator (fun y => ‖GoldbachGRHKernel.kernel D y‖ ^ 2) x
    by_cases hx : x ∈ S
    · have hx1 : x + 1 ∈ S := by
        change r < OAI.Problem337.RealPhase.integerDistance (x + 1)
        rw [integerDistance_add_one]
        exact hx
      rw [Set.indicator_of_mem hx1, Set.indicator_of_mem hx, GoldbachGRHKernel.kernel_periodic D x]
    · have hx1 : x + 1 ∉ S := by
        intro hmem
        apply hx
        change r < OAI.Problem337.RealPhase.integerDistance x
        rw [← integerDistance_add_one]
        exact hmem
      rw [Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx]
  have hcontK : Continuous (fun x : ℝ => ‖GoldbachGRHKernel.kernel D x‖ ^ 2) :=
    (GoldbachGRHKernel.kernel_continuous D).norm.pow 2
  have hInt1 : IntervalIntegrable (W.indicator (fun t => ‖BulkCircle.U L D (t - c)‖ ^ 2)) volume 0 1 := by
    have hc : Continuous (fun t : ℝ => ‖BulkCircle.U L D (t - c)‖ ^ 2) := by
      simp_rw [norm_U_sq_eq_grh]
      exact hcontK.comp (continuous_id.sub continuous_const)
    have hi := hc.intervalIntegrable (μ := volume) 0 1
    exact ⟨hi.1.indicator hW, hi.2.indicator hW⟩
  have hInt2 : IntervalIntegrable (fun t => F (t - c)) volume 0 1 := by
    have hmeas_pre : MeasurableSet ((fun t : ℝ => t - c) ⁻¹' S) :=
      hS_meas.preimage (measurable_id.sub measurable_const)
    have hc : Continuous (fun t : ℝ => ‖GoldbachGRHKernel.kernel D (t - c)‖ ^ 2) :=
      hcontK.comp (continuous_id.sub continuous_const)
    have hi := hc.intervalIntegrable (μ := volume) 0 1
    have heq : (fun t => F (t - c)) =
        ((fun t : ℝ => t - c) ⁻¹' S).indicator (fun t => ‖GoldbachGRHKernel.kernel D (t - c)‖ ^ 2) := by
      funext t
      by_cases ht : t - c ∈ S <;> simp [F, ht]
    rw [heq]
    exact ⟨hi.1.indicator hmeas_pre, hi.2.indicator hmeas_pre⟩
  have hmono : (∫ t in (0 : ℝ)..1, W.indicator (fun t => ‖BulkCircle.U L D (t - c)‖ ^ 2) t) ≤
      ∫ t in (0 : ℝ)..1, F (t - c) := by
    apply intervalIntegral.integral_mono_on (by norm_num) hInt1 hInt2
    intro t ht
    by_cases htW : t ∈ W
    · have htS : t - c ∈ S := hcut t ⟨htW, ht⟩
      simp only [Set.indicator_of_mem htW, F, Set.indicator_of_mem htS, norm_U_sq_eq_grh]
      exact le_rfl
    · simp only [Set.indicator_of_notMem htW, F]
      by_cases htS : t - c ∈ S
      · simp only [Set.indicator_of_mem htS]; exact sq_nonneg _
      · simp only [Set.indicator_of_notMem htS]; exact le_rfl
  have hshift : (∫ t in (0 : ℝ)..1, F (t - c)) = ∫ β in (-(1 / 2) : ℝ)..(1 / 2), F β := by
    rw [intervalIntegral.integral_comp_sub_right F c]
    have hper := hF_per.intervalIntegral_add_eq (0 - c) (-(1 / 2 : ℝ))
    have h1 : (0 - c) + 1 = 1 - c := by ring
    have h2 : (-(1 / 2 : ℝ)) + 1 = 1 / 2 := by norm_num
    rw [h1, h2] at hper
    exact hper
  let I0 : Set ℝ := Set.Icc (-(1 / 2) : ℝ) (1 / 2)
  let Tset : Set ℝ := {β : ℝ | β ∈ I0 ∧ r < |β|}
  have hI0_meas : MeasurableSet I0 := measurableSet_Icc
  have hT_meas : MeasurableSet Tset :=
    hI0_meas.inter (measurableSet_lt measurable_const measurable_id.abs)
  have hT_sub : Tset ⊆ I0 := fun _ h => h.1
  have htail_bound : (∫ β in (-(1 / 2) : ℝ)..(1 / 2), F β) ≤
      ∫ β in Tset, ‖GoldbachGRHKernel.kernel D β‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2),
        ← integral_Icc_eq_integral_Ioc,
        ← integral_indicator hT_meas]
    change (∫ β in I0, F β) ≤ _
    rw [← integral_indicator hI0_meas]
    apply integral_mono
    · have hi : IntegrableOn (fun β => ‖GoldbachGRHKernel.kernel D β‖ ^ 2) I0 volume :=
        hcontK.integrableOn_Icc
      exact (hi.indicator hS_meas).integrable_indicator hI0_meas
    · have hi : IntegrableOn (fun β => ‖GoldbachGRHKernel.kernel D β‖ ^ 2) I0 volume :=
        hcontK.integrableOn_Icc
      exact (hi.mono_set hT_sub).integrable_indicator hT_meas
    · intro β
      by_cases hI : β ∈ I0
      · rw [Set.indicator_of_mem hI]
        by_cases hβS : β ∈ S
        · have hβT : β ∈ Tset := ⟨hI, lt_of_lt_of_le hβS (integerDistance_le_abs β)⟩
          rw [Set.indicator_of_mem hβT]
          change S.indicator (fun x => ‖GoldbachGRHKernel.kernel D x‖ ^ 2) β ≤ _
          rw [Set.indicator_of_mem hβS]
        · change S.indicator (fun x => ‖GoldbachGRHKernel.kernel D x‖ ^ 2) β ≤ _
          rw [Set.indicator_of_notMem hβS]
          by_cases hβT : β ∈ Tset
          · rw [Set.indicator_of_mem hβT]; exact sq_nonneg _
          · rw [Set.indicator_of_notMem hβT]
      · have hβT : β ∉ Tset := fun h => hI h.1
        rw [Set.indicator_of_notMem hI, Set.indicator_of_notMem hβT]
  have htail := BeaumontLowModel.kernel_tail_le D Tset r hr hrhalf hT_sub (fun _ h => h.2)
  linarith

private lemma sum_inv_sqrt_le (Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, 1 / Real.sqrt (q : ℝ)) ≤ 2 * Real.sqrt (Q : ℝ) := by
  induction Q with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep : 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) := by
      have hnp : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsum_pos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) := by positivity
      have hdiff : (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
          (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) = 1 := by
        have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ (n + 1 : ℕ) by positivity)
        have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℕ) by positivity)
        push_cast at h1 ⊢
        nlinarith
      have hle : Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) ≤
          2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        have hmono : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
        linarith
      rw [div_le_iff₀ hnp]
      nlinarith
    linarith

private lemma sum_unitMean_sq_le (Q : ℕ) :
    (∑ s ∈ ThinKernel.centers Q, ‖unitMean s.1 s.2‖ ^ 2) ≤ 4 * Real.sqrt (Q : ℝ) := by
  rw [ThinKernel.sum_centers Q (fun q a => ‖unitMean q a‖ ^ 2)]
  have hrow : ∀ q ∈ Finset.Icc 1 Q,
      (∑ a ∈ ThinKernel.units q, ‖unitMean q a‖ ^ 2) ≤ 2 / Real.sqrt (q : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hφpos : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hcard : (ThinKernel.units q).card = q.totient := by
      unfold ThinKernel.units
      rw [Nat.totient_eq_card_coprime]
      congr 1
      ext a
      simp [Nat.coprime_comm]
    have hterm : ∀ a ∈ ThinKernel.units q, ‖unitMean q a‖ ^ 2 ≤ (1 / (q.totient : ℝ)) ^ 2 := by
      intro a ha
      have hcop : a.Coprime q := (Finset.mem_filter.mp ha).2
      have hnorm : ‖unitMean q a‖ ≤ 1 / (q.totient : ℝ) := by
        rw [GoldbachMajorArc.unitMean_eq_ram hcop, norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right (ThinRamanujan.ram_one_norm_le q) hφpos.le
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    calc (∑ a ∈ ThinKernel.units q, ‖unitMean q a‖ ^ 2)
        ≤ ∑ _a ∈ ThinKernel.units q, (1 / (q.totient : ℝ)) ^ 2 := Finset.sum_le_sum hterm
      _ = (q.totient : ℝ) * (1 / (q.totient : ℝ)) ^ 2 := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = 1 / (q.totient : ℝ) := by field_simp
      _ ≤ 2 / Real.sqrt (q : ℝ) := by
          have hsq := ThinRamanujan.sqrt_le_twice_totient q
          have hqp : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq1)
          rw [div_le_div_iff₀ hφpos hqp]
          linarith
  calc (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ ThinKernel.units q, ‖unitMean q a‖ ^ 2)
      ≤ ∑ q ∈ Finset.Icc 1 Q, 2 / Real.sqrt (q : ℝ) := Finset.sum_le_sum hrow
    _ = 2 * ∑ q ∈ Finset.Icc 1 Q, 1 / Real.sqrt (q : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _; ring
    _ ≤ 2 * (2 * Real.sqrt (Q : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sqrt_le Q) (by norm_num)
    _ = 4 * Real.sqrt (Q : ℝ) := by ring

private lemma sq_le_two_sq_add_two_sq {x a b : ℝ} (hx : 0 ≤ x) (h : x ≤ a + b) :
    x ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h1 := pow_le_pow_left₀ hx h 2
  have h2 := sq_nonneg (a - b)
  linarith

private lemma norm_dyadicM1_sq_pointwise (Y Q : ℕ) (hY : 1 ≤ Y) (hQ : 1 ≤ Q) (t : ℝ) :
    ‖dyadicM1 Y Q t‖ ^ 2 ≤
      2 * (∑ s ∈ ThinKernel.centers Q, ‖ThinKernel.modelTerm (Y - 1) (Y - 1) t s‖ ^ 2) +
        8 * (Q : ℝ) ^ 6 := by
  let f : ℕ × ℕ → ℂ := fun s => ThinKernel.modelTerm (Y - 1) (Y - 1) t s
  have heqM : dyadicM1 Y Q t = ∑ s ∈ ThinKernel.centers Q, f s :=
    dyadicM1_eq_sum_centers Y Q hY t
  obtain ⟨p, hp, hmin, _⟩ := ThinKernel.exists_nearest hQ t
  have hsplit : ∑ s ∈ ThinKernel.centers Q, f s =
      f p + ∑ s ∈ (ThinKernel.centers Q).erase p, f s :=
    (Finset.add_sum_erase (ThinKernel.centers Q) f hp).symm
  have htail : ∑ s ∈ (ThinKernel.centers Q).erase p, ‖f s‖ ≤ 2 * (Q : ℝ) ^ 3 :=
    ThinKernel.tail_nearest (L := Y - 1) (D := Y - 1) hQ t hp hmin
  have htri : ‖dyadicM1 Y Q t‖ ≤ ‖f p‖ + 2 * (Q : ℝ) ^ 3 := by
    rw [heqM, hsplit]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans htail))
  have hsq : ‖dyadicM1 Y Q t‖ ^ 2 ≤ 2 * ‖f p‖ ^ 2 + 8 * (Q : ℝ) ^ 6 := by
    have h1 := sq_le_two_sq_add_two_sq (norm_nonneg _) htri
    have h2 : 2 * (2 * (Q : ℝ) ^ 3) ^ 2 = 8 * (Q : ℝ) ^ 6 := by ring
    exact h1.trans_eq (by rw [h2])
  have hsingle : ‖f p‖ ^ 2 ≤ ∑ s ∈ ThinKernel.centers Q, ‖f s‖ ^ 2 :=
    Finset.single_le_sum (f := fun s => ‖f s‖ ^ 2) (fun s _ => sq_nonneg _) hp
  exact hsq.trans (add_le_add (mul_le_mul_of_nonneg_left hsingle (by norm_num)) le_rfl)

private lemma global_dyadicM1_energy (Y Q : ℕ) (hY : 1 ≤ Y) (hQ : 1 ≤ Q) :
    (∫ t in (0 : ℝ)..1, ‖dyadicM1 Y Q t‖ ^ 2) ≤
      8 * Real.sqrt (Q : ℝ) * (Y : ℝ) + 8 * (Q : ℝ) ^ 6 := by
  have hcontM : Continuous (fun t => ‖dyadicM1 Y Q t‖ ^ 2) := (continuous_dyadicM1 Y Q).norm.pow 2
  have hcontS : ∀ s : ℕ × ℕ, Continuous (fun t => ‖ThinKernel.modelTerm (Y - 1) (Y - 1) t s‖ ^ 2) := by
    intro s
    unfold ThinKernel.modelTerm BulkCircle.U kernel phase
    fun_prop
  have hRHS_cont : Continuous (fun t =>
      2 * (∑ s ∈ ThinKernel.centers Q, ‖ThinKernel.modelTerm (Y - 1) (Y - 1) t s‖ ^ 2) +
        8 * (Q : ℝ) ^ 6) := by
    refine Continuous.add (continuous_const.mul (continuous_finsetSum _ (fun s _ => hcontS s))) continuous_const
  have hmono : (∫ t in (0 : ℝ)..1, ‖dyadicM1 Y Q t‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..1,
        (2 * (∑ s ∈ ThinKernel.centers Q, ‖ThinKernel.modelTerm (Y - 1) (Y - 1) t s‖ ^ 2) +
          8 * (Q : ℝ) ^ 6) :=
    intervalIntegral.integral_mono_on (by norm_num) (hcontM.intervalIntegrable 0 1)
      (hRHS_cont.intervalIntegrable 0 1) (fun t _ => norm_dyadicM1_sq_pointwise Y Q hY hQ t)
  have heval : (∫ t in (0 : ℝ)..1,
        (2 * (∑ s ∈ ThinKernel.centers Q, ‖ThinKernel.modelTerm (Y - 1) (Y - 1) t s‖ ^ 2) +
          8 * (Q : ℝ) ^ 6)) =
      2 * (∑ s ∈ ThinKernel.centers Q,
        ∫ t in (0 : ℝ)..1, ‖ThinKernel.modelTerm (Y - 1) (Y - 1) t s‖ ^ 2) + 8 * (Q : ℝ) ^ 6 := by
    have hi1 : IntervalIntegrable
        (fun t => 2 * ∑ s ∈ ThinKernel.centers Q, ‖ThinKernel.modelTerm (Y - 1) (Y - 1) t s‖ ^ 2)
        volume 0 1 :=
      (continuous_const.mul (continuous_finsetSum _ (fun s _ => hcontS s))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hi1 intervalIntegrable_const,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum (fun s _ => (hcontS s).intervalIntegrable 0 1),
        intervalIntegral.integral_const]
    simp
  have hterm : ∀ s ∈ ThinKernel.centers Q,
      (∫ t in (0 : ℝ)..1, ‖ThinKernel.modelTerm (Y - 1) (Y - 1) t s‖ ^ 2) =
        ‖unitMean s.1 s.2‖ ^ 2 * (Y : ℝ) := by
    intro s _
    have h1 : ∀ t : ℝ, ‖ThinKernel.modelTerm (Y - 1) (Y - 1) t s‖ ^ 2 =
        ‖unitMean s.1 s.2‖ ^ 2 * ‖BulkCircle.U (Y - 1) (Y - 1) (t - ThinKernel.center s)‖ ^ 2 := by
      intro t
      unfold ThinKernel.modelTerm
      rw [norm_mul, mul_pow]
    simp_rw [h1]
    rw [intervalIntegral.integral_const_mul, kernel_shift_full_integral]
    have hYeq : ((Y - 1 : ℕ) : ℝ) + 1 = (Y : ℝ) := by exact_mod_cast (by omega : Y - 1 + 1 = Y)
    rw [hYeq]
  rw [heval] at hmono
  have hsum_eq : (∑ s ∈ ThinKernel.centers Q,
      ∫ t in (0 : ℝ)..1, ‖ThinKernel.modelTerm (Y - 1) (Y - 1) t s‖ ^ 2) =
      (∑ s ∈ ThinKernel.centers Q, ‖unitMean s.1 s.2‖ ^ 2) * (Y : ℝ) := by
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  rw [hsum_eq] at hmono
  have hunit := sum_unitMean_sq_le Q
  calc (∫ t in (0 : ℝ)..1, ‖dyadicM1 Y Q t‖ ^ 2)
      ≤ 2 * ((∑ s ∈ ThinKernel.centers Q, ‖unitMean s.1 s.2‖ ^ 2) * (Y : ℝ)) + 8 * (Q : ℝ) ^ 6 := hmono
    _ ≤ 2 * ((4 * Real.sqrt (Q : ℝ)) * (Y : ℝ)) + 8 * (Q : ℝ) ^ 6 := by gcongr
    _ = 8 * Real.sqrt (Q : ℝ) * (Y : ℝ) + 8 * (Q : ℝ) ^ 6 := by ring

private lemma minor_dyadicM1_energy (Y Q B : ℕ) (hY : 2 ≤ Y) (hQ : 1 ≤ Q)
    (hQB : Q ≤ B) (hBY : 2 * B ≤ Y - 1) :
    (∫ t in (0 : ℝ)..1,
      (GoldbachBlockGeometry.arcs B (Y - 1))ᶜ.indicator (fun t => ‖dyadicM1 Y Q t‖ ^ 2) t) ≤
      16 * (Q : ℝ) ^ 2 * (Y : ℝ) / (B : ℝ) + 8 * (Q : ℝ) ^ 6 := by
  let W : Set ℝ := (GoldbachBlockGeometry.arcs B (Y - 1))ᶜ
  have hW : MeasurableSet W := (GoldbachEstermann.measurable_block_arcs B (Y - 1)).compl
  have hcontM : Continuous (fun t => ‖dyadicM1 Y Q t‖ ^ 2) := (continuous_dyadicM1 Y Q).norm.pow 2
  have hcontS : ∀ s : ℕ × ℕ, Continuous (fun t => ‖ThinKernel.modelTerm (Y - 1) (Y - 1) t s‖ ^ 2) := by
    intro s
    unfold ThinKernel.modelTerm BulkCircle.U kernel phase
    fun_prop
  have hIntL : IntervalIntegrable (W.indicator (fun t => ‖dyadicM1 Y Q t‖ ^ 2)) volume 0 1 := by
    have hi := hcontM.intervalIntegrable (μ := volume) 0 1
    exact ⟨hi.1.indicator hW, hi.2.indicator hW⟩
  have hIntS : ∀ s ∈ ThinKernel.centers Q,
      IntervalIntegrable (W.indicator (fun t => ‖ThinKernel.modelTerm (Y - 1) (Y - 1) t s‖ ^ 2))
        volume 0 1 := by
    intro s _
    have hi := (hcontS s).intervalIntegrable (μ := volume) 0 1
    exact ⟨hi.1.indicator hW, hi.2.indicator hW⟩
  have hIntSum : IntervalIntegrable
      (fun t => ∑ s ∈ ThinKernel.centers Q,
        W.indicator (fun u => ‖ThinKernel.modelTerm (Y - 1) (Y - 1) u s‖ ^ 2) t) volume 0 1 := by
    have heq : (fun t => ∑ s ∈ ThinKernel.centers Q,
        W.indicator (fun u => ‖ThinKernel.modelTerm (Y - 1) (Y - 1) u s‖ ^ 2) t) =
        ∑ s ∈ ThinKernel.centers Q,
          W.indicator (fun u => ‖ThinKernel.modelTerm (Y - 1) (Y - 1) u s‖ ^ 2) := by
      funext t; simp [Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum (ThinKernel.centers Q) (fun s hs => hIntS s hs)
  have hIntR : IntervalIntegrable
      (fun t => 2 * (∑ s ∈ ThinKernel.centers Q,
          W.indicator (fun u => ‖ThinKernel.modelTerm (Y - 1) (Y - 1) u s‖ ^ 2) t) +
        8 * (Q : ℝ) ^ 6) volume 0 1 :=
    (hIntSum.const_mul 2).add intervalIntegrable_const
  have hmono : (∫ t in (0 : ℝ)..1, W.indicator (fun t => ‖dyadicM1 Y Q t‖ ^ 2) t) ≤
      ∫ t in (0 : ℝ)..1,
        (2 * (∑ s ∈ ThinKernel.centers Q,
            W.indicator (fun u => ‖ThinKernel.modelTerm (Y - 1) (Y - 1) u s‖ ^ 2) t) +
          8 * (Q : ℝ) ^ 6) := by
    apply intervalIntegral.integral_mono_on (by norm_num) hIntL hIntR
    intro t _
    by_cases ht : t ∈ W
    · simp only [Set.indicator_of_mem ht]
      exact norm_dyadicM1_sq_pointwise Y Q (by omega) hQ t
    · simp only [Set.indicator_of_notMem ht, Finset.sum_const_zero, mul_zero, zero_add]
      positivity
  have hsum_int : (∫ t in (0 : ℝ)..1,
        (2 * (∑ s ∈ ThinKernel.centers Q,
            W.indicator (fun u => ‖ThinKernel.modelTerm (Y - 1) (Y - 1) u s‖ ^ 2) t) +
          8 * (Q : ℝ) ^ 6)) =
      2 * (∑ s ∈ ThinKernel.centers Q,
        ∫ t in (0 : ℝ)..1,
          W.indicator (fun u => ‖ThinKernel.modelTerm (Y - 1) (Y - 1) u s‖ ^ 2) t) +
        8 * (Q : ℝ) ^ 6 := by
    rw [intervalIntegral.integral_add (hIntSum.const_mul 2) intervalIntegrable_const,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum (fun s hs => hIntS s hs),
        intervalIntegral.integral_const]
    simp
  -- Bound each center term using kernel_shift_tail_integral
  have hterm : ∀ s ∈ ThinKernel.centers Q,
      (∫ t in (0 : ℝ)..1,
        W.indicator (fun u => ‖ThinKernel.modelTerm (Y - 1) (Y - 1) u s‖ ^ 2) t) ≤
        8 * (Y : ℝ) / (B : ℝ) := by
    intro s hs
    obtain ⟨hq1, hqQ, ha, hcop⟩ := ThinKernel.mem_centers.mp hs
    have hBp : 0 < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hDp : 0 < ((Y - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Y - 1)
    have hqp : 0 < (s.1 : ℝ) := by exact_mod_cast hq1
    let r : ℝ := (B : ℝ) / (2 * (s.1 : ℝ) * ((Y - 1 : ℕ) : ℝ))
    have hr : 0 < r := by dsimp [r]; positivity
    have hrhalf : r ≤ 1 / 2 := by
      dsimp [r]
      rw [div_le_iff₀ (by positivity)]
      have h1 : 2 * (B : ℝ) ≤ ((Y - 1 : ℕ) : ℝ) := by exact_mod_cast hBY
      have hq1r : (1 : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast hq1
      nlinarith [mul_le_mul_of_nonneg_right hq1r hDp.le]
    have hcut : ∀ t ∈ W ∩ Set.Icc (0 : ℝ) 1,
        r < OAI.Problem337.RealPhase.integerDistance (t - ThinKernel.center s) := by
      intro t ht
      have h_off : ‖BulkCircle.U (Y - 1) (Y - 1) (t - ThinKernel.center s)‖ ≤
          ((Y - 1 : ℕ) : ℝ) * (s.1 : ℝ) / (B : ℝ) :=
        ThinKernel.kernel_off_arcs hQB (by omega : 0 < Y - 1) hs ht.2 ht.1 (Y - 1)
      -- Also directly prove (B : ℝ) / ((s.1 : ℝ) * (Y - 1)) ≤ integerDistance (t - center s)
      have hout : ∀ a q : ℕ, 1 ≤ q → q ≤ B → a ≤ q → a.Coprime q →
          (B : ℝ) / ((q : ℝ) * ((Y - 1 : ℕ) : ℝ)) < |t - (a : ℝ) / (q : ℝ)| := by
        intro a q h1 h2 h3 h4
        by_contra hle
        push Not at hle
        exact ht.1 ⟨q, a, h1, h2, h3, h4, hle⟩
      have h0 := hout 0 1 (by decide) (by omega) (by decide) (by decide)
      have h1 := hout 1 1 (by decide) (by omega) (by decide) (by decide)
      have hx := hout s.2 s.1 hq1 (hqQ.trans hQB) ha.le hcop
      change (B : ℝ) / ((s.1 : ℝ) * ((Y - 1 : ℕ) : ℝ)) < |t - ThinKernel.center s| at hx
      norm_num only [Nat.cast_zero, Nat.cast_one, one_mul, div_one, sub_zero] at h0 h1
      rw [abs_of_nonneg ht.2.1] at h0
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2.2), neg_sub] at h1
      have hle : (B : ℝ) / ((s.1 : ℝ) * ((Y - 1 : ℕ) : ℝ)) ≤ (B : ℝ) / ((Y - 1 : ℕ) : ℝ) := by
        apply div_le_div_of_nonneg_left hBp.le hDp
        exact le_mul_of_one_le_left hDp.le (by exact_mod_cast hq1)
      have hbd := ThinKernel.center_bounds hs
      have hdist_ge : (B : ℝ) / ((s.1 : ℝ) * ((Y - 1 : ℕ) : ℝ)) ≤
          OAI.Problem337.RealPhase.integerDistance (t - ThinKernel.center s) := by
        unfold OAI.Problem337.RealPhase.integerDistance
        rcases lt_trichotomy (round (t - ThinKernel.center s)) 0 with hk | hk | hk
        · have hk' : ((round (t - ThinKernel.center s) : ℤ) : ℝ) ≤ -1 := by
            exact_mod_cast (show round (t - ThinKernel.center s) ≤ -1 by omega)
          exact (le_trans (by linarith [ht.2.1, hbd.2, hle.trans h0.le]) (le_abs_self _))
        · rw [hk, Int.cast_zero, sub_zero]; exact hx.le
        · have hk' : (1 : ℝ) ≤ ((round (t - ThinKernel.center s) : ℤ) : ℝ) := by
            exact_mod_cast (show 1 ≤ round (t - ThinKernel.center s) by omega)
          exact (le_trans (by linarith [hbd.1, hle.trans h1.le]) (neg_le_abs _))
      have hr_lt : r < (B : ℝ) / ((s.1 : ℝ) * ((Y - 1 : ℕ) : ℝ)) := by
        dsimp [r]
        have hpos : 0 < (B : ℝ) / ((s.1 : ℝ) * ((Y - 1 : ℕ) : ℝ)) := by positivity
        have heq : (B : ℝ) / (2 * (s.1 : ℝ) * ((Y - 1 : ℕ) : ℝ)) =
            ((B : ℝ) / ((s.1 : ℝ) * ((Y - 1 : ℕ) : ℝ))) / 2 := by ring
        linarith
      exact hr_lt.trans_le hdist_ge
    have hind_eq : (fun u => W.indicator (fun t => ‖ThinKernel.modelTerm (Y - 1) (Y - 1) t s‖ ^ 2) u) =
        fun u => ‖unitMean s.1 s.2‖ ^ 2 *
          W.indicator (fun t => ‖BulkCircle.U (Y - 1) (Y - 1) (t - ThinKernel.center s)‖ ^ 2) u := by
      funext u
      by_cases hu : u ∈ W
      · simp only [Set.indicator_of_mem hu, ThinKernel.modelTerm, norm_mul, mul_pow]
      · simp only [Set.indicator_of_notMem hu, mul_zero]
    rw [hind_eq, intervalIntegral.integral_const_mul]
    have htail := kernel_shift_tail_integral (Y - 1) (Y - 1) (ThinKernel.center s) r hr hrhalf W hW hcut
    have hmean := BeaumontLowModel.mean_sq_le s.1 s.2 hq1 hcop
    have hnon : 0 ≤ ∫ t in (0 : ℝ)..1,
        W.indicator (fun t => ‖BulkCircle.U (Y - 1) (Y - 1) (t - ThinKernel.center s)‖ ^ 2) t :=
      intervalIntegral.integral_nonneg (by norm_num) (fun t _ => by
        by_cases ht : t ∈ W <;> simp [ht])
    have hprod := mul_le_mul hmean htail hnon (by positivity)
    have hcalc : (4 / (s.1 : ℝ)) * (1 / (2 * r)) = 4 * ((Y - 1 : ℕ) : ℝ) / (B : ℝ) := by
      dsimp [r]; field_simp
    rw [hcalc] at hprod
    have hDY : ((Y - 1 : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast Nat.sub_le Y 1
    calc ‖unitMean s.1 s.2‖ ^ 2 *
            (∫ t in (0 : ℝ)..1,
              W.indicator (fun t => ‖BulkCircle.U (Y - 1) (Y - 1) (t - ThinKernel.center s)‖ ^ 2) t)
        ≤ 4 * ((Y - 1 : ℕ) : ℝ) / (B : ℝ) := hprod
      _ ≤ 8 * (Y : ℝ) / (B : ℝ) := by
          apply div_le_div_of_nonneg_right _ hBp.le
          linarith
  have hcard : ((ThinKernel.centers Q).card : ℝ) ≤ (Q : ℝ) ^ 2 := by
    have hsub : ThinKernel.centers Q ⊆ Finset.Icc 1 Q ×ˢ Finset.range Q := Finset.filter_subset _ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_product, Nat.card_Icc, Finset.card_range] at hc
    have hQ1 : Q + 1 - 1 = Q := by omega
    rw [hQ1] at hc
    exact_mod_cast (show (ThinKernel.centers Q).card ≤ Q ^ 2 by rw [pow_two]; exact hc)
  rw [hsum_int] at hmono
  calc (∫ t in (0 : ℝ)..1, W.indicator (fun t => ‖dyadicM1 Y Q t‖ ^ 2) t)
      ≤ 2 * (∑ s ∈ ThinKernel.centers Q,
          ∫ t in (0 : ℝ)..1,
            W.indicator (fun u => ‖ThinKernel.modelTerm (Y - 1) (Y - 1) u s‖ ^ 2) t) +
          8 * (Q : ℝ) ^ 6 := hmono
    _ ≤ 2 * (∑ _s ∈ ThinKernel.centers Q, 8 * (Y : ℝ) / (B : ℝ)) + 8 * (Q : ℝ) ^ 6 := by
        exact add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)) le_rfl
    _ = 2 * (((ThinKernel.centers Q).card : ℝ) * (8 * (Y : ℝ) / (B : ℝ))) + 8 * (Q : ℝ) ^ 6 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * ((Q : ℝ) ^ 2 * (8 * (Y : ℝ) / (B : ℝ))) + 8 * (Q : ℝ) ^ 6 := by gcongr
    _ = 16 * (Q : ℝ) ^ 2 * (Y : ℝ) / (B : ℝ) + 8 * (Q : ℝ) ^ 6 := by ring

/-- Cell-local minor-arc energy for `dyadicS1 Y` on cells of width `1 / Nat.sqrt Y`,
    derived directly from `Task474580c269b155c270797611_aux`'s `high_cells` and `low_denominator_cellM`
    at parameter `m = 10`. -/
private theorem dyadic_minor_S1_sqrt_cell :
    ∀ᶠ Y : ℕ in atTop, ∀ j < Nat.sqrt Y,
      (∫ t in ((j : ℝ) / (Nat.sqrt Y : ℝ))..(((j : ℝ) + 1) / (Nat.sqrt Y : ℝ)),
        (dyadicMajArcs Y)ᶜ.indicator (fun u => ‖dyadicS1 Y u‖ ^ 2) t) ≤
        (3 * (Y : ℝ)) / (logScale Y : ℝ) ^ 30 := by
  have hhigh : highBound 10 :=
    high_cells 10 (by omega)
      (all_box_cells 10 (by omega) (typeII_cells 10 (by omega)) (residual_cells 10 (by omega)))
  have hlow : lowBound 10 :=
    low_denominator_cellM 10 (by omega) (prefix_errorM 10 (by omega)) (pktRadM_bounds 10)
  have hgeom := geometryM 10 (by omega)
  filter_upwards [hhigh, hlow, hgeom, eventually_ge_atTop (10 : ℕ)] with Y hhi hlo hgm hY
  intro j hj
  obtain ⟨hqr, _hQH, _hphys, hcut, _hprog, _hR4, _hg8⟩ := hgm
  have hQpos : 0 < denCutM 10 Y := pow_pos (logScale_pos Y) _
  have hRpos : 0 < appBoundM 10 Y := by omega
  have hHp : 0 < window Y := hRpos.trans_le (Nat.div_le_self _ _)
  have hHr : 0 < (window Y : ℝ) := by exact_mod_cast hHp
  let α : ℝ := (j : ℝ) / (window Y : ℝ)
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · dsimp [α]; positivity
    · apply (div_le_one hHr).mpr
      exact_mod_cast hj.le
  obtain ⟨q, a, hq, hqR, ha, hc, happ⟩ :=
    GoldbachBeaumontHigh.endpoint_approximant (appBoundM 10 Y) hRpos α hα
  have hL : scale Y ≤ 10 * (Y - 1) := by dsimp [scale]; omega
  have hupper : (Y - 1) + (Y - 1) + 1 ≤ scale Y := by dsimp [scale]; omega
  have hD : 2 * majCutM 10 Y ≤ Y - 1 := by
    have : GoldbachBeaumontMainArc.centralWidth Y ≤ Y - 1 := by
      dsimp [GoldbachBeaumontMainArc.centralWidth, BulkCircle.length]
      omega
    omega
  by_cases hqsmall : q ≤ denCutM 10 Y
  · have hres := hlo (Y - 1) (Y - 1) q a j hL hupper hD hq hqsmall ha hc happ
    simpa only [dyadicMajArcs, dyadicS1, scale, window, Nat.cast_mul, Nat.cast_ofNat] using hres
  · have hqbig : denCutM 10 Y < q := Nat.lt_of_not_ge hqsmall
    have he := hhi (Y - 1) (Y - 1) hupper α a q hqbig hqR hc happ
    have hS : Continuous (dyadicS1 Y) := continuous_dyadicS1 Y
    have hmask := GoldbachBeaumontHigh.masked_cell_le (dyadicMajArcs Y)ᶜ
      (measurableSet_dyadicMajArcs Y).compl _ hS
      α (α + 1 / (window Y : ℝ)) (by linarith [one_div_pos.mpr hHr])
    have hend : α + 1 / (window Y : ℝ) = ((j : ℝ) + 1) / (window Y : ℝ) := by
      dsimp [α]; ring
    have hresult := hmask.trans he
    rw [hend] at hresult
    simpa only [α, dyadicS1, scale, window, Nat.cast_mul, Nat.cast_ofNat] using hresult

/-- Passing from cells of width `1 / Nat.sqrt Y` to finer cells of width `1 / N` (`N ≥ Nat.sqrt Y`),
    losing at most a factor of 2. -/
private lemma subcell_integral_le_two_cells {M N r : ℕ} (hM : 0 < M) (hMN : M ≤ N) (hr : r < N)
    {f : ℝ → ℝ} (hf_nonneg : ∀ t, 0 ≤ f t)
    (hf_int : IntervalIntegrable f volume 0 1) {B : ℝ}
    (hcell : ∀ j < M, (∫ t in ((j : ℝ) / (M : ℝ))..(((j : ℝ) + 1) / (M : ℝ)), f t) ≤ B) :
    (∫ t in ((r : ℝ) / (N : ℝ))..(((r : ℝ) + 1) / (N : ℝ)), f t) ≤ 2 * B := by
  have hMp : 0 < (M : ℝ) := by exact_mod_cast hM
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (hM.trans_le hMN)
  have hMNr : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
  let j0 : ℕ := (r * M) / N
  have hj0_lt : j0 < M := by
    dsimp [j0]
    exact Nat.div_lt_of_lt_mul (by nlinarith)
  have hj0_lo : (j0 : ℝ) / (M : ℝ) ≤ (r : ℝ) / (N : ℝ) := by
    rw [div_le_div_iff₀ hMp hNp]
    have h1 : j0 * N ≤ r * M := Nat.div_mul_le_self (r * M) N
    exact_mod_cast h1
  have hr_lt_j0 : (r : ℝ) / (N : ℝ) < ((j0 : ℝ) + 1) / (M : ℝ) := by
    rw [div_lt_div_iff₀ hNp hMp]
    have h1 : r * M < (j0 + 1) * N := by
      dsimp [j0]
      have hdiv := Nat.lt_div_mul_add (a := r * M) (b := N) (hM.trans_le hMN)
      nlinarith
    exact_mod_cast h1
  have hhi_le_1 : ((r : ℝ) + 1) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNp]
    exact_mod_cast hr
  have hlo_ge_0 : (0 : ℝ) ≤ (r : ℝ) / (N : ℝ) := by positivity
  have hstep_le : ((r : ℝ) + 1) / (N : ℝ) ≤ ((j0 : ℝ) + 2) / (M : ℝ) := by
    have h1 : 1 / (N : ℝ) ≤ 1 / (M : ℝ) := one_div_le_one_div_of_le hMp hMNr
    have h2 : ((r : ℝ) + 1) / (N : ℝ) = (r : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by ring
    have h3 : ((j0 : ℝ) + 2) / (M : ℝ) = ((j0 : ℝ) + 1) / (M : ℝ) + 1 / (M : ℝ) := by ring
    linarith
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] f :=
    Filter.Eventually.of_forall (fun t => hf_nonneg t)
  by_cases hj1 : j0 + 1 < M
  · have hsub1 : (j0 : ℝ) / (M : ℝ) ≤ (r : ℝ) / (N : ℝ) := hj0_lo
    have hsub2 : ((r : ℝ) + 1) / (N : ℝ) ≤ ((j0 : ℝ) + 2) / (M : ℝ) := hstep_le
    have hj2_le_1 : ((j0 : ℝ) + 2) / (M : ℝ) ≤ 1 := by
      rw [div_le_one hMp]
      exact_mod_cast (show j0 + 2 ≤ M by omega)
    have h0_le_j0 : (0 : ℝ) ≤ (j0 : ℝ) / (M : ℝ) := by positivity
    have hj0_le_1 : (j0 : ℝ) / (M : ℝ) ≤ 1 := by
      rw [div_le_one hMp]; exact_mod_cast hj0_lt.le
    have h_int_sub : IntervalIntegrable f volume ((j0 : ℝ) / (M : ℝ)) (((j0 : ℝ) + 2) / (M : ℝ)) :=
      hf_int.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; left; exact ⟨h0_le_j0, hj0_le_1⟩)
        (by rw [Set.mem_uIcc]; left; exact ⟨by positivity, hj2_le_1⟩))
    have hmono := intervalIntegral.integral_mono_interval hsub1
      (by rw [div_le_div_iff₀ hNp hNp]; nlinarith) hsub2
      (Filter.Eventually.of_forall (fun t => hf_nonneg t)) h_int_sub
    have hsplit_int :
        (∫ t in ((j0 : ℝ) / (M : ℝ))..(((j0 : ℝ) + 2) / (M : ℝ)), f t) =
        (∫ t in ((j0 : ℝ) / (M : ℝ))..(((j0 : ℝ) + 1) / (M : ℝ)), f t) +
        (∫ t in (((j0 : ℝ) + 1) / (M : ℝ))..(((j0 : ℝ) + 2) / (M : ℝ)), f t) := by
      symm
      apply intervalIntegral.integral_add_adjacent_intervals
      · exact hf_int.mono_set (Set.uIcc_subset_uIcc
          (by rw [Set.mem_uIcc]; left; exact ⟨h0_le_j0, hj0_le_1⟩)
          (by rw [Set.mem_uIcc]; left; exact ⟨by positivity, by rw [div_le_one hMp]; exact_mod_cast (show j0 + 1 ≤ M by omega)⟩))
      · exact hf_int.mono_set (Set.uIcc_subset_uIcc
          (by rw [Set.mem_uIcc]; left; exact ⟨by positivity, by rw [div_le_one hMp]; exact_mod_cast (show j0 + 1 ≤ M by omega)⟩)
          (by rw [Set.mem_uIcc]; left; exact ⟨by positivity, hj2_le_1⟩))
    have hb0 := hcell j0 hj0_lt
    have hb1 := hcell (j0 + 1) hj1
    have hcast1 : (((j0 + 1 : ℕ) : ℝ) / (M : ℝ)) = ((j0 : ℝ) + 1) / (M : ℝ) := by push_cast; ring
    have hcast2 : ((((j0 + 1 : ℕ) : ℝ) + 1) / (M : ℝ)) = ((j0 : ℝ) + 2) / (M : ℝ) := by push_cast; ring
    rw [hcast1, hcast2] at hb1
    linarith
  · have hj_eq : j0 + 1 = M := by omega
    have h1_eq : ((j0 : ℝ) + 1) / (M : ℝ) = 1 := by
      have : (j0 : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hj_eq
      rw [this, div_self hMp.ne']
    have hsub2 : ((r : ℝ) + 1) / (N : ℝ) ≤ ((j0 : ℝ) + 1) / (M : ℝ) := by
      rw [h1_eq]; exact hhi_le_1
    have h0_le_j0 : (0 : ℝ) ≤ (j0 : ℝ) / (M : ℝ) := by positivity
    have h_int_sub : IntervalIntegrable f volume ((j0 : ℝ) / (M : ℝ)) (((j0 : ℝ) + 1) / (M : ℝ)) :=
      hf_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.mem_uIcc]; left; exact ⟨h0_le_j0, by linarith⟩)
        (by rw [Set.mem_uIcc]; left; exact ⟨by positivity, h1_eq.le⟩))
    have hmono := intervalIntegral.integral_mono_interval hj0_lo
      (by rw [div_le_div_iff₀ hNp hNp]; nlinarith) hsub2
      (Filter.Eventually.of_forall (fun t => hf_nonneg t)) h_int_sub
    have hb0 := hcell j0 hj0_lt
    have hB0 : 0 ≤ B :=
      (intervalIntegral.integral_nonneg (by rw [div_le_div_iff₀ hMp hMp]; nlinarith)
        (fun t _ => hf_nonneg t)).trans hb0
    linarith

/-- Uniform major-arc approximation for `dyadicS1 Y` on `majCutM 10 Y = Polylog.cutoff 180 (3 * Y)`. -/
private theorem dyadic_major_approx :
    ∀ᶠ Y : ℕ in atTop, ∀ q a : ℕ, ∀ β : ℝ,
      0 < q → q ≤ majCutM 10 Y →
      |β| ≤ blockWidth (Y - 1) (majCutM 10 Y) q →
      ‖dyadicS1 Y ((a : ℝ) / q + β) - unitMean q a * BulkCircle.U (Y - 1) (Y - 1) β‖ ≤
        (Y : ℝ) / (logScale Y : ℝ) ^ 220 := by
  obtain ⟨M, hM, hpre⟩ := Polylog.uniform_prefix_error 180 420 (by omega)
  let C : ℝ := 3000 * ((4 : ℝ) ^ 180 * (4 : ℝ) ^ 220)
  have hC : 0 < C := by dsimp [C]; positivity
  have hlim := (Polylog.envelope_saving 180 420 M).eventually_lt_const (show (0 : ℝ) < 1 / C by positivity)
  have ht3 : Tendsto (fun Y : ℕ => 3 * Y) atTop atTop :=
    tendsto_atTop_mono (fun Y => by change Y ≤ 3 * Y; omega) tendsto_id
  filter_upwards [ht3.eventually hpre, ht3.eventually hlim, eventually_ge_atTop (4 : ℕ),
    logScale_tendsto.eventually_ge_atTop 4] with Y hpreY hlimY hY4 hg4
  intro q a β hq hqmax hβ
  have hcut_eq : majCutM 10 Y = Polylog.cutoff 180 (3 * Y) := rfl
  rw [hcut_eq] at hqmax hβ
  let E := Polylog.errorEnvelope 180 420 M (3 * Y)
  have hE : 0 ≤ E := by dsimp [E, Polylog.errorEnvelope]; positivity
  have hgeom : 3 * Y ≤ 64 * (Y - 1) := by omega
  have hL : 0 < Y - 1 := by omega
  have hux : (Y - 1) + (Y - 1) + 1 ≤ 3 * Y := by omega
  have hsmall (u : ℕ) (hu : 0 < u) (hu' : u ≤ 3 * Y) :=
    BulkCircle.point_approx (a := a) (D := Y - 1) hgeom hu hu' hq hqmax hβ hE (hpreY q a hq hqmax)
  have herr :
      ‖dyadicS1 Y ((a : ℝ) / q + β) - unitMean q a * BulkCircle.U (Y - 1) (Y - 1) β‖ ≤
      1000 * (Polylog.cutoff 180 (3 * Y) : ℝ) * E := by
    have heq : dyadicS1 Y ((a : ℝ) / q + β) - unitMean q a * BulkCircle.U (Y - 1) (Y - 1) β =
        (primeSum ((Y - 1) + (Y - 1) + 1) ((a : ℝ) / q + β) -
          unitMean q a * kernel ((Y - 1) + (Y - 1) + 1) β) -
        (primeSum (Y - 1) ((a : ℝ) / q + β) - unitMean q a * kernel (Y - 1) β) := by
      unfold dyadicS1 BulkCircle.S BulkCircle.U; ring
    rw [heq]
    exact (norm_sub_le _ _).trans (by
      linarith [hsmall ((Y - 1) + (Y - 1) + 1) (by omega) hux, hsmall (Y - 1) hL (by omega)])
  have h3Y_pos : (0 : ℝ) < ((3 * Y : ℕ) : ℝ) := by positivity
  have hlog3Y_pos : 0 < Real.log ((3 * Y : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 3 * Y))
  have hlog3Y_1 : 1 ≤ Real.log ((3 * Y : ℕ) : ℝ) := by
    have h3 : (3 : ℝ) ≤ ((3 * Y : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ 3 * Y)
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3
    linarith [Real.log_three_gt_d9]
  have hcut_le : (Polylog.cutoff 180 (3 * Y) : ℝ) ≤ (4 * Real.log ((3 * Y : ℕ) : ℝ)) ^ 180 :=
    Polylog.cutoff_le_log 180 (by omega : 2 ≤ 3 * Y)
  have hg_le : (logScale Y : ℝ) ≤ 4 * Real.log ((3 * Y : ℕ) : ℝ) := by
    have h1 := Polylog.cutoff_le_log 1 (n := 3 * Y) (by omega)
    simpa only [Polylog.cutoff, pow_one, logScale] using h1
  have hgp : 0 < (logScale Y : ℝ) := by exact_mod_cast logScale_pos Y
  apply herr.trans
  rw [le_div_iff₀ (pow_pos hgp 220)]
  have hL400 : (Real.log ((3 * Y : ℕ) : ℝ)) ^ 180 * (Real.log ((3 * Y : ℕ) : ℝ)) ^ 220 =
      (Real.log ((3 * Y : ℕ) : ℝ)) ^ 400 := by rw [← pow_add]
  calc 1000 * (Polylog.cutoff 180 (3 * Y) : ℝ) * E * (logScale Y : ℝ) ^ 220
      ≤ 1000 * (4 * Real.log ((3 * Y : ℕ) : ℝ)) ^ 180 * E *
          (4 * Real.log ((3 * Y : ℕ) : ℝ)) ^ 220 := by gcongr
    _ = (1000 * ((4 : ℝ) ^ 180 * (4 : ℝ) ^ 220)) * ((Real.log ((3 * Y : ℕ) : ℝ)) ^ 400 * E) := by
        rw [mul_pow, mul_pow, ← hL400]; ring
    _ ≤ (1000 * ((4 : ℝ) ^ 180 * (4 : ℝ) ^ 220)) * ((Real.log ((3 * Y : ℕ) : ℝ)) ^ 420 * E) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hlog3Y_1 (by omega)) hE
    _ ≤ (Y : ℝ) := by
        change (Real.log ((3 * Y : ℕ) : ℝ)) ^ 420 * E / ((3 * Y : ℕ) : ℝ) < 1 / C at hlimY
        have hlt := (div_lt_div_iff₀ h3Y_pos hC).mp hlimY
        have h3Ycast : ((3 * Y : ℕ) : ℝ) = 3 * (Y : ℝ) := by push_cast; ring
        rw [h3Ycast] at hlt ⊢
        dsimp [C] at hlt
        linarith only [hlt]

/-- Combined cell-local `L^2` bound for `dyadicS1 Y - dyadicM1 Y ((logScale Y)^28)`
    on every cell `[r/N, (r+1)/N]` (`r < N`) when `Nat.sqrt Y ≤ N` and `2 * (majCutM 10 Y)^2 < N`. -/
private theorem dyadic_cell_diff_energy :
    ∃ Y₀ : ℕ, ∀ Y N : ℕ, Y₀ ≤ Y → Nat.sqrt Y ≤ N → 2 * (majCutM 10 Y) ^ 2 < N →
      ∀ r < N,
        let Q0 := (logScale Y) ^ 28
        (∫ t in ((r : ℝ) / (N : ℝ))..(((r : ℝ) + 1) / (N : ℝ)),
          ‖dyadicS1 Y t - dyadicM1 Y Q0 t‖ ^ 2) ≤
          50 * (Y : ℝ) / (logScale Y : ℝ) ^ 28 := by
  have hev_pow1 : ∀ᶠ Y : ℕ in atTop,
      (16 : ℝ) * (logScale Y : ℝ) ^ 700 ≤ (Y : ℝ) := by
    have h := eventually_mul_logScale_power_le_rpow 16 (by norm_num) 700 1 (by norm_num)
    filter_upwards [h] with Y hY
    simpa only [Real.rpow_one] using hY
  have hev : ∀ᶠ Y : ℕ in atTop,
      100 ≤ Y ∧ 4 ≤ logScale Y ∧
      (16 : ℝ) * (logScale Y : ℝ) ^ 700 ≤ (Y : ℝ) ∧
      (∀ j < Nat.sqrt Y,
        (∫ t in ((j : ℝ) / (Nat.sqrt Y : ℝ))..(((j : ℝ) + 1) / (Nat.sqrt Y : ℝ)),
          (dyadicMajArcs Y)ᶜ.indicator (fun u => ‖dyadicS1 Y u‖ ^ 2) t) ≤
          (3 * (Y : ℝ)) / (logScale Y : ℝ) ^ 30) ∧
      (∀ q a : ℕ, ∀ β : ℝ,
        0 < q → q ≤ majCutM 10 Y →
        |β| ≤ blockWidth (Y - 1) (majCutM 10 Y) q →
        ‖dyadicS1 Y ((a : ℝ) / q + β) - unitMean q a * BulkCircle.U (Y - 1) (Y - 1) β‖ ≤
          (Y : ℝ) / (logScale Y : ℝ) ^ 220) := by
    filter_upwards [eventually_ge_atTop (100 : ℕ), logScale_tendsto.eventually_ge_atTop 4,
      hev_pow1, dyadic_minor_S1_sqrt_cell, dyadic_major_approx] with Y h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hev
  refine ⟨Y₀, ?_⟩
  intro Y N hY hMN hQ1N r hr
  dsimp only
  obtain ⟨hY100, hg4, hYpow, hminorS1, hmajApp⟩ := hY₀ Y hY
  set g : ℕ := logScale Y
  set Q0 : ℕ := g ^ 28
  set Q1 : ℕ := majCutM 10 Y
  have hQ1_def : Q1 = g ^ 180 := rfl
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : 1 ≤ g)
  have hgp : (0 : ℝ) < (g : ℝ) := by linarith
  have hYp : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hDp : (0 : ℝ) < ((Y - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Y - 1)
  have hD_ge_half : (Y : ℝ) / 2 ≤ ((Y - 1 : ℕ) : ℝ) := by
    have : Y ≤ 2 * (Y - 1) := by omega
    have hR : (Y : ℝ) ≤ 2 * ((Y - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hQ0_pos : 1 ≤ Q0 := one_le_pow₀ (by omega)
  have hQ0_le_Q1 : Q0 ≤ Q1 := by
    rw [hQ1_def]
    exact pow_le_pow_right₀ (by omega : 1 ≤ g) (by omega : 28 ≤ 180)
  have hQ1_pos : 1 ≤ Q1 := hQ0_pos.trans hQ0_le_Q1
  have hQ1p : 0 < (Q1 : ℝ) := by exact_mod_cast hQ1_pos
  have h4Q1_cube : 4 * (Q1 : ℝ) ^ 3 < ((Y - 1 : ℕ) : ℝ) := by
    have h1 : (Q1 : ℝ) ^ 3 = (g : ℝ) ^ 540 := by
      rw [hQ1_def]; push_cast; rw [← pow_mul]
    rw [h1]
    have h2 : (g : ℝ) ^ 540 ≤ (g : ℝ) ^ 700 := pow_le_pow_right₀ hg1 (by omega)
    linarith
  have h2Q1_le_D : 2 * Q1 ≤ Y - 1 := by
    have h1 : 2 * (Q1 : ℝ) ≤ 4 * (Q1 : ℝ) ^ 3 := by
      have : (Q1 : ℝ) ≤ (Q1 : ℝ) ^ 3 := le_self_pow₀ (by exact_mod_cast hQ1_pos) (by omega)
      linarith
    have h2 : 2 * (Q1 : ℝ) ≤ ((Y - 1 : ℕ) : ℝ) := h1.trans h4Q1_cube.le
    exact_mod_cast h2
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hroot_pos : 0 < Nat.sqrt Y := Nat.sqrt_pos.mpr (by omega)
  let l : ℝ := (r : ℝ) / (N : ℝ)
  let u : ℝ := ((r : ℝ) + 1) / (N : ℝ)
  have hlu : l ≤ u := by
    dsimp [l, u]; exact div_le_div_of_nonneg_right (by linarith) hNp.le
  have hl0 : 0 ≤ l := by dsimp [l]; positivity
  have hu1 : u ≤ 1 := by dsimp [u]; rw [div_le_one hNp]; exact_mod_cast hr
  -- Split integral into majArcs and (majArcs)ᶜ
  have hcontDiff : Continuous (fun t => ‖dyadicS1 Y t - dyadicM1 Y Q0 t‖ ^ 2) :=
    ((continuous_dyadicS1 Y).sub (continuous_dyadicM1 Y Q0)).norm.pow 2
  have hsplit_real :
      (∫ t in l..u, ‖dyadicS1 Y t - dyadicM1 Y Q0 t‖ ^ 2) =
      (∫ t in l..u, (dyadicMajArcs Y).indicator (fun t => ‖dyadicS1 Y t - dyadicM1 Y Q0 t‖ ^ 2) t) +
      (∫ t in l..u, (dyadicMajArcs Y)ᶜ.indicator (fun t => ‖dyadicS1 Y t - dyadicM1 Y Q0 t‖ ^ 2) t) := by
    have h1 : IntervalIntegrable
        ((dyadicMajArcs Y).indicator (fun t => ‖dyadicS1 Y t - dyadicM1 Y Q0 t‖ ^ 2)) volume l u := by
      have hi := hcontDiff.intervalIntegrable (μ := volume) l u
      exact ⟨hi.1.indicator (measurableSet_dyadicMajArcs Y),
             hi.2.indicator (measurableSet_dyadicMajArcs Y)⟩
    have h2 : IntervalIntegrable
        ((dyadicMajArcs Y)ᶜ.indicator (fun t => ‖dyadicS1 Y t - dyadicM1 Y Q0 t‖ ^ 2)) volume l u := by
      have hi := hcontDiff.intervalIntegrable (μ := volume) l u
      exact ⟨hi.1.indicator (measurableSet_dyadicMajArcs Y).compl,
             hi.2.indicator (measurableSet_dyadicMajArcs Y).compl⟩
    rw [← intervalIntegral.integral_add h1 h2]
    apply intervalIntegral.integral_congr
    intro t _
    by_cases ht : t ∈ dyadicMajArcs Y <;> simp [ht]
  -- Part A: Minor-arc part on [l, u]
  have hminor_part :
      (∫ t in l..u, (dyadicMajArcs Y)ᶜ.indicator (fun t => ‖dyadicS1 Y t - dyadicM1 Y Q0 t‖ ^ 2) t) ≤
        20 * (Y : ℝ) / (g : ℝ) ^ 28 := by
    have hW : MeasurableSet (dyadicMajArcs Y)ᶜ := (measurableSet_dyadicMajArcs Y).compl
    have hiS : IntervalIntegrable
        ((dyadicMajArcs Y)ᶜ.indicator (fun t => ‖dyadicS1 Y t‖ ^ 2)) volume 0 1 := by
      have hi := ((continuous_dyadicS1 Y).norm.pow 2).intervalIntegrable (μ := volume) 0 1
      exact ⟨hi.1.indicator hW, hi.2.indicator hW⟩
    have hiM : IntervalIntegrable
        ((dyadicMajArcs Y)ᶜ.indicator (fun t => ‖dyadicM1 Y Q0 t‖ ^ 2)) volume 0 1 := by
      have hi := ((continuous_dyadicM1 Y Q0).norm.pow 2).intervalIntegrable (μ := volume) 0 1
      exact ⟨hi.1.indicator hW, hi.2.indicator hW⟩
    have hiD : IntervalIntegrable
        ((dyadicMajArcs Y)ᶜ.indicator (fun t => ‖dyadicS1 Y t - dyadicM1 Y Q0 t‖ ^ 2)) volume l u := by
      have hi := hcontDiff.intervalIntegrable (μ := volume) l u
      exact ⟨hi.1.indicator hW, hi.2.indicator hW⟩
    have hiS_lu := hiS.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; left; exact ⟨hl0, by linarith⟩)
      (by rw [Set.mem_uIcc]; left; exact ⟨by linarith, hu1⟩))
    have hiM_lu := hiM.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; left; exact ⟨hl0, by linarith⟩)
      (by rw [Set.mem_uIcc]; left; exact ⟨by linarith, hu1⟩))
    have htri_int :
        (∫ t in l..u, (dyadicMajArcs Y)ᶜ.indicator (fun t => ‖dyadicS1 Y t - dyadicM1 Y Q0 t‖ ^ 2) t) ≤
        2 * (∫ t in l..u, (dyadicMajArcs Y)ᶜ.indicator (fun t => ‖dyadicS1 Y t‖ ^ 2) t) +
        2 * (∫ t in l..u, (dyadicMajArcs Y)ᶜ.indicator (fun t => ‖dyadicM1 Y Q0 t‖ ^ 2) t) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hiS_lu.const_mul 2) (hiM_lu.const_mul 2)]
      apply intervalIntegral.integral_mono_on hlu hiD ((hiS_lu.const_mul 2).add (hiM_lu.const_mul 2))
      intro t _
      by_cases ht : t ∈ (dyadicMajArcs Y)ᶜ
      · simp only [Set.indicator_of_mem ht]
        have h1 := norm_sub_le (dyadicS1 Y t) (dyadicM1 Y Q0 t)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have h3 := sq_nonneg (‖dyadicS1 Y t‖ - ‖dyadicM1 Y Q0 t‖)
        linarith only [h2, h3]
      · simp [ht]
    have hS1_cell : (∫ t in l..u, (dyadicMajArcs Y)ᶜ.indicator (fun t => ‖dyadicS1 Y t‖ ^ 2) t) ≤
        6 * (Y : ℝ) / (g : ℝ) ^ 30 := by
      have hsub := subcell_integral_le_two_cells hroot_pos hMN hr
        (f := (dyadicMajArcs Y)ᶜ.indicator (fun t => ‖dyadicS1 Y t‖ ^ 2))
        (fun t => by by_cases ht : t ∈ (dyadicMajArcs Y)ᶜ <;> simp [ht])
        hiS hminorS1
      change (∫ t in l..u, (dyadicMajArcs Y)ᶜ.indicator (fun t => ‖dyadicS1 Y t‖ ^ 2) t) ≤
        2 * (3 * (Y : ℝ) / (g : ℝ) ^ 30) at hsub
      exact hsub.trans_eq (by ring)
    have hM1_cell : (∫ t in l..u, (dyadicMajArcs Y)ᶜ.indicator (fun t => ‖dyadicM1 Y Q0 t‖ ^ 2) t) ≤
        16 * (Q0 : ℝ) ^ 2 * (Y : ℝ) / (Q1 : ℝ) + 8 * (Q0 : ℝ) ^ 6 := by
      have hmono := intervalIntegral.integral_mono_interval hl0 hlu hu1
        (Filter.Eventually.of_forall (fun t => by by_cases ht : t ∈ (dyadicMajArcs Y)ᶜ <;> simp [ht]))
        hiM
      exact hmono.trans (minor_dyadicM1_energy Y Q0 Q1 (by omega) hQ0_pos hQ0_le_Q1 h2Q1_le_D)
    have hS1_g28 : 6 * (Y : ℝ) / (g : ℝ) ^ 30 ≤ 6 * (Y : ℝ) / (g : ℝ) ^ 28 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hg1 (by omega))
    have hM1_t1 : 16 * (Q0 : ℝ) ^ 2 * (Y : ℝ) / (Q1 : ℝ) ≤ (Y : ℝ) / (g : ℝ) ^ 28 := by
      have hQ0_eq : (Q0 : ℝ) ^ 2 = (g : ℝ) ^ 56 := by dsimp [Q0]; push_cast; rw [← pow_mul]
      have hQ1_eq : (Q1 : ℝ) = (g : ℝ) ^ 180 := by rw [hQ1_def]; push_cast; rfl
      rw [hQ0_eq, hQ1_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow : (16 : ℝ) * (g : ℝ) ^ 84 ≤ (g : ℝ) ^ 180 := by
        have h16 : (16 : ℝ) ≤ (g : ℝ) ^ 2 := by
          have h4 : (4 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg4
          have hs := sq_nonneg ((g : ℝ) - 4)
          linarith only [h4, hs]
        calc (16 : ℝ) * (g : ℝ) ^ 84
            ≤ (g : ℝ) ^ 2 * (g : ℝ) ^ 84 := mul_le_mul_of_nonneg_right h16 (by positivity)
          _ = (g : ℝ) ^ 86 := by rw [← pow_add]
          _ ≤ (g : ℝ) ^ 180 := pow_le_pow_right₀ hg1 (by omega)
      calc 16 * (g : ℝ) ^ 56 * (Y : ℝ) * (g : ℝ) ^ 28
          = (16 * ((g : ℝ) ^ 56 * (g : ℝ) ^ 28)) * (Y : ℝ) := by ring
        _ = (16 * (g : ℝ) ^ 84) * (Y : ℝ) := by rw [← pow_add]
        _ ≤ (g : ℝ) ^ 180 * (Y : ℝ) := mul_le_mul_of_nonneg_right hpow hYp.le
        _ = (Y : ℝ) * (g : ℝ) ^ 180 := by ring
    have hM1_t2 : 8 * (Q0 : ℝ) ^ 6 ≤ (Y : ℝ) / (g : ℝ) ^ 28 := by
      rw [le_div_iff₀ (by positivity)]
      have hQ06 : (Q0 : ℝ) ^ 6 = (g : ℝ) ^ 168 := by dsimp [Q0]; push_cast; rw [← pow_mul]
      rw [hQ06]
      calc 8 * (g : ℝ) ^ 168 * (g : ℝ) ^ 28
          = 8 * ((g : ℝ) ^ 168 * (g : ℝ) ^ 28) := by ring
        _ = 8 * (g : ℝ) ^ 196 := by rw [← pow_add]
        _ ≤ 16 * (g : ℝ) ^ 700 := by
            have h1 := pow_le_pow_right₀ hg1 (show 196 ≤ 700 by omega)
            linarith [pow_nonneg hgp.le 196]
        _ ≤ (Y : ℝ) := hYpow
    have hsum_comb : 2 * (6 * (Y : ℝ) / (g : ℝ) ^ 28) +
        2 * ((Y : ℝ) / (g : ℝ) ^ 28 + (Y : ℝ) / (g : ℝ) ^ 28) ≤ 20 * (Y : ℝ) / (g : ℝ) ^ 28 := by
      have heq : 2 * (6 * (Y : ℝ) / (g : ℝ) ^ 28) +
          2 * ((Y : ℝ) / (g : ℝ) ^ 28 + (Y : ℝ) / (g : ℝ) ^ 28) = 16 * (Y : ℝ) / (g : ℝ) ^ 28 := by ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith only [htri_int, hS1_cell, hS1_g28, hM1_cell, hM1_t1, hM1_t2, hsum_comb]
  -- Part B: Major-arc part on [l, u]
  have hmajor_part :
      (∫ t in l..u, (dyadicMajArcs Y).indicator (fun t => ‖dyadicS1 Y t - dyadicM1 Y Q0 t‖ ^ 2) t) ≤
        30 * (Y : ℝ) / (g : ℝ) ^ 28 := by
    by_cases hne : ∃ t0 ∈ Set.Icc l u, t0 ∈ dyadicMajArcs Y
    · obtain ⟨t0, ht0_lu, ht0_arc⟩ := hne
      obtain ⟨q0, a0, hq0, hq0_Q1, ha0, hc0, hw0⟩ := ht0_arc
      obtain ⟨p0, hp0, hp0_q, hp0_dist, _⟩ :=
        ThinKernel.normalized_center hq0 hq0_Q1 ha0 hc0 t0 (Y - 1) (Y - 1)
      have hp0_dist_le : ThinKernel.dist t0 p0 ≤ (Q1 : ℝ) / ((Y - 1 : ℕ) : ℝ) := by
        apply hp0_dist.trans (hw0.trans _)
        apply div_le_div_of_nonneg_left hQ1p.le hDp
        exact le_mul_of_one_le_left hDp.le (by exact_mod_cast hq0)
      -- Every t ∈ [l, u] ∩ dyadicMajArcs Y has the SAME center p0, and |t - t0| ≤ 2 * Q1 / (Y - 1)
      have hpoint_info : ∀ t ∈ Set.Icc l u, t ∈ dyadicMajArcs Y →
          |t - t0| ≤ 2 * (Q1 : ℝ) / ((Y - 1 : ℕ) : ℝ) ∧
          ‖dyadicS1 Y t - ThinKernel.modelTerm (Y - 1) (Y - 1) t p0‖ ≤ (Y : ℝ) / (g : ℝ) ^ 220 ∧
          ThinKernel.dist t p0 ≤ 1 / (2 * (Q1 : ℝ) ^ 2) := by
        intro t ht_lu ht_arc
        obtain ⟨q, a, hq, hq_Q1, ha, hc, hw⟩ := ht_arc
        obtain ⟨p, hp, hp_q, hp_dist, hp_model⟩ :=
          ThinKernel.normalized_center hq hq_Q1 ha hc t (Y - 1) (Y - 1)
        have hp_dist_le : ThinKernel.dist t p ≤ (Q1 : ℝ) / ((Y - 1 : ℕ) : ℝ) := by
          apply hp_dist.trans (hw.trans _)
          apply div_le_div_of_nonneg_left hQ1p.le hDp
          exact le_mul_of_one_le_left hDp.le (by exact_mod_cast hq)
        have hdiff_lu : |t - t0| ≤ 1 / (N : ℝ) := by
          rw [abs_le]
          have h1 : u - l = 1 / (N : ℝ) := by dsimp [l, u]; ring
          constructor <;> linarith [ht_lu.1, ht_lu.2, ht0_lu.1, ht0_lu.2]
        have hdist_cross : ThinKernel.dist t0 p ≤ 1 / (N : ℝ) + (Q1 : ℝ) / ((Y - 1 : ℕ) : ℝ) := by
          unfold ThinKernel.dist
          have hadd : t0 - ThinKernel.center p = (t0 - t) + (t - ThinKernel.center p) := by ring
          rw [hadd]
          have htri := integerDistance_triangle (t0 - t) (t - ThinKernel.center p)
          have h1 : OAI.Problem337.RealPhase.integerDistance (t0 - t) ≤ |t - t0| := by
            rw [abs_sub_comm]; exact integerDistance_le_abs (t0 - t)
          change OAI.Problem337.RealPhase.integerDistance (t - ThinKernel.center p) ≤
            (Q1 : ℝ) / ((Y - 1 : ℕ) : ℝ) at hp_dist_le
          linarith only [htri, h1, hdiff_lu, hp_dist_le]
        have hp_eq : p = p0 := by
          by_contra hne_p
          have hsep := ThinKernel.separation_sum hp0 hp hne_p t0
          have h1N : 1 / (N : ℝ) < 1 / (2 * (Q1 : ℝ) ^ 2) := by
            apply one_div_lt_one_div_of_lt (by positivity)
            exact_mod_cast hQ1N
          have h2Q : 2 * ((Q1 : ℝ) / ((Y - 1 : ℕ) : ℝ)) < 1 / (2 * (Q1 : ℝ) ^ 2) := by
            rw [← mul_div_assoc, div_lt_div_iff₀ hDp (by positivity)]
            have h4 : 2 * (Q1 : ℝ) * (2 * (Q1 : ℝ) ^ 2) = 4 * (Q1 : ℝ) ^ 3 := by ring
            linarith only [h4Q1_cube, h4]
          have hhalf : 1 / (2 * (Q1 : ℝ) ^ 2) + 1 / (2 * (Q1 : ℝ) ^ 2) = 1 / (Q1 : ℝ) ^ 2 := by ring
          linarith only [hsep, hdist_cross, hp0_dist_le, h1N, h2Q, hhalf]
        subst hp_eq
        have htt0_small : |t - t0| ≤ 2 * (Q1 : ℝ) / ((Y - 1 : ℕ) : ℝ) := by
          have hN_ge_3 : (1 / (N : ℝ)) < 1 / 2 := by
            apply one_div_lt_one_div_of_lt (by norm_num)
            have h1 : 2 < N := by
              have : 2 * 1 ^ 2 ≤ 2 * Q1 ^ 2 := by gcongr
              omega
            exact_mod_cast h1
          have hlt_half : |t - t0| < 1 / 2 := hdiff_lu.trans_lt hN_ge_3
          have hr0 : round (t - t0) = 0 := by
            rw [round_eq_zero_iff]
            exact ⟨by linarith [(abs_lt.mp hlt_half).1], (abs_lt.mp hlt_half).2⟩
          have hid_eq : |t - t0| = OAI.Problem337.RealPhase.integerDistance (t - t0) := by
            unfold OAI.Problem337.RealPhase.integerDistance
            rw [hr0, Int.cast_zero, sub_zero]
          have hadd : t - t0 = (t - ThinKernel.center p) + (-(t0 - ThinKernel.center p)) := by ring
          have hneg : OAI.Problem337.RealPhase.integerDistance (-(t0 - ThinKernel.center p)) =
              ThinKernel.dist t0 p := by
            unfold ThinKernel.dist OAI.Problem337.RealPhase.integerDistance
            have h1 : |-(t0 - ThinKernel.center p) - (round (-(t0 - ThinKernel.center p)) : ℝ)| ≤
                |t0 - ThinKernel.center p - (round (t0 - ThinKernel.center p) : ℝ)| := by
              have hle := round_le (-(t0 - ThinKernel.center p)) (-round (t0 - ThinKernel.center p))
              push_cast at hle
              have heq : -(t0 - ThinKernel.center p) - -(round (t0 - ThinKernel.center p) : ℝ) =
                  -(t0 - ThinKernel.center p - (round (t0 - ThinKernel.center p) : ℝ)) := by ring
              rw [heq, abs_neg] at hle
              exact hle
            have h2 : |t0 - ThinKernel.center p - (round (t0 - ThinKernel.center p) : ℝ)| ≤
                |-(t0 - ThinKernel.center p) - (round (-(t0 - ThinKernel.center p)) : ℝ)| := by
              have hle := round_le (t0 - ThinKernel.center p) (-round (-(t0 - ThinKernel.center p)))
              push_cast at hle
              have heq : t0 - ThinKernel.center p - -(round (-(t0 - ThinKernel.center p)) : ℝ) =
                  -(-(t0 - ThinKernel.center p) - (round (-(t0 - ThinKernel.center p)) : ℝ)) := by ring
              rw [heq, abs_neg] at hle
              exact hle
            linarith
          have htri := integerDistance_triangle (t - ThinKernel.center p) (-(t0 - ThinKernel.center p))
          rw [← hadd, ← hid_eq, hneg] at htri
          change |t - t0| ≤ ThinKernel.dist t p + ThinKernel.dist t0 p at htri
          have h2eq : (Q1 : ℝ) / ((Y - 1 : ℕ) : ℝ) + (Q1 : ℝ) / ((Y - 1 : ℕ) : ℝ) =
              2 * (Q1 : ℝ) / ((Y - 1 : ℕ) : ℝ) := by ring
          linarith only [htri, hp_dist_le, hp0_dist_le, h2eq]
        have hnear_app : ‖dyadicS1 Y t - ThinKernel.modelTerm (Y - 1) (Y - 1) t p‖ ≤
            (Y : ℝ) / (g : ℝ) ^ 220 := by
          have hmaj := hmajApp q a (t - (a : ℝ) / q) hq hq_Q1 hw
          rw [add_sub_cancel, hp_model] at hmaj
          exact hmaj
        have hdist_Q1 : ThinKernel.dist t p ≤ 1 / (2 * (Q1 : ℝ) ^ 2) := by
          apply hp_dist_le.trans
          rw [div_le_div_iff₀ hDp (by positivity)]
          linarith [h4Q1_cube]
        exact ⟨htt0_small, hnear_app, hdist_Q1⟩
      -- Helper bound: tail ≤ Y / g^220
      have htail_small : (Q0 : ℝ) * (2 * (Q1 : ℝ) ^ 2) ≤ (Y : ℝ) / (g : ℝ) ^ 220 := by
        rw [le_div_iff₀ (by positivity)]
        have hQ0_eq : (Q0 : ℝ) = (g : ℝ) ^ 28 := by dsimp [Q0]; push_cast; rfl
        have hQ12_eq : (Q1 : ℝ) ^ 2 = (g : ℝ) ^ 360 := by rw [hQ1_def]; push_cast; rw [← pow_mul]
        have h1 : (Q0 : ℝ) * (2 * (Q1 : ℝ) ^ 2) * (g : ℝ) ^ 220 = 2 * (g : ℝ) ^ 608 := by
          rw [hQ0_eq, hQ12_eq]
          calc (g : ℝ) ^ 28 * (2 * (g : ℝ) ^ 360) * (g : ℝ) ^ 220
              = 2 * ((g : ℝ) ^ 28 * (g : ℝ) ^ 360 * (g : ℝ) ^ 220) := by ring
            _ = 2 * (g : ℝ) ^ 608 := by rw [← pow_add, ← pow_add]
        rw [h1]
        have h2 : (g : ℝ) ^ 608 ≤ (g : ℝ) ^ 700 := pow_le_pow_right₀ hg1 (by omega)
        linarith [pow_nonneg hgp.le 608]
      -- Helper bound: integral of constant M over [l, u] ∩ majArcs Y ≤ (4 * Q1 / (Y - 1)) * M
      have hsmall_box_int : ∀ M : ℝ, 0 ≤ M →
          (∫ t in l..u, (dyadicMajArcs Y).indicator (fun _ => M) t) ≤
            (4 * (Q1 : ℝ) / ((Y - 1 : ℕ) : ℝ)) * M := by
        intro M hM
        let J : Set ℝ := Set.Icc (t0 - 2 * (Q1 : ℝ) / ((Y - 1 : ℕ) : ℝ))
          (t0 + 2 * (Q1 : ℝ) / ((Y - 1 : ℕ) : ℝ))
        have hJ_meas : MeasurableSet J := measurableSet_Icc
        have hInt1 : IntervalIntegrable ((dyadicMajArcs Y).indicator (fun _ => M)) volume l u := by
          have hi := (intervalIntegrable_const (c := M) (μ := volume) (a := l) (b := u))
          exact ⟨hi.1.indicator (measurableSet_dyadicMajArcs Y),
                 hi.2.indicator (measurableSet_dyadicMajArcs Y)⟩
        have hInt2 : IntervalIntegrable (J.indicator (fun _ => M)) volume l u := by
          have hi := (intervalIntegrable_const (c := M) (μ := volume) (a := l) (b := u))
          exact ⟨hi.1.indicator hJ_meas, hi.2.indicator hJ_meas⟩
        have hle_J : (∫ t in l..u, (dyadicMajArcs Y).indicator (fun _ => M) t) ≤
            ∫ t in l..u, J.indicator (fun _ => M) t := by
          apply intervalIntegral.integral_mono_on hlu hInt1 hInt2
          intro t ht
          by_cases hta : t ∈ dyadicMajArcs Y
          · have htJ : t ∈ J := by
              have habs := (hpoint_info t ht hta).1
              have hpair := abs_le.mp habs
              exact ⟨by linarith, by linarith⟩
            simp [Set.indicator_of_mem hta, Set.indicator_of_mem htJ]
          · simp only [Set.indicator_of_notMem hta]
            by_cases htJ : t ∈ J <;> simp [htJ, hM]
        have hJ_val : (∫ t in l..u, J.indicator (fun _ => M) t) ≤
            (4 * (Q1 : ℝ) / ((Y - 1 : ℕ) : ℝ)) * M := by
          rw [intervalIntegral.integral_of_le hlu]
          have hsub : (∫ t in Set.Ioc l u, J.indicator (fun _ => M) t) ≤
              ∫ t in J, M := by
            rw [← integral_indicator hJ_meas]
            have h1 : (∫ t in Set.Ioc l u, J.indicator (fun _ => M) t) =
                ∫ t, (Set.Ioc l u).indicator (J.indicator (fun _ => M)) t :=
              (integral_indicator measurableSet_Ioc).symm
            rw [h1]
            apply integral_mono
            · exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator hJ_meas
                |>.indicator measurableSet_Ioc
            · exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator hJ_meas
            · intro t
              by_cases ht1 : t ∈ Set.Ioc l u
              · simp [Set.indicator_of_mem ht1]
              · simp only [Set.indicator_of_notMem ht1]
                by_cases ht2 : t ∈ J <;> simp [ht2, hM]
          apply hsub.trans
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]
          have hlen : (t0 + 2 * (Q1 : ℝ) / ((Y - 1 : ℕ) : ℝ)) -
              (t0 - 2 * (Q1 : ℝ) / ((Y - 1 : ℕ) : ℝ)) = 4 * (Q1 : ℝ) / ((Y - 1 : ℕ) : ℝ) := by ring
          rw [hlen, ENNReal.toReal_ofReal (by positivity)]
        exact hle_J.trans hJ_val
      have herr_box : (4 * (Q1 : ℝ) / ((Y - 1 : ℕ) : ℝ)) * (8 * ((Y : ℝ) / (g : ℝ) ^ 220) ^ 2) ≤
          (Y : ℝ) / (g : ℝ) ^ 28 := by
        have hQ1_eq : (Q1 : ℝ) = (g : ℝ) ^ 180 := by rw [hQ1_def]; push_cast; rfl
        have h1 : 4 * (Q1 : ℝ) / ((Y - 1 : ℕ) : ℝ) ≤ 8 * (g : ℝ) ^ 180 / (Y : ℝ) := by
          rw [hQ1_eq, div_le_div_iff₀ hDp hYp]
          have hm := mul_le_mul_of_nonneg_left hD_ge_half (show 0 ≤ 8 * (g : ℝ) ^ 180 by positivity)
          linarith only [hm]
        calc (4 * (Q1 : ℝ) / ((Y - 1 : ℕ) : ℝ)) * (8 * ((Y : ℝ) / (g : ℝ) ^ 220) ^ 2)
            ≤ (8 * (g : ℝ) ^ 180 / (Y : ℝ)) * (8 * ((Y : ℝ) / (g : ℝ) ^ 220) ^ 2) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 64 * (g : ℝ) ^ 180 * (Y : ℝ) / (g : ℝ) ^ 440 := by
              rw [div_pow, ← pow_mul]
              field_simp
              ring
          _ ≤ (Y : ℝ) / (g : ℝ) ^ 28 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have h64 : (64 : ℝ) ≤ (g : ℝ) ^ 3 := by
                have h4 : (4 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg4
                have h43 : (4 : ℝ) ^ 3 ≤ (g : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) h4 3
                linarith only [h43]
              have hpow : 64 * (g : ℝ) ^ 208 ≤ (g : ℝ) ^ 440 := by
                calc 64 * (g : ℝ) ^ 208
                    ≤ (g : ℝ) ^ 3 * (g : ℝ) ^ 208 := mul_le_mul_of_nonneg_right h64 (by positivity)
                  _ = (g : ℝ) ^ 211 := by rw [← pow_add]
                  _ ≤ (g : ℝ) ^ 440 := pow_le_pow_right₀ hg1 (by omega)
              calc 64 * (g : ℝ) ^ 180 * (Y : ℝ) * (g : ℝ) ^ 28
                  = (64 * ((g : ℝ) ^ 180 * (g : ℝ) ^ 28)) * (Y : ℝ) := by ring
                _ = (64 * (g : ℝ) ^ 208) * (Y : ℝ) := by rw [← pow_add]
                _ ≤ (g : ℝ) ^ 440 * (Y : ℝ) := mul_le_mul_of_nonneg_right hpow hYp.le
                _ = (Y : ℝ) * (g : ℝ) ^ 440 := by ring
      have hInt_maj : IntervalIntegrable
          ((dyadicMajArcs Y).indicator (fun t => ‖dyadicS1 Y t - dyadicM1 Y Q0 t‖ ^ 2)) volume l u := by
        have hi := hcontDiff.intervalIntegrable (μ := volume) l u
        exact ⟨hi.1.indicator (measurableSet_dyadicMajArcs Y),
               hi.2.indicator (measurableSet_dyadicMajArcs Y)⟩
      by_cases hp0_in : p0 ∈ ThinKernel.centers Q0
      · -- Case 1: p0 ∈ centers Q0
        have hpt : ∀ t ∈ Set.Icc l u,
            (dyadicMajArcs Y).indicator (fun t => ‖dyadicS1 Y t - dyadicM1 Y Q0 t‖ ^ 2) t ≤
            (dyadicMajArcs Y).indicator (fun _ => 8 * ((Y : ℝ) / (g : ℝ) ^ 220) ^ 2) t := by
          intro t ht
          by_cases hta : t ∈ dyadicMajArcs Y
          · simp only [Set.indicator_of_mem hta]
            obtain ⟨_, hnear, hdist⟩ := hpoint_info t ht hta
            have hrest := ThinKernel.tail_near_large_center (L := Y - 1) (D := Y - 1)
              hQ0_le_Q1 hp0 hdist
            have hM1_eq : dyadicM1 Y Q0 t = ThinKernel.modelTerm (Y - 1) (Y - 1) t p0 +
                ∑ s ∈ (ThinKernel.centers Q0).erase p0, ThinKernel.modelTerm (Y - 1) (Y - 1) t s := by
              rw [dyadicM1_eq_sum_centers Y Q0 (by omega) t, Finset.add_sum_erase _ _ hp0_in]
            have hdiff : dyadicS1 Y t - dyadicM1 Y Q0 t =
                (dyadicS1 Y t - ThinKernel.modelTerm (Y - 1) (Y - 1) t p0) -
                ∑ s ∈ (ThinKernel.centers Q0).erase p0, ThinKernel.modelTerm (Y - 1) (Y - 1) t s := by
              rw [hM1_eq]; ring
            have hnorm : ‖dyadicS1 Y t - dyadicM1 Y Q0 t‖ ≤ 2 * ((Y : ℝ) / (g : ℝ) ^ 220) := by
              rw [hdiff]
              calc ‖(dyadicS1 Y t - ThinKernel.modelTerm (Y - 1) (Y - 1) t p0) -
                    ∑ s ∈ (ThinKernel.centers Q0).erase p0, ThinKernel.modelTerm (Y - 1) (Y - 1) t s‖
                  ≤ ‖dyadicS1 Y t - ThinKernel.modelTerm (Y - 1) (Y - 1) t p0‖ +
                    ‖∑ s ∈ (ThinKernel.centers Q0).erase p0, ThinKernel.modelTerm (Y - 1) (Y - 1) t s‖ :=
                    norm_sub_le _ _
                _ ≤ (Y : ℝ) / (g : ℝ) ^ 220 +
                    ∑ s ∈ (ThinKernel.centers Q0).erase p0, ‖ThinKernel.modelTerm (Y - 1) (Y - 1) t s‖ := by
                    exact add_le_add hnear (norm_sum_le _ _)
                _ ≤ (Y : ℝ) / (g : ℝ) ^ 220 + (Q0 : ℝ) * (2 * (Q1 : ℝ) ^ 2) := by
                    exact add_le_add le_rfl hrest
                _ ≤ 2 * ((Y : ℝ) / (g : ℝ) ^ 220) := by linarith
            have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
            nlinarith [sq_nonneg ((Y : ℝ) / (g : ℝ) ^ 220)]
          · simp [hta]
        have hIntC : IntervalIntegrable
            ((dyadicMajArcs Y).indicator (fun _ => 8 * ((Y : ℝ) / (g : ℝ) ^ 220) ^ 2)) volume l u := by
          have hi := intervalIntegrable_const (c := 8 * ((Y : ℝ) / (g : ℝ) ^ 220) ^ 2) (μ := volume) (a := l) (b := u)
          exact ⟨hi.1.indicator (measurableSet_dyadicMajArcs Y),
                 hi.2.indicator (measurableSet_dyadicMajArcs Y)⟩
        have h1 := intervalIntegral.integral_mono_on hlu hInt_maj hIntC hpt
        have h2 := hsmall_box_int (8 * ((Y : ℝ) / (g : ℝ) ^ 220) ^ 2) (by positivity)
        have h3 : (Y : ℝ) / (g : ℝ) ^ 28 ≤ 30 * (Y : ℝ) / (g : ℝ) ^ 28 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        exact (h1.trans (h2.trans herr_box)).trans h3
      · -- Case 2: p0 ∉ centers Q0, so Q0 < p0.1
        obtain ⟨hp0_1, hp0_Q1, hp0_a, hp0_cop⟩ := ThinKernel.mem_centers.mp hp0
        have hp0_gt : Q0 < p0.1 := by
          by_contra hle
          push Not at hle
          exact hp0_in (ThinKernel.mem_centers.mpr ⟨hp0_1, hle, hp0_a, hp0_cop⟩)
        have hcontP : Continuous (fun t => ‖ThinKernel.modelTerm (Y - 1) (Y - 1) t p0‖ ^ 2) := by
          unfold ThinKernel.modelTerm BulkCircle.U kernel phase
          fun_prop
        have hIntP : IntervalIntegrable (fun t => 2 * ‖ThinKernel.modelTerm (Y - 1) (Y - 1) t p0‖ ^ 2) volume l u :=
          (hcontP.const_mul 2).intervalIntegrable l u
        have hIntC : IntervalIntegrable
            ((dyadicMajArcs Y).indicator (fun _ => 8 * ((Y : ℝ) / (g : ℝ) ^ 220) ^ 2)) volume l u := by
          have hi := intervalIntegrable_const (c := 8 * ((Y : ℝ) / (g : ℝ) ^ 220) ^ 2) (μ := volume) (a := l) (b := u)
          exact ⟨hi.1.indicator (measurableSet_dyadicMajArcs Y),
                 hi.2.indicator (measurableSet_dyadicMajArcs Y)⟩
        have hpt : ∀ t ∈ Set.Icc l u,
            (dyadicMajArcs Y).indicator (fun t => ‖dyadicS1 Y t - dyadicM1 Y Q0 t‖ ^ 2) t ≤
            2 * ‖ThinKernel.modelTerm (Y - 1) (Y - 1) t p0‖ ^ 2 +
              (dyadicMajArcs Y).indicator (fun _ => 8 * ((Y : ℝ) / (g : ℝ) ^ 220) ^ 2) t := by
          intro t ht
          by_cases hta : t ∈ dyadicMajArcs Y
          · simp only [Set.indicator_of_mem hta]
            obtain ⟨_, hnear, hdist⟩ := hpoint_info t ht hta
            have hrest := ThinKernel.tail_near_large_center (L := Y - 1) (D := Y - 1)
              hQ0_le_Q1 hp0 hdist
            rw [Finset.erase_eq_of_notMem hp0_in] at hrest
            have hM1_norm : ‖dyadicM1 Y Q0 t‖ ≤ (Y : ℝ) / (g : ℝ) ^ 220 := by
              rw [dyadicM1_eq_sum_centers Y Q0 (by omega) t]
              exact ((norm_sum_le _ _).trans hrest).trans htail_small
            have hdiff : dyadicS1 Y t - dyadicM1 Y Q0 t =
                ThinKernel.modelTerm (Y - 1) (Y - 1) t p0 +
                ((dyadicS1 Y t - ThinKernel.modelTerm (Y - 1) (Y - 1) t p0) - dyadicM1 Y Q0 t) := by ring
            have hnorm : ‖dyadicS1 Y t - dyadicM1 Y Q0 t‖ ≤
                ‖ThinKernel.modelTerm (Y - 1) (Y - 1) t p0‖ + 2 * ((Y : ℝ) / (g : ℝ) ^ 220) := by
              rw [hdiff]
              have h1 := norm_add_le (ThinKernel.modelTerm (Y - 1) (Y - 1) t p0)
                ((dyadicS1 Y t - ThinKernel.modelTerm (Y - 1) (Y - 1) t p0) - dyadicM1 Y Q0 t)
              have h2 := norm_sub_le (dyadicS1 Y t - ThinKernel.modelTerm (Y - 1) (Y - 1) t p0)
                (dyadicM1 Y Q0 t)
              linarith
            set x := ‖dyadicS1 Y t - dyadicM1 Y Q0 t‖
            set a := ‖ThinKernel.modelTerm (Y - 1) (Y - 1) t p0‖
            set b := 2 * ((Y : ℝ) / (g : ℝ) ^ 220)
            have h1 : x ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
            have h2 : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
            have h3 : 2 * b ^ 2 = 8 * ((Y : ℝ) / (g : ℝ) ^ 220) ^ 2 := by dsimp [b]; ring
            linarith
          · simp only [Set.indicator_of_notMem hta, add_zero]
            positivity
        have h1 := intervalIntegral.integral_mono_on hlu hInt_maj (hIntP.add hIntC) hpt
        rw [intervalIntegral.integral_add hIntP hIntC, intervalIntegral.integral_const_mul] at h1
        have hP_full : (∫ t in l..u, ‖ThinKernel.modelTerm (Y - 1) (Y - 1) t p0‖ ^ 2) ≤
            4 * (Y : ℝ) / (g : ℝ) ^ 28 := by
          have hmono := intervalIntegral.integral_mono_interval hl0 hlu hu1
            (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (hcontP.intervalIntegrable (μ := volume) 0 1)
          have heq : (∫ t in (0 : ℝ)..1, ‖ThinKernel.modelTerm (Y - 1) (Y - 1) t p0‖ ^ 2) =
              ‖unitMean p0.1 p0.2‖ ^ 2 * (Y : ℝ) := by
            have hterm : ∀ t : ℝ, ‖ThinKernel.modelTerm (Y - 1) (Y - 1) t p0‖ ^ 2 =
                ‖unitMean p0.1 p0.2‖ ^ 2 *
                  ‖BulkCircle.U (Y - 1) (Y - 1) (t - ThinKernel.center p0)‖ ^ 2 := by
              intro t; unfold ThinKernel.modelTerm; rw [norm_mul, mul_pow]
            simp_rw [hterm]
            rw [intervalIntegral.integral_const_mul, kernel_shift_full_integral]
            have hYeq : ((Y - 1 : ℕ) : ℝ) + 1 = (Y : ℝ) := by exact_mod_cast (by omega : Y - 1 + 1 = Y)
            rw [hYeq]
          rw [heq] at hmono
          have hmean := BeaumontLowModel.mean_sq_le p0.1 p0.2 hp0_1 hp0_cop
          have hQ0_le_p0 : ((g : ℝ) ^ 28) ≤ (p0.1 : ℝ) := by
            have : Q0 ≤ p0.1 := hp0_gt.le
            have hR : (Q0 : ℝ) ≤ (p0.1 : ℝ) := by exact_mod_cast this
            simpa [Q0] using hR
          calc (∫ t in l..u, ‖ThinKernel.modelTerm (Y - 1) (Y - 1) t p0‖ ^ 2)
              ≤ (4 / (p0.1 : ℝ)) * (Y : ℝ) := hmono.trans (mul_le_mul_of_nonneg_right hmean hYp.le)
            _ ≤ (4 / (g : ℝ) ^ 28) * (Y : ℝ) := by
                apply mul_le_mul_of_nonneg_right _ hYp.le
                exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hQ0_le_p0
            _ = 4 * (Y : ℝ) / (g : ℝ) ^ 28 := by ring
        have h2 := hsmall_box_int (8 * ((Y : ℝ) / (g : ℝ) ^ 220) ^ 2) (by positivity)
        have hcomb : 2 * (4 * (Y : ℝ) / (g : ℝ) ^ 28) + (Y : ℝ) / (g : ℝ) ^ 28 ≤
            30 * (Y : ℝ) / (g : ℝ) ^ 28 := by
          have heq : 2 * (4 * (Y : ℝ) / (g : ℝ) ^ 28) + (Y : ℝ) / (g : ℝ) ^ 28 =
              9 * (Y : ℝ) / (g : ℝ) ^ 28 := by ring
          rw [heq]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        exact h1.trans ((add_le_add (mul_le_mul_of_nonneg_left hP_full (by norm_num))
          (h2.trans herr_box)).trans hcomb)
    · -- Empty intersection: integral is 0
      push Not at hne
      have hzero : (∫ t in l..u, (dyadicMajArcs Y).indicator (fun t => ‖dyadicS1 Y t - dyadicM1 Y Q0 t‖ ^ 2) t) = 0 := by
        have hcongr : (∫ t in l..u, (dyadicMajArcs Y).indicator (fun t => ‖dyadicS1 Y t - dyadicM1 Y Q0 t‖ ^ 2) t) =
            ∫ t in l..u, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le hlu] at ht
          simp [Set.indicator_of_notMem (hne t ht)]
        rw [hcongr]
        simp
      rw [hzero]
      positivity
  change (∫ t in l..u, ‖dyadicS1 Y t - dyadicM1 Y Q0 t‖ ^ 2) ≤ 50 * (Y : ℝ) / (g : ℝ) ^ 28
  have h50 : 30 * (Y : ℝ) / (g : ℝ) ^ 28 + 20 * (Y : ℝ) / (g : ℝ) ^ 28 = 50 * (Y : ℝ) / (g : ℝ) ^ 28 := by ring
  linarith only [hsplit_real, hminor_part, hmajor_part, h50]

end
end

/-! ### Section 4: Local Bessel Variance Bound per Dyadic Scale -/

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 2000000 in
section

open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc GoldbachBeaumontParameters
open Conjectures.Cuts.Task474580c269b155c270797611_aux

private noncomputable def dyadicTrueMass (Y n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ico Y (2 * Y)).filter (fun p => p ≤ n),
    primeWeight p * primeWeight (n - p)

private noncomputable def dyadicS2 (k Y : ℕ) (t : ℝ) : ℂ :=
  BulkCircle.S (k ^ 2 - 2 * Y) (Y + 2 * k + 1) t

private lemma continuous_dyadicS2 (k Y : ℕ) : Continuous (dyadicS2 k Y) := by
  unfold dyadicS2 BulkCircle.S primeSum phase
  fun_prop

private lemma dyadicS1_eq_poly (Y : ℕ) (hY : 1 ≤ Y) (t : ℝ) :
    dyadicS1 Y t = ThinWindowMinor.poly (Finset.Ico Y (2 * Y)) primeWeight t := by
  unfold dyadicS1 BulkCircle.S primeSum ThinWindowMinor.poly
  have hlen : (Y - 1) + (Y - 1) + 1 + 1 = 2 * Y := by omega
  have hlo : (Y - 1) + 1 = Y := by omega
  rw [hlen, hlo]
  have hsplit : Finset.range (2 * Y) = Finset.range Y ∪ Finset.Ico Y (2 * Y) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range Y) (Finset.Ico Y (2 * Y)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_range] at hm1
    rw [Finset.mem_Ico] at hm2
    omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]

private lemma maskedCoeff_univ_eq_coeff (f : ℝ → ℂ) (n : ℕ) :
    GoldbachBeaumontLocalBessel.maskedCoeff Set.univ f n = ThinWindowMinor.coeff f n := by
  unfold GoldbachBeaumontLocalBessel.maskedCoeff
  rw [ThinWindowMinor.coeff_integral]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Set.indicator_univ, GoldbachBeaumontLocalBessel.conj_wave]
  rfl

private lemma dyadic_diff_eq_maskedCoeff {k Y Q0 n : ℕ}
    (hY : 1 ≤ Y) (h2Y : 2 * Y ≤ k ^ 2) (hn : n ∈ Finset.Icc (k ^ 2) ((k + 1) ^ 2)) :
    GoldbachBeaumontLocalBessel.maskedCoeff Set.univ
      (fun t => (dyadicS1 Y t - dyadicM1 Y Q0 t) * dyadicS2 k Y t) n =
      ((dyadicTrueMass Y n -
        ThinWindowMinor.modelMass (Finset.Ico Y (2 * Y)) (ThinWindowModel.realWeight Q0) n : ℝ) : ℂ) := by
  rw [maskedCoeff_univ_eq_coeff]
  have hnIcc := Finset.mem_Icc.mp hn
  let L2 : ℕ := k ^ 2 - 2 * Y
  let D2 : ℕ := Y + 2 * k + 1
  let N : ℕ := (k + 1) ^ 2 + 2
  have hupper : L2 + D2 + 1 ≤ N := by
    dsimp [L2, D2, N]
    have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    omega
  have hnN : n ≤ N := by dsimp [N]; omega
  have hS1M1 : ∀ t : ℝ, dyadicS1 Y t - dyadicM1 Y Q0 t =
      ThinWindowMinor.poly (Finset.Ico Y (2 * Y))
        (fun p => primeWeight p - ThinWindowModel.realWeight Q0 p) t := by
    intro t
    rw [dyadicS1_eq_poly Y hY t]
    unfold dyadicM1 ThinWindowMinor.poly
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [Complex.ofReal_sub, sub_mul]
  have hS2 : ∀ t : ℝ, dyadicS2 k Y t =
      ThinWindowMinor.poly (Finset.range (N + 1)) (BulkCircle.ww L2 D2) t := by
    intro t
    have has := BulkCircle.as_mask N L2 D2 hupper t
    change dyadicS2 k Y t = GoldbachWindow.poly (N + 1) (fun m => (BulkCircle.ww L2 D2 m : ℂ)) t at has
    rw [has]
    rfl
  have hfun : (fun t => (dyadicS1 Y t - dyadicM1 Y Q0 t) * dyadicS2 k Y t) =
      fun t => ThinWindowMinor.poly (Finset.Ico Y (2 * Y))
        (fun p => primeWeight p - ThinWindowModel.realWeight Q0 p) t *
        ThinWindowMinor.poly (Finset.range (N + 1)) (BulkCircle.ww L2 D2) t := by
    funext t
    rw [hS1M1 t, hS2 t]
  rw [hfun, ThinWindowMinor.product_coefficient _ _ _ hnN]
  congr 1
  unfold dyadicTrueMass ThinWindowMinor.modelMass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hpIco := (Finset.mem_filter.mp hp).1
  have hpB := Finset.mem_Ico.mp hpIco
  have hww : BulkCircle.ww L2 D2 (n - p) = primeWeight (n - p) := by
    unfold BulkCircle.ww
    have hcond : L2 < n - p ∧ n - p ≤ L2 + D2 + 1 := by
      dsimp [L2, D2]
      have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      omega
    exact ite_eq_left hcond
  rw [hww]
  ring

private lemma bulkCircle_S_energy_le (L D : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖BulkCircle.S L D t‖ ^ 2) ≤
      ((D + 1 : ℕ) : ℝ) * (Real.log ((L + D + 1 : ℕ) : ℝ)) ^ 2 := by
  let N : ℕ := L + D + 1
  have hpoly : ∀ t : ℝ, BulkCircle.S L D t =
      GoldbachWindow.poly (N + 1) (fun m => (BulkCircle.ww L D m : ℂ)) t :=
    BulkCircle.as_mask N L D le_rfl
  simp_rw [hpoly]
  rw [GoldbachWindow.parseval]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsum_eq : (∑ m ∈ Finset.range (N + 1), (BulkCircle.ww L D m) ^ 2) =
      ∑ m ∈ Finset.Ioc L N, (primeWeight m) ^ 2 := by
    have hsub : Finset.Ioc L N ⊆ Finset.range (N + 1) := by
      intro m hm
      rw [Finset.mem_Ioc] at hm
      rw [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro m hm
      have hm' := Finset.mem_Ioc.mp hm
      unfold BulkCircle.ww
      rw [ite_eq_left hm']
    · intro m _ hm
      have hnot : ¬ (L < m ∧ m ≤ N) := by
        intro h; exact hm (Finset.mem_Ioc.mpr h)
      unfold BulkCircle.ww
      rw [ite_eq_right hnot, zero_pow (by decide)]
  rw [hsum_eq]
  have hterm : ∀ m ∈ Finset.Ioc L N, (primeWeight m) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by
    intro m hm
    have hm' := Finset.mem_Ioc.mp hm
    unfold primeWeight
    split_ifs with hp
    · apply pow_le_pow_left₀ (Real.log_natCast_nonneg m)
      exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hm'.2)
    · rw [zero_pow (by decide)]; exact sq_nonneg _
  calc (∑ m ∈ Finset.Ioc L N, (primeWeight m) ^ 2)
      ≤ ∑ _m ∈ Finset.Ioc L N, (Real.log (N : ℝ)) ^ 2 := Finset.sum_le_sum hterm
    _ = ((Finset.Ioc L N).card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((D + 1 : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        have hc : (Finset.Ioc L N).card = D + 1 := by
          rw [Nat.card_Ioc]
          dsimp [N]; omega
        rw [hc]

private lemma dyadicS2_energy_le {k Y : ℕ} (hk : 10 ≤ k) (hY_lo : 2 * k + 4 ≤ Y) (hY_hi : Y ≤ k ^ 2 / 4) :
    (∫ t in (0 : ℝ)..1, ‖dyadicS2 k Y t‖ ^ 2) ≤
      3 * (Y : ℝ) * (Real.log ((2 * k ^ 2 : ℕ) : ℝ)) ^ 2 := by
  unfold dyadicS2
  have h1 := bulkCircle_S_energy_le (k ^ 2 - 2 * Y) (Y + 2 * k + 1)
  have hD : ((Y + 2 * k + 1 + 1 : ℕ) : ℝ) ≤ 3 * (Y : ℝ) := by
    exact_mod_cast (show Y + 2 * k + 1 + 1 ≤ 3 * Y by omega)
  have htop : k ^ 2 - 2 * Y + (Y + 2 * k + 1) + 1 ≤ 2 * k ^ 2 := by
    have : 2 * k + 2 ≤ k ^ 2 := by nlinarith
    omega
  have htop_pos : 0 < ((k ^ 2 - 2 * Y + (Y + 2 * k + 1) + 1 : ℕ) : ℝ) := by positivity
  have hlog : Real.log ((k ^ 2 - 2 * Y + (Y + 2 * k + 1) + 1 : ℕ) : ℝ) ≤
      Real.log ((2 * k ^ 2 : ℕ) : ℝ) :=
    Real.log_le_log htop_pos (by exact_mod_cast htop)
  have hlog_sq : (Real.log ((k ^ 2 - 2 * Y + (Y + 2 * k + 1) + 1 : ℕ) : ℝ)) ^ 2 ≤
      (Real.log ((2 * k ^ 2 : ℕ) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog 2
  exact h1.trans (mul_le_mul hD hlog_sq (sq_nonneg _) (by positivity))

private lemma dyadicS1_energy_le {Y : ℕ} (hY : 2 ≤ Y) :
    (∫ t in (0 : ℝ)..1, ‖dyadicS1 Y t‖ ^ 2) ≤
      (Y : ℝ) * (Real.log ((2 * Y : ℕ) : ℝ)) ^ 2 := by
  unfold dyadicS1
  have h1 := bulkCircle_S_energy_le (Y - 1) (Y - 1)
  have hD : ((Y - 1 + 1 : ℕ) : ℝ) = (Y : ℝ) := by exact_mod_cast (by omega : Y - 1 + 1 = Y)
  have htop : (Y - 1) + (Y - 1) + 1 ≤ 2 * Y := by omega
  have hlog : Real.log (((Y - 1) + (Y - 1) + 1 : ℕ) : ℝ) ≤ Real.log ((2 * Y : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast htop)
  have hlog_sq := pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog 2
  rw [hD] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hlog_sq (Nat.cast_nonneg Y))

/-- Mean-square error bound over `squareEvenWindow k` for each dyadic scale `Y ∈ [(k^2)^(15/16), k^2 / 4]`. -/
private theorem dyadic_variance_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → ∀ Y : ℕ,
      ((k ^ 2 : ℕ) : ℝ) ^ (15 / 16 : ℝ) ≤ (Y : ℝ) → Y ≤ k ^ 2 / 4 →
      let Q0 := (logScale Y) ^ 28
      (∑ n ∈ squareEvenWindow k,
        (dyadicTrueMass Y n -
          ThinWindowMinor.modelMass (Finset.Ico Y (2 * Y)) (ThinWindowModel.realWeight Q0) n) ^ 2) ≤
        C * (2 * (k : ℝ) + 1) * (Y : ℝ) ^ 2 / (Real.log ((k ^ 2 : ℕ) : ℝ)) ^ 4 := by
  obtain ⟨Y₀, hCell⟩ := dyadic_cell_diff_energy
  have hev_Y0 : ∀ᶠ k : ℕ in atTop,
      (max Y₀ 100 : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) ^ (15 / 16 : ℝ) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_log_pow_le_rpow (max Y₀ 100 : ℝ) (by positivity) 0 (15 / 8) (by norm_num))
    filter_upwards [h, eventually_ge_atTop (4 : ℕ)] with k hk hk4
    have hkp : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk' : (max Y₀ 100 : ℝ) ≤ (k : ℝ) ^ (15 / 8 : ℝ) := by simpa only [pow_zero, mul_one] using hk
    have heq : ((k ^ 2 : ℕ) : ℝ) ^ (15 / 16 : ℝ) = (k : ℝ) ^ (15 / 8 : ℝ) := by
      push_cast; rw [← Real.rpow_natCast, ← Real.rpow_mul hkp.le]; norm_num
    rwa [heq]
  have hev_Q1 : ∀ᶠ k : ℕ in atTop,
      2 * (4 * Real.log ((3 * k ^ 2 : ℕ) : ℝ)) ^ 360 < (2 * (k : ℝ) + 1) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_log_pow_le_rpow (2 * ((16 : ℝ) ^ 180 * (16 : ℝ) ^ 180)) (by positivity) 360 1 (by norm_num))
    filter_upwards [h, eventually_ge_atTop (10 : ℕ)] with k hk hk10
    have hkp : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hlog_le : Real.log ((3 * k ^ 2 : ℕ) : ℝ) ≤ 4 * Real.log (k : ℝ) := by
      have h3k : ((3 * k ^ 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 4 := by
        push_cast
        have hk10r : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk10
        nlinarith [sq_nonneg ((k : ℝ) - 10)]
      calc Real.log ((3 * k ^ 2 : ℕ) : ℝ)
          ≤ Real.log ((k : ℝ) ^ 4) := Real.log_le_log (by positivity) h3k
        _ = 4 * Real.log (k : ℝ) := by rw [Real.log_pow]; norm_num
    have h16 : (4 * Real.log ((3 * k ^ 2 : ℕ) : ℝ)) ^ 360 ≤
        ((16 : ℝ) ^ 180 * (16 : ℝ) ^ 180) * (Real.log (k : ℝ)) ^ 360 := by
      have h1 : 4 * Real.log ((3 * k ^ 2 : ℕ) : ℝ) ≤ 16 * Real.log (k : ℝ) := by linarith
      calc (4 * Real.log ((3 * k ^ 2 : ℕ) : ℝ)) ^ 360
          ≤ (16 * Real.log (k : ℝ)) ^ 360 :=
            pow_le_pow_left₀ (by positivity) h1 360
        _ = (16 : ℝ) ^ 360 * (Real.log (k : ℝ)) ^ 360 := by rw [mul_pow]
        _ = ((16 : ℝ) ^ 180 * (16 : ℝ) ^ 180) * (Real.log (k : ℝ)) ^ 360 := by rw [← pow_add]
    have hk' : 2 * ((16 : ℝ) ^ 180 * (16 : ℝ) ^ 180) * (Real.log (k : ℝ)) ^ 360 ≤ (k : ℝ) := by
      simpa only [Real.rpow_one] using hk
    have h2 : 2 * (4 * Real.log ((3 * k ^ 2 : ℕ) : ℝ)) ^ 360 ≤
        2 * ((16 : ℝ) ^ 180 * (16 : ℝ) ^ 180) * (Real.log (k : ℝ)) ^ 360 := by
      have hm := mul_le_mul_of_nonneg_left h16 (by norm_num : (0 : ℝ) ≤ 2)
      exact hm.trans_eq (by ring)
    exact (h2.trans hk').trans_lt (by linarith only [hkp])
  have hev_Ybig : ∀ᶠ k : ℕ in atTop,
      (2 * (k : ℝ) + 4) ≤ ((k ^ 2 : ℕ) : ℝ) ^ (15 / 16 : ℝ) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_log_pow_le_rpow 6 (by norm_num) 0 (7 / 8) (by norm_num))
    filter_upwards [h, eventually_ge_atTop (4 : ℕ)] with k hk hk4
    have hkr : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    have hkp : 0 < (k : ℝ) := by linarith
    have hk6 : (6 : ℝ) ≤ (k : ℝ) ^ (7 / 8 : ℝ) := by simpa only [pow_zero, mul_one] using hk
    have hmul : (6 : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ (15 / 8 : ℝ) := by
      calc (6 : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ (7 / 8 : ℝ) * (k : ℝ) :=
            mul_le_mul_of_nonneg_right hk6 hkp.le
        _ = (k : ℝ) ^ (7 / 8 : ℝ) * (k : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (k : ℝ) ^ ((7 / 8 : ℝ) + 1) := (Real.rpow_add hkp _ _).symm
        _ = (k : ℝ) ^ (15 / 8 : ℝ) := by norm_num
    have heq : ((k ^ 2 : ℕ) : ℝ) ^ (15 / 16 : ℝ) = (k : ℝ) ^ (15 / 8 : ℝ) := by
      push_cast; rw [← Real.rpow_natCast, ← Real.rpow_mul hkp.le]; norm_num
    rw [heq]; linarith
  have hev_Q06 : ∀ᶠ Y : ℕ in atTop,
      (8 : ℝ) * ((logScale Y : ℝ) ^ 28) ^ 6 ≤ (Y : ℝ) := by
    have h := eventually_mul_logScale_power_le_rpow 8 (by norm_num) 168 1 (by norm_num)
    filter_upwards [h] with Y hY
    simpa only [← pow_mul, Real.rpow_one] using hY
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp hev_Q06
  have hev_Y1 : ∀ᶠ k : ℕ in atTop,
      (max Y₁ 100 : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) ^ (15 / 16 : ℝ) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_log_pow_le_rpow (max Y₁ 100 : ℝ) (by positivity) 0 (15 / 8) (by norm_num))
    filter_upwards [h, eventually_ge_atTop (4 : ℕ)] with k hk hk4
    have hkp : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk' : (max Y₁ 100 : ℝ) ≤ (k : ℝ) ^ (15 / 8 : ℝ) := by simpa only [pow_zero, mul_one] using hk
    have heq : ((k ^ 2 : ℕ) : ℝ) ^ (15 / 16 : ℝ) = (k : ℝ) ^ (15 / 8 : ℝ) := by
      push_cast; rw [← Real.rpow_natCast, ← Real.rpow_mul hkp.le]; norm_num
    rwa [heq]
  have hev : ∀ᶠ k : ℕ in atTop,
      100 ≤ k ∧
      (max Y₀ 100 : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) ^ (15 / 16 : ℝ) ∧
      (max Y₁ 100 : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) ^ (15 / 16 : ℝ) ∧
      (2 * (k : ℝ) + 4) ≤ ((k ^ 2 : ℕ) : ℝ) ^ (15 / 16 : ℝ) ∧
      2 * (4 * Real.log ((3 * k ^ 2 : ℕ) : ℝ)) ^ 360 < (2 * (k : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop (100 : ℕ), hev_Y0, hev_Y1, hev_Ybig, hev_Q1]
      with k h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
  let Cval : ℝ := 2 * (1 + 4 * Real.pi) * (15 * 10 * 512)
  refine ⟨Cval, by dsimp [Cval]; positivity, K₀, ?_⟩
  intro k hk Y hYlo hYhi
  dsimp only
  obtain ⟨hk100, hY0_le, hY1_le, hYbig_r, hQ1_lt⟩ := hK₀ k hk
  set g : ℕ := logScale Y
  set Q0 : ℕ := g ^ 28
  set N : ℕ := 2 * k + 1
  have hY_ge_Y0 : Y₀ ≤ Y := by
    have h1 : (Y₀ : ℝ) ≤ (Y : ℝ) := ((le_max_left (Y₀ : ℝ) 100).trans (by exact_mod_cast hY0_le)).trans hYlo
    exact_mod_cast h1
  have hY_ge_Y1 : Y₁ ≤ Y := by
    have h1 : (Y₁ : ℝ) ≤ (Y : ℝ) := ((le_max_left (Y₁ : ℝ) 100).trans (by exact_mod_cast hY1_le)).trans hYlo
    exact_mod_cast h1
  have hY_ge_100 : 100 ≤ Y := by
    have h1 : (100 : ℝ) ≤ (Y : ℝ) := ((le_max_right (Y₀ : ℝ) 100).trans (by exact_mod_cast hY0_le)).trans hYlo
    exact_mod_cast h1
  have hY_big : 2 * k + 4 ≤ Y := by
    have hR : (2 * (k : ℝ) + 4) ≤ (Y : ℝ) := hYbig_r.trans hYlo
    exact_mod_cast hR
  have h2Y_le_k2 : 2 * Y ≤ k ^ 2 := by omega
  have hroot_le_N : Nat.sqrt Y ≤ N := by
    have h1 : Y ≤ N ^ 2 := by dsimp [N]; nlinarith
    have h2 := Nat.sqrt_le_sqrt h1
    rwa [Nat.sqrt_eq'] at h2
  have hQ1_lt_N : 2 * (majCutM 10 Y) ^ 2 < N := by
    have hg_le : (logScale Y : ℝ) ≤ 4 * Real.log ((3 * k ^ 2 : ℕ) : ℝ) := by
      have h1 : (logScale Y : ℝ) ≤ 4 * Real.log ((3 * Y : ℕ) : ℝ) := by
        have hcut := Polylog.cutoff_le_log 1 (n := 3 * Y) (by omega)
        simpa only [Polylog.cutoff, pow_one, logScale] using hcut
      have h2 : Real.log ((3 * Y : ℕ) : ℝ) ≤ Real.log ((3 * k ^ 2 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (show 3 * Y ≤ 3 * k ^ 2 by omega))
      linarith
    have hR : (2 * ((majCutM 10 Y) ^ 2 : ℕ) : ℝ) < (N : ℝ) := by
      have hcast : ((majCutM 10 Y : ℕ) : ℝ) ^ 2 = (logScale Y : ℝ) ^ 360 := by
        dsimp [majCutM]; push_cast; rw [← pow_mul]
      push_cast at hcast ⊢
      rw [hcast]
      have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hg_le 360
      have hNr : (N : ℝ) = 2 * (k : ℝ) + 1 := by dsimp [N]; push_cast; ring
      rw [hNr]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 2)) hQ1_lt
    exact_mod_cast hR
  have hYp : 0 < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hgp : 0 < (g : ℝ) := by exact_mod_cast logScale_pos Y
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast logScale_pos Y
  have hlogk2_pos : 0 < Real.log ((k ^ 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by nlinarith : 1 < k ^ 2))
  have hlog2k2_pos : 0 < Real.log ((2 * k ^ 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by nlinarith : 1 < 2 * k ^ 2))
  -- Relate log(k^2), log(2*k^2), log(2*Y), and g = logScale Y
  have hlogk2_le_2g : Real.log ((k ^ 2 : ℕ) : ℝ) ≤ 2 * (g : ℝ) := by
    have hlt : 3 * Y + 2 < 2 ^ (g + 1) := Nat.lt_pow_succ_log_self (by decide) (3 * Y + 2)
    have hY_lt : (Y : ℝ) ≤ (2 : ℝ) ^ (g + 1) := by
      have h1 : Y ≤ 2 ^ (g + 1) := by omega
      exact_mod_cast h1
    have hlogY_le : Real.log (Y : ℝ) ≤ ((g : ℝ) + 1) * Real.log 2 := by
      calc Real.log (Y : ℝ) ≤ Real.log ((2 : ℝ) ^ (g + 1)) := Real.log_le_log hYp hY_lt
        _ = ((g : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
    have hlog_rpow : (15 / 16 : ℝ) * Real.log ((k ^ 2 : ℕ) : ℝ) ≤ Real.log (Y : ℝ) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) hYlo
      rwa [Real.log_rpow (by positivity)] at h1
    have hlog2_le : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
    have hg_ge_4 : (4 : ℝ) ≤ (g : ℝ) := by
      have h4 : 4 ≤ g := by
        dsimp [g, logScale]
        exact Nat.le_log_of_pow_le (by decide) (by omega)
      exact_mod_cast h4
    nlinarith
  have hlog2k2_le_4g : Real.log ((2 * k ^ 2 : ℕ) : ℝ) ≤ 4 * (g : ℝ) := by
    have h1 : Real.log ((2 * k ^ 2 : ℕ) : ℝ) ≤ 2 * Real.log ((k ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)]
      have h2le : (2 : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 2 ≤ k ^ 2)
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2le]
    linarith
  -- Global L2 bound on dyadicS2 k Y
  have hS2_glob : (∫ t in (0 : ℝ)..1, ‖dyadicS2 k Y t‖ ^ 2) ≤
      3 * (Y : ℝ) * (Real.log ((2 * k ^ 2 : ℕ) : ℝ)) ^ 2 :=
    dyadicS2_energy_le (by omega) hY_big hYhi
  -- Global L2 bound on dyadicS1 Y - dyadicM1 Y Q0
  have hDiff_glob : (∫ t in (0 : ℝ)..1, ‖dyadicS1 Y t - dyadicM1 Y Q0 t‖ ^ 2) ≤
      25 * (g : ℝ) ^ 14 * (Y : ℝ) := by
    have hc1 : Continuous (fun t => ‖dyadicS1 Y t‖ ^ 2) := (continuous_dyadicS1 Y).norm.pow 2
    have hc2 : Continuous (fun t => ‖dyadicM1 Y Q0 t‖ ^ 2) := (continuous_dyadicM1 Y Q0).norm.pow 2
    have hcD : Continuous (fun t => ‖dyadicS1 Y t - dyadicM1 Y Q0 t‖ ^ 2) :=
      ((continuous_dyadicS1 Y).sub (continuous_dyadicM1 Y Q0)).norm.pow 2
    have htri : (∫ t in (0 : ℝ)..1, ‖dyadicS1 Y t - dyadicM1 Y Q0 t‖ ^ 2) ≤
        2 * (∫ t in (0 : ℝ)..1, ‖dyadicS1 Y t‖ ^ 2) +
        2 * (∫ t in (0 : ℝ)..1, ‖dyadicM1 Y Q0 t‖ ^ 2) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add ((hc1.intervalIntegrable 0 1).const_mul 2)
            ((hc2.intervalIntegrable 0 1).const_mul 2)]
      apply intervalIntegral.integral_mono_on (by norm_num) (hcD.intervalIntegrable 0 1)
        (((hc1.intervalIntegrable 0 1).const_mul 2).add ((hc2.intervalIntegrable 0 1).const_mul 2))
      intro t _
      exact sq_le_two_sq_add_two_sq (norm_nonneg _) (norm_sub_le _ _)
    have hS1_g := dyadicS1_energy_le (by omega : 2 ≤ Y)
    have hM1_g := global_dyadicM1_energy Y Q0 (by omega) (one_le_pow₀ (logScale_pos Y))
    have hsqrtQ0 : Real.sqrt (Q0 : ℝ) = (g : ℝ) ^ 14 := by
      have heq : (Q0 : ℝ) = ((g : ℝ) ^ 14) ^ 2 := by dsimp [Q0]; push_cast; rw [← pow_mul]
      rw [heq, Real.sqrt_sq (by positivity)]
    have hQ06_le : 8 * (Q0 : ℝ) ^ 6 ≤ (Y : ℝ) := by
      have h1 := hY₁ Y hY_ge_Y1
      simpa only [Q0, Nat.cast_pow] using h1
    have hlog2Y_le : Real.log ((2 * Y : ℕ) : ℝ) ≤ (g : ℝ) ^ 2 := by
      have hlt : 3 * Y + 2 < 2 ^ (g + 1) := Nat.lt_pow_succ_log_self (by decide) (3 * Y + 2)
      have h2Y_lt : ((2 * Y : ℕ) : ℝ) ≤ (2 : ℝ) ^ (g + 1) := by
        exact_mod_cast (show 2 * Y ≤ 2 ^ (g + 1) by omega)
      have h1 : Real.log ((2 * Y : ℕ) : ℝ) ≤ ((g : ℝ) + 1) * Real.log 2 := by
        calc Real.log ((2 * Y : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ (g + 1)) := Real.log_le_log (by positivity) h2Y_lt
          _ = ((g : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hg2 : (2 : ℝ) ≤ (g : ℝ) := by
        have : 2 ≤ g := by dsimp [g, logScale]; exact Nat.le_log_of_pow_le (by decide) (by omega)
        exact_mod_cast this
      nlinarith
    have hlog2Y_sq : (Real.log ((2 * Y : ℕ) : ℝ)) ^ 2 ≤ (g : ℝ) ^ 14 := by
      calc (Real.log ((2 * Y : ℕ) : ℝ)) ^ 2
          ≤ ((g : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog2Y_le 2
        _ = (g : ℝ) ^ 4 := by rw [← pow_mul]
        _ ≤ (g : ℝ) ^ 14 := pow_le_pow_right₀ hg1 (by omega)
    have h1_le_g14 : (1 : ℝ) ≤ (g : ℝ) ^ 14 := one_le_pow₀ hg1
    have hS1_bound : (Y : ℝ) * (Real.log ((2 * Y : ℕ) : ℝ)) ^ 2 ≤ (g : ℝ) ^ 14 * (Y : ℝ) := by
      calc (Y : ℝ) * (Real.log ((2 * Y : ℕ) : ℝ)) ^ 2
          ≤ (Y : ℝ) * (g : ℝ) ^ 14 := mul_le_mul_of_nonneg_left hlog2Y_sq hYp.le
        _ = (g : ℝ) ^ 14 * (Y : ℝ) := by ring
    have hQ06_bound : 8 * (Q0 : ℝ) ^ 6 ≤ (g : ℝ) ^ 14 * (Y : ℝ) := by
      calc 8 * (Q0 : ℝ) ^ 6 ≤ (Y : ℝ) := hQ06_le
        _ = 1 * (Y : ℝ) := (one_mul _).symm
        _ ≤ (g : ℝ) ^ 14 * (Y : ℝ) := mul_le_mul_of_nonneg_right h1_le_g14 hYp.le
    rw [hsqrtQ0] at hM1_g
    have h8 : 8 * (g : ℝ) ^ 14 * (Y : ℝ) = 8 * ((g : ℝ) ^ 14 * (Y : ℝ)) := by ring
    have h25 : 25 * (g : ℝ) ^ 14 * (Y : ℝ) = 25 * ((g : ℝ) ^ 14 * (Y : ℝ)) := by ring
    have hnn : 0 ≤ (g : ℝ) ^ 14 * (Y : ℝ) := by positivity
    linarith only [htri, hS1_g, hM1_g, hS1_bound, hQ06_bound, h8, h25, hnn]
  -- Apply GoldbachBeaumontLocalBessel.masked_window_bessel with P t = (S1 - M1) * S2
  let P : ℝ → ℂ := fun t => (dyadicS1 Y t - dyadicM1 Y Q0 t) * dyadicS2 k Y t
  have hP_cont : Continuous P :=
    ((continuous_dyadicS1 Y).sub (continuous_dyadicM1 Y Q0)).mul (continuous_dyadicS2 k Y)
  let E : ℝ := 15 * (Y : ℝ) * Real.log ((2 * k ^ 2 : ℕ) : ℝ) / (g : ℝ) ^ 14
  have hE_pos : 0 < E := by dsimp [E]; positivity
  have hloc : ∀ r < N,
      (∫ t in ((r : ℝ) / (N : ℝ))..(((r : ℝ) + 1) / (N : ℝ)),
        (Set.univ : Set ℝ).indicator (fun u => ‖P u‖) t) ≤ E := by
    intro r hr
    simp only [Set.indicator_univ]
    have hNp : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlu : (r : ℝ) / (N : ℝ) ≤ ((r : ℝ) + 1) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hNp.le
    have hnormP : (fun u => ‖P u‖) = fun u => ‖dyadicS1 Y u - dyadicM1 Y Q0 u‖ * ‖dyadicS2 k Y u‖ := by
      funext u; dsimp [P]; exact norm_mul _ _
    rw [hnormP]
    have hcs := interval_cs_nonneg hlu (fun u => norm_nonneg _) (fun u => norm_nonneg _)
      ((continuous_dyadicS1 Y).sub (continuous_dyadicM1 Y Q0)).norm
      (continuous_dyadicS2 k Y).norm
    have hc1 := hCell Y N hY_ge_Y0 hroot_le_N hQ1_lt_N r hr
    have hc2 : (∫ t in ((r : ℝ) / (N : ℝ))..(((r : ℝ) + 1) / (N : ℝ)), ‖dyadicS2 k Y t‖ ^ 2) ≤
        3 * (Y : ℝ) * (Real.log ((2 * k ^ 2 : ℕ) : ℝ)) ^ 2 := by
      have hmono := intervalIntegral.integral_mono_interval
        (by positivity : (0 : ℝ) ≤ (r : ℝ) / (N : ℝ)) hlu
        (by rw [div_le_one hNp]; exact_mod_cast hr)
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (((continuous_dyadicS2 k Y).norm.pow 2).intervalIntegrable (μ := volume) 0 1)
      exact hmono.trans hS2_glob
    have hs1 : Real.sqrt (∫ t in ((r : ℝ) / (N : ℝ))..(((r : ℝ) + 1) / (N : ℝ)),
        ‖dyadicS1 Y t - dyadicM1 Y Q0 t‖ ^ 2) ≤
        Real.sqrt (50 * (Y : ℝ) / (g : ℝ) ^ 28) := Real.sqrt_le_sqrt hc1
    have hs2 : Real.sqrt (∫ t in ((r : ℝ) / (N : ℝ))..(((r : ℝ) + 1) / (N : ℝ)),
        ‖dyadicS2 k Y t‖ ^ 2) ≤
        Real.sqrt (3 * (Y : ℝ) * (Real.log ((2 * k ^ 2 : ℕ) : ℝ)) ^ 2) := Real.sqrt_le_sqrt hc2
    have hprod_sqrt : Real.sqrt (50 * (Y : ℝ) / (g : ℝ) ^ 28) *
        Real.sqrt (3 * (Y : ℝ) * (Real.log ((2 * k ^ 2 : ℕ) : ℝ)) ^ 2) ≤ E := by
      rw [← Real.sqrt_mul (by positivity)]
      have harg : (50 * (Y : ℝ) / (g : ℝ) ^ 28) * (3 * (Y : ℝ) * (Real.log ((2 * k ^ 2 : ℕ) : ℝ)) ^ 2) ≤
          E ^ 2 := by
        dsimp [E]
        rw [div_pow, ← pow_mul]
        have h150 : (150 : ℝ) ≤ 225 := by norm_num
        have heq1 : (50 * (Y : ℝ) / (g : ℝ) ^ 28) * (3 * (Y : ℝ) * (Real.log ((2 * k ^ 2 : ℕ) : ℝ)) ^ 2) =
            150 * ((Y : ℝ) * Real.log ((2 * k ^ 2 : ℕ) : ℝ)) ^ 2 / (g : ℝ) ^ 28 := by ring
        have heq2 : (15 * (Y : ℝ) * Real.log ((2 * k ^ 2 : ℕ) : ℝ)) ^ 2 / (g : ℝ) ^ 28 =
            225 * ((Y : ℝ) * Real.log ((2 * k ^ 2 : ℕ) : ℝ)) ^ 2 / (g : ℝ) ^ 28 := by ring
        rw [heq1, heq2]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right h150 (sq_nonneg _)) (by positivity)
      exact (Real.sqrt_le_sqrt harg).trans_eq (Real.sqrt_sq hE_pos.le)
    exact hcs.trans ((mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans hprod_sqrt)
  have hglob_P : (∫ t in (0 : ℝ)..1, (Set.univ : Set ℝ).indicator (fun u => ‖P u‖) t) ≤
      10 * (Y : ℝ) * (g : ℝ) ^ 7 * Real.log ((2 * k ^ 2 : ℕ) : ℝ) := by
    simp only [Set.indicator_univ]
    have hnormP : (fun u => ‖P u‖) = fun u => ‖dyadicS1 Y u - dyadicM1 Y Q0 u‖ * ‖dyadicS2 k Y u‖ := by
      funext u; dsimp [P]; exact norm_mul _ _
    rw [hnormP]
    have hcs := interval_cs_nonneg (by norm_num : (0 : ℝ) ≤ 1)
      (fun u => norm_nonneg _) (fun u => norm_nonneg _)
      ((continuous_dyadicS1 Y).sub (continuous_dyadicM1 Y Q0)).norm
      (continuous_dyadicS2 k Y).norm
    have hs1 := Real.sqrt_le_sqrt hDiff_glob
    have hs2 := Real.sqrt_le_sqrt hS2_glob
    have hprod_sqrt : Real.sqrt (25 * (g : ℝ) ^ 14 * (Y : ℝ)) *
        Real.sqrt (3 * (Y : ℝ) * (Real.log ((2 * k ^ 2 : ℕ) : ℝ)) ^ 2) ≤
        10 * (Y : ℝ) * (g : ℝ) ^ 7 * Real.log ((2 * k ^ 2 : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      have harg : (25 * (g : ℝ) ^ 14 * (Y : ℝ)) * (3 * (Y : ℝ) * (Real.log ((2 * k ^ 2 : ℕ) : ℝ)) ^ 2) ≤
          (10 * (Y : ℝ) * (g : ℝ) ^ 7 * Real.log ((2 * k ^ 2 : ℕ) : ℝ)) ^ 2 := by
        have h75 : (75 : ℝ) ≤ 100 := by norm_num
        have heq1 : (25 * (g : ℝ) ^ 14 * (Y : ℝ)) * (3 * (Y : ℝ) * (Real.log ((2 * k ^ 2 : ℕ) : ℝ)) ^ 2) =
            75 * ((Y : ℝ) * (g : ℝ) ^ 7 * Real.log ((2 * k ^ 2 : ℕ) : ℝ)) ^ 2 := by ring
        have heq2 : (10 * (Y : ℝ) * (g : ℝ) ^ 7 * Real.log ((2 * k ^ 2 : ℕ) : ℝ)) ^ 2 =
            100 * ((Y : ℝ) * (g : ℝ) ^ 7 * Real.log ((2 * k ^ 2 : ℕ) : ℝ)) ^ 2 := by ring
        rw [heq1, heq2]
        exact mul_le_mul_of_nonneg_right h75 (sq_nonneg _)
      exact (Real.sqrt_le_sqrt harg).trans_eq (Real.sqrt_sq (by positivity))
    exact hcs.trans ((mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans hprod_sqrt)
  have hbessel := GoldbachBeaumontLocalBessel.masked_window_bessel N (k ^ 2) (by dsimp [N]; omega)
    Set.univ MeasurableSet.univ P hP_cont E hE_pos hloc
  -- Relate sum over squareEvenWindow k to sum over Icc (k^2) (k^2 + N)
  have hsub_win : squareEvenWindow k ⊆ Finset.Icc (k ^ 2) (k ^ 2 + N) := by
    intro n hn
    have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    rw [Finset.mem_Icc]
    have : (k + 1) ^ 2 = k ^ 2 + N := by dsimp [N]; ring
    omega
  have hsum_eq : (∑ n ∈ squareEvenWindow k,
      (dyadicTrueMass Y n -
        ThinWindowMinor.modelMass (Finset.Ico Y (2 * Y)) (ThinWindowModel.realWeight Q0) n) ^ 2) =
      ∑ n ∈ squareEvenWindow k, ‖GoldbachBeaumontLocalBessel.maskedCoeff Set.univ P n‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro n hn
    have hnIcc : n ∈ Finset.Icc (k ^ 2) ((k + 1) ^ 2) := by
      have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
      exact Finset.mem_Icc.mpr ⟨h1.1.le, h1.2⟩
    rw [dyadic_diff_eq_maskedCoeff (by omega) h2Y_le_k2 hnIcc]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsum_le : (∑ n ∈ squareEvenWindow k, ‖GoldbachBeaumontLocalBessel.maskedCoeff Set.univ P n‖ ^ 2) ≤
      ∑ n ∈ Finset.Icc (k ^ 2) (k ^ 2 + N), ‖GoldbachBeaumontLocalBessel.maskedCoeff Set.univ P n‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_win (fun _ _ _ => sq_nonneg _)
  -- Final algebra: E * hglob_P ≤ 15 * 10 * 512 * Y^2 / (log (k^2))^4
  have hratio : (Real.log ((2 * k ^ 2 : ℕ) : ℝ)) ^ 2 / (g : ℝ) ^ 7 ≤
      512 / (Real.log ((k ^ 2 : ℕ) : ℝ)) ^ 4 := by
    have hlog2_sq : (Real.log ((2 * k ^ 2 : ℕ) : ℝ)) ^ 2 ≤ 16 * (g : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ hlog2k2_pos.le hlog2k2_le_4g 2
      linarith
    have hlogk2_4 : (Real.log ((k ^ 2 : ℕ) : ℝ)) ^ 4 ≤ 16 * (g : ℝ) ^ 4 := by
      have h1 := pow_le_pow_left₀ hlogk2_pos.le hlogk2_le_2g 4
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (Real.log ((2 * k ^ 2 : ℕ) : ℝ)) ^ 2 * (Real.log ((k ^ 2 : ℕ) : ℝ)) ^ 4
        ≤ (16 * (g : ℝ) ^ 2) * (16 * (g : ℝ) ^ 4) :=
          mul_le_mul hlog2_sq hlogk2_4 (by positivity) (by positivity)
      _ = 256 * (g : ℝ) ^ 6 := by ring
      _ ≤ 512 * (g : ℝ) ^ 7 := by
          have h67 : (g : ℝ) ^ 6 ≤ (g : ℝ) ^ 7 := pow_le_pow_right₀ hg1 (by omega)
          nlinarith [pow_nonneg hgp.le 6]
  have hEG : E * (10 * (Y : ℝ) * (g : ℝ) ^ 7 * Real.log ((2 * k ^ 2 : ℕ) : ℝ)) ≤
      (15 * 10 * 512) * (Y : ℝ) ^ 2 / (Real.log ((k ^ 2 : ℕ) : ℝ)) ^ 4 := by
    have heq : E * (10 * (Y : ℝ) * (g : ℝ) ^ 7 * Real.log ((2 * k ^ 2 : ℕ) : ℝ)) =
        (15 * 10) * (Y : ℝ) ^ 2 * ((Real.log ((2 * k ^ 2 : ℕ) : ℝ)) ^ 2 / (g : ℝ) ^ 7) := by
      dsimp [E]
      field_simp
    rw [heq]
    calc (15 * 10) * (Y : ℝ) ^ 2 * ((Real.log ((2 * k ^ 2 : ℕ) : ℝ)) ^ 2 / (g : ℝ) ^ 7)
        ≤ (15 * 10) * (Y : ℝ) ^ 2 * (512 / (Real.log ((k ^ 2 : ℕ) : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (15 * 10 * 512) * (Y : ℝ) ^ 2 / (Real.log ((k ^ 2 : ℕ) : ℝ)) ^ 4 := by ring
  have hNr : (N : ℝ) = 2 * (k : ℝ) + 1 := by dsimp [N]; push_cast; ring
  calc (∑ n ∈ squareEvenWindow k,
        (dyadicTrueMass Y n -
          ThinWindowMinor.modelMass (Finset.Ico Y (2 * Y)) (ThinWindowModel.realWeight Q0) n) ^ 2)
      ≤ (2 * (1 + 4 * Real.pi) * (N : ℝ) * E) *
          (∫ t in (0 : ℝ)..1, (Set.univ : Set ℝ).indicator (fun u => ‖P u‖) t) := by
        rw [hsum_eq]; exact hsum_le.trans hbessel
    _ ≤ (2 * (1 + 4 * Real.pi) * (N : ℝ) * E) *
          (10 * (Y : ℝ) * (g : ℝ) ^ 7 * Real.log ((2 * k ^ 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hglob_P (by positivity)
    _ = (2 * (1 + 4 * Real.pi) * (N : ℝ)) *
          (E * (10 * (Y : ℝ) * (g : ℝ) ^ 7 * Real.log ((2 * k ^ 2 : ℕ) : ℝ))) := by ring
    _ ≤ (2 * (1 + 4 * Real.pi) * (N : ℝ)) *
          ((15 * 10 * 512) * (Y : ℝ) ^ 2 / (Real.log ((k ^ 2 : ℕ) : ℝ)) ^ 4) :=
        mul_le_mul_of_nonneg_left hEG (by positivity)
    _ = Cval * (2 * (k : ℝ) + 1) * (Y : ℝ) ^ 2 / (Real.log ((k ^ 2 : ℕ) : ℝ)) ^ 4 := by
        rw [hNr]; dsimp [Cval]; ring

end
end

/-! ### Section 5: Dyadic Summation and Final Theorem `exists_dyadic_good_window` -/

section FinalAssembly

open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc GoldbachBeaumontParameters

private def dyadicScales (k : ℕ) : Finset ℕ :=
  let M := Nat.log 2 (k ^ 2)
  Finset.Icc (M - M / 32) (M - 3)

private lemma dyadicScales_bounds {k : ℕ} (hk : 2 ^ 100 ≤ k) :
    ∀ j ∈ dyadicScales k,
      ((k ^ 2 : ℕ) : ℝ) ^ (15 / 16 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) ∧
      2 ^ j ≤ k ^ 2 / 4 ∧
      k ≤ 2 ^ j := by
  intro j hj
  set M := Nat.log 2 (k ^ 2)
  have hM_ge : 200 ≤ M := by
    dsimp [M]
    apply Nat.le_log_of_pow_le (by decide)
    have hsq : (2 ^ 100) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
    have hpow : 2 ^ 200 = (2 ^ 100) ^ 2 := by rw [← pow_mul]
    omega
  have hjIcc := Finset.mem_Icc.mp hj
  have h2M_le : 2 ^ M ≤ k ^ 2 := Nat.pow_log_le_self 2 (by positivity)
  have hk2_lt : k ^ 2 < 2 ^ (M + 1) := Nat.lt_pow_succ_log_self (by decide) (k ^ 2)
  have hj_hi : 2 ^ j ≤ k ^ 2 / 4 := by
    have h1 : 2 ^ j * 4 ≤ 2 ^ M := by
      calc 2 ^ j * 4 = 2 ^ j * 2 ^ 2 := by norm_num
        _ = 2 ^ (j + 2) := (pow_add 2 j 2).symm
        _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hj_lo : ((k ^ 2 : ℕ) : ℝ) ^ (15 / 16 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
    have h1 : ((k ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (M + 1) := by exact_mod_cast hk2_lt.le
    have h2 : ((k ^ 2 : ℕ) : ℝ) ^ (15 / 16 : ℝ) ≤ ((2 : ℝ) ^ (M + 1)) ^ (15 / 16 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : ((2 : ℝ) ^ (M + 1)) ^ (15 / 16 : ℝ) = (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * (15 / 16 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : ((M + 1 : ℕ) : ℝ) * (15 / 16 : ℝ) ≤ (j : ℝ) := by
      have hM_div : 32 * (M / 32) ≤ M := Nat.mul_div_le M 32
      have hj_nat : 15 * (M + 1) ≤ 16 * j := by omega
      have hj_r : (15 : ℝ) * ((M + 1 : ℕ) : ℝ) ≤ 16 * (j : ℝ) := by exact_mod_cast hj_nat
      linarith
    have h4 : (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * (15 / 16 : ℝ)) ≤ (2 : ℝ) ^ (j : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    rw [Real.rpow_natCast] at h4
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2.trans (h3.trans_le h4)
  have hk_le : k ≤ 2 ^ j := by
    have hk1_nat : 1 ≤ k := (Nat.one_le_pow 100 2 (by decide)).trans hk
    have h1 : (k : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) ^ (15 / 16 : ℝ) := by
      have hkp : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1_nat
      calc (k : ℝ) = (k : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (k : ℝ) ^ (15 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
        _ = ((k ^ 2 : ℕ) : ℝ) ^ (15 / 16 : ℝ) := by
            push_cast; rw [← Real.rpow_natCast, ← Real.rpow_mul hkp.le]; norm_num
    have hR : (k : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := h1.trans hj_lo
    exact_mod_cast hR
  exact ⟨hj_lo, hj_hi, hk_le⟩

private lemma dyadicScales_card_ge {k : ℕ} (hk : 2 ^ 100 ≤ k) :
    Real.log (k : ℝ) / 50 ≤ ((dyadicScales k).card : ℝ) := by
  set M := Nat.log 2 (k ^ 2)
  have hM_ge : 200 ≤ M := by
    dsimp [M]
    apply Nat.le_log_of_pow_le (by decide)
    have hsq : (2 ^ 100) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
    have hpow : 2 ^ 200 = (2 ^ 100) ^ 2 := by rw [← pow_mul]
    omega
  have hk2_lt : k ^ 2 < 2 ^ (M + 1) := Nat.lt_pow_succ_log_self (by decide) (k ^ 2)
  have hlogk : 2 * Real.log (k : ℝ) ≤ ((M : ℝ) + 1) * Real.log 2 := by
    have hk1_nat : 1 ≤ k := (Nat.one_le_pow 100 2 (by decide)).trans hk
    have h1 : ((k ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (M + 1) := by exact_mod_cast hk2_lt.le
    have h2 := Real.log_le_log (by exact_mod_cast (by nlinarith : 0 < k ^ 2)) h1
    rw [Nat.cast_pow, Real.log_pow, Real.log_pow] at h2
    push_cast at h2 ⊢
    exact h2
  have hcard : (dyadicScales k).card = M - 3 + 1 - (M - M / 32) := by
    dsimp [dyadicScales]
    rw [Nat.card_Icc]
  have hcard_ge : M ≤ 64 * (dyadicScales k).card := by
    rw [hcard]
    omega
  have hcard_r : (M : ℝ) ≤ 64 * ((dyadicScales k).card : ℝ) := by exact_mod_cast hcard_ge
  have hlog2_le : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hM_r : (200 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
  nlinarith

private lemma rawWeight_sum_ge_dyadic {k n : ℕ} (hk : 2 ^ 100 ≤ k) (hn : n ∈ squareEvenWindow k) :
    (Real.log (Real.log (k : ℝ)) / (6 * Real.log (k : ℝ))) *
      (∑ j ∈ dyadicScales k, dyadicTrueMass (2 ^ j) n / ((2 ^ j : ℕ) : ℝ)) ≤
      ∑ p ∈ candPrimes k n, rawWeight p := by
  have hk_pos : 0 < (k : ℝ) := by positivity
  have hk_ge_100 : 100 ≤ k := by
    have : 100 ≤ 2 ^ 100 := by
      have h1 : 2 ^ 7 ≤ 2 ^ 100 := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 100 ≤ 2 ^ 7 := by norm_num
      omega
    omega
  have hlogk_ge_3 : 3 ≤ Real.log (k : ℝ) := by
    have h1 : (27 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 27 ≤ k by omega)
    have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 27) h1
    have h3 : Real.log (27 : ℝ) = 3 * Real.log 3 := by
      have : (27 : ℝ) = (3 : ℝ) ^ 3 := by norm_num
      rw [this, Real.log_pow]; norm_num
    linarith [Real.log_three_gt_d9]
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  have hloglogk_pos : 0 < Real.log (Real.log (k : ℝ)) := Real.log_pos (by linarith)
  have hnIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
  have hbounds := dyadicScales_bounds hk
  -- Pairwise disjointness of the dyadic blocks Ico (2^j) (2^(j+1))
  have hdisj : Set.PairwiseDisjoint (↑(dyadicScales k) : Set ℕ)
      (fun j => (candPrimes k n).filter (fun p => p ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j))) := by
    intro j1 _ j2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hp1).2
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 * 2 ^ j1 ≤ 2 ^ j2 := by
        rw [mul_comm, ← pow_succ]
        exact Nat.pow_le_pow_right (by decide) hlt
      omega
    · have : 2 * 2 ^ j2 ≤ 2 ^ j1 := by
        rw [mul_comm, ← pow_succ]
        exact Nat.pow_le_pow_right (by decide) hgt
      omega
  have hsub_union :
      (dyadicScales k).biUnion (fun j => (candPrimes k n).filter (fun p => p ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j))) ⊆
        candPrimes k n := by
    intro p hp
    obtain ⟨_, _, hp'⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hp').1
  have hraw_nonneg : ∀ p ∈ candPrimes k n, 0 ≤ rawWeight p := by
    intro p hp
    have hp_ge : k ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hlogp : 3 ≤ Real.log (p : ℝ) :=
      hlogk_ge_3.trans (Real.log_le_log hk_pos (by exact_mod_cast hp_ge))
    unfold rawWeight
    have h1 : 0 ≤ Real.log (Real.log (p : ℝ)) := Real.log_nonneg (by linarith)
    positivity
  have hsum_union :
      (∑ j ∈ dyadicScales k,
        ∑ p ∈ (candPrimes k n).filter (fun p => p ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j)), rawWeight p) ≤
      ∑ p ∈ candPrimes k n, rawWeight p := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_union (fun p hp _ => hraw_nonneg p hp)
  -- Per-scale comparison
  have hper_scale : ∀ j ∈ dyadicScales k,
      (Real.log (Real.log (k : ℝ)) / (6 * Real.log (k : ℝ))) *
        (dyadicTrueMass (2 ^ j) n / ((2 ^ j : ℕ) : ℝ)) ≤
      ∑ p ∈ (candPrimes k n).filter (fun p => p ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j)), rawWeight p := by
    intro j hj
    obtain ⟨_, hj_hi, hk_le⟩ := hbounds j hj
    have hYpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hfilt_eq :
        (candPrimes k n).filter (fun p => p ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j)) =
        ((Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (fun p => p ≤ n)).filter
          (fun p => Nat.Prime p ∧ Nat.Prime (n - p)) := by
      ext p
      simp only [candPrimes, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨⟨_, _⟩, hp⟩, hlo, hhi⟩
        refine ⟨⟨⟨hlo, hhi⟩, ?_⟩, hp⟩
        omega
      · rintro ⟨⟨⟨hlo, hhi⟩, _⟩, hp⟩
        refine ⟨⟨⟨?_, ?_⟩, hp⟩, hlo, hhi⟩ <;> omega
    rw [hfilt_eq]
    have hmass_eq : dyadicTrueMass (2 ^ j) n =
        ∑ p ∈ ((Finset.Ico (2 ^ j) (2 * 2 ^ j)).filter (fun p => p ≤ n)).filter
          (fun p => Nat.Prime p ∧ Nat.Prime (n - p)),
          Real.log (p : ℝ) * Real.log ((n - p : ℕ) : ℝ) := by
      symm
      rw [Finset.sum_filter]
      unfold dyadicTrueMass
      apply Finset.sum_congr rfl
      intro p _
      unfold primeWeight
      by_cases h1 : Nat.Prime p <;> by_cases h2 : Nat.Prime (n - p) <;> simp [h1, h2]
    rw [hmass_eq, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hp1 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have hp_prime := (Finset.mem_filter.mp hp).2.1
    have hq_prime := (Finset.mem_filter.mp hp).2.2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hq_pos : (0 : ℝ) < ((n - p : ℕ) : ℝ) := by exact_mod_cast hq_prime.pos
    have hp_ge_k : k ≤ p := hk_le.trans hp1.1
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hloglogp : Real.log (Real.log (k : ℝ)) ≤ Real.log (Real.log (p : ℝ)) :=
      Real.log_le_log hlogk_pos (Real.log_le_log hk_pos (by exact_mod_cast hp_ge_k))
    have hlogq : Real.log ((n - p : ℕ) : ℝ) ≤ 3 * Real.log (k : ℝ) := by
      have hq_le : ((n - p : ℕ) : ℝ) ≤ (k : ℝ) ^ 3 := by
        have hnat : n - p ≤ k ^ 3 := by
          have : (k + 1) ^ 2 ≤ k ^ 3 := by nlinarith
          omega
        exact_mod_cast hnat
      calc Real.log ((n - p : ℕ) : ℝ) ≤ Real.log ((k : ℝ) ^ 3) := Real.log_le_log hq_pos hq_le
        _ = 3 * Real.log (k : ℝ) := by rw [Real.log_pow]; norm_num
    have hp_le_2Y : (p : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by
      have : p ≤ 2 * 2 ^ j := hp1.2.le
      exact_mod_cast this
    have hloglogp_nn : 0 ≤ Real.log (Real.log (p : ℝ)) := hloglogk_pos.le.trans hloglogp
    unfold rawWeight
    calc (Real.log (Real.log (k : ℝ)) / (6 * Real.log (k : ℝ))) *
            (Real.log (p : ℝ) * Real.log ((n - p : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ))
        ≤ (Real.log (Real.log (p : ℝ)) / (6 * Real.log (k : ℝ))) *
            (Real.log (p : ℝ) * (3 * Real.log (k : ℝ)) / ((2 ^ j : ℕ) : ℝ)) := by
          gcongr
      _ = Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) / (2 * ((2 ^ j : ℕ) : ℝ)) := by
          field_simp
          ring
      _ ≤ Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) / (p : ℝ) :=
          div_le_div_of_nonneg_left (mul_nonneg hlogp_nn (hloglogk_pos.le.trans hloglogp))
            hp_pos hp_le_2Y
  calc (Real.log (Real.log (k : ℝ)) / (6 * Real.log (k : ℝ))) *
          (∑ j ∈ dyadicScales k, dyadicTrueMass (2 ^ j) n / ((2 ^ j : ℕ) : ℝ))
      = ∑ j ∈ dyadicScales k,
          (Real.log (Real.log (k : ℝ)) / (6 * Real.log (k : ℝ))) *
            (dyadicTrueMass (2 ^ j) n / ((2 ^ j : ℕ) : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ dyadicScales k,
          ∑ p ∈ (candPrimes k n).filter (fun p => p ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j)), rawWeight p :=
        Finset.sum_le_sum hper_scale
    _ ≤ ∑ p ∈ candPrimes k n, rawWeight p := hsum_union

/-- Main theorem of Part 1: outside a set of size `O((2k+1) / (log(k^2))^4)`, every even integer
    in `(k^2, (k+1)^2]` has weighted prime-pair reservoir mass at least `c0 * log(log k)`. -/
theorem exists_dyadic_good_window :
    ∃ c0 : ℝ, 0 < c0 ∧ ∃ C : ℝ, 0 < C ∧ ∃ K0 : ℕ, ∀ k : ℕ, K0 ≤ k →
      ((squareEvenWindow k \ dyadicGoodSet c0 k).card : ℝ) ≤
        C * ((2 * (k : ℝ) + 1) / (Real.log ((k ^ 2 : ℕ) : ℝ)) ^ 4) := by
  obtain ⟨K1, hFloor⟩ := dyadic_modelMass_floor
  obtain ⟨Cvar, hCvar, K2, hVar⟩ := dyadic_variance_bound
  refine ⟨1 / 10000, by norm_num, 144 * Cvar, by positivity, max (max K1 K2) (2 ^ 100), ?_⟩
  intro k hk
  have hK1 : K1 ≤ k := (le_max_left K1 K2).trans ((le_max_left _ _).trans hk)
  have hK2 : K2 ≤ k := (le_max_right K1 K2).trans ((le_max_left _ _).trans hk)
  have hk100 : 2 ^ 100 ≤ k := (le_max_right _ _).trans hk
  have hk_ge_100 : 100 ≤ k := by
    have h1 : 2 ^ 7 ≤ 2 ^ 100 := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 100 ≤ 2 ^ 7 := by norm_num
    omega
  have hlogk_ge_3 : 3 ≤ Real.log (k : ℝ) := by
    have h1 : (27 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 27 ≤ k by omega)
    have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 27) h1
    have h3 : Real.log (27 : ℝ) = 3 * Real.log 3 := by
      have : (27 : ℝ) = (3 : ℝ) ^ 3 := by norm_num
      rw [this, Real.log_pow]; norm_num
    linarith [Real.log_three_gt_d9]
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  have hloglogk_pos : 0 < Real.log (Real.log (k : ℝ)) := Real.log_pos (by linarith)
  set S := dyadicScales k
  have hS_card_ge : Real.log (k : ℝ) / 50 ≤ (S.card : ℝ) := dyadicScales_card_ge hk100
  have hS_pos : 0 < (S.card : ℝ) := by linarith
  let bad := squareEvenWindow k \ dyadicGoodSet (1 / 10000) k
  have hbad_sub : bad ⊆ squareEvenWindow k := Finset.sdiff_subset
  let err (j n : ℕ) : ℝ :=
    dyadicTrueMass (2 ^ j) n -
      ThinWindowMinor.modelMass (Finset.Ico (2 ^ j) (2 * 2 ^ j))
        (ThinWindowModel.realWeight ((logScale (2 ^ j)) ^ 28)) n
  -- For every n ∈ bad, (S.card / 144) ≤ ∑ j ∈ S, (err j n / 2^j)^2
  have hbad_pt : ∀ n ∈ bad,
      (S.card : ℝ) / 144 ≤ ∑ j ∈ S, (err j n / ((2 ^ j : ℕ) : ℝ)) ^ 2 := by
    intro n hn
    have hn_win : n ∈ squareEvenWindow k := (Finset.mem_sdiff.mp hn).1
    have hn_not_good : n ∉ dyadicGoodSet (1 / 10000) k := (Finset.mem_sdiff.mp hn).2
    have hraw_lt : (∑ p ∈ candPrimes k n, rawWeight p) < (1 / 10000 : ℝ) * Real.log (Real.log (k : ℝ)) := by
      by_contra hge
      push Not at hge
      exact hn_not_good (Finset.mem_filter.mpr ⟨hn_win, hge⟩)
    have hraw_ge := rawWeight_sum_ge_dyadic hk100 hn_win
    have htrue_lt : (∑ j ∈ S, dyadicTrueMass (2 ^ j) n / ((2 ^ j : ℕ) : ℝ)) < (S.card : ℝ) / 12 := by
      by_contra hge
      push Not at hge
      have h1 : (Real.log (Real.log (k : ℝ)) / (6 * Real.log (k : ℝ))) * ((S.card : ℝ) / 12) ≤
          ∑ p ∈ candPrimes k n, rawWeight p :=
        (mul_le_mul_of_nonneg_left hge (by positivity)).trans hraw_ge
      have h2 : (1 / 10000 : ℝ) * Real.log (Real.log (k : ℝ)) ≤
          (Real.log (Real.log (k : ℝ)) / (6 * Real.log (k : ℝ))) * ((S.card : ℝ) / 12) := by
        have h3 : (Real.log (Real.log (k : ℝ)) / (6 * Real.log (k : ℝ))) *
            ((Real.log (k : ℝ) / 50) / 12) = (1 / 3600 : ℝ) * Real.log (Real.log (k : ℝ)) := by
          field_simp; ring
        have h4 : (Real.log (Real.log (k : ℝ)) / (6 * Real.log (k : ℝ))) *
            ((Real.log (k : ℝ) / 50) / 12) ≤
            (Real.log (Real.log (k : ℝ)) / (6 * Real.log (k : ℝ))) * ((S.card : ℝ) / 12) := by
          gcongr
        linarith
      linarith
    have hmodel_ge : (S.card : ℝ) / 6 ≤
        ∑ j ∈ S, ThinWindowMinor.modelMass (Finset.Ico (2 ^ j) (2 * 2 ^ j))
          (ThinWindowModel.realWeight ((logScale (2 ^ j)) ^ 28)) n / ((2 ^ j : ℕ) : ℝ) := by
      calc (S.card : ℝ) / 6 = ∑ _j ∈ S, (1 / 6 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ j ∈ S, ThinWindowMinor.modelMass (Finset.Ico (2 ^ j) (2 * 2 ^ j))
              (ThinWindowModel.realWeight ((logScale (2 ^ j)) ^ 28)) n / ((2 ^ j : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro j hj
            obtain ⟨hj_lo, hj_hi, _⟩ := dyadicScales_bounds hk100 j hj
            have hf := hFloor k hK1 n hn_win (2 ^ j) hj_lo hj_hi
            dsimp only at hf
            have hYp : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
            rw [div_le_div_iff₀ (by norm_num) hYp]
            linarith
    have hdiff_ge : (S.card : ℝ) / 12 ≤ ∑ j ∈ S, |err j n / ((2 ^ j : ℕ) : ℝ)| := by
      have h1 : (S.card : ℝ) / 12 ≤
          ∑ j ∈ S, -(err j n / ((2 ^ j : ℕ) : ℝ)) := by
        have hsum_neg : (∑ j ∈ S, -(err j n / ((2 ^ j : ℕ) : ℝ))) =
            (∑ j ∈ S, ThinWindowMinor.modelMass (Finset.Ico (2 ^ j) (2 * 2 ^ j))
              (ThinWindowModel.realWeight ((logScale (2 ^ j)) ^ 28)) n / ((2 ^ j : ℕ) : ℝ)) -
            (∑ j ∈ S, dyadicTrueMass (2 ^ j) n / ((2 ^ j : ℕ) : ℝ)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          dsimp [err]
          ring
        rw [hsum_neg]
        linarith
      exact h1.trans (Finset.sum_le_sum (fun j _ => neg_le_abs _))
    have hcs : (∑ j ∈ S, |err j n / ((2 ^ j : ℕ) : ℝ)|) ^ 2 ≤
        (S.card : ℝ) * ∑ j ∈ S, (err j n / ((2 ^ j : ℕ) : ℝ)) ^ 2 := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := S)
        (f := fun j => |err j n / ((2 ^ j : ℕ) : ℝ)|)
      simpa only [sq_abs] using h1
    have hsq := pow_le_pow_left₀ (by positivity) hdiff_ge 2
    have hcomb : ((S.card : ℝ) / 12) ^ 2 ≤
        (S.card : ℝ) * ∑ j ∈ S, (err j n / ((2 ^ j : ℕ) : ℝ)) ^ 2 := hsq.trans hcs
    have hdiv : ((S.card : ℝ) / 12) ^ 2 = (S.card : ℝ) * ((S.card : ℝ) / 144) := by ring
    rw [hdiv] at hcomb
    exact le_of_mul_le_mul_left hcomb hS_pos
  -- Sum over n ∈ bad, swap sums, and apply dyadic_variance_bound
  have htotal : (bad.card : ℝ) * ((S.card : ℝ) / 144) ≤
      (S.card : ℝ) * (Cvar * ((2 * (k : ℝ) + 1) / (Real.log ((k ^ 2 : ℕ) : ℝ)) ^ 4)) := by
    calc (bad.card : ℝ) * ((S.card : ℝ) / 144)
        = ∑ _n ∈ bad, ((S.card : ℝ) / 144) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ bad, ∑ j ∈ S, (err j n / ((2 ^ j : ℕ) : ℝ)) ^ 2 := Finset.sum_le_sum hbad_pt
      _ ≤ ∑ n ∈ squareEvenWindow k, ∑ j ∈ S, (err j n / ((2 ^ j : ℕ) : ℝ)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hbad_sub (fun _ _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      _ = ∑ j ∈ S, ∑ n ∈ squareEvenWindow k, (err j n / ((2 ^ j : ℕ) : ℝ)) ^ 2 := Finset.sum_comm
      _ ≤ ∑ _j ∈ S, (Cvar * ((2 * (k : ℝ) + 1) / (Real.log ((k ^ 2 : ℕ) : ℝ)) ^ 4)) := by
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨hj_lo, hj_hi, _⟩ := dyadicScales_bounds hk100 j hj
          have hv := hVar k hK2 (2 ^ j) hj_lo hj_hi
          dsimp only at hv
          have hYp : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
          have heq : (∑ n ∈ squareEvenWindow k, (err j n / ((2 ^ j : ℕ) : ℝ)) ^ 2) =
              (∑ n ∈ squareEvenWindow k, (err j n) ^ 2) / ((2 ^ j : ℕ) : ℝ) ^ 2 := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro n _
            rw [div_pow]
          rw [heq]
          rw [div_le_iff₀ (sq_pos_of_pos hYp)]
          exact hv.trans_eq (by ring)
      _ = (S.card : ℝ) * (Cvar * ((2 * (k : ℝ) + 1) / (Real.log ((k ^ 2 : ℕ) : ℝ)) ^ 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcancel : (S.card : ℝ) * ((bad.card : ℝ) / 144) ≤
      (S.card : ℝ) * (Cvar * ((2 * (k : ℝ) + 1) / (Real.log ((k ^ 2 : ℕ) : ℝ)) ^ 4)) := by
    have heq : (bad.card : ℝ) * ((S.card : ℝ) / 144) = (S.card : ℝ) * ((bad.card : ℝ) / 144) := by ring
    rwa [← heq]
  have hfinal := le_of_mul_le_mul_left hcancel hS_pos
  linarith

end FinalAssembly


end Part1
end Part1Sec

section Part2Sec
namespace Part2
open scoped BigOperators

/-! ## Section 1: Elementary Analytic and Prime-Counting Helpers -/

lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa hfga
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ihs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga ihs hfs hga

lemma one_le_prod_real {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, (1 : ℝ) ≤ f i) :
    (1 : ℝ) ≤ ∏ i ∈ s, f i := by
  have h1 : (1 : ℝ) = ∏ _i ∈ s, (1 : ℝ) := by simp
  rw [h1]
  exact prod_le_prod_nonneg (fun _ _ => zero_le_one) hf

lemma singularFactor_factor_ge_one {p : ℕ} (hp : 2 < p) :
    (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by
    have : (3 : ℕ) ≤ p := hp
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
    linarith
  rw [le_div_iff₀ hp2]
  linarith

lemma singularFactor_ge_one (d : ℕ) : (1 : ℝ) ≤ singularFactor d := by
  unfold singularFactor
  exact one_le_prod_real fun p hp =>
    singularFactor_factor_ge_one (Finset.mem_filter.mp hp).2

lemma singularFactor_pos (d : ℕ) : (0 : ℝ) < singularFactor d :=
  lt_of_lt_of_le zero_lt_one (singularFactor_ge_one d)

lemma harmonic_lower_bound (M : ℕ) :
    Real.log ((M : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
      simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hstep : Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      rw [← Real.log_div hm2.ne' hm1.ne']
      have hdiv : ((m : ℝ) + 2) / ((m : ℝ) + 1) = 1 + 1 / ((m : ℝ) + 1) := by
        field_simp
        ring
      rw [hdiv]
      have hpos : (0 : ℝ) < 1 + 1 / ((m : ℝ) + 1) := by positivity
      linarith [Real.log_le_sub_one_of_pos hpos]
    have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    push_cast
    linarith

lemma harmonic_upper_bound (J : ℕ) (hJ : 1 ≤ J) :
    ∑ j ∈ Finset.Icc 2 J, (1 : ℝ) / (j : ℝ) ≤ Real.log (J : ℝ) := by
  induction J, hJ using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 2 m := by
      simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hstep : (1 : ℝ) / ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
      rw [← Real.log_div hm1pos.ne' hmpos.ne']
      have hratio : (0 : ℝ) < (m : ℝ) / ((m : ℝ) + 1) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hratio
      have hneg : Real.log ((m : ℝ) / ((m : ℝ) + 1)) = -Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
        rw [Real.log_div hmpos.ne' hm1pos.ne', Real.log_div hm1pos.ne' hmpos.ne']
        ring
      have hsub : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by
        field_simp
        ring
      linarith
    push_cast
    linarith

lemma inv_sq_sum_le (a b : ℕ) (ha : 2 ≤ a) :
    ∑ j ∈ Finset.Icc a b, (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 1 / ((a : ℝ) - 1) := by
  have hterm : ∀ j ∈ Finset.Icc a b,
      (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 1 / ((j : ℝ) - 1) - 1 / (j : ℝ) := by
    intro j hj
    have hj2 : (2 : ℝ) ≤ (j : ℝ) := by
      exact_mod_cast (le_trans ha (Finset.mem_Icc.mp hj).1)
    have hjm1 : (0 : ℝ) < (j : ℝ) - 1 := by linarith
    have hjpos : (0 : ℝ) < (j : ℝ) := by linarith
    have hdiff : 1 / ((j : ℝ) - 1) - 1 / (j : ℝ) = 1 / (((j : ℝ) - 1) * (j : ℝ)) := by
      field_simp
      ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  calc
    ∑ j ∈ Finset.Icc a b, (1 : ℝ) / ((j : ℝ) ^ 2)
      ≤ ∑ j ∈ Finset.Icc a b, (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) :=
        Finset.sum_le_sum hterm
    _ ≤ 1 / ((a : ℝ) - 1) := by
        by_cases hab : a ≤ b
        · have htele : ∀ n : ℕ, a ≤ n →
              ∑ j ∈ Finset.Icc a n, (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) =
                1 / ((a : ℝ) - 1) - 1 / (n : ℝ) := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base => simp
            | succ m hm ihm =>
              have hIcc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
                ext x
                simp only [Finset.mem_Icc, Finset.mem_insert]
                omega
              have hnm : m + 1 ∉ Finset.Icc a m := by simp
              rw [hIcc, Finset.sum_insert hnm, ihm]
              push_cast
              ring
          rw [htele b hab]
          have hbpos : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
          linarith
        · have hempty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
          rw [hempty, Finset.sum_empty]
          have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
          have : (0 : ℝ) < (a : ℝ) - 1 := by linarith
          positivity

lemma inv_mul_sub_two_sum_le (M y : ℕ) (hM : 3 ≤ M) :
    ∑ n ∈ Finset.Icc M y, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 2)) ≤ 1 / ((M : ℝ) - 2) := by
  have hterm : ∀ n ∈ Finset.Icc M y,
      (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 2)) ≤ 1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1) := by
    intro n hn
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans hM (Finset.mem_Icc.mp hn).1)
    have hnm2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hdiff : 1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1) = 1 / (((n : ℝ) - 2) * ((n : ℝ) - 1)) := by
      field_simp
      ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  calc
    ∑ n ∈ Finset.Icc M y, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 2))
      ≤ ∑ n ∈ Finset.Icc M y, (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) :=
        Finset.sum_le_sum hterm
    _ ≤ 1 / ((M : ℝ) - 2) := by
        by_cases hMy : M ≤ y
        · have htele : ∀ k : ℕ, M ≤ k →
              ∑ n ∈ Finset.Icc M k, (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) =
                1 / ((M : ℝ) - 2) - 1 / ((k : ℝ) - 1) := by
            intro k hk
            induction k, hk using Nat.le_induction with
            | base => simp
            | succ m hm ihm =>
              have hIcc : Finset.Icc M (m + 1) = insert (m + 1) (Finset.Icc M m) := by
                ext x
                simp only [Finset.mem_Icc, Finset.mem_insert]
                omega
              have hnm : m + 1 ∉ Finset.Icc M m := by simp
              rw [hIcc, Finset.sum_insert hnm, ihm]
              push_cast
              ring
          rw [htele y hMy]
          have hy3 : (3 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (le_trans hM hMy)
          have : (0 : ℝ) < (y : ℝ) - 1 := by linarith
          have : (0 : ℝ) ≤ 1 / ((y : ℝ) - 1) := by positivity
          linarith
        · have hempty : Finset.Icc M y = ∅ := Finset.Icc_eq_empty hMy
          rw [hempty, Finset.sum_empty]
          have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          have : (0 : ℝ) < (M : ℝ) - 2 := by linarith
          positivity

lemma prime_dvd_choose_middle {p a b : ℕ} (hp : Nat.Prime p)
    (ha : a < p) (hb : b < p) (hab : p ≤ a + b) :
    p ∣ Nat.choose (a + b) a := by
  have hmul : Nat.choose (a + b) a * (a.factorial * b.factorial) = (a + b).factorial := by
    have h := Nat.add_choose_mul_factorial_mul_factorial b a
    rw [add_comm b a] at h
    calc
      Nat.choose (a + b) a * (a.factorial * b.factorial)
        = Nat.choose (a + b) a * b.factorial * a.factorial := by ring
      _ = (a + b).factorial := h
  have hdvd_tot : p ∣ (a + b).factorial := hp.dvd_factorial.mpr hab
  rw [← hmul] at hdvd_tot
  have hna : ¬ p ∣ a.factorial := fun h => absurd (hp.dvd_factorial.mp h) (not_le.mpr ha)
  have hnb : ¬ p ∣ b.factorial := fun h => absurd (hp.dvd_factorial.mp h) (not_le.mpr hb)
  have hnab : ¬ p ∣ a.factorial * b.factorial := by
    intro h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact hna h1
    · exact hnb h2
  rcases hp.dvd_mul.mp hdvd_tot with h1 | h2
  · exact h1
  · exact absurd h2 hnab

lemma prod_primes_dvd_of_forall_dvd {S : Finset ℕ} {N : ℕ}
    (hprime : ∀ p ∈ S, Nat.Prime p) (hdvd : ∀ p ∈ S, p ∣ N) :
    (∏ p ∈ S, p) ∣ N := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp : Nat.Prime p := hprime p (Finset.mem_insert_self p s)
    have hpdvd : p ∣ N := hdvd p (Finset.mem_insert_self p s)
    have hsdvd : (∏ q ∈ s, q) ∣ N :=
      ih (fun q hq => hprime q (Finset.mem_insert_of_mem hq))
        (fun q hq => hdvd q (Finset.mem_insert_of_mem hq))
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqprime : Nat.Prime q := hprime q (Finset.mem_insert_of_mem hq)
      have hne : p ≠ q := fun heq => hps (heq ▸ hq)
      exact (Nat.coprime_primes hp hqprime).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd hpdvd hsdvd

lemma choose_two_mul_add_one_le_four_pow (m : ℕ) :
    Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
  have hsum := Nat.sum_range_choose (2 * m + 1)
  have hmem1 : m ∈ Finset.range (2 * m + 2) := by
    simp only [Finset.mem_range]
    omega
  have hmem2 : m + 1 ∈ Finset.range (2 * m + 2) := by
    simp only [Finset.mem_range]
    omega
  have hne : m ≠ m + 1 := by omega
  have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hmem1
    · exact hmem2
  have hle := Finset.sum_le_sum_of_subset (f := fun i => Nat.choose (2 * m + 1) i) hsub
  rw [Finset.sum_pair hne] at hle
  have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
    have h := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
    have hsubeq : 2 * m + 1 - m = m + 1 := by omega
    rw [hsubeq] at h
    exact h
  rw [hsym, hsum] at hle
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  omega

lemma primorial_le_four_pow (y : ℕ) :
    ∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, p ≤ 4 ^ y := by
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    match y with
    | 0 => simp
    | 1 => decide
    | 2 =>
      have hset : (Finset.Icc 1 2).filter Nat.Prime = {2} := by decide
      rw [hset]
      norm_num
    | y + 3 =>
      by_cases heven : Even (y + 3)
      · have hnotprime : ¬ Nat.Prime (y + 3) := by
          rcases heven with ⟨m, hm⟩
          intro hp
          have h2 : 2 ∣ y + 3 := ⟨m, by omega⟩
          rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
        have hEq : (Finset.Icc 1 (y + 3)).filter Nat.Prime =
            (Finset.Icc 1 (y + 2)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            by_contra hgt
            have : p = y + 3 := by omega
            exact hnotprime (this ▸ hp)
          · rintro ⟨⟨h1, h2⟩, hp⟩
            exact ⟨⟨h1, by omega⟩, hp⟩
        rw [hEq]
        calc
          ∏ p ∈ (Finset.Icc 1 (y + 2)).filter Nat.Prime, p
            ≤ 4 ^ (y + 2) := ih (y + 2) (by omega)
          _ ≤ 4 ^ (y + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      · obtain ⟨m, hm⟩ : ∃ m, y + 3 = 2 * m + 1 := by
          rw [Nat.not_even_iff_odd] at heven
          exact heven
        have hm1 : 1 ≤ m := by omega
        have hsplit : (Finset.Icc 1 (2 * m + 1)).filter Nat.Prime =
            ((Finset.Icc 1 (m + 1)).filter Nat.Prime) ∪
              ((Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime) := by
          ext p
          by_cases hp : Nat.Prime p
          · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, hp, and_true]
            omega
          · simp [hp]
        have hdisj : Disjoint ((Finset.Icc 1 (m + 1)).filter Nat.Prime)
            ((Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2
          omega
        rw [hm, hsplit, Finset.prod_union hdisj]
        have hleft : ∏ p ∈ (Finset.Icc 1 (m + 1)).filter Nat.Prime, p ≤ 4 ^ (m + 1) :=
          ih (m + 1) (by omega)
        have hright_dvd :
            (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p) ∣
              Nat.choose (2 * m + 1) m := by
          refine prod_primes_dvd_of_forall_dvd (fun p hp => (Finset.mem_filter.mp hp).2) ?_
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hIoc, hprime⟩
          rcases Finset.mem_Ioc.mp hIoc with ⟨hlo, hhi⟩
          have hsum : m + (m + 1) = 2 * m + 1 := by omega
          rw [← hsum]
          exact prime_dvd_choose_middle hprime (by omega) (by omega) (by omega)
        have hchoose_pos : 0 < Nat.choose (2 * m + 1) m :=
          Nat.choose_pos (by omega)
        have hright : ∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p ≤ 4 ^ m :=
          le_trans (Nat.le_of_dvd hchoose_pos hright_dvd)
            (choose_two_mul_add_one_le_four_pow m)
        calc
          (∏ p ∈ (Finset.Icc 1 (m + 1)).filter Nat.Prime, p) *
              (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p)
            ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul hleft hright
          _ = 4 ^ (2 * m + 1) := by rw [← pow_add]; ring_nf

lemma chebyshev_dyadic_prime_count (j : ℕ) (_hj : 1 ≤ j) :
    j * ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card ≤ 2 ^ (j + 1) := by
  set S := (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
  set m := 2 ^ j
  have h2m : 2 ^ (j + 1) = m + m := by
    simp only [m, pow_succ]
    ring
  have hdvd : (∏ p ∈ S, p) ∣ Nat.choose (m + m) m := by
    refine prod_primes_dvd_of_forall_dvd (fun p hp => (Finset.mem_filter.mp hp).2) ?_
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hIoc, hprime⟩
    rcases Finset.mem_Ioc.mp hIoc with ⟨hlo, hhi⟩
    exact prime_dvd_choose_middle hprime hlo hlo (h2m ▸ hhi)
  have hm_pos : 0 < m := by positivity
  have hchoose_le : Nat.choose (m + m) m ≤ 2 ^ (m + m) := by
    have hsum := Nat.sum_range_choose (m + m)
    rw [← hsum]
    exact Finset.single_le_sum (f := fun i => Nat.choose (m + m) i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hprod_le : ∏ p ∈ S, p ≤ 2 ^ (2 ^ (j + 1)) := by
    have hpos : 0 < Nat.choose (m + m) m := Nat.choose_pos (by omega)
    calc
      ∏ p ∈ S, p ≤ Nat.choose (m + m) m := Nat.le_of_dvd hpos hdvd
      _ ≤ 2 ^ (m + m) := hchoose_le
      _ = 2 ^ (2 ^ (j + 1)) := by rw [h2m]
  have hprod_ge : (2 ^ j) ^ S.card ≤ ∏ p ∈ S, p := by
    calc
      (2 ^ j) ^ S.card = ∏ _p ∈ S, (2 ^ j) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod fun p hp => le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have hpow : 2 ^ (j * S.card) ≤ 2 ^ (2 ^ (j + 1)) := by
    rw [pow_mul]
    exact le_trans hprod_ge hprod_le
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow

lemma prime_recip_sub_two_sum_le (X : ℕ) (hX : 4 ≤ X) :
    ∑ p ∈ (Finset.Icc 3 X).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 2) ≤
      5 + 4 * Real.log ((Nat.log 2 X : ℝ) + 1) := by
  set J := Nat.log 2 X
  have hJ2 : 2 ≤ J := by
    have hle : 2 ^ 2 ≤ X := by omega
    exact Nat.le_log_of_pow_le (by norm_num) hle
  have hcover : (Finset.Icc 3 X).filter Nat.Prime ⊆
      insert 3 ((Finset.Icc 2 J).biUnion fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hIcc, hprime⟩
    rcases Finset.mem_Icc.mp hIcc with ⟨h3, hpX⟩
    by_cases hp3 : p = 3
    · exact Finset.mem_insert.mpr (Or.inl hp3)
    · apply Finset.mem_insert.mpr
      right
      have hp5 : 5 ≤ p := by
        have h4 : p ≠ 4 := by
          intro h4
          rw [h4] at hprime
          norm_num at hprime
        omega
      refine Finset.mem_biUnion.mpr ⟨Nat.log 2 p, ?_, ?_⟩
      · refine Finset.mem_Icc.mpr ⟨?_, Nat.log_mono_right hpX⟩
        exact Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 2 ≤ p)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hprime⟩
        · have hle := Nat.pow_log_le_self 2 (by omega : p ≠ 0)
          have hne : 2 ^ Nat.log 2 p ≠ p := by
            intro heq
            have h2dvd : 2 ∣ p := by
              rw [← heq]
              have hlogpos : 1 ≤ Nat.log 2 p :=
                Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ p)
              exact dvd_pow_self 2 (by omega)
            rcases hprime.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
          omega
        · exact le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) p)
  have hnonneg : ∀ p ∈ insert 3 ((Finset.Icc 2 J).biUnion fun j =>
      (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime),
      (0 : ℝ) ≤ 1 / ((p : ℝ) - 2) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hmem
    · norm_num
    · rcases Finset.mem_biUnion.mp hmem with ⟨j, hj, hpj⟩
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hgt : 2 ^ j < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpj).1).1
      have hp4 : 4 < p := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num : 0 < 2) hj2) hgt
      have hpR : (4 : ℝ) < (p : ℝ) := by exact_mod_cast hp4
      have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      positivity
  have hblock : ∀ j ∈ Finset.Icc 2 J,
      ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 2) ≤
        4 / (j : ℝ) := by
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj1 : 1 ≤ j := by omega
    set S := (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
    have hterm : ∀ p ∈ S, (1 : ℝ) / ((p : ℝ) - 2) ≤ 1 / (2 ^ (j - 1) : ℝ) := by
      intro p hp
      have hgt : 2 ^ j < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have h2j : 4 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num : 0 < 2) hj2
      have hhalf : 2 ^ (j - 1) * 2 = 2 ^ j := by
        rw [← pow_succ, Nat.sub_add_cancel hj1]
      have hsub : 2 ^ (j - 1) ≤ p - 2 := by omega
      have hsubR : (2 ^ (j - 1) : ℝ) ≤ (p : ℝ) - 2 := by
        have hp2 : 2 ≤ p := by omega
        have : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := Nat.cast_sub hp2
        rw [← this]
        exact_mod_cast hsub
      exact one_div_le_one_div_of_le (by positivity) hsubR
    calc
      ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 2)
        ≤ ∑ _p ∈ S, (1 : ℝ) / (2 ^ (j - 1) : ℝ) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) / (2 ^ (j - 1) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ 4 / (j : ℝ) := by
          have hcheb : (j : ℝ) * (S.card : ℝ) ≤ (2 ^ (j + 1) : ℝ) := by
            exact_mod_cast chebyshev_dyadic_prime_count j hj1
          have hpow : (2 ^ (j + 1) : ℝ) = 4 * (2 ^ (j - 1) : ℝ) := by
            have : j + 1 = (j - 1) + 2 := by omega
            rw [this, pow_add]
            ring
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
  have hpair : ((Finset.Icc 2 J : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro j1 _ j2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1 with ⟨h1lo, h1hi⟩
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1 with ⟨h2lo, h2hi⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (j1 + 1) ≤ 2 ^ j2 := Nat.pow_le_pow_right (by norm_num : 0 < 2) hlt
      omega
    · have : 2 ^ (j2 + 1) ≤ 2 ^ j1 := Nat.pow_le_pow_right (by norm_num : 0 < 2) hgt
      omega
  calc
    ∑ p ∈ (Finset.Icc 3 X).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 2)
      ≤ ∑ p ∈ insert 3 ((Finset.Icc 2 J).biUnion fun j =>
          (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime), (1 : ℝ) / ((p : ℝ) - 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun p hp _ => hnonneg p hp)
    _ ≤ 1 + ∑ p ∈ (Finset.Icc 2 J).biUnion (fun j =>
            (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime),
            (1 : ℝ) / ((p : ℝ) - 2) := by
        by_cases h3in : 3 ∈ (Finset.Icc 2 J).biUnion (fun j =>
            (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime)
        · rw [Finset.insert_eq_of_mem h3in]
          linarith
        · rw [Finset.sum_insert h3in]
          norm_num
    _ = 1 + ∑ j ∈ Finset.Icc 2 J,
          ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime,
            (1 : ℝ) / ((p : ℝ) - 2) := by
        rw [Finset.sum_biUnion hpair]
    _ ≤ 1 + ∑ j ∈ Finset.Icc 2 J, (4 : ℝ) / (j : ℝ) := by
        linarith [Finset.sum_le_sum hblock]
    _ = 1 + 4 * ∑ j ∈ Finset.Icc 2 J, (1 : ℝ) / (j : ℝ) := by
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ 1 + 4 * Real.log (J : ℝ) := by
        linarith [harmonic_upper_bound J (by omega)]
    _ ≤ 5 + 4 * Real.log ((J : ℝ) + 1) := by
        have hlog : Real.log (J : ℝ) ≤ Real.log ((J : ℝ) + 1) :=
          Real.log_le_log (by positivity) (by linarith)
        linarith

/-! ## Section 2: Exponential Cubic Moment of `singularFactor` -/

noncomputable def smallPrimeSum (y n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors.filter (fun p => 2 < p ∧ p ≤ y), (1 : ℝ) / ((p : ℝ) - 2)

lemma singularFactor_le_exp_split {k n : ℕ} (hk : 2 ^ 40 ≤ k)
    (hn1 : 1 ≤ n) (hnb : n ≤ (k + 1) ^ 2) :
    singularFactor n ≤ Real.exp 18 * Real.exp (smallPrimeSum (Nat.log 2 k / 4) n) := by
  set y := Nat.log 2 k / 4
  have hlogk : 40 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) hk
  have hy10 : 10 ≤ y := by omega
  have hsplit : n.primeFactors.filter (fun p => 2 < p) =
      (n.primeFactors.filter (fun p => 2 < p ∧ p ≤ y)) ∪
        (n.primeFactors.filter (fun p => y < p)) := by
    ext p
    by_cases hp : p ∈ n.primeFactors
    · simp only [Finset.mem_union, Finset.mem_filter, hp, true_and]
      omega
    · simp [hp]
  have hdisj : Disjoint (n.primeFactors.filter (fun p => 2 < p ∧ p ≤ y))
      (n.primeFactors.filter (fun p => y < p)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  have hfac_exp : ∀ p : ℕ, 2 < p →
      ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ Real.exp ((1 : ℝ) / ((p : ℝ) - 2)) := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hpos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    have heq : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 / ((p : ℝ) - 2) + 1 := by
      field_simp
      ring
    rw [heq]
    exact Real.add_one_le_exp (1 / ((p : ℝ) - 2))
  have hsmall :
      ∏ p ∈ n.primeFactors.filter (fun p => 2 < p ∧ p ≤ y), ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
        Real.exp (smallPrimeSum y n) := by
    unfold smallPrimeSum
    rw [Real.exp_sum]
    refine prod_le_prod_nonneg (fun p hp => ?_) (fun p hp => hfac_exp p (Finset.mem_filter.mp hp).2.1)
    exact le_trans zero_le_one (singularFactor_factor_ge_one (Finset.mem_filter.mp hp).2.1)
  set L := n.primeFactors.filter (fun p => y < p)
  have hLcard : L.card ≤ 9 * y := by
    have hprod_dvd : (∏ p ∈ L, p) ∣ n := by
      refine prod_primes_dvd_of_forall_dvd ?_ ?_
      · intro p hp
        exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      · intro p hp
        exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hprod_le : ∏ p ∈ L, p ≤ n := Nat.le_of_dvd (by omega) hprod_dvd
    have h2pow_le : 2 ^ L.card ≤ ∏ p ∈ L, p := by
      calc
        2 ^ L.card = ∏ _p ∈ L, 2 := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ L, p := Finset.prod_le_prod fun p hp =>
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
    have hk_lt : k < 2 ^ (4 * y + 4) := by
      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
      have hexp : Nat.log 2 k + 1 ≤ 4 * y + 4 := by omega
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hexp)
    have hn_le : n ≤ 2 ^ (9 * y) := by
      have hk1 : k + 1 ≤ 2 ^ (4 * y + 4) := hk_lt
      calc
        n ≤ (k + 1) ^ 2 := hnb
        _ ≤ (2 ^ (4 * y + 4)) ^ 2 := Nat.pow_le_pow_left hk1 2
        _ = 2 ^ (8 * y + 8) := by rw [← pow_mul]; ring_nf
        _ ≤ 2 ^ (9 * y) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2le : 2 ^ L.card ≤ 2 ^ (9 * y) := le_trans (le_trans h2pow_le hprod_le) hn_le
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2le
  have hlarge :
      ∏ p ∈ L, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ Real.exp 18 := by
    calc
      ∏ p ∈ L, ((p : ℝ) - 1) / ((p : ℝ) - 2)
        ≤ ∏ p ∈ L, Real.exp ((1 : ℝ) / ((p : ℝ) - 2)) := by
          refine prod_le_prod_nonneg (fun p hp => ?_) (fun p hp => ?_)
          · have hp2 : 2 < p := by
              have : y < p := (Finset.mem_filter.mp hp).2
              omega
            exact le_trans zero_le_one (singularFactor_factor_ge_one hp2)
          · have hp2 : 2 < p := by
              have : y < p := (Finset.mem_filter.mp hp).2
              omega
            exact hfac_exp p hp2
      _ = Real.exp (∑ p ∈ L, (1 : ℝ) / ((p : ℝ) - 2)) := by rw [Real.exp_sum]
      _ ≤ Real.exp 18 := by
          apply Real.exp_le_exp.mpr
          have hyR : (10 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy10
          have hterm : ∀ p ∈ L, (1 : ℝ) / ((p : ℝ) - 2) ≤ 2 / (y : ℝ) := by
            intro p hp
            have hpy : y + 1 ≤ p := (Finset.mem_filter.mp hp).2
            have hpyR : (y : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hpy
            rw [div_le_div_iff₀ (by linarith) (by linarith)]
            linarith
          calc
            ∑ p ∈ L, (1 : ℝ) / ((p : ℝ) - 2)
              ≤ ∑ _p ∈ L, (2 : ℝ) / (y : ℝ) := Finset.sum_le_sum hterm
            _ = (L.card : ℝ) * (2 / (y : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (9 * (y : ℝ)) * (2 / (y : ℝ)) := by
                have hcardR : (L.card : ℝ) ≤ 9 * (y : ℝ) := by exact_mod_cast hLcard
                have hpos : (0 : ℝ) ≤ 2 / (y : ℝ) := by positivity
                exact mul_le_mul_of_nonneg_right hcardR hpos
            _ = 18 := by field_simp; ring
  unfold singularFactor
  rw [hsplit, Finset.prod_union hdisj, mul_comm]
  exact mul_le_mul hlarge hsmall
    (Finset.prod_nonneg fun p hp =>
      le_trans zero_le_one (singularFactor_factor_ge_one (Finset.mem_filter.mp hp).2.1))
    (Real.exp_nonneg _)

lemma count_multiples_Ioc_le (a b m : ℕ) (hm : 0 < m) :
    ((Finset.Ioc a b).filter (fun n => m ∣ n)).card ≤ (b - a) / m + 1 := by
  by_cases hab : a ≤ b
  · have hmap : (Finset.Ioc a b).filter (fun n => m ∣ n) ⊆
        (Finset.Ioc (a / m) (b / m)).image (fun q => q * m) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hIoc, hdvd⟩
      rcases Finset.mem_Ioc.mp hIoc with ⟨han, hnb⟩
      rcases hdvd with ⟨q, rfl⟩
      refine Finset.mem_image.mpr ⟨q, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, mul_comm q m⟩
      · exact (Nat.div_lt_iff_lt_mul hm).mpr (by rw [mul_comm]; exact han)
      · exact (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact hnb)
    have hcard : ((Finset.Ioc a b).filter (fun n => m ∣ n)).card ≤ b / m - a / m := by
      calc
        ((Finset.Ioc a b).filter (fun n => m ∣ n)).card
          ≤ ((Finset.Ioc (a / m) (b / m)).image (fun q => q * m)).card :=
            Finset.card_le_card hmap
        _ ≤ (Finset.Ioc (a / m) (b / m)).card := Finset.card_image_le
        _ = b / m - a / m := Nat.card_Ioc (a / m) (b / m)
    have hdiv : b / m ≤ a / m + (b - a) / m + 1 := by
      have h1 : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
      have h2 : a = m * (a / m) + Nat.mod a m := (Nat.div_add_mod a m).symm
      have h3 : b - a = m * ((b - a) / m) + Nat.mod (b - a) m := (Nat.div_add_mod (b - a) m).symm
      have hmod1 : Nat.mod a m < m := Nat.mod_lt a hm
      have hmod2 : Nat.mod (b - a) m < m := Nat.mod_lt (b - a) hm
      have hbound : b < m * (a / m + (b - a) / m + 2) := by
        calc
          b = m * (a / m) + Nat.mod a m + (m * ((b - a) / m) + Nat.mod (b - a) m) := by omega
          _ < m * (a / m) + m + (m * ((b - a) / m) + m) := by omega
          _ = m * (a / m + (b - a) / m + 2) := by ring
      have hlt : b / m < a / m + (b - a) / m + 2 := (Nat.div_lt_iff_lt_mul hm).mpr (by linarith)
      exact Nat.le_of_lt_succ hlt
    exact le_trans hcard (Nat.sub_le_of_le_add (by linarith))
  · have : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    simp [this]

lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h1mx : 0 < 1 - x := by linarith
  have hexp_neg : 1 - x ≤ Real.exp (-x) := by
    have h := Real.add_one_le_exp (-x)
    linarith
  have hexp_le : Real.exp x ≤ 1 / (1 - x) := by
    rw [le_div_iff₀ h1mx]
    calc
      Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_left hexp_neg (Real.exp_nonneg x)
      _ = 1 := by rw [← Real.exp_add]; simp
  have hrat : 1 / (1 - x) - 1 ≤ 2 * x := by
    have heq : 1 / (1 - x) - 1 = x / (1 - x) := by
      field_simp
      ring
    rw [heq, div_le_iff₀ h1mx]
    nlinarith
  linarith

lemma exp_moment_smallPrimeSum_le {k a b : ℕ} (hk : 2 ^ 40 ≤ k)
    (hba : 2 * k ≤ b - a) {t : ℝ} (ht : 4 ≤ t) :
    ∑ n ∈ Finset.Ioc a b, Real.exp (t * smallPrimeSum (Nat.log 2 k / 4) n) ≤
      2 * ((b - a : ℕ) : ℝ) *
        Real.exp (1 + t * (5 + 4 * Real.log ((Nat.log 2 (⌊2 * t⌋₊ + 2) : ℝ) + 1))) := by
  set y := Nat.log 2 k / 4
  set Py := (Finset.Icc 3 y).filter Nat.Prime
  set f : ℕ → ℝ := fun p => Real.exp (t / ((p : ℝ) - 2)) - 1
  have hf_nonneg : ∀ p ∈ Py, 0 ≤ f p := by
    intro p hp
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hpos : (0 : ℝ) ≤ t / ((p : ℝ) - 2) := by
      have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      positivity
    linarith [Real.one_le_exp hpos]
  have hprim_le : ∏ p ∈ Py, p ≤ b - a := by
    have hsub : Py ⊆ (Finset.Icc 1 y).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hIcc, hprime⟩
      rcases Finset.mem_Icc.mp hIcc with ⟨h3, hy⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hy⟩, hprime⟩
    have h1 : ∏ p ∈ Py, p ≤ ∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, p :=
      Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ =>
        (Finset.mem_filter.mp hp).2.one_le
    have h2 : 4 ^ y ≤ k := by
      calc
        4 ^ y = 2 ^ (2 * y) := by rw [pow_mul]; norm_num
        _ ≤ 2 ^ (Nat.log 2 k) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ k := Nat.pow_log_le_self 2 (by omega)
    exact le_trans (le_trans h1 (primorial_le_four_pow y)) (by omega)
  have hexpand : ∀ n ∈ Finset.Ioc a b,
      Real.exp (t * smallPrimeSum y n) =
        ∑ S ∈ Py.powerset, if (∏ p ∈ S, p) ∣ n then ∏ p ∈ S, f p else 0 := by
    intro n hn
    have hn1 : 1 ≤ n := by
      have := (Finset.mem_Ioc.mp hn).1
      omega
    have hfilt : n.primeFactors.filter (fun p => 2 < p ∧ p ≤ y) = Py.filter (fun p => p ∣ n) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors, Py]
      constructor
      · rintro ⟨⟨hprime, hdvd, _⟩, h2, hpy⟩
        exact ⟨⟨⟨by omega, hpy⟩, hprime⟩, hdvd⟩
      · rintro ⟨⟨⟨h3, hpy⟩, hprime⟩, hdvd⟩
        exact ⟨⟨hprime, hdvd, by omega⟩, by omega, hpy⟩
    unfold smallPrimeSum
    rw [hfilt, Finset.mul_sum, Real.exp_sum]
    have hprod_eq :
        ∏ p ∈ Py.filter (fun p => p ∣ n), Real.exp (t * (1 / ((p : ℝ) - 2))) =
          ∏ p ∈ Py.filter (fun p => p ∣ n), (1 + f p) := by
      refine Finset.prod_congr rfl fun p _ => ?_
      simp only [f]
      ring_nf
    rw [hprod_eq, Finset.prod_one_add]
    have hiff : ∀ S ∈ Py.powerset,
        (∏ p ∈ S, p) ∣ n ↔ S ∈ (Py.filter (fun p => p ∣ n)).powerset := by
      intro S hS
      rw [Finset.mem_powerset] at hS ⊢
      constructor
      · intro hdvd p hpS
        have hpPy : p ∈ Py := hS hpS
        refine Finset.mem_filter.mpr ⟨hpPy, dvd_trans (Finset.dvd_prod_of_mem id hpS) hdvd⟩
      · intro hsub
        refine prod_primes_dvd_of_forall_dvd
          (fun p hpS => (Finset.mem_filter.mp (hS hpS)).2)
          (fun p hpS => (Finset.mem_filter.mp (hsub hpS)).2)
    have hsubpow : (Py.filter (fun p => p ∣ n)).powerset ⊆ Py.powerset :=
      Finset.powerset_mono.mpr (Finset.filter_subset _ _)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp only [Finset.mem_filter]
    constructor
    · intro hS
      exact ⟨hsubpow hS, (hiff S (hsubpow hS)).mpr hS⟩
    · rintro ⟨hS, hdvd⟩
      exact (hiff S hS).mp hdvd
  have hsum_eq :
      ∑ n ∈ Finset.Ioc a b, Real.exp (t * smallPrimeSum y n) =
        ∑ S ∈ Py.powerset,
          (((Finset.Ioc a b).filter (fun n => (∏ p ∈ S, p) ∣ n)).card : ℝ) *
            (∏ p ∈ S, f p) := by
    calc
      ∑ n ∈ Finset.Ioc a b, Real.exp (t * smallPrimeSum y n)
        = ∑ n ∈ Finset.Ioc a b,
            ∑ S ∈ Py.powerset, if (∏ p ∈ S, p) ∣ n then ∏ p ∈ S, f p else 0 :=
          Finset.sum_congr rfl hexpand
      _ = ∑ S ∈ Py.powerset,
            ∑ n ∈ Finset.Ioc a b, if (∏ p ∈ S, p) ∣ n then ∏ p ∈ S, f p else 0 :=
          Finset.sum_comm
      _ = ∑ S ∈ Py.powerset,
            (((Finset.Ioc a b).filter (fun n => (∏ p ∈ S, p) ∣ n)).card : ℝ) *
              (∏ p ∈ S, f p) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hsum_le_prod :
      ∑ n ∈ Finset.Ioc a b, Real.exp (t * smallPrimeSum y n) ≤
        2 * ((b - a : ℕ) : ℝ) * ∏ p ∈ Py, (1 + f p / (p : ℝ)) := by
    rw [hsum_eq, Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    have hSsub : S ⊆ Py := Finset.mem_powerset.mp hS
    set m := ∏ p ∈ S, p
    have hm_pos : 0 < m :=
      Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hSsub hp)).2.pos
    have hm_le : m ≤ b - a := by
      have hle : m ≤ ∏ p ∈ Py, p :=
        Finset.prod_le_prod_of_subset_of_one_le hSsub fun p hp _ =>
          (Finset.mem_filter.mp hp).2.one_le
      exact le_trans hle hprim_le
    have hcard_le :
        (((Finset.Ioc a b).filter (fun n => m ∣ n)).card : ℝ) ≤
          2 * ((b - a : ℕ) : ℝ) / (m : ℝ) := by
      have h1 : (((Finset.Ioc a b).filter (fun n => m ∣ n)).card : ℝ) ≤
          (((b - a) / m : ℕ) : ℝ) + 1 := by
        exact_mod_cast count_multiples_Ioc_le a b m hm_pos
      have h2 : (((b - a) / m : ℕ) : ℝ) ≤ ((b - a : ℕ) : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hm_pos)]
        exact_mod_cast Nat.div_mul_le_self (b - a) m
      have h3 : (1 : ℝ) ≤ ((b - a : ℕ) : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hm_pos), one_mul]
        exact_mod_cast hm_le
      have h4 : 2 * ((b - a : ℕ) : ℝ) / (m : ℝ) =
          ((b - a : ℕ) : ℝ) / (m : ℝ) + ((b - a : ℕ) : ℝ) / (m : ℝ) := by ring
      linarith
    have hprod_nonneg : 0 ≤ ∏ p ∈ S, f p :=
      Finset.prod_nonneg fun p hp => hf_nonneg p (hSsub hp)
    have hdiv_prod : ∏ p ∈ S, (f p / (p : ℝ)) = (∏ p ∈ S, f p) / (m : ℝ) := by
      rw [Finset.prod_div_distrib]
      congr 1
      simp [m]
    rw [hdiv_prod]
    calc
      (((Finset.Ioc a b).filter (fun n => m ∣ n)).card : ℝ) * (∏ p ∈ S, f p)
        ≤ (2 * ((b - a : ℕ) : ℝ) / (m : ℝ)) * (∏ p ∈ S, f p) :=
          mul_le_mul_of_nonneg_right hcard_le hprod_nonneg
      _ = 2 * ((b - a : ℕ) : ℝ) * ((∏ p ∈ S, f p) / (m : ℝ)) := by ring
  -- Now bound the Euler product by splitting at M = ⌊2 * t⌋₊ + 2
  set M := ⌊2 * t⌋₊ + 2
  have hM4 : 4 ≤ M := by
    have hfl : (8 : ℕ) ≤ ⌊2 * t⌋₊ := Nat.le_floor (by push_cast; linarith)
    exact le_trans (by norm_num : 4 ≤ 8 + 2) (Nat.add_le_add_right hfl 2)
  have hPsplit : Py = Py.filter (fun p => p ≤ M) ∪ Py.filter (fun p => M < p) := by
    ext p
    by_cases hp : p ∈ Py
    · by_cases hM : p ≤ M
      · simp [hp, hM]
      · have hgt : M < p := Nat.lt_of_not_le hM
        simp [hp, hM, hgt]
    · simp [hp]
  have hPdisj : Disjoint (Py.filter (fun p => p ≤ M)) (Py.filter (fun p => M < p)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  have hsmall_prod :
      ∏ p ∈ Py.filter (fun p => p ≤ M), (1 + f p / (p : ℝ)) ≤
        Real.exp (t * (5 + 4 * Real.log ((Nat.log 2 M : ℝ) + 1))) := by
    have h1 : ∏ p ∈ Py.filter (fun p => p ≤ M), (1 + f p / (p : ℝ)) ≤
        ∏ p ∈ Py.filter (fun p => p ≤ M), Real.exp (t / ((p : ℝ) - 2)) := by
      refine prod_le_prod_nonneg (fun p hp => ?_) (fun p hp => ?_)
      · have hfp := hf_nonneg p (Finset.mem_filter.mp hp).1
        positivity
      · have hpPy := (Finset.mem_filter.mp hp).1
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
          have : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpPy).1).1
          exact_mod_cast (by omega : 1 ≤ p)
        have hfp := hf_nonneg p hpPy
        have hdiv : f p / (p : ℝ) ≤ f p := div_le_self hfp hp1
        simp only [f] at hdiv ⊢
        linarith
    calc
      ∏ p ∈ Py.filter (fun p => p ≤ M), (1 + f p / (p : ℝ))
        ≤ ∏ p ∈ Py.filter (fun p => p ≤ M), Real.exp (t / ((p : ℝ) - 2)) := h1
      _ = Real.exp (∑ p ∈ Py.filter (fun p => p ≤ M), t / ((p : ℝ) - 2)) := by rw [Real.exp_sum]
      _ ≤ Real.exp (t * (5 + 4 * Real.log ((Nat.log 2 M : ℝ) + 1))) := by
          apply Real.exp_le_exp.mpr
          have hsub : Py.filter (fun p => p ≤ M) ⊆ (Finset.Icc 3 M).filter Nat.Prime := by
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpPy, hpM⟩
            rcases Finset.mem_filter.mp hpPy with ⟨hIcc, hprime⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc).1, hpM⟩, hprime⟩
          have hsum_le :
              ∑ p ∈ Py.filter (fun p => p ≤ M), (1 : ℝ) / ((p : ℝ) - 2) ≤
                ∑ p ∈ (Finset.Icc 3 M).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 2) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
            have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
            positivity
          have hrew : ∑ p ∈ Py.filter (fun p => p ≤ M), t / ((p : ℝ) - 2) =
              t * ∑ p ∈ Py.filter (fun p => p ≤ M), (1 : ℝ) / ((p : ℝ) - 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_left
            (le_trans hsum_le (prime_recip_sub_two_sum_le M hM4)) (by linarith)
  have hlarge_prod :
      ∏ p ∈ Py.filter (fun p => M < p), (1 + f p / (p : ℝ)) ≤ Real.exp 1 := by
    have hterm : ∀ p ∈ Py.filter (fun p => M < p),
        1 + f p / (p : ℝ) ≤ Real.exp (2 * t / ((p : ℝ) * ((p : ℝ) - 2))) := by
      intro p hp
      have hpM : M + 1 ≤ p := (Finset.mem_filter.mp hp).2
      have hfloor : 2 * t < (⌊2 * t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * t)
      have hp2 : 2 * t < (p : ℝ) - 2 := by
        have hM1 : (⌊2 * t⌋₊ : ℝ) + 3 ≤ (p : ℝ) := by exact_mod_cast hpM
        linarith
      have hx0 : 0 ≤ t / ((p : ℝ) - 2) := by
        have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
        positivity
      have hx1 : t / ((p : ℝ) - 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have hfp : f p ≤ 2 * (t / ((p : ℝ) - 2)) := exp_sub_one_le_two_mul hx0 hx1
      have hppos : (0 : ℝ) < (p : ℝ) := by linarith
      have hdiv : f p / (p : ℝ) ≤ 2 * t / ((p : ℝ) * ((p : ℝ) - 2)) := by
        calc
          f p / (p : ℝ) ≤ (2 * (t / ((p : ℝ) - 2))) / (p : ℝ) :=
            div_le_div_of_nonneg_right hfp hppos.le
          _ = 2 * t / ((p : ℝ) * ((p : ℝ) - 2)) := by
              have hpm2 : (p : ℝ) - 2 ≠ 0 := by linarith
              field_simp
      calc
        1 + f p / (p : ℝ) ≤ 1 + 2 * t / ((p : ℝ) * ((p : ℝ) - 2)) := by linarith
        _ = 2 * t / ((p : ℝ) * ((p : ℝ) - 2)) + 1 := by ring
        _ ≤ Real.exp (2 * t / ((p : ℝ) * ((p : ℝ) - 2))) := Real.add_one_le_exp _
    calc
      ∏ p ∈ Py.filter (fun p => M < p), (1 + f p / (p : ℝ))
        ≤ ∏ p ∈ Py.filter (fun p => M < p), Real.exp (2 * t / ((p : ℝ) * ((p : ℝ) - 2))) := by
          refine prod_le_prod_nonneg (fun p hp => ?_) hterm
          have hfp := hf_nonneg p (Finset.mem_filter.mp hp).1
          positivity
      _ = Real.exp (∑ p ∈ Py.filter (fun p => M < p), 2 * t / ((p : ℝ) * ((p : ℝ) - 2))) := by
          rw [Real.exp_sum]
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          have hsub : Py.filter (fun p => M < p) ⊆ Finset.Icc (M + 1) y := by
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpPy, hMp⟩
            exact Finset.mem_Icc.mpr ⟨hMp, (Finset.mem_Icc.mp (Finset.mem_filter.mp hpPy).1).2⟩
          have hsum_le :
              ∑ p ∈ Py.filter (fun p => M < p), (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2)) ≤
                ∑ n ∈ Finset.Icc (M + 1) y, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 2)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => ?_
            have hn3 : (3 : ℝ) ≤ (n : ℝ) := by
              have := (Finset.mem_Icc.mp hn).1
              exact_mod_cast (by omega : 3 ≤ n)
            have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
            positivity
          have hrew :
              ∑ p ∈ Py.filter (fun p => M < p), 2 * t / ((p : ℝ) * ((p : ℝ) - 2)) =
                2 * t * ∑ p ∈ Py.filter (fun p => M < p), (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
          rw [hrew]
          have hbound := inv_mul_sub_two_sum_le (M + 1) y (by omega)
          have hfloor : 2 * t < ((M + 1 : ℕ) : ℝ) - 2 := by
            have hlt := Nat.lt_floor_add_one (2 * t)
            have hcast : ((M + 1 : ℕ) : ℝ) = (⌊2 * t⌋₊ : ℝ) + 3 := by
              simp only [M]
              push_cast
              ring
            linarith
          calc
            2 * t * ∑ p ∈ Py.filter (fun p => M < p), (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2))
              ≤ 2 * t * (1 / (((M + 1 : ℕ) : ℝ) - 2)) :=
                mul_le_mul_of_nonneg_left (le_trans hsum_le hbound) (by linarith)
            _ ≤ 1 := by
                rw [mul_one_div, div_le_one (by linarith)]
                exact le_of_lt hfloor
  have hprod_tot :
      ∏ p ∈ Py, (1 + f p / (p : ℝ)) ≤
        Real.exp (1 + t * (5 + 4 * Real.log ((Nat.log 2 M : ℝ) + 1))) := by
    rw [hPsplit, Finset.prod_union hPdisj, Real.exp_add, mul_comm (Real.exp 1)]
    exact mul_le_mul hsmall_prod hlarge_prod
      (Finset.prod_nonneg fun p hp => by
        have hfp := hf_nonneg p (Finset.mem_filter.mp hp).1
        positivity)
      (Real.exp_nonneg _)
  exact le_trans hsum_le_prod
    (mul_le_mul_of_nonneg_left hprod_tot (by positivity))

lemma log_two_ge_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have hexp : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
    have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_nonneg ((1 : ℝ) / 2)]
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at hlog

lemma nat_log2_le_two_mul_log (m : ℕ) (hm : 1 ≤ m) :
    (Nat.log 2 m : ℝ) ≤ 2 * Real.log (m : ℝ) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hhalf := log_two_ge_half
  have hnonneg : (0 : ℝ) ≤ (Nat.log 2 m : ℝ) := by positivity
  nlinarith

lemma level_exponent_bound {u : ℕ} (hu : 2 ^ 300 ≤ u) :
    (1 : ℝ) / 2 * Real.log (u : ℝ) ≤
      Real.log (u : ℝ) - 23 - 4 * Real.log ((Nat.log 2 (⌊2 * ((u : ℝ) ^ 4)⌋₊ + 2) : ℝ) + 1) := by
  have huR : (2 : ℝ) ^ 300 ≤ (u : ℝ) := by exact_mod_cast hu
  have hu1 : (1 : ℝ) ≤ (u : ℝ) :=
    le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) huR
  have hlogu_ge : (150 : ℝ) ≤ Real.log (u : ℝ) := by
    have hlog := Real.log_le_log (by positivity) huR
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith [log_two_ge_half]
  set m := ⌊2 * ((u : ℝ) ^ 4)⌋₊ + 2
  have hm1 : 1 ≤ m := by omega
  have hm_le : (m : ℝ) ≤ 4 * (u : ℝ) ^ 4 := by
    have hfl : (⌊2 * ((u : ℝ) ^ 4)⌋₊ : ℝ) ≤ 2 * (u : ℝ) ^ 4 := Nat.floor_le (by positivity)
    have hu4 : (1 : ℝ) ≤ (u : ℝ) ^ 4 := one_le_pow₀ hu1
    simp only [m]
    push_cast
    linarith
  have hlog2m : (Nat.log 2 m : ℝ) + 1 ≤ 12 * Real.log (u : ℝ) := by
    have h1 := nat_log2_le_two_mul_log m hm1
    have h2 : Real.log (m : ℝ) ≤ Real.log (4 * (u : ℝ) ^ 4) :=
      Real.log_le_log (by exact_mod_cast hm1) hm_le
    have h3 : Real.log (4 * (u : ℝ) ^ 4) = Real.log 4 + 4 * Real.log (u : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      ring
    have hlog4 : Real.log 4 ≤ 4 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    linarith
  have hlog_inner : Real.log ((Nat.log 2 m : ℝ) + 1) ≤ Real.log (12 * Real.log (u : ℝ)) :=
    Real.log_le_log (by positivity) hlog2m
  have hlog1000 : Real.log 1000 ≤ 10 := by
    have h1 : (1000 : ℝ) ≤ Real.exp 10 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h10 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h2 10
      rw [← Real.exp_nat_mul] at h10
      norm_num at h10 ⊢
      linarith
    have h := Real.log_le_log (by norm_num) h1
    rwa [Real.log_exp] at h
  have hlog_lin : Real.log (12 * Real.log (u : ℝ)) ≤ 10 + 12 * Real.log (u : ℝ) / 1000 := by
    have hpos : (0 : ℝ) < 12 * Real.log (u : ℝ) / 1000 := by positivity
    have heq : 12 * Real.log (u : ℝ) = 1000 * (12 * Real.log (u : ℝ) / 1000) := by ring
    rw [heq, Real.log_mul (by norm_num) hpos.ne']
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  linarith

theorem interval_exp_cube_singularFactor_sum (lam : ℝ) (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∃ K0 : ℕ, ∀ k : ℕ, K0 ≤ k →
      ∀ a b : ℕ, 2 * k ≤ b - a → b ≤ (k + 1) ^ 2 →
        ∑ n ∈ Finset.Ioc a b, Real.exp (lam * (singularFactor n) ^ 3) ≤
          C * ((b - a : ℕ) : ℝ) := by
  set U0 : ℕ := max (2 ^ 300) (⌈16 * lam⌉₊ + 1)
  refine ⟨Real.exp (lam * (U0 : ℝ) ^ 3) + 4, by positivity, 2 ^ 40, ?_⟩
  intro k hk a b hba hb
  set I := Finset.Ioc a b
  set y := Nat.log 2 k / 4
  have hba_pos : 1 ≤ b - a := by omega
  have hI_card : (I.card : ℝ) = ((b - a : ℕ) : ℝ) := by
    simp only [I, Nat.card_Ioc]
  -- Choose a finite upper bound M above all singularFactor n on I
  set M : ℕ := U0 + 1 + I.sup (fun n => ⌈singularFactor n⌉₊)
  have hM_gt : ∀ n ∈ I, singularFactor n < (M : ℝ) := by
    intro n hn
    have hle : ⌈singularFactor n⌉₊ ≤ I.sup (fun n => ⌈singularFactor n⌉₊) :=
      Finset.le_sup (f := fun n => ⌈singularFactor n⌉₊) hn
    have h1 : singularFactor n ≤ (⌈singularFactor n⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈singularFactor n⌉₊ : ℝ) < (M : ℝ) := by
      have : ⌈singularFactor n⌉₊ < M := by omega
      exact_mod_cast this
    linarith
  -- Partition I into small (< U0) and integer levels u in Ico U0 M
  set I_small := I.filter (fun n => singularFactor n < (U0 : ℝ))
  set I_large := I.filter (fun n => (U0 : ℝ) ≤ singularFactor n)
  have hsplit_sum :
      ∑ n ∈ I, Real.exp (lam * (singularFactor n) ^ 3) =
        ∑ n ∈ I_small, Real.exp (lam * (singularFactor n) ^ 3) +
          ∑ n ∈ I_large, Real.exp (lam * (singularFactor n) ^ 3) := by
    have h := Finset.sum_filter_add_sum_filter_not I
      (fun n => singularFactor n < (U0 : ℝ))
      (fun n => Real.exp (lam * (singularFactor n) ^ 3))
    rw [← h]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_filter, not_lt, I_large]
  have hsmall_bound :
      ∑ n ∈ I_small, Real.exp (lam * (singularFactor n) ^ 3) ≤
        Real.exp (lam * (U0 : ℝ) ^ 3) * ((b - a : ℕ) : ℝ) := by
    calc
      ∑ n ∈ I_small, Real.exp (lam * (singularFactor n) ^ 3)
        ≤ ∑ _n ∈ I_small, Real.exp (lam * (U0 : ℝ) ^ 3) := by
          refine Finset.sum_le_sum fun n hn => ?_
          apply Real.exp_le_exp.mpr
          have hlt : singularFactor n < (U0 : ℝ) := (Finset.mem_filter.mp hn).2
          have hpow : (singularFactor n) ^ 3 ≤ (U0 : ℝ) ^ 3 :=
            pow_le_pow_left₀ (singularFactor_pos n).le hlt.le 3
          exact mul_le_mul_of_nonneg_left hpow hlam.le
      _ = (I_small.card : ℝ) * Real.exp (lam * (U0 : ℝ) ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (I.card : ℝ) * Real.exp (lam * (U0 : ℝ) ^ 3) := by
          have hle : (I_small.card : ℝ) ≤ (I.card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
          exact mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
      _ = Real.exp (lam * (U0 : ℝ) ^ 3) * ((b - a : ℕ) : ℝ) := by
          rw [hI_card, mul_comm]
  -- Decompose I_large by floor u = ⌊singularFactor n⌋₊ ∈ Ico U0 M
  have hlarge_decomp :
      ∑ n ∈ I_large, Real.exp (lam * (singularFactor n) ^ 3) =
        ∑ u ∈ Finset.Ico U0 M,
          ∑ n ∈ I.filter (fun n => ⌊singularFactor n⌋₊ = u),
            Real.exp (lam * (singularFactor n) ^ 3) := by
    have hmap : ∀ n ∈ I_large, ⌊singularFactor n⌋₊ ∈ Finset.Ico U0 M := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hge⟩
      refine Finset.mem_Ico.mpr ⟨Nat.le_floor hge, ?_⟩
      exact (Nat.floor_lt (singularFactor_pos n).le).mpr (hM_gt n hnI)
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun u hu => ?_
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_filter, I_large]
    constructor
    · rintro ⟨⟨hnI, _⟩, hfl⟩
      exact ⟨hnI, hfl⟩
    · rintro ⟨hnI, hfl⟩
      refine ⟨⟨hnI, ?_⟩, hfl⟩
      have huU : (U0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hu).1
      have hle : (u : ℝ) ≤ singularFactor n := by
        rw [← hfl]
        exact Nat.floor_le (singularFactor_pos n).le
      linarith
  -- Bound each level u ∈ Ico U0 M via Markov with t = (u : ℝ) ^ 4
  have hlevel_bound : ∀ u ∈ Finset.Ico U0 M,
      ∑ n ∈ I.filter (fun n => ⌊singularFactor n⌋₊ = u),
          Real.exp (lam * (singularFactor n) ^ 3) ≤
        2 * ((b - a : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ u := by
    intro u hu
    have huU0 : U0 ≤ u := (Finset.mem_Ico.mp hu).1
    have hu300 : 2 ^ 300 ≤ u := le_trans (le_max_left _ _) huU0
    have hulam : 16 * lam ≤ (u : ℝ) := by
      have h1 : ⌈16 * lam⌉₊ + 1 ≤ u := le_trans (le_max_right _ _) huU0
      have h2 : 16 * lam ≤ (⌈16 * lam⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈16 * lam⌉₊ : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : ⌈16 * lam⌉₊ ≤ u)
      linarith
    have hu2 : (2 : ℝ) ≤ (u : ℝ) := by
      have : 2 ≤ u := le_trans (Nat.le_self_pow (by omega) 2) hu300
      exact_mod_cast this
    set S_u := I.filter (fun n => ⌊singularFactor n⌋₊ = u)
    set t : ℝ := (u : ℝ) ^ 4
    have ht4 : 4 ≤ t := by
      have : (2 : ℝ) ^ 4 ≤ (u : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hu2 4
      linarith
    have hgu_ge : ∀ n ∈ S_u, Real.log (u : ℝ) - 18 ≤ smallPrimeSum y n := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hfl⟩
      have hn1 : 1 ≤ n := by
        have := (Finset.mem_Ioc.mp hnI).1
        omega
      have hnb : n ≤ (k + 1) ^ 2 := le_trans (Finset.mem_Ioc.mp hnI).2 hb
      have hsplit := singularFactor_le_exp_split hk hn1 hnb
      have hu_le_sf : (u : ℝ) ≤ singularFactor n := by
        rw [← hfl]
        exact Nat.floor_le (singularFactor_pos n).le
      have hle_exp : (u : ℝ) ≤ Real.exp (18 + smallPrimeSum y n) := by
        rw [Real.exp_add]
        exact le_trans hu_le_sf hsplit
      have hlog := Real.log_le_log (by linarith) hle_exp
      rw [Real.log_exp] at hlog
      linarith
    have hmarkov :
        (S_u.card : ℝ) * Real.exp (t * (Real.log (u : ℝ) - 18)) ≤
          2 * ((b - a : ℕ) : ℝ) *
            Real.exp (1 + t * (5 + 4 * Real.log ((Nat.log 2 (⌊2 * t⌋₊ + 2) : ℝ) + 1))) := by
      calc
        (S_u.card : ℝ) * Real.exp (t * (Real.log (u : ℝ) - 18))
          = ∑ _n ∈ S_u, Real.exp (t * (Real.log (u : ℝ) - 18)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ S_u, Real.exp (t * smallPrimeSum y n) := by
            refine Finset.sum_le_sum fun n hn => Real.exp_le_exp.mpr ?_
            exact mul_le_mul_of_nonneg_left (hgu_ge n hn) (by linarith)
        _ ≤ ∑ n ∈ I, Real.exp (t * smallPrimeSum y n) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Real.exp_nonneg _)
        _ ≤ 2 * ((b - a : ℕ) : ℝ) *
              Real.exp (1 + t * (5 + 4 * Real.log ((Nat.log 2 (⌊2 * t⌋₊ + 2) : ℝ) + 1))) :=
            exp_moment_smallPrimeSum_le hk hba ht4
    have hcube_bound : ∀ n ∈ S_u, Real.exp (lam * (singularFactor n) ^ 3) ≤
        Real.exp (8 * lam * (u : ℝ) ^ 3) := by
      intro n hn
      have hfl : ⌊singularFactor n⌋₊ = u := (Finset.mem_filter.mp hn).2
      have hlt : singularFactor n < (u : ℝ) + 1 := by
        rw [← hfl]
        exact Nat.lt_floor_add_one _
      have hle2u : singularFactor n ≤ 2 * (u : ℝ) := by linarith
      have hpow : (singularFactor n) ^ 3 ≤ 8 * (u : ℝ) ^ 3 := by
        calc
          (singularFactor n) ^ 3 ≤ (2 * (u : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (singularFactor_pos n).le hle2u 3
          _ = 8 * (u : ℝ) ^ 3 := by ring
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hsum_Su :
        ∑ n ∈ S_u, Real.exp (lam * (singularFactor n) ^ 3) ≤
          (S_u.card : ℝ) * Real.exp (8 * lam * (u : ℝ) ^ 3) := by
      calc
        ∑ n ∈ S_u, Real.exp (lam * (singularFactor n) ^ 3)
          ≤ ∑ _n ∈ S_u, Real.exp (8 * lam * (u : ℝ) ^ 3) := Finset.sum_le_sum hcube_bound
        _ = (S_u.card : ℝ) * Real.exp (8 * lam * (u : ℝ) ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    -- Compare exponents
    have hexp_diff :
        8 * lam * (u : ℝ) ^ 3 +
          (1 + t * (5 + 4 * Real.log ((Nat.log 2 (⌊2 * t⌋₊ + 2) : ℝ) + 1))) -
          t * (Real.log (u : ℝ) - 18) ≤ -(u : ℝ) := by
      have hlev := level_exponent_bound hu300
      have hlogu_ge : (150 : ℝ) ≤ Real.log (u : ℝ) := by
        have huR : (2 : ℝ) ^ 300 ≤ (u : ℝ) := by exact_mod_cast hu300
        have hlog := Real.log_le_log (by positivity) huR
        rw [Real.log_pow] at hlog
        push_cast at hlog
        linarith [log_two_ge_half]
      have hmul : t * (75 : ℝ) ≤
          t * (Real.log (u : ℝ) - 23 - 4 * Real.log ((Nat.log 2 (⌊2 * t⌋₊ + 2) : ℝ) + 1)) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hlam_u : 8 * lam * (u : ℝ) ^ 3 ≤ t := by
        have hupos : (0 : ℝ) ≤ (u : ℝ) ^ 3 := by positivity
        have : 8 * lam * (u : ℝ) ^ 3 ≤ (u : ℝ) * (u : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith) hupos
        calc
          8 * lam * (u : ℝ) ^ 3 ≤ (u : ℝ) * (u : ℝ) ^ 3 := this
          _ = t := by simp only [t]; ring
      have hu_le_t : (u : ℝ) ≤ t := by
        have : (1 : ℝ) ≤ (u : ℝ) ^ 3 := one_le_pow₀ (by linarith)
        calc
          (u : ℝ) = (u : ℝ) * 1 := (mul_one _).symm
          _ ≤ (u : ℝ) * (u : ℝ) ^ 3 := mul_le_mul_of_nonneg_left this (by linarith)
          _ = t := by simp only [t]; ring
      linarith
    have hexp_neg_u : Real.exp (-(u : ℝ)) ≤ ((1 : ℝ) / 2) ^ u := by
      have hbase : Real.exp (-1 : ℝ) ≤ (1 : ℝ) / 2 := by
        rw [Real.exp_neg, inv_eq_one_div]
        apply one_div_le_one_div_of_le (by norm_num)
        linarith [Real.add_one_le_exp (1 : ℝ)]
      calc
        Real.exp (-(u : ℝ)) = Real.exp ((u : ℝ) * (-1 : ℝ)) := by ring_nf
        _ = (Real.exp (-1 : ℝ)) ^ u := by rw [Real.exp_nat_mul]
        _ ≤ ((1 : ℝ) / 2) ^ u := pow_le_pow_left₀ (Real.exp_nonneg _) hbase u
    have hcard_bound :
        (S_u.card : ℝ) * Real.exp (8 * lam * (u : ℝ) ^ 3) ≤
          2 * ((b - a : ℕ) : ℝ) * Real.exp (-(u : ℝ)) := by
      have hpos := Real.exp_pos (t * (Real.log (u : ℝ) - 18))
      have hdiv :
          (S_u.card : ℝ) ≤
            2 * ((b - a : ℕ) : ℝ) *
              Real.exp (1 + t * (5 + 4 * Real.log ((Nat.log 2 (⌊2 * t⌋₊ + 2) : ℝ) + 1)) -
                t * (Real.log (u : ℝ) - 18)) := by
        rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ hpos]
        exact hmarkov
      calc
        (S_u.card : ℝ) * Real.exp (8 * lam * (u : ℝ) ^ 3)
          ≤ (2 * ((b - a : ℕ) : ℝ) *
              Real.exp (1 + t * (5 + 4 * Real.log ((Nat.log 2 (⌊2 * t⌋₊ + 2) : ℝ) + 1)) -
                t * (Real.log (u : ℝ) - 18))) *
              Real.exp (8 * lam * (u : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right hdiv (Real.exp_nonneg _)
        _ = 2 * ((b - a : ℕ) : ℝ) *
              Real.exp (8 * lam * (u : ℝ) ^ 3 +
                (1 + t * (5 + 4 * Real.log ((Nat.log 2 (⌊2 * t⌋₊ + 2) : ℝ) + 1))) -
                t * (Real.log (u : ℝ) - 18)) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring
        _ ≤ 2 * ((b - a : ℕ) : ℝ) * Real.exp (-(u : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_diff) (by positivity)
    exact le_trans hsum_Su
      (le_trans hcard_bound (mul_le_mul_of_nonneg_left hexp_neg_u (by positivity)))
  have hgeom : ∑ u ∈ Finset.Ico U0 M, ((1 : ℝ) / 2) ^ u ≤ 2 := by
    have hsub : Finset.Ico U0 M ⊆ Finset.range M := by
      intro u hu
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hu).2
    calc
      ∑ u ∈ Finset.Ico U0 M, ((1 : ℝ) / 2) ^ u
        ≤ ∑ u ∈ Finset.range M, ((1 : ℝ) / 2) ^ u :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = (((1 : ℝ) / 2) ^ M - 1) / ((1 : ℝ) / 2 - 1) := geom_sum_eq (by norm_num) M
      _ = 2 - 2 * ((1 : ℝ) / 2) ^ M := by ring
      _ ≤ 2 := by
          have : (0 : ℝ) ≤ 2 * ((1 : ℝ) / 2) ^ M := by positivity
          linarith
  have hlarge_bound :
      ∑ n ∈ I_large, Real.exp (lam * (singularFactor n) ^ 3) ≤ 4 * ((b - a : ℕ) : ℝ) := by
    rw [hlarge_decomp]
    calc
      ∑ u ∈ Finset.Ico U0 M,
          ∑ n ∈ I.filter (fun n => ⌊singularFactor n⌋₊ = u),
            Real.exp (lam * (singularFactor n) ^ 3)
        ≤ ∑ u ∈ Finset.Ico U0 M, 2 * ((b - a : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ u :=
          Finset.sum_le_sum hlevel_bound
      _ = 2 * ((b - a : ℕ) : ℝ) * ∑ u ∈ Finset.Ico U0 M, ((1 : ℝ) / 2) ^ u := by
          rw [Finset.mul_sum]
      _ ≤ 2 * ((b - a : ℕ) : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 4 * ((b - a : ℕ) : ℝ) := by ring
  rw [hsplit_sum]
  linarith

/-! ## Section 3: Elementary 3D Selberg Upper-Bound Sieve and Overlap Bound -/

def badMod (n1 n2 ℓ x : ℕ) : Prop :=
  x ≡ 0 [MOD ℓ] ∨ x ≡ n1 [MOD ℓ] ∨ x ≡ n2 [MOD ℓ]

instance instDecidableBadMod (n1 n2 ℓ x : ℕ) : Decidable (badMod n1 n2 ℓ x) := by
  unfold badMod
  infer_instance

def badResSet (n1 n2 ℓ : ℕ) : Finset ℕ :=
  {0, Nat.mod n1 ℓ, Nat.mod n2 ℓ}

def rho (n1 n2 ℓ : ℕ) : ℕ :=
  (badResSet n1 n2 ℓ).card

lemma badMod_iff_mod_mem {n1 n2 ℓ x : ℕ} :
    badMod n1 n2 ℓ x ↔ Nat.mod x ℓ ∈ badResSet n1 n2 ℓ := by
  unfold badMod badResSet Nat.ModEq
  simp only [Nat.zero_mod, Finset.mem_insert, Finset.mem_singleton]
  rfl

lemma badResSet_subset_range {n1 n2 ℓ : ℕ} (hℓ : 0 < ℓ) :
    badResSet n1 n2 ℓ ⊆ Finset.range ℓ := by
  intro r hr
  simp only [badResSet, Finset.mem_insert, Finset.mem_singleton] at hr
  simp only [Finset.mem_range]
  rcases hr with rfl | rfl | rfl
  · exact hℓ
  · exact Nat.mod_lt n1 hℓ
  · exact Nat.mod_lt n2 hℓ

lemma one_le_rho (n1 n2 ℓ : ℕ) : 1 ≤ rho n1 n2 ℓ := by
  unfold rho
  exact Finset.card_pos.mpr ⟨0, by simp [badResSet]⟩

lemma rho_le_three (n1 n2 ℓ : ℕ) : rho n1 n2 ℓ ≤ 3 := by
  unfold rho badResSet
  exact le_trans (Finset.card_insert_le _ _)
    (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))

lemma mod_eq_mod_iff_dvd_abs_diff {n1 n2 ℓ : ℕ} :
    Nat.mod n1 ℓ = Nat.mod n2 ℓ ↔
      ℓ ∣ (if n1 ≤ n2 then n2 - n1 else n1 - n2) := by
  by_cases h : n1 ≤ n2
  · rw [ite_eq_left h]
    change n1 ≡ n2 [MOD ℓ] ↔ ℓ ∣ (n2 - n1)
    exact Nat.modEq_iff_dvd' h
  · rw [ite_eq_right h]
    have h2 : n2 ≤ n1 := by omega
    have hsym : (Nat.mod n1 ℓ = Nat.mod n2 ℓ) ↔ (n2 ≡ n1 [MOD ℓ]) := by
      unfold Nat.ModEq
      exact eq_comm
    rw [hsym]
    exact Nat.modEq_iff_dvd' h2

lemma rho_exact_cases {n1 n2 ℓ : ℕ} :
    let d := if n1 ≤ n2 then n2 - n1 else n1 - n2
    (¬ ℓ ∣ n1 ∧ ¬ ℓ ∣ n2 ∧ ¬ ℓ ∣ d → rho n1 n2 ℓ = 3) ∧
    (ℓ ∣ n1 ∧ ℓ ∣ n2 → rho n1 n2 ℓ = 1 ∧ ℓ ∣ d) ∧
    ((ℓ ∣ n1 ∧ ¬ ℓ ∣ n2) ∨ (¬ ℓ ∣ n1 ∧ ℓ ∣ n2) ∨ (¬ ℓ ∣ n1 ∧ ¬ ℓ ∣ n2 ∧ ℓ ∣ d) →
      rho n1 n2 ℓ = 2) := by
  dsimp only
  set d := if n1 ≤ n2 then n2 - n1 else n1 - n2
  have h01 : Nat.mod n1 ℓ = 0 ↔ ℓ ∣ n1 := Nat.dvd_iff_mod_eq_zero.symm
  have h02 : Nat.mod n2 ℓ = 0 ↔ ℓ ∣ n2 := Nat.dvd_iff_mod_eq_zero.symm
  have h12 : Nat.mod n1 ℓ = Nat.mod n2 ℓ ↔ ℓ ∣ d := mod_eq_mod_iff_dvd_abs_diff
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, h2, hd⟩
    have hn1 : Nat.mod n1 ℓ ≠ 0 := fun heq => h1 (h01.mp heq)
    have hn2 : Nat.mod n2 ℓ ≠ 0 := fun heq => h2 (h02.mp heq)
    have hn12 : Nat.mod n1 ℓ ≠ Nat.mod n2 ℓ := fun heq => hd (h12.mp heq)
    unfold rho badResSet
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hn12]
    · simp [hn1.symm, hn2.symm]
  · rintro ⟨h1, h2⟩
    have hm1 : Nat.mod n1 ℓ = 0 := h01.mpr h1
    have hm2 : Nat.mod n2 ℓ = 0 := h02.mpr h2
    refine ⟨?_, h12.mp (hm1.trans hm2.symm)⟩
    unfold rho badResSet
    rw [hm1, hm2]
    simp
  · intro hcase
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, hd⟩
    · have hm1 : Nat.mod n1 ℓ = 0 := h01.mpr h1
      have hm2 : Nat.mod n2 ℓ ≠ 0 := fun heq => h2 (h02.mp heq)
      unfold rho badResSet
      rw [hm1]
      have hset : ({0, 0, Nat.mod n2 ℓ} : Finset ℕ) = {0, Nat.mod n2 ℓ} := by
        ext x; simp
      rw [hset, Finset.card_pair hm2.symm]
    · have hm1 : Nat.mod n1 ℓ ≠ 0 := fun heq => h1 (h01.mp heq)
      have hm2 : Nat.mod n2 ℓ = 0 := h02.mpr h2
      unfold rho badResSet
      rw [hm2]
      have hset : ({0, Nat.mod n1 ℓ, 0} : Finset ℕ) = {0, Nat.mod n1 ℓ} := by
        ext x; simp [or_comm]
      rw [hset, Finset.card_pair hm1.symm]
    · have hm1 : Nat.mod n1 ℓ ≠ 0 := fun heq => h1 (h01.mp heq)
      have hm12 : Nat.mod n1 ℓ = Nat.mod n2 ℓ := h12.mpr hd
      unfold rho badResSet
      rw [← hm12]
      have hset : ({0, Nat.mod n1 ℓ, Nat.mod n1 ℓ} : Finset ℕ) = {0, Nat.mod n1 ℓ} := by
        ext x; simp
      rw [hset, Finset.card_pair hm1.symm]

def badDiv (n1 n2 m x : ℕ) : Prop :=
  ∀ ℓ ∈ m.primeFactors, badMod n1 n2 ℓ x

instance instDecidableBadDiv (n1 n2 m x : ℕ) : Decidable (badDiv n1 n2 m x) := by
  unfold badDiv
  infer_instance

def rhoProd (n1 n2 m : ℕ) : ℕ :=
  ∏ ℓ ∈ m.primeFactors, rho n1 n2 ℓ

lemma primeFactors_lcm_of_ne_zero {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  have hlcm : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  simp only [Nat.mem_primeFactors, Finset.mem_union]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    have hmul : p ∣ a * b := dvd_trans hdvd (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
    rcases hp.dvd_mul.mp hmul with h1 | h2
    · exact Or.inl ⟨hp, h1, ha⟩
    · exact Or.inr ⟨hp, h2, hb⟩
  · rintro (⟨hp, h1, _⟩ | ⟨hp, h2, _⟩)
    · exact ⟨hp, dvd_trans h1 (Nat.dvd_lcm_left a b), hlcm⟩
    · exact ⟨hp, dvd_trans h2 (Nat.dvd_lcm_right a b), hlcm⟩

lemma primeFactors_gcd_of_ne_zero {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
  ext p
  have hgcd : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha
  simp only [Nat.mem_primeFactors, Finset.mem_inter]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    exact ⟨⟨hp, dvd_trans hdvd (Nat.gcd_dvd_left a b), ha⟩,
      ⟨hp, dvd_trans hdvd (Nat.gcd_dvd_right a b), hb⟩⟩
  · rintro ⟨⟨hp, h1, _⟩, ⟨_, h2, _⟩⟩
    exact ⟨hp, Nat.dvd_gcd h1 h2, hgcd⟩

lemma badDiv_lcm_iff {n1 n2 a b x : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    badDiv n1 n2 (Nat.lcm a b) x ↔ badDiv n1 n2 a x ∧ badDiv n1 n2 b x := by
  unfold badDiv
  rw [primeFactors_lcm_of_ne_zero ha hb]
  simp only [Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun ℓ hℓ => h ℓ (Or.inl hℓ), fun ℓ hℓ => h ℓ (Or.inr hℓ)⟩
  · rintro ⟨h1, h2⟩ ℓ (hℓ | hℓ)
    · exact h1 ℓ hℓ
    · exact h2 ℓ hℓ

lemma badDiv_mul_iff {n1 n2 a b x : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    badDiv n1 n2 (a * b) x ↔ badDiv n1 n2 a x ∧ badDiv n1 n2 b x := by
  unfold badDiv
  rw [Nat.primeFactors_mul ha hb]
  simp only [Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun ℓ hℓ => h ℓ (Or.inl hℓ), fun ℓ hℓ => h ℓ (Or.inr hℓ)⟩
  · rintro ⟨h1, h2⟩ ℓ (hℓ | hℓ)
    · exact h1 ℓ hℓ
    · exact h2 ℓ hℓ

lemma badDiv_of_modEq {n1 n2 m x y : ℕ} (hxy : x ≡ y [MOD m]) :
    badDiv n1 n2 m x ↔ badDiv n1 n2 m y := by
  unfold badDiv badMod
  refine forall₂_congr fun ℓ hℓ => ?_
  have hdvd : ℓ ∣ m := Nat.dvd_of_mem_primeFactors hℓ
  have hxyℓ : x ≡ y [MOD ℓ] := Nat.ModEq.of_dvd hdvd hxy
  constructor
  · rintro (h | h | h)
    · exact Or.inl (hxyℓ.symm.trans h)
    · exact Or.inr (Or.inl (hxyℓ.symm.trans h))
    · exact Or.inr (Or.inr (hxyℓ.symm.trans h))
  · rintro (h | h | h)
    · exact Or.inl (hxyℓ.trans h)
    · exact Or.inr (Or.inl (hxyℓ.trans h))
    · exact Or.inr (Or.inr (hxyℓ.trans h))

lemma card_badDiv_range_mul {n1 n2 a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) :
    ((Finset.range (a * b)).filter (badDiv n1 n2 (a * b))).card =
      ((Finset.range a).filter (badDiv n1 n2 a)).card *
        ((Finset.range b).filter (badDiv n1 n2 b)).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun x _ => (Nat.mod x a, Nat.mod x b)) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨_, hbad⟩
    rcases (badDiv_mul_iff ha.ne' hb.ne').mp hbad with ⟨hba, hbb⟩
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x ha), ?_⟩
      exact (badDiv_of_modEq (Nat.mod_modEq x a)).mpr hba
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hb), ?_⟩
      exact (badDiv_of_modEq (Nat.mod_modEq x b)).mpr hbb
  · intro x hx y hy hxy
    have hxlt : x < a * b := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hylt : y < a * b := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    have hma : x ≡ y [MOD a] := congrArg Prod.fst hxy
    have hmb : x ≡ y [MOD b] := congrArg Prod.snd hxy
    have hmab : x ≡ y [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hma, hmb⟩
    unfold Nat.ModEq at hmab
    rwa [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at hmab
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_filter.mp hp1 with ⟨hr1, hb1⟩
    rcases Finset.mem_filter.mp hp2 with ⟨hr2, hb2⟩
    have hlt1 : p.1 < a := Finset.mem_range.mp hr1
    have hlt2 : p.2 < b := Finset.mem_range.mp hr2
    set cr := Nat.chineseRemainder hcop p.1 p.2
    set x := Nat.mod cr.1 (a * b)
    have hxa : x ≡ p.1 [MOD a] :=
      (Nat.ModEq.of_dvd (dvd_mul_right a b) (Nat.mod_modEq cr.1 (a * b))).trans cr.2.1
    have hxb : x ≡ p.2 [MOD b] :=
      (Nat.ModEq.of_dvd (dvd_mul_left b a) (Nat.mod_modEq cr.1 (a * b))).trans cr.2.2
    refine ⟨x, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos ha hb)), ?_⟩
      rw [badDiv_mul_iff ha.ne' hb.ne']
      exact ⟨(badDiv_of_modEq hxa).mpr hb1, (badDiv_of_modEq hxb).mpr hb2⟩
    · apply Prod.ext
      · unfold Nat.ModEq at hxa
        rwa [Nat.mod_eq_of_lt hlt1] at hxa
      · unfold Nat.ModEq at hxb
        rwa [Nat.mod_eq_of_lt hlt2] at hxb

lemma card_badDiv_range_prime {n1 n2 p : ℕ} (hp : Nat.Prime p) :
    ((Finset.range p).filter (badDiv n1 n2 p)).card = rho n1 n2 p := by
  have heq : (Finset.range p).filter (badDiv n1 n2 p) = badResSet n1 n2 p := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hx, hbad⟩
      have hmod : badMod n1 n2 p x := hbad p (by simp [hp.primeFactors])
      rw [badMod_iff_mod_mem] at hmod
      have hxeq : Nat.mod x p = x := Nat.mod_eq_of_lt hx
      rwa [hxeq] at hmod
    · intro hmem
      have hx : x < p := Finset.mem_range.mp (badResSet_subset_range hp.pos hmem)
      refine ⟨hx, ?_⟩
      intro ℓ hℓ
      rw [hp.primeFactors, Finset.mem_singleton] at hℓ
      subst hℓ
      rw [badMod_iff_mod_mem]
      have hxeq : Nat.mod x ℓ = x := Nat.mod_eq_of_lt hx
      rwa [hxeq]
  rw [heq]
  rfl

lemma card_badDiv_range_squarefree {n1 n2 m : ℕ} (hm : Squarefree m) :
    ((Finset.range m).filter (badDiv n1 n2 m)).card = rhoProd n1 n2 m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hm_ne : m ≠ 0 := hm.ne_zero
    by_cases hm1 : m = 1
    · subst hm1
      have hset : (Finset.range 1).filter (badDiv n1 n2 1) = {0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, badDiv,
          Nat.primeFactors_one, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
        omega
      rw [hset, Finset.card_singleton]
      simp [rhoProd]
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      set m' := m / p
      have hmul : m = p * m' := (Nat.mul_div_cancel' hpm).symm
      have hm'pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm_ne) hpm) hp.pos
      have hm'lt : m' < m := by
        have hp2 : 2 ≤ p := hp.two_le
        calc
          m' = 1 * m' := (one_mul m').symm
          _ < p * m' := Nat.mul_lt_mul_of_pos_right (by omega) hm'pos
          _ = m := hmul.symm
      have hcop : Nat.Coprime p m' := by
        rw [hp.coprime_iff_not_dvd]
        intro hpm'
        have hp2 : p * p ∣ m := by
          rw [hmul]
          exact mul_dvd_mul_left p hpm'
        have hunit : IsUnit p := hm p hp2
        exact hp.ne_one (Nat.isUnit_iff.mp hunit)
      have hm'sq : Squarefree m' := by
        rw [hmul] at hm
        exact hm.of_mul_right
      have hpf : m.primeFactors = insert p m'.primeFactors := by
        rw [hmul, Nat.primeFactors_mul hp.ne_zero hm'pos.ne', hp.primeFactors,
          Finset.singleton_union]
      have hpnot : p ∉ m'.primeFactors := by
        intro hmem
        have : p ∣ m' := Nat.dvd_of_mem_primeFactors hmem
        exact (hp.coprime_iff_not_dvd.mp hcop) this
      rw [hmul, card_badDiv_range_mul hp.pos hm'pos hcop,
        card_badDiv_range_prime hp, ih m' hm'lt hm'sq]
      unfold rhoProd
      rw [← hmul, hpf, Finset.prod_insert hpnot]

lemma card_badDiv_Ico_full {n1 n2 A m : ℕ} (hm : Squarefree m) :
    ((Finset.Ico A (A + m)).filter (badDiv n1 n2 m)).card = rhoProd n1 n2 m := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  rw [← card_badDiv_range_squarefree hm]
  refine Finset.card_bij (fun x _ => Nat.mod x m) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨_, hbad⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hmpos), ?_⟩
    exact (badDiv_of_modEq (Nat.mod_modEq x m)).mpr hbad
  · intro x hx y hy hxy
    rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1 with ⟨hAx, hxA⟩
    rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1 with ⟨hAy, hyA⟩
    by_cases hle : x ≤ y
    · have hdvd : m ∣ (y - x) := (Nat.modEq_iff_dvd' hle).mp hxy
      have hlt : y - x < m := by omega
      have h0 : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
    · have hle2 : y ≤ x := by omega
      have hdvd : m ∣ (x - y) := (Nat.modEq_iff_dvd' hle2).mp hxy.symm
      have hlt : x - y < m := by omega
      have h0 : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrlt, hbad⟩
    have hr_lt : r < m := Finset.mem_range.mp hrlt
    set a0 := Nat.mod A m
    have ha0 : a0 < m := Nat.mod_lt A hmpos
    set delta := Nat.mod (m + r - a0) m
    have hdelta : delta < m := Nat.mod_lt _ hmpos
    set x := A + delta
    have hxmod : Nat.mod x m = r := by
      have hsum : a0 + (m + r - a0) = m + r := by omega
      have h1 : x ≡ a0 + delta [MOD m] :=
        Nat.ModEq.add (Nat.mod_modEq A m).symm rfl
      have h2 : a0 + delta ≡ a0 + (m + r - a0) [MOD m] :=
        Nat.ModEq.add rfl (Nat.mod_modEq _ m)
      have h3 : x ≡ m + r [MOD m] := by
        rw [← hsum]
        exact h1.trans h2
      have h4 : m + r ≡ r [MOD m] := by
        unfold Nat.ModEq
        rw [Nat.add_mod_left]
      have h5 : x ≡ r [MOD m] := h3.trans h4
      unfold Nat.ModEq at h5
      rwa [Nat.mod_eq_of_lt hr_lt] at h5
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, hxmod⟩
    have hmodEq : x ≡ r [MOD m] := by
      change Nat.mod x m = Nat.mod r m
      rw [hxmod]
      exact (Nat.mod_eq_of_lt hr_lt).symm
    exact (badDiv_of_modEq hmodEq).mpr hbad

lemma card_badDiv_Ico_mul {n1 n2 A m q : ℕ} (hm : Squarefree m) :
    ((Finset.Ico A (A + q * m)).filter (badDiv n1 n2 m)).card = q * rhoProd n1 n2 m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Ico A (A + (q + 1) * m) =
        Finset.Ico A (A + q * m) ∪ Finset.Ico (A + q * m) (A + q * m + m) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Ico]
      have : A + (q + 1) * m = A + q * m + m := by ring
      omega
    have hdisj : Disjoint (Finset.Ico A (A + q * m)) (Finset.Ico (A + q * m) (A + q * m + m)) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [Finset.mem_Ico] at h1 h2
      omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      ih, card_badDiv_Ico_full hm]
    ring

lemma card_badDiv_Ico_approx {n1 n2 A Y m : ℕ} (hm : Squarefree m) :
    |(((Finset.Ico A (A + Y)).filter (badDiv n1 n2 m)).card : ℝ) -
        (Y : ℝ) * ((rhoProd n1 n2 m : ℝ) / (m : ℝ))| ≤
      (rhoProd n1 n2 m : ℝ) := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  set q := Y / m
  have hlo_nat : q * m ≤ Y := by
    have := Nat.div_mul_le_self Y m
    exact this
  have hhi_nat : Y ≤ (q + 1) * m := by
    have hdiv : m * q + Nat.mod Y m = Y := Nat.div_add_mod Y m
    have hmod : Nat.mod Y m < m := Nat.mod_lt Y hmpos
    have hmul : (q + 1) * m = m * q + m := by ring
    omega
  have hsub1 : (Finset.Ico A (A + q * m)).filter (badDiv n1 n2 m) ⊆
      (Finset.Ico A (A + Y)).filter (badDiv n1 n2 m) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hI, hb⟩
    rcases Finset.mem_Ico.mp hI with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, by omega⟩, hb⟩
  have hsub2 : (Finset.Ico A (A + Y)).filter (badDiv n1 n2 m) ⊆
      (Finset.Ico A (A + (q + 1) * m)).filter (badDiv n1 n2 m) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hI, hb⟩
    rcases Finset.mem_Ico.mp hI with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, by omega⟩, hb⟩
  have hN_lo : (q : ℝ) * (rhoProd n1 n2 m : ℝ) ≤
      (((Finset.Ico A (A + Y)).filter (badDiv n1 n2 m)).card : ℝ) := by
    have h := Finset.card_le_card hsub1
    rw [card_badDiv_Ico_mul hm] at h
    exact_mod_cast h
  have hN_hi : (((Finset.Ico A (A + Y)).filter (badDiv n1 n2 m)).card : ℝ) ≤
      ((q : ℝ) + 1) * (rhoProd n1 n2 m : ℝ) := by
    have h := Finset.card_le_card hsub2
    rw [card_badDiv_Ico_mul hm] at h
    exact_mod_cast h
  have hY_lo : (q : ℝ) * (rhoProd n1 n2 m : ℝ) ≤
      (Y : ℝ) * ((rhoProd n1 n2 m : ℝ) / (m : ℝ)) := by
    have h1 : (q : ℝ) * (m : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hlo_nat
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
    have hrR : (0 : ℝ) ≤ (rhoProd n1 n2 m : ℝ) := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hmR]
    calc
      (q : ℝ) * (rhoProd n1 n2 m : ℝ) * (m : ℝ)
        = ((q : ℝ) * (m : ℝ)) * (rhoProd n1 n2 m : ℝ) := by ring
      _ ≤ (Y : ℝ) * (rhoProd n1 n2 m : ℝ) := mul_le_mul_of_nonneg_right h1 hrR
  have hY_hi : (Y : ℝ) * ((rhoProd n1 n2 m : ℝ) / (m : ℝ)) ≤
      ((q : ℝ) + 1) * (rhoProd n1 n2 m : ℝ) := by
    have h1 : (Y : ℝ) ≤ ((q : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hhi_nat
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
    have hrR : (0 : ℝ) ≤ (rhoProd n1 n2 m : ℝ) := by positivity
    rw [← mul_div_assoc, div_le_iff₀ hmR]
    calc
      (Y : ℝ) * (rhoProd n1 n2 m : ℝ)
        ≤ (((q : ℝ) + 1) * (m : ℝ)) * (rhoProd n1 n2 m : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hrR
      _ = ((q : ℝ) + 1) * (rhoProd n1 n2 m : ℝ) * (m : ℝ) := by ring
  rw [abs_le]
  constructor <;> linarith

/-! ### Multiplicative Sieve Functions and Squarefree Divisor Helpers -/

def sieveDivs (z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter (fun m => Squarefree m ∧ ∀ ℓ ∈ m.primeFactors, 5 ≤ ℓ)

noncomputable def omegaVal (n1 n2 m : ℕ) : ℝ :=
  (rhoProd n1 n2 m : ℝ) / (m : ℝ)

noncomputable def gVal (n1 n2 m : ℕ) : ℝ :=
  ∏ ℓ ∈ m.primeFactors, ((ℓ : ℝ) - (rho n1 n2 ℓ : ℝ)) / (rho n1 n2 ℓ : ℝ)

noncomputable def hVal (n1 n2 m : ℕ) : ℝ :=
  ∏ ℓ ∈ m.primeFactors, (rho n1 n2 ℓ : ℝ) / ((ℓ : ℝ) - (rho n1 n2 ℓ : ℝ))

noncomputable def muSign (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m.primeFactors.card

lemma prod_primeFactors_of_squarefree {m : ℕ} (hm : Squarefree m) :
    ∏ p ∈ m.primeFactors, p = m := by
  exact Nat.prod_primeFactors_of_squarefree hm

lemma divisors_eq_image_powerset_of_squarefree {m : ℕ} (hm : Squarefree m) :
    m.divisors = m.primeFactors.powerset.image (fun S => ∏ p ∈ S, p) := by
  have hmne : m ≠ 0 := hm.ne_zero
  ext d
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨hdm, _⟩
    have hdsq : Squarefree d := hm.squarefree_of_dvd hdm
    refine ⟨d.primeFactors, Nat.primeFactors_mono hdm hmne, prod_primeFactors_of_squarefree hdsq⟩
  · rintro ⟨S, hS, rfl⟩
    refine ⟨?_, hmne⟩
    refine prod_primes_dvd_of_forall_dvd
      (fun p hp => Nat.prime_of_mem_primeFactors (hS hp))
      (fun p hp => Nat.dvd_of_mem_primeFactors (hS hp))

lemma primeFactors_prod_primes {S : Finset ℕ} (hprime : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : Nat.Prime p := hprime p (Finset.mem_insert_self p s)
    have hs_pos : ∏ q ∈ s, q ≠ 0 :=
      (Finset.prod_pos fun q hq => (hprime q (Finset.mem_insert_of_mem hq)).pos).ne'
    rw [Finset.prod_insert hps, Nat.primeFactors_mul hp.ne_zero hs_pos, hp.primeFactors,
      ih (fun q hq => hprime q (Finset.mem_insert_of_mem hq)), Finset.singleton_union]

lemma sum_divisors_eq_prod_one_add {m : ℕ} (hm : Squarefree m) (f : ℕ → ℝ) :
    ∑ d ∈ m.divisors, (∏ p ∈ d.primeFactors, f p) = ∏ p ∈ m.primeFactors, (1 + f p) := by
  rw [Finset.prod_one_add, divisors_eq_image_powerset_of_squarefree hm]
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hprime : ∀ p ∈ S, Nat.Prime p :=
      fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp)
    rw [primeFactors_prod_primes hprime]
  · intro S1 hS1 S2 hS2 heq
    dsimp only at heq
    have h1 : ∀ p ∈ S1, Nat.Prime p :=
      fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS1 hp)
    have h2 : ∀ p ∈ S2, Nat.Prime p :=
      fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS2 hp)
    rw [← primeFactors_prod_primes h1, ← primeFactors_prod_primes h2, heq]

lemma sum_muSign_divisors {m : ℕ} (hm : Squarefree m) :
    ∑ d ∈ m.divisors, muSign d = if m = 1 then 1 else 0 := by
  have heq : ∑ d ∈ m.divisors, muSign d =
      ∑ d ∈ m.divisors, ∏ _p ∈ d.primeFactors, (-1 : ℝ) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [muSign]
  rw [heq, sum_divisors_eq_prod_one_add hm (fun _ => (-1 : ℝ))]
  have hzero : ∀ p ∈ m.primeFactors, (1 : ℝ) + (-1 : ℝ) = 0 := fun _ _ => by ring
  by_cases hm1 : m = 1
  · subst hm1
    simp
  · rw [ite_eq_right hm1]
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
    have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne_zero⟩
    exact Finset.prod_eq_zero hmem (by ring)

lemma sieveDivs_mem_props {z m : ℕ} (hm : m ∈ sieveDivs z) :
    1 ≤ m ∧ m ≤ z ∧ Squarefree m ∧ ∀ ℓ ∈ m.primeFactors, 5 ≤ ℓ := by
  rcases Finset.mem_filter.mp hm with ⟨hIcc, hsq, h5⟩
  rcases Finset.mem_Icc.mp hIcc with ⟨h1, hz⟩
  exact ⟨h1, hz, hsq, h5⟩

lemma sieveDivs_dvd_mem {z d m : ℕ} (hm : m ∈ sieveDivs z) (hdm : d ∣ m) :
    d ∈ sieveDivs z := by
  rcases sieveDivs_mem_props hm with ⟨hm1, hmz, hmsq, hm5⟩
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0] at hdm
    have : m = 0 := zero_dvd_iff.mp hdm
    omega
  have hd_le : d ≤ z := le_trans (Nat.le_of_dvd (by omega) hdm) hmz
  have hdsq : Squarefree d := hmsq.squarefree_of_dvd hdm
  have hd5 : ∀ ℓ ∈ d.primeFactors, 5 ≤ ℓ :=
    fun ℓ hℓ => hm5 ℓ (Nat.primeFactors_mono hdm (by omega) hℓ)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hdsq, hd5⟩

lemma omegaVal_eq_prod {n1 n2 m : ℕ} (hm : Squarefree m) :
    omegaVal n1 n2 m = ∏ ℓ ∈ m.primeFactors, (rho n1 n2 ℓ : ℝ) / (ℓ : ℝ) := by
  unfold omegaVal rhoProd
  rw [Finset.prod_div_distrib, Nat.cast_prod]
  congr 1
  rw [← Nat.cast_prod, prod_primeFactors_of_squarefree hm]

lemma omegaVal_pos {n1 n2 m : ℕ} (hm : Squarefree m) : 0 < omegaVal n1 n2 m := by
  rw [omegaVal_eq_prod hm]
  refine Finset.prod_pos fun ℓ hℓ => ?_
  have hρ : (1 : ℝ) ≤ (rho n1 n2 ℓ : ℝ) := by exact_mod_cast one_le_rho n1 n2 ℓ
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hℓ).pos
  positivity

lemma gVal_pos {n1 n2 m : ℕ} (h5 : ∀ ℓ ∈ m.primeFactors, 5 ≤ ℓ) : 0 < gVal n1 n2 m := by
  unfold gVal
  refine Finset.prod_pos fun ℓ hℓ => ?_
  have hℓ5 : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h5 ℓ hℓ
  have hρ1 : (1 : ℝ) ≤ (rho n1 n2 ℓ : ℝ) := by exact_mod_cast one_le_rho n1 n2 ℓ
  have hρ3 : (rho n1 n2 ℓ : ℝ) ≤ 3 := by exact_mod_cast rho_le_three n1 n2 ℓ
  have : (0 : ℝ) < (ℓ : ℝ) - (rho n1 n2 ℓ : ℝ) := by linarith
  positivity

lemma hVal_pos {n1 n2 m : ℕ} (h5 : ∀ ℓ ∈ m.primeFactors, 5 ≤ ℓ) : 0 < hVal n1 n2 m := by
  unfold hVal
  refine Finset.prod_pos fun ℓ hℓ => ?_
  have hℓ5 : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h5 ℓ hℓ
  have hρ1 : (1 : ℝ) ≤ (rho n1 n2 ℓ : ℝ) := by exact_mod_cast one_le_rho n1 n2 ℓ
  have hρ3 : (rho n1 n2 ℓ : ℝ) ≤ 3 := by exact_mod_cast rho_le_three n1 n2 ℓ
  have : (0 : ℝ) < (ℓ : ℝ) - (rho n1 n2 ℓ : ℝ) := by linarith
  positivity

lemma gVal_mul_hVal {n1 n2 m : ℕ} (h5 : ∀ ℓ ∈ m.primeFactors, 5 ≤ ℓ) :
    gVal n1 n2 m * hVal n1 n2 m = 1 := by
  unfold gVal hVal
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun ℓ hℓ => ?_
  have hℓ5 : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h5 ℓ hℓ
  have hρ1 : (1 : ℝ) ≤ (rho n1 n2 ℓ : ℝ) := by exact_mod_cast one_le_rho n1 n2 ℓ
  have hρ3 : (rho n1 n2 ℓ : ℝ) ≤ 3 := by exact_mod_cast rho_le_three n1 n2 ℓ
  have h1 : (ℓ : ℝ) - (rho n1 n2 ℓ : ℝ) ≠ 0 := by linarith
  have h2 : (rho n1 n2 ℓ : ℝ) ≠ 0 := by linarith
  field_simp

lemma inv_omegaVal_eq_sum_gVal {n1 n2 m : ℕ} (hm : Squarefree m) :
    1 / omegaVal n1 n2 m = ∑ r ∈ m.divisors, gVal n1 n2 r := by
  have h1 : ∑ r ∈ m.divisors, gVal n1 n2 r =
      ∏ ℓ ∈ m.primeFactors, (1 + ((ℓ : ℝ) - (rho n1 n2 ℓ : ℝ)) / (rho n1 n2 ℓ : ℝ)) :=
    sum_divisors_eq_prod_one_add hm (fun ℓ => ((ℓ : ℝ) - (rho n1 n2 ℓ : ℝ)) / (rho n1 n2 ℓ : ℝ))
  rw [h1, omegaVal_eq_prod hm, one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun ℓ hℓ => ?_
  have hρ1 : (1 : ℝ) ≤ (rho n1 n2 ℓ : ℝ) := by exact_mod_cast one_le_rho n1 n2 ℓ
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hℓ).pos
  field_simp
  ring

lemma inv_omegaVal_mul_gVal_eq_sum_hVal {n1 n2 m : ℕ} (hm : Squarefree m)
    (h5 : ∀ ℓ ∈ m.primeFactors, 5 ≤ ℓ) :
    1 / (omegaVal n1 n2 m * gVal n1 n2 m) = ∑ u ∈ m.divisors, hVal n1 n2 u := by
  have h1 : ∑ u ∈ m.divisors, hVal n1 n2 u =
      ∏ ℓ ∈ m.primeFactors, (1 + (rho n1 n2 ℓ : ℝ) / ((ℓ : ℝ) - (rho n1 n2 ℓ : ℝ))) :=
    sum_divisors_eq_prod_one_add hm (fun ℓ => (rho n1 n2 ℓ : ℝ) / ((ℓ : ℝ) - (rho n1 n2 ℓ : ℝ)))
  rw [h1, omegaVal_eq_prod hm]
  unfold gVal
  rw [← Finset.prod_mul_distrib, one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun ℓ hℓ => ?_
  have hℓ5 : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h5 ℓ hℓ
  have hρ1 : (1 : ℝ) ≤ (rho n1 n2 ℓ : ℝ) := by exact_mod_cast one_le_rho n1 n2 ℓ
  have hρ3 : (rho n1 n2 ℓ : ℝ) ≤ 3 := by exact_mod_cast rho_le_three n1 n2 ℓ
  have hsub : (ℓ : ℝ) - (rho n1 n2 ℓ : ℝ) ≠ 0 := by linarith
  have hρne : (rho n1 n2 ℓ : ℝ) ≠ 0 := by linarith
  have hℓne : (ℓ : ℝ) ≠ 0 := by linarith
  field_simp
  ring

lemma coprime_of_mul_squarefree {a b : ℕ} (h : Squarefree (a * b)) : Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hdvd : Nat.gcd a b * Nat.gcd a b ∣ a * b :=
    mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  exact Nat.isUnit_iff.mp (h (Nat.gcd a b) hdvd)

lemma squarefree_lcm {d1 d2 : ℕ} (h1 : Squarefree d1) (h2 : Squarefree d2) :
    Squarefree (Nat.lcm d1 d2) := by
  have h1ne : d1 ≠ 0 := h1.ne_zero
  have h2ne : d2 ≠ 0 := h2.ne_zero
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hvp1 : d1.factorization p ≤ 1 := by
    by_contra hgt
    have h2p : p ^ 2 ∣ d1 := (hp.pow_dvd_iff_le_factorization h1ne).mpr (by omega)
    exact hp.ne_one (Nat.isUnit_iff.mp (h1 p (by simpa [sq] using h2p)))
  have hvp2 : d2.factorization p ≤ 1 := by
    by_contra hgt
    have h2p : p ^ 2 ∣ d2 := (hp.pow_dvd_iff_le_factorization h2ne).mpr (by omega)
    exact hp.ne_one (Nat.isUnit_iff.mp (h2 p (by simpa [sq] using h2p)))
  have hvlcm : (Nat.lcm d1 d2).factorization p =
      max (d1.factorization p) (d2.factorization p) := by
    rw [Nat.factorization_lcm h1ne h2ne, Finsupp.sup_apply]
  have h2lcm : 2 ≤ (Nat.lcm d1 d2).factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero h1ne h2ne)).mp
      (by simpa [sq] using hpp)
  omega

lemma omegaVal_lcm {n1 n2 d1 d2 : ℕ} (h1 : Squarefree d1) (h2 : Squarefree d2) :
    omegaVal n1 n2 (Nat.lcm d1 d2) =
      omegaVal n1 n2 d1 * omegaVal n1 n2 d2 * (1 / omegaVal n1 n2 (Nat.gcd d1 d2)) := by
  have h1ne : d1 ≠ 0 := h1.ne_zero
  have h2ne : d2 ≠ 0 := h2.ne_zero
  have hlcm_sq : Squarefree (Nat.lcm d1 d2) := squarefree_lcm h1 h2
  have hgcd_sq : Squarefree (Nat.gcd d1 d2) := h1.squarefree_of_dvd (Nat.gcd_dvd_left d1 d2)
  rw [omegaVal_eq_prod hlcm_sq, omegaVal_eq_prod h1, omegaVal_eq_prod h2,
    omegaVal_eq_prod hgcd_sq, primeFactors_lcm_of_ne_zero h1ne h2ne,
    primeFactors_gcd_of_ne_zero h1ne h2ne]
  have hmul_inter := Finset.prod_union_inter (s₁ := d1.primeFactors) (s₂ := d2.primeFactors)
    (f := fun ℓ => (rho n1 n2 ℓ : ℝ) / (ℓ : ℝ))
  have hgcd_pos : 0 < ∏ ℓ ∈ d1.primeFactors ∩ d2.primeFactors, (rho n1 n2 ℓ : ℝ) / (ℓ : ℝ) := by
    rw [← primeFactors_gcd_of_ne_zero h1ne h2ne, ← omegaVal_eq_prod hgcd_sq]
    exact omegaVal_pos hgcd_sq
  have hne : (∏ ℓ ∈ d1.primeFactors ∩ d2.primeFactors, (rho n1 n2 ℓ : ℝ) / (ℓ : ℝ)) ≠ 0 :=
    hgcd_pos.ne'
  field_simp [hne]
  linarith

lemma hVal_mul_of_coprime {n1 n2 a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    hVal n1 n2 (a * b) = hVal n1 n2 a * hVal n1 n2 b := by
  unfold hVal
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union]
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have h1 : p ∣ a := Nat.dvd_of_mem_primeFactors hp1
  have h2 : p ∣ b := Nat.dvd_of_mem_primeFactors hp2
  have h3 : p ∣ Nat.gcd a b := Nat.dvd_gcd h1 h2
  rw [hcop.gcd_eq_one] at h3
  exact (Nat.prime_of_mem_primeFactors hp1).ne_one (Nat.isUnit_iff.mp (isUnit_of_dvd_one h3))

lemma muSign_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    muSign (a * b) = muSign a * muSign b := by
  unfold muSign
  rw [Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint, pow_add]
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have h1 : p ∣ a := Nat.dvd_of_mem_primeFactors hp1
  have h2 : p ∣ b := Nat.dvd_of_mem_primeFactors hp2
  have h3 : p ∣ Nat.gcd a b := Nat.dvd_gcd h1 h2
  rw [hcop.gcd_eq_one] at h3
  exact (Nat.prime_of_mem_primeFactors hp1).ne_one (Nat.isUnit_iff.mp (isUnit_of_dvd_one h3))

lemma muSign_sq (m : ℕ) : muSign m * muSign m = 1 := by
  unfold muSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

lemma abs_muSign (m : ℕ) : |muSign m| = 1 := by
  unfold muSign
  rw [abs_pow, abs_neg, abs_one, one_pow]

/-! ### Elementary 3D Selberg Upper-Bound Sieve -/

def unsiftedMod (n1 n2 z x : ℕ) : Prop :=
  ∀ ℓ ≤ z, 5 ≤ ℓ → Nat.Prime ℓ → ¬ badMod n1 n2 ℓ x

instance instDecidableUnsiftedMod (n1 n2 z x : ℕ) : Decidable (unsiftedMod n1 n2 z x) := by
  unfold unsiftedMod
  infer_instance

noncomputable def selbergG (n1 n2 z : ℕ) : ℝ :=
  ∑ r ∈ sieveDivs z, hVal n1 n2 r

noncomputable def selbergY (n1 n2 z r : ℕ) : ℝ :=
  muSign r * hVal n1 n2 r / selbergG n1 n2 z

noncomputable def selbergLam (n1 n2 z d : ℕ) : ℝ :=
  (1 / omegaVal n1 n2 d) *
    ∑ r ∈ (sieveDivs z).filter (fun r => d ∣ r), muSign (r / d) * selbergY n1 n2 z r

lemma selbergG_ge_one {n1 n2 z : ℕ} (hz : 1 ≤ z) : (1 : ℝ) ≤ selbergG n1 n2 z := by
  have h1mem : 1 ∈ sieveDivs z :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz⟩, squarefree_one, by simp⟩
  have h1 : hVal n1 n2 1 = 1 := by simp [hVal]
  rw [← h1]
  exact Finset.single_le_sum (fun r hr => (hVal_pos (sieveDivs_mem_props hr).2.2.2).le) h1mem

lemma selbergLam_one {n1 n2 z : ℕ} (hz : 1 ≤ z) : selbergLam n1 n2 z 1 = 1 := by
  have hG_pos : 0 < selbergG n1 n2 z := lt_of_lt_of_le zero_lt_one (selbergG_ge_one hz)
  have hfilt : (sieveDivs z).filter (fun r => 1 ∣ r) = sieveDivs z := by
    ext r; simp
  have hom1 : omegaVal n1 n2 1 = 1 := by simp [omegaVal, rhoProd]
  simp only [selbergLam, selbergY, hfilt, hom1, div_one, one_mul, Nat.div_one]
  have hrew : ∑ r ∈ sieveDivs z, muSign r * (muSign r * hVal n1 n2 r / selbergG n1 n2 z) =
      (∑ r ∈ sieveDivs z, hVal n1 n2 r) / selbergG n1 n2 z := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    calc
      muSign r * (muSign r * hVal n1 n2 r / selbergG n1 n2 z)
        = (muSign r * muSign r) * hVal n1 n2 r / selbergG n1 n2 z := by ring
      _ = 1 * hVal n1 n2 r / selbergG n1 n2 z := by rw [muSign_sq]
      _ = hVal n1 n2 r / selbergG n1 n2 z := by ring
  rw [hrew]
  exact div_self hG_pos.ne'

lemma selbergLam_mobius {n1 n2 z s : ℕ} (hs : s ∈ sieveDivs z) :
    ∑ d ∈ (sieveDivs z).filter (fun d => s ∣ d),
        selbergLam n1 n2 z d * omegaVal n1 n2 d = selbergY n1 n2 z s := by
  set D := sieveDivs z
  have hsimp : ∑ d ∈ D.filter (fun d => s ∣ d), selbergLam n1 n2 z d * omegaVal n1 n2 d =
      ∑ d ∈ D.filter (fun d => s ∣ d),
        ∑ r ∈ D.filter (fun r => d ∣ r), muSign (r / d) * selbergY n1 n2 z r := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdD : d ∈ D := (Finset.mem_filter.mp hd).1
    have hpos : omegaVal n1 n2 d ≠ 0 := (omegaVal_pos (sieveDivs_mem_props hdD).2.2.1).ne'
    simp only [selbergLam]
    field_simp [hpos]
    rfl
  rw [hsimp]
  have hswap :
      ∑ d ∈ D.filter (fun d => s ∣ d),
        ∑ r ∈ D.filter (fun r => d ∣ r), muSign (r / d) * selbergY n1 n2 z r =
      ∑ r ∈ D.filter (fun r => s ∣ r),
        selbergY n1 n2 z r * (∑ d ∈ D.filter (fun d => s ∣ d ∧ d ∣ r), muSign (r / d)) := by
    calc
      ∑ d ∈ D.filter (fun d => s ∣ d),
          ∑ r ∈ D.filter (fun r => d ∣ r), muSign (r / d) * selbergY n1 n2 z r
        = ∑ d ∈ D, ∑ r ∈ D,
            if s ∣ d ∧ d ∣ r then muSign (r / d) * selbergY n1 n2 z r else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hsd : s ∣ d
          · simp only [hsd, true_and, ite_true, Finset.sum_filter]
          · simp [hsd]
      _ = ∑ r ∈ D, ∑ d ∈ D,
            if s ∣ d ∧ d ∣ r then muSign (r / d) * selbergY n1 n2 z r else 0 := Finset.sum_comm
      _ = ∑ r ∈ D.filter (fun r => s ∣ r),
            selbergY n1 n2 z r * (∑ d ∈ D.filter (fun d => s ∣ d ∧ d ∣ r), muSign (r / d)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hsr : s ∣ r
          · rw [ite_eq_left hsr, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun d _ => ?_
            split_ifs <;> ring
          · rw [ite_eq_right hsr]
            refine Finset.sum_eq_zero fun d _ => ?_
            rw [ite_eq_right]
            rintro ⟨h1, h2⟩
            exact hsr (dvd_trans h1 h2)
  rw [hswap]
  have hinner : ∀ r ∈ D.filter (fun r => s ∣ r),
      ∑ d ∈ D.filter (fun d => s ∣ d ∧ d ∣ r), muSign (r / d) =
        if r = s then 1 else 0 := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrD, hsr⟩
    have hrsq : Squarefree r := (sieveDivs_mem_props hrD).2.2.1
    have hspos : 0 < s := (sieveDivs_mem_props hs).1
    have hrpos : 0 < r := (sieveDivs_mem_props hrD).1
    have hqsq : Squarefree (r / s) := hrsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hsr)
    have hbij :
        ∑ d ∈ D.filter (fun d => s ∣ d ∧ d ∣ r), muSign (r / d) =
          ∑ u ∈ (r / s).divisors, muSign u := by
      refine Finset.sum_bij (fun d _ => r / d) ?_ ?_ ?_ ?_
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨_, hsd, hdr⟩
        refine Nat.mem_divisors.mpr ⟨?_, (Nat.div_pos (Nat.le_of_dvd hrpos hsr) hspos).ne'⟩
        rcases hsd with ⟨k, rfl⟩
        rcases hdr with ⟨u, hru⟩
        have hdiv1 : r / (s * k) = u := by
          rw [hru]
          have hsk : 0 < s * k := by
            by_contra h0
            have : s * k = 0 := by omega
            rw [this, zero_mul] at hru
            omega
          exact Nat.mul_div_cancel_left u hsk
        have hdiv2 : r / s = k * u := by
          rw [hru, mul_assoc]
          exact Nat.mul_div_cancel_left (k * u) hspos
        rw [hdiv1, hdiv2]
        exact dvd_mul_left u k
      · intro d1 hd1 d2 hd2 heq
        have hd1r : d1 ∣ r := (Finset.mem_filter.mp hd1).2.2
        have hd2r : d2 ∣ r := (Finset.mem_filter.mp hd2).2.2
        have h1 : d1 * (r / d1) = r := Nat.mul_div_cancel' hd1r
        have h2 : d2 * (r / d2) = r := Nat.mul_div_cancel' hd2r
        have hqpos : 0 < r / d1 :=
          Nat.div_pos (Nat.le_of_dvd hrpos hd1r) (sieveDivs_mem_props (Finset.mem_filter.mp hd1).1).1
        rw [heq] at h1
        exact Nat.eq_of_mul_eq_mul_right (heq ▸ hqpos) (h1.trans h2.symm)
      · intro u hu
        rcases Nat.mem_divisors.mp hu with ⟨huq, _⟩
        rcases huq with ⟨k, hk⟩
        set d := s * k
        have hmul : d * u = r := by
          calc
            d * u = s * (u * k) := by simp only [d]; ring
            _ = s * (r / s) := by rw [← hk]
            _ = r := Nat.mul_div_cancel' hsr
        have hdr : d ∣ r := ⟨u, hmul.symm⟩
        have hdD : d ∈ D := sieveDivs_dvd_mem hrD hdr
        have hdpos : 0 < d := (sieveDivs_mem_props hdD).1
        refine ⟨d, Finset.mem_filter.mpr ⟨hdD, ⟨k, rfl⟩, hdr⟩, ?_⟩
        rw [← hmul]
        exact Nat.mul_div_cancel_left u hdpos
      · intro _ _
        rfl
    rw [hbij, sum_muSign_divisors hqsq]
    by_cases hrs : r = s
    · subst hrs
      rw [Nat.div_self hspos, ite_eq_left rfl, ite_eq_left rfl]
    · have hne1 : r / s ≠ 1 := by
        intro h1
        have := Nat.mul_div_cancel' hsr
        rw [h1, mul_one] at this
        exact hrs this.symm
      rw [ite_eq_right hne1, ite_eq_right hrs]
  calc
    ∑ r ∈ D.filter (fun r => s ∣ r),
        selbergY n1 n2 z r * (∑ d ∈ D.filter (fun d => s ∣ d ∧ d ∣ r), muSign (r / d))
      = ∑ r ∈ D.filter (fun r => s ∣ r), selbergY n1 n2 z r * (if r = s then 1 else 0) :=
        Finset.sum_congr rfl fun r hr => by rw [hinner r hr]
    _ = selbergY n1 n2 z s := by
        rw [Finset.sum_eq_single s]
        · simp
        · intro r _ hne
          simp [hne]
        · intro hnot
          exfalso
          exact hnot (Finset.mem_filter.mpr ⟨hs, dvd_refl s⟩)

lemma selbergLam_quad {n1 n2 z : ℕ} (hz : 1 ≤ z) :
    ∑ d1 ∈ sieveDivs z, ∑ d2 ∈ sieveDivs z,
        selbergLam n1 n2 z d1 * selbergLam n1 n2 z d2 * omegaVal n1 n2 (Nat.lcm d1 d2) =
      1 / selbergG n1 n2 z := by
  set D := sieveDivs z
  have hG_pos : 0 < selbergG n1 n2 z := lt_of_lt_of_le zero_lt_one (selbergG_ge_one hz)
  have hexp : ∀ d1 ∈ D, ∀ d2 ∈ D,
      selbergLam n1 n2 z d1 * selbergLam n1 n2 z d2 * omegaVal n1 n2 (Nat.lcm d1 d2) =
        ∑ r ∈ D, if r ∣ d1 ∧ r ∣ d2 then
          gVal n1 n2 r * (selbergLam n1 n2 z d1 * omegaVal n1 n2 d1) *
            (selbergLam n1 n2 z d2 * omegaVal n1 n2 d2) else 0 := by
    intro d1 hd1 d2 hd2
    have h1sq : Squarefree d1 := (sieveDivs_mem_props hd1).2.2.1
    have h2sq : Squarefree d2 := (sieveDivs_mem_props hd2).2.2.1
    have hgcd_sq : Squarefree (Nat.gcd d1 d2) := h1sq.squarefree_of_dvd (Nat.gcd_dvd_left d1 d2)
    rw [omegaVal_lcm h1sq h2sq, inv_omegaVal_eq_sum_gVal hgcd_sq]
    have hsub : (Nat.gcd d1 d2).divisors = D.filter (fun r => r ∣ d1 ∧ r ∣ d2) := by
      ext r
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, _⟩
        exact ⟨sieveDivs_dvd_mem hd1 h1, h1, h2⟩
      · rintro ⟨_, h1, h2⟩
        exact ⟨⟨h1, h2⟩, Nat.gcd_ne_zero_left h1sq.ne_zero⟩
    rw [hsub, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> ring
  have hstep1 :
      ∑ d1 ∈ D, ∑ d2 ∈ D,
          selbergLam n1 n2 z d1 * selbergLam n1 n2 z d2 * omegaVal n1 n2 (Nat.lcm d1 d2) =
      ∑ r ∈ D, gVal n1 n2 r *
        (∑ d ∈ D.filter (fun d => r ∣ d), selbergLam n1 n2 z d * omegaVal n1 n2 d) ^ 2 := by
    calc
      ∑ d1 ∈ D, ∑ d2 ∈ D,
          selbergLam n1 n2 z d1 * selbergLam n1 n2 z d2 * omegaVal n1 n2 (Nat.lcm d1 d2)
        = ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ r ∈ D,
            if r ∣ d1 ∧ r ∣ d2 then
              gVal n1 n2 r * (selbergLam n1 n2 z d1 * omegaVal n1 n2 d1) *
                (selbergLam n1 n2 z d2 * omegaVal n1 n2 d2)
            else 0 :=
          Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 =>
            hexp d1 hd1 d2 hd2
      _ = ∑ d1 ∈ D, ∑ r ∈ D, ∑ d2 ∈ D,
            if r ∣ d1 ∧ r ∣ d2 then
              gVal n1 n2 r * (selbergLam n1 n2 z d1 * omegaVal n1 n2 d1) *
                (selbergLam n1 n2 z d2 * omegaVal n1 n2 d2)
            else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r ∈ D, ∑ d1 ∈ D, ∑ d2 ∈ D,
            if r ∣ d1 ∧ r ∣ d2 then
              gVal n1 n2 r * (selbergLam n1 n2 z d1 * omegaVal n1 n2 d1) *
                (selbergLam n1 n2 z d2 * omegaVal n1 n2 d2)
            else 0 := Finset.sum_comm
      _ = ∑ r ∈ D, gVal n1 n2 r *
            (∑ d ∈ D.filter (fun d => r ∣ d), selbergLam n1 n2 z d * omegaVal n1 n2 d) ^ 2 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun d1 _ => ?_
          by_cases h1 : r ∣ d1
          · rw [ite_eq_left h1, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun d2 _ => ?_
            by_cases h2 : r ∣ d2
            · simp only [h1, h2, and_self, ite_true]
              ring
            · simp [h1, h2]
          · simp [h1]
  rw [hstep1]
  calc
    ∑ r ∈ D, gVal n1 n2 r *
        (∑ d ∈ D.filter (fun d => r ∣ d), selbergLam n1 n2 z d * omegaVal n1 n2 d) ^ 2
      = ∑ r ∈ D, gVal n1 n2 r * (selbergY n1 n2 z r) ^ 2 :=
        Finset.sum_congr rfl fun r hr => by rw [selbergLam_mobius hr]
    _ = ∑ r ∈ D, hVal n1 n2 r / (selbergG n1 n2 z) ^ 2 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hgh := gVal_mul_hVal (n1 := n1) (n2 := n2) (sieveDivs_mem_props hr).2.2.2
        simp only [selbergY]
        calc
          gVal n1 n2 r * (muSign r * hVal n1 n2 r / selbergG n1 n2 z) ^ 2
            = (gVal n1 n2 r * hVal n1 n2 r) * (muSign r * muSign r) * hVal n1 n2 r /
                (selbergG n1 n2 z) ^ 2 := by ring
          _ = 1 * 1 * hVal n1 n2 r / (selbergG n1 n2 z) ^ 2 := by rw [hgh, muSign_sq]
          _ = hVal n1 n2 r / (selbergG n1 n2 z) ^ 2 := by ring
    _ = selbergG n1 n2 z / (selbergG n1 n2 z) ^ 2 := by rw [← Finset.sum_div]; rfl
    _ = 1 / selbergG n1 n2 z := by field_simp [hG_pos.ne']

lemma abs_selbergLam_le_one {n1 n2 z d : ℕ} (hz : 1 ≤ z) (hd : d ∈ sieveDivs z) :
    |selbergLam n1 n2 z d| ≤ 1 := by
  set D := sieveDivs z
  set G := selbergG n1 n2 z
  have hG_pos : 0 < G := lt_of_lt_of_le zero_lt_one (selbergG_ge_one hz)
  rcases sieveDivs_mem_props hd with ⟨hd1, hdz, hdsq, hd5⟩
  have hdne : d ≠ 0 := by omega
  have hbij :
      ∑ r ∈ D.filter (fun r => d ∣ r), muSign (r / d) * selbergY n1 n2 z r =
        (muSign d * hVal n1 n2 d / G) *
          ∑ t ∈ D.filter (fun t => t ≤ z / d ∧ Nat.Coprime d t), hVal n1 n2 t := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ => r / d) ?_ ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrD, hdr⟩
      have hr_props := sieveDivs_mem_props hrD
      have htd : r / d ∣ r := Nat.div_dvd_of_dvd hdr
      have htD : r / d ∈ D := sieveDivs_dvd_mem hrD htd
      have ht_le : r / d ≤ z / d := Nat.div_le_div_right hr_props.2.1
      have hcop : Nat.Coprime d (r / d) := by
        have hmul : d * (r / d) = r := Nat.mul_div_cancel' hdr
        exact coprime_of_mul_squarefree (hmul.symm ▸ hr_props.2.2.1)
      exact Finset.mem_filter.mpr ⟨htD, ht_le, hcop⟩
    · intro r1 hr1 r2 hr2 heq
      have h1 : d * (r1 / d) = r1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr1).2
      have h2 : d * (r2 / d) = r2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr2).2
      rw [← h1, ← h2, heq]
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htD, htle, hcop⟩
      rcases sieveDivs_mem_props htD with ⟨ht1, _, htsq, ht5⟩
      have hdt_le : d * t ≤ z := le_trans (Nat.mul_le_mul_left d htle) (Nat.mul_div_le z d)
      have hdt_sq : Squarefree (d * t) := (Nat.squarefree_mul hcop).mpr ⟨hdsq, htsq⟩
      have hdt_5 : ∀ ℓ ∈ (d * t).primeFactors, 5 ≤ ℓ := by
        intro ℓ hℓ
        rw [Nat.primeFactors_mul hdne (by omega : t ≠ 0), Finset.mem_union] at hℓ
        rcases hℓ with h1 | h2
        · exact hd5 ℓ h1
        · exact ht5 ℓ h2
      have hdtD : d * t ∈ D :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 ht1, hdt_le⟩, hdt_sq, hdt_5⟩
      refine ⟨d * t, Finset.mem_filter.mpr ⟨hdtD, dvd_mul_right d t⟩, ?_⟩
      exact Nat.mul_div_cancel_left t hd1
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrD, hdr⟩
      set t := r / d
      have hmul : d * t = r := Nat.mul_div_cancel' hdr
      have hcop : Nat.Coprime d t := coprime_of_mul_squarefree (hmul.symm ▸ (sieveDivs_mem_props hrD).2.2.1)
      have htne : t ≠ 0 := by
        have := (sieveDivs_mem_props (sieveDivs_dvd_mem hrD (Nat.div_dvd_of_dvd hdr))).1
        omega
      have hmu_r : muSign r = muSign d * muSign t := by
        rw [← hmul, muSign_mul_of_coprime hdne htne hcop]
      have hh_r : hVal n1 n2 r = hVal n1 n2 d * hVal n1 n2 t := by
        rw [← hmul, hVal_mul_of_coprime hdne htne hcop]
      simp only [selbergY]
      rw [hmu_r, hh_r]
      calc
        muSign t * (muSign d * muSign t * (hVal n1 n2 d * hVal n1 n2 t) / G)
          = (muSign t * muSign t) * (muSign d * hVal n1 n2 d / G * hVal n1 n2 t) := by ring
        _ = 1 * (muSign d * hVal n1 n2 d / G * hVal n1 n2 t) := by rw [muSign_sq]
        _ = muSign d * hVal n1 n2 d / G * hVal n1 n2 t := by ring
  have hlam_eq :
      selbergLam n1 n2 z d = (muSign d / (G * omegaVal n1 n2 d * gVal n1 n2 d)) *
        ∑ t ∈ D.filter (fun t => t ≤ z / d ∧ Nat.Coprime d t), hVal n1 n2 t := by
    have hgh := gVal_mul_hVal (n1 := n1) (n2 := n2) hd5
    have hom_ne : omegaVal n1 n2 d ≠ 0 := (omegaVal_pos hdsq).ne'
    have hg_ne : gVal n1 n2 d ≠ 0 := (gVal_pos hd5).ne'
    simp only [selbergLam]
    rw [hbij]
    have hcoef : (1 / omegaVal n1 n2 d) * (muSign d * hVal n1 n2 d / G) =
        muSign d / (G * omegaVal n1 n2 d * gVal n1 n2 d) := by
      field_simp [hom_ne, hg_ne, hG_pos.ne']
      calc
        muSign d * hVal n1 n2 d * gVal n1 n2 d
          = muSign d * (gVal n1 n2 d * hVal n1 n2 d) := by ring
        _ = muSign d * 1 := by rw [hgh]
        _ = muSign d := by ring
    rw [← mul_assoc, hcoef]
  rw [hlam_eq, abs_mul, abs_div, abs_muSign]
  have hden_pos : 0 < G * omegaVal n1 n2 d * gVal n1 n2 d :=
    mul_pos (mul_pos hG_pos (omegaVal_pos hdsq)) (gVal_pos hd5)
  have hsum_nonneg : 0 ≤ ∑ t ∈ D.filter (fun t => t ≤ z / d ∧ Nat.Coprime d t), hVal n1 n2 t :=
    Finset.sum_nonneg fun t ht =>
      (hVal_pos (sieveDivs_mem_props (Finset.mem_filter.mp ht).1).2.2.2).le
  rw [abs_of_pos hden_pos, abs_of_nonneg hsum_nonneg]
  have hprod_le_G :
      (1 / (omegaVal n1 n2 d * gVal n1 n2 d)) *
          ∑ t ∈ D.filter (fun t => t ≤ z / d ∧ Nat.Coprime d t), hVal n1 n2 t ≤ G := by
    rw [inv_omegaVal_mul_gVal_eq_sum_hVal hdsq hd5, Finset.sum_mul_sum]
    set T := D.filter (fun t => t ≤ z / d ∧ Nat.Coprime d t)
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2)
        ((d.divisors ×ˢ T : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro p1 hp1 p2 hp2 heq
      dsimp only at heq
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hp1) with ⟨hu1, ht1⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hp2) with ⟨hu2, ht2⟩
      have hu1d : p1.1 ∣ d := (Nat.mem_divisors.mp hu1).1
      have hu2d : p2.1 ∣ d := (Nat.mem_divisors.mp hu2).1
      have hcop1 : Nat.Coprime d p1.2 := (Finset.mem_filter.mp ht1).2.2
      have hcop2 : Nat.Coprime d p2.2 := (Finset.mem_filter.mp ht2).2.2
      have hgcd1 : Nat.gcd (p1.1 * p1.2) d = p1.1 := by
        rw [mul_comm, (hcop1.symm).gcd_mul_left_cancel, Nat.gcd_eq_left hu1d]
      have hgcd2 : Nat.gcd (p2.1 * p2.2) d = p2.1 := by
        rw [mul_comm, (hcop2.symm).gcd_mul_left_cancel, Nat.gcd_eq_left hu2d]
      have hu_eq : p1.1 = p2.1 := by rw [← hgcd1, ← hgcd2, heq]
      have hu1_pos : 0 < p1.1 := Nat.pos_of_dvd_of_pos hu1d hd1
      have ht_eq : p1.2 = p2.2 :=
        Nat.eq_of_mul_eq_mul_left hu1_pos (by rw [← hu_eq] at heq; exact heq)
      exact Prod.ext hu_eq ht_eq
    have hmaps : ∀ p ∈ d.divisors ×ˢ T, p.1 * p.2 ∈ D := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hu, ht⟩
      have hud : p.1 ∣ d := (Nat.mem_divisors.mp hu).1
      rcases Finset.mem_filter.mp ht with ⟨htD, htle, hcop⟩
      have huD : p.1 ∈ D := sieveDivs_dvd_mem hd hud
      rcases sieveDivs_mem_props huD with ⟨hu1, _, husq, hu5⟩
      rcases sieveDivs_mem_props htD with ⟨ht1, _, htsq, ht5⟩
      have hcop_ut : Nat.Coprime p.1 p.2 := hcop.coprime_dvd_left hud
      have hle : p.1 * p.2 ≤ z :=
        le_trans (Nat.mul_le_mul (Nat.le_of_dvd hd1 hud) htle) (Nat.mul_div_le z d)
      have hsq : Squarefree (p.1 * p.2) := (Nat.squarefree_mul hcop_ut).mpr ⟨husq, htsq⟩
      have h5 : ∀ ℓ ∈ (p.1 * p.2).primeFactors, 5 ≤ ℓ := by
        intro ℓ hℓ
        rw [Nat.primeFactors_mul (by omega : p.1 ≠ 0) (by omega : p.2 ≠ 0), Finset.mem_union] at hℓ
        rcases hℓ with h1 | h2
        · exact hu5 ℓ h1
        · exact ht5 ℓ h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hu1 ht1, hle⟩, hsq, h5⟩
    have hrew :
        ∑ p ∈ d.divisors ×ˢ T, hVal n1 n2 p.1 * hVal n1 n2 p.2 =
          ∑ r ∈ (d.divisors ×ˢ T).image (fun p : ℕ × ℕ => p.1 * p.2), hVal n1 n2 r := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun p hp => ?_
      rcases Finset.mem_product.mp hp with ⟨hu, ht⟩
      have hud : p.1 ∣ d := (Nat.mem_divisors.mp hu).1
      have hu_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hud hd1
      have ht_pos : 0 < p.2 := (sieveDivs_mem_props (Finset.mem_filter.mp ht).1).1
      have hcop : Nat.Coprime p.1 p.2 := (Finset.mem_filter.mp ht).2.2.coprime_dvd_left hud
      exact (hVal_mul_of_coprime hu_pos.ne' ht_pos.ne' hcop).symm
    rw [← Finset.sum_product', hrew]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun r hr _ => (hVal_pos (sieveDivs_mem_props hr).2.2.2).le)
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
    exact hmaps p hp
  have heq : 1 / (G * omegaVal n1 n2 d * gVal n1 n2 d) *
      ∑ t ∈ D.filter (fun t => t ≤ z / d ∧ Nat.Coprime d t), hVal n1 n2 t =
      ((1 / (omegaVal n1 n2 d * gVal n1 n2 d)) *
        ∑ t ∈ D.filter (fun t => t ≤ z / d ∧ Nat.Coprime d t), hVal n1 n2 t) / G := by
    ring
  rw [heq, div_le_one hG_pos]
  exact hprod_le_G

lemma selberg_upper_bound {n1 n2 A Y z : ℕ} (hz : 1 ≤ z) :
    (((Finset.Ico A (A + Y)).filter (unsiftedMod n1 n2 z)).card : ℝ) ≤
      (Y : ℝ) / selbergG n1 n2 z + (z : ℝ) ^ 4 := by
  set D := sieveDivs z
  set lam := selbergLam n1 n2 z
  have h1mem : 1 ∈ D :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz⟩, squarefree_one, by simp⟩
  set S_unsifted := (Finset.Ico A (A + Y)).filter (unsiftedMod n1 n2 z)
  have hunsifted_le :
      (S_unsifted.card : ℝ) ≤
        ∑ x ∈ Finset.Ico A (A + Y), (∑ d ∈ D, if badDiv n1 n2 d x then lam d else 0) ^ 2 := by
    have h1 : (S_unsifted.card : ℝ) = ∑ _x ∈ S_unsifted, (1 : ℝ) := by simp
    rw [h1]
    calc
      ∑ _x ∈ S_unsifted, (1 : ℝ)
        = ∑ x ∈ S_unsifted, (∑ d ∈ D, if badDiv n1 n2 d x then lam d else 0) ^ 2 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hno : unsiftedMod n1 n2 z x := (Finset.mem_filter.mp hx).2
          have hsum_eq1 : ∑ d ∈ D, (if badDiv n1 n2 d x then lam d else 0) = lam 1 := by
            rw [Finset.sum_eq_single 1]
            · have hb1 : badDiv n1 n2 1 x := by simp [badDiv]
              simp [hb1]
            · intro d hd hd1
              rw [ite_eq_right]
              intro hbad
              rcases sieveDivs_mem_props hd with ⟨_, hdz, _, hd5⟩
              obtain ⟨ℓ, hℓp, hℓd⟩ := Nat.exists_prime_and_dvd hd1
              have hℓmem : ℓ ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓp, hℓd, by omega⟩
              have hℓ5 : 5 ≤ ℓ := hd5 ℓ hℓmem
              have hℓz : ℓ ≤ z := le_trans (Nat.le_of_dvd (by omega) hℓd) hdz
              exact hno ℓ hℓz hℓ5 hℓp (hbad ℓ hℓmem)
            · intro hnot; exact absurd h1mem hnot
          rw [hsum_eq1]
          simp only [lam, selbergLam_one hz]
          norm_num
      _ ≤ ∑ x ∈ Finset.Ico A (A + Y), (∑ d ∈ D, if badDiv n1 n2 d x then lam d else 0) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => sq_nonneg _)
  have hexpand :
      ∑ x ∈ Finset.Ico A (A + Y), (∑ d ∈ D, if badDiv n1 n2 d x then lam d else 0) ^ 2 =
        ∑ d1 ∈ D, ∑ d2 ∈ D,
          lam d1 * lam d2 *
            (((Finset.Ico A (A + Y)).filter (badDiv n1 n2 (Nat.lcm d1 d2))).card : ℝ) := by
    have hsq : ∀ x ∈ Finset.Ico A (A + Y),
        (∑ d ∈ D, if badDiv n1 n2 d x then lam d else 0) ^ 2 =
          ∑ d1 ∈ D, ∑ d2 ∈ D,
            if badDiv n1 n2 (Nat.lcm d1 d2) x then lam d1 * lam d2 else 0 := by
      intro x _
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => ?_
      have h1ne : d1 ≠ 0 := (sieveDivs_mem_props hd1).2.2.1.ne_zero
      have h2ne : d2 ≠ 0 := (sieveDivs_mem_props hd2).2.2.1.ne_zero
      have hiff := badDiv_lcm_iff (n1 := n1) (n2 := n2) (x := x) h1ne h2ne
      by_cases h1 : badDiv n1 n2 d1 x <;> by_cases h2 : badDiv n1 n2 d2 x <;> simp [h1, h2, hiff]
    calc
      ∑ x ∈ Finset.Ico A (A + Y), (∑ d ∈ D, if badDiv n1 n2 d x then lam d else 0) ^ 2
        = ∑ x ∈ Finset.Ico A (A + Y), ∑ d1 ∈ D, ∑ d2 ∈ D,
            if badDiv n1 n2 (Nat.lcm d1 d2) x then lam d1 * lam d2 else 0 :=
          Finset.sum_congr rfl hsq
      _ = ∑ d1 ∈ D, ∑ x ∈ Finset.Ico A (A + Y), ∑ d2 ∈ D,
            if badDiv n1 n2 (Nat.lcm d1 d2) x then lam d1 * lam d2 else 0 := Finset.sum_comm
      _ = ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ x ∈ Finset.Ico A (A + Y),
            if badDiv n1 n2 (Nat.lcm d1 d2) x then lam d1 * lam d2 else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ d1 ∈ D, ∑ d2 ∈ D,
            lam d1 * lam d2 *
              (((Finset.Ico A (A + Y)).filter (badDiv n1 n2 (Nat.lcm d1 d2))).card : ℝ) := by
          refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have herr_bound :
      ∑ d1 ∈ D, ∑ d2 ∈ D,
          lam d1 * lam d2 *
            (((Finset.Ico A (A + Y)).filter (badDiv n1 n2 (Nat.lcm d1 d2))).card : ℝ) ≤
        (Y : ℝ) * (∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 * omegaVal n1 n2 (Nat.lcm d1 d2)) +
          (z : ℝ) ^ 4 := by
    have hsplit :
        ∑ d1 ∈ D, ∑ d2 ∈ D,
            lam d1 * lam d2 *
              (((Finset.Ico A (A + Y)).filter (badDiv n1 n2 (Nat.lcm d1 d2))).card : ℝ) -
          (Y : ℝ) * (∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 * omegaVal n1 n2 (Nat.lcm d1 d2)) =
        ∑ d1 ∈ D, ∑ d2 ∈ D,
          lam d1 * lam d2 *
            ((((Finset.Ico A (A + Y)).filter (badDiv n1 n2 (Nat.lcm d1 d2))).card : ℝ) -
              (Y : ℝ) * omegaVal n1 n2 (Nat.lcm d1 d2)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d1 _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d2 _ => by ring
    have hDcard : (D.card : ℝ) ≤ (z : ℝ) := by
      have hsub : D ⊆ Finset.Icc 1 z := Finset.filter_subset _ _
      have hc : D.card ≤ (Finset.Icc 1 z).card := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hc
      have : D.card ≤ z := by omega
      exact_mod_cast this
    have hterm_le : ∀ d1 ∈ D, ∀ d2 ∈ D,
        lam d1 * lam d2 *
            ((((Finset.Ico A (A + Y)).filter (badDiv n1 n2 (Nat.lcm d1 d2))).card : ℝ) -
              (Y : ℝ) * omegaVal n1 n2 (Nat.lcm d1 d2)) ≤ (z : ℝ) ^ 2 := by
      intro d1 hd1 d2 hd2
      rcases sieveDivs_mem_props hd1 with ⟨_, h1z, h1sq, h15⟩
      rcases sieveDivs_mem_props hd2 with ⟨_, h2z, h2sq, h25⟩
      have hlcm_sq : Squarefree (Nat.lcm d1 d2) := squarefree_lcm h1sq h2sq
      have hrho_le : rhoProd n1 n2 (Nat.lcm d1 d2) ≤ z ^ 2 := by
        have hle1 : rhoProd n1 n2 d1 ≤ d1 := by
          unfold rhoProd
          calc
            ∏ ℓ ∈ d1.primeFactors, rho n1 n2 ℓ
              ≤ ∏ ℓ ∈ d1.primeFactors, ℓ := Finset.prod_le_prod fun ℓ hℓ =>
                le_trans (rho_le_three n1 n2 ℓ) (by have := h15 ℓ hℓ; omega)
            _ = d1 := prod_primeFactors_of_squarefree h1sq
        have hle2 : rhoProd n1 n2 d2 ≤ d2 := by
          unfold rhoProd
          calc
            ∏ ℓ ∈ d2.primeFactors, rho n1 n2 ℓ
              ≤ ∏ ℓ ∈ d2.primeFactors, ℓ := Finset.prod_le_prod fun ℓ hℓ =>
                le_trans (rho_le_three n1 n2 ℓ) (by have := h25 ℓ hℓ; omega)
            _ = d2 := prod_primeFactors_of_squarefree h2sq
        have hlcm_le : rhoProd n1 n2 (Nat.lcm d1 d2) ≤ rhoProd n1 n2 d1 * rhoProd n1 n2 d2 := by
          unfold rhoProd
          rw [primeFactors_lcm_of_ne_zero h1sq.ne_zero h2sq.ne_zero]
          have hmul := Finset.prod_union_inter (s₁ := d1.primeFactors) (s₂ := d2.primeFactors)
            (f := fun ℓ => rho n1 n2 ℓ)
          have hge1 : 1 ≤ ∏ ℓ ∈ d1.primeFactors ∩ d2.primeFactors, rho n1 n2 ℓ :=
            Finset.one_le_prod fun ℓ _ => one_le_rho n1 n2 ℓ
          calc
            ∏ ℓ ∈ d1.primeFactors ∪ d2.primeFactors, rho n1 n2 ℓ
              = (∏ ℓ ∈ d1.primeFactors ∪ d2.primeFactors, rho n1 n2 ℓ) * 1 := (mul_one _).symm
            _ ≤ (∏ ℓ ∈ d1.primeFactors ∪ d2.primeFactors, rho n1 n2 ℓ) *
                  (∏ ℓ ∈ d1.primeFactors ∩ d2.primeFactors, rho n1 n2 ℓ) :=
                Nat.mul_le_mul_left _ hge1
            _ = (∏ ℓ ∈ d1.primeFactors, rho n1 n2 ℓ) * (∏ ℓ ∈ d2.primeFactors, rho n1 n2 ℓ) := hmul
        calc
          rhoProd n1 n2 (Nat.lcm d1 d2) ≤ rhoProd n1 n2 d1 * rhoProd n1 n2 d2 := hlcm_le
          _ ≤ d1 * d2 := Nat.mul_le_mul hle1 hle2
          _ ≤ z * z := Nat.mul_le_mul h1z h2z
          _ = z ^ 2 := by ring
      have happ := card_badDiv_Ico_approx (n1 := n1) (n2 := n2) (A := A) (Y := Y) hlcm_sq
      calc
        lam d1 * lam d2 *
            ((((Finset.Ico A (A + Y)).filter (badDiv n1 n2 (Nat.lcm d1 d2))).card : ℝ) -
              (Y : ℝ) * omegaVal n1 n2 (Nat.lcm d1 d2))
          ≤ |lam d1 * lam d2 *
              ((((Finset.Ico A (A + Y)).filter (badDiv n1 n2 (Nat.lcm d1 d2))).card : ℝ) -
                (Y : ℝ) * omegaVal n1 n2 (Nat.lcm d1 d2))| := le_abs_self _
        _ = |lam d1| * |lam d2| *
              |(((Finset.Ico A (A + Y)).filter (badDiv n1 n2 (Nat.lcm d1 d2))).card : ℝ) -
                (Y : ℝ) * omegaVal n1 n2 (Nat.lcm d1 d2)| := by
            rw [abs_mul, abs_mul]
        _ ≤ 1 * 1 * (rhoProd n1 n2 (Nat.lcm d1 d2) : ℝ) := by
            have h12 : |lam d1| * |lam d2| ≤ 1 * 1 :=
              mul_le_mul (abs_selbergLam_le_one hz hd1) (abs_selbergLam_le_one hz hd2)
                (abs_nonneg _) zero_le_one
            exact mul_le_mul h12 happ (abs_nonneg _) (by norm_num)
        _ ≤ (z : ℝ) ^ 2 := by
            rw [one_mul, one_mul]
            exact_mod_cast hrho_le
    have hdiff_le :
        ∑ d1 ∈ D, ∑ d2 ∈ D,
            lam d1 * lam d2 *
              ((((Finset.Ico A (A + Y)).filter (badDiv n1 n2 (Nat.lcm d1 d2))).card : ℝ) -
                (Y : ℝ) * omegaVal n1 n2 (Nat.lcm d1 d2)) ≤ (z : ℝ) ^ 4 := by
      calc
        ∑ d1 ∈ D, ∑ d2 ∈ D,
            lam d1 * lam d2 *
              ((((Finset.Ico A (A + Y)).filter (badDiv n1 n2 (Nat.lcm d1 d2))).card : ℝ) -
                (Y : ℝ) * omegaVal n1 n2 (Nat.lcm d1 d2))
          ≤ ∑ _d1 ∈ D, ∑ _d2 ∈ D, (z : ℝ) ^ 2 :=
            Finset.sum_le_sum fun d1 hd1 => Finset.sum_le_sum fun d2 hd2 => hterm_le d1 hd1 d2 hd2
        _ = (D.card : ℝ) * ((D.card : ℝ) * (z : ℝ) ^ 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (z : ℝ) * ((z : ℝ) * (z : ℝ) ^ 2) := by
            have h1 : (D.card : ℝ) * (z : ℝ) ^ 2 ≤ (z : ℝ) * (z : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hDcard (sq_nonneg _)
            exact mul_le_mul hDcard h1 (by positivity) (by positivity)
        _ = (z : ℝ) ^ 4 := by ring
    linarith
  calc
    (S_unsifted.card : ℝ)
      ≤ ∑ x ∈ Finset.Ico A (A + Y), (∑ d ∈ D, if badDiv n1 n2 d x then lam d else 0) ^ 2 :=
        hunsifted_le
    _ = ∑ d1 ∈ D, ∑ d2 ∈ D,
          lam d1 * lam d2 *
            (((Finset.Ico A (A + Y)).filter (badDiv n1 n2 (Nat.lcm d1 d2))).card : ℝ) := hexpand
    _ ≤ (Y : ℝ) * (∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 * omegaVal n1 n2 (Nat.lcm d1 d2)) +
          (z : ℝ) ^ 4 := herr_bound
    _ = (Y : ℝ) / selbergG n1 n2 z + (z : ℝ) ^ 4 := by rw [selbergLam_quad hz, mul_one_div]

/-! ### Multiplicative Convolution Comparison for `G` -/

noncomputable def H0Val (m : ℕ) : ℝ :=
  ∏ ℓ ∈ m.primeFactors, (3 : ℝ) / ((ℓ : ℝ) - 3)

noncomputable def kVal (n1 n2 ℓ : ℕ) : ℝ :=
  max (0 : ℝ) ((3 : ℝ) / ((ℓ : ℝ) - 3) - (rho n1 n2 ℓ : ℝ) / ((ℓ : ℝ) - (rho n1 n2 ℓ : ℝ)))

lemma inv_sub_three_sub_one_sum_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 5 N, (3 : ℝ) / (((n : ℝ) - 3) * ((n : ℝ) - 1)) ≤ 2 := by
  have hterm : ∀ n ∈ Finset.Icc 5 N,
      (3 : ℝ) / (((n : ℝ) - 3) * ((n : ℝ) - 1)) ≤
        (3 / 2 : ℝ) * ((1 / ((n : ℝ) - 3) - 1 / ((n : ℝ) - 2)) +
          (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1))) := by
    intro n hn
    have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have h1 : (n : ℝ) - 3 ≠ 0 := by linarith
    have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
    have h3 : (n : ℝ) - 1 ≠ 0 := by linarith
    have heq :
        (3 / 2 : ℝ) * ((1 / ((n : ℝ) - 3) - 1 / ((n : ℝ) - 2)) +
          (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1))) =
        (3 : ℝ) / (((n : ℝ) - 3) * ((n : ℝ) - 1)) := by
      field_simp [h1, h2, h3]
      ring
    linarith
  calc
    ∑ n ∈ Finset.Icc 5 N, (3 : ℝ) / (((n : ℝ) - 3) * ((n : ℝ) - 1))
      ≤ ∑ n ∈ Finset.Icc 5 N,
          (3 / 2 : ℝ) * ((1 / ((n : ℝ) - 3) - 1 / ((n : ℝ) - 2)) +
            (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1))) := Finset.sum_le_sum hterm
    _ = (3 / 2 : ℝ) *
          ((∑ n ∈ Finset.Icc 5 N, (1 / ((n : ℝ) - 3) - 1 / ((n : ℝ) - 2))) +
            (∑ n ∈ Finset.Icc 5 N, (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (3 / 2 : ℝ) * ((1 / 2 : ℝ) + (1 / 3 : ℝ)) := by
        have htele1 : ∑ n ∈ Finset.Icc 5 N, (1 / ((n : ℝ) - 3) - 1 / ((n : ℝ) - 2)) ≤ 1 / 2 := by
          by_cases h5N : 5 ≤ N
          · have haux : ∀ k : ℕ, 5 ≤ k →
                ∑ n ∈ Finset.Icc 5 k, (1 / ((n : ℝ) - 3) - 1 / ((n : ℝ) - 2)) =
                  1 / 2 - 1 / ((k : ℝ) - 2) := by
              intro k hk
              induction k, hk using Nat.le_induction with
              | base => norm_num
              | succ m hm ih =>
                have hIcc : Finset.Icc 5 (m + 1) = insert (m + 1) (Finset.Icc 5 m) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have hnm : m + 1 ∉ Finset.Icc 5 m := by simp
                rw [hIcc, Finset.sum_insert hnm, ih]
                push_cast
                ring
            rw [haux N h5N]
            have hN5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h5N
            have : (0 : ℝ) ≤ 1 / ((N : ℝ) - 2) := by
              have : (0 : ℝ) < (N : ℝ) - 2 := by linarith
              positivity
            linarith
          · rw [Finset.Icc_eq_empty h5N, Finset.sum_empty]
            norm_num
        have htele2 : ∑ n ∈ Finset.Icc 5 N, (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) ≤ 1 / 3 := by
          by_cases h5N : 5 ≤ N
          · have haux : ∀ k : ℕ, 5 ≤ k →
                ∑ n ∈ Finset.Icc 5 k, (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) =
                  1 / 3 - 1 / ((k : ℝ) - 1) := by
              intro k hk
              induction k, hk using Nat.le_induction with
              | base => norm_num
              | succ m hm ih =>
                have hIcc : Finset.Icc 5 (m + 1) = insert (m + 1) (Finset.Icc 5 m) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have hnm : m + 1 ∉ Finset.Icc 5 m := by simp
                rw [hIcc, Finset.sum_insert hnm, ih]
                push_cast
                ring
            rw [haux N h5N]
            have hN5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h5N
            have : (0 : ℝ) ≤ 1 / ((N : ℝ) - 1) := by
              have : (0 : ℝ) < (N : ℝ) - 1 := by linarith
              positivity
            linarith
          · rw [Finset.Icc_eq_empty h5N, Finset.sum_empty]
            norm_num
        linarith
    _ ≤ 2 := by norm_num

lemma one_add_kVal_le {n1 n2 ℓ : ℕ} (hℓ5 : 5 ≤ ℓ) :
    let d := if n1 ≤ n2 then n2 - n1 else n1 - n2
    1 + kVal n1 n2 ℓ ≤
      (1 + (3 : ℝ) / (((ℓ : ℝ) - 3) * ((ℓ : ℝ) - 1))) *
        (if ℓ ∣ n1 then ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) else 1) *
        (if ℓ ∣ n2 then ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) else 1) *
        (if ℓ ∣ d then ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) else 1) := by
  dsimp only
  set d := if n1 ≤ n2 then n2 - n1 else n1 - n2
  have hℓR : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ5
  have hℓ3 : (0 : ℝ) < (ℓ : ℝ) - 3 := by linarith
  have hℓ2 : (0 : ℝ) < (ℓ : ℝ) - 2 := by linarith
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  have hquad_ge1 : (1 : ℝ) ≤ 1 + 3 / (((ℓ : ℝ) - 3) * ((ℓ : ℝ) - 1)) := by
    have : (0 : ℝ) ≤ 3 / (((ℓ : ℝ) - 3) * ((ℓ : ℝ) - 1)) := by positivity
    linarith
  have hfac_ge1 : (1 : ℝ) ≤ ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) :=
    singularFactor_factor_ge_one (by omega)
  have hcases := rho_exact_cases (n1 := n1) (n2 := n2) (ℓ := ℓ)
  by_cases h1 : ℓ ∣ n1
  · by_cases h2 : ℓ ∣ n2
    · -- Both divide: rho = 1, ℓ ∣ d
      rcases hcases.2.1 ⟨h1, h2⟩ with ⟨hrho, hd⟩
      change ℓ ∣ d at hd
      simp only [h1, h2, hd, ite_true, kVal, hrho, Nat.cast_one]
      have hdiff_pos : 0 ≤ (3 : ℝ) / ((ℓ : ℝ) - 3) - 1 / ((ℓ : ℝ) - 1) := by
        rw [sub_nonneg, div_le_div_iff₀ hℓ1 hℓ3]
        linarith
      rw [max_eq_right hdiff_pos]
      have hcube :
          1 + (3 / ((ℓ : ℝ) - 3) - 1 / ((ℓ : ℝ) - 1)) ≤
            (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) ^ 3 := by
        have hpos : (0 : ℝ) < ((ℓ : ℝ) - 3) * ((ℓ : ℝ) - 1) * ((ℓ : ℝ) - 2) ^ 3 := by positivity
        rw [div_pow]
        have hrew : 1 + (3 / ((ℓ : ℝ) - 3) - 1 / ((ℓ : ℝ) - 1)) =
            ((ℓ : ℝ) ^ 2 - 2 * (ℓ : ℝ) + 3) / (((ℓ : ℝ) - 3) * ((ℓ : ℝ) - 1)) := by
          field_simp [hℓ3.ne', hℓ1.ne']
          ring
        rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
        set x : ℝ := (ℓ : ℝ) - 2
        have hx : 3 ≤ x := by simp only [x]; linarith
        have hpoly :
            ((ℓ : ℝ) - 1) ^ 3 * (((ℓ : ℝ) - 3) * ((ℓ : ℝ) - 1)) -
              ((ℓ : ℝ) ^ 2 - 2 * (ℓ : ℝ) + 3) * ((ℓ : ℝ) - 2) ^ 3 =
            (x - 3) * (x ^ 3 + 2 * x ^ 2 + 4 * x + 9) + 26 := by
          simp only [x]
          ring
        have hnonneg : 0 ≤ (x - 3) * (x ^ 3 + 2 * x ^ 2 + 4 * x + 9) + 26 := by
          have : 0 ≤ x - 3 := by linarith
          have : 0 ≤ x ^ 3 + 2 * x ^ 2 + 4 * x + 9 := by positivity
          nlinarith
        linarith
      calc
        1 + (3 / ((ℓ : ℝ) - 3) - 1 / ((ℓ : ℝ) - 1))
          ≤ (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) ^ 3 := hcube
        _ = 1 * (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) * (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) *
              (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) := by ring
        _ ≤ (1 + 3 / (((ℓ : ℝ) - 3) * ((ℓ : ℝ) - 1))) *
              (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) * (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) *
              (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) := by
            have : (0 : ℝ) ≤ (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) ^ 3 := by positivity
            nlinarith
    · -- ℓ ∣ n1, ¬ ℓ ∣ n2, hence ¬ ℓ ∣ d, rho = 2
      have hd : ¬ ℓ ∣ d := by
        intro hd
        have hm1 : Nat.mod n1 ℓ = 0 := Nat.dvd_iff_mod_eq_zero.mp h1
        have hm12 : Nat.mod n1 ℓ = Nat.mod n2 ℓ := mod_eq_mod_iff_dvd_abs_diff.mpr hd
        exact h2 (Nat.dvd_iff_mod_eq_zero.mpr (hm12.symm.trans hm1))
      have hrho : rho n1 n2 ℓ = 2 := hcases.2.2 (Or.inl ⟨h1, h2⟩)
      simp only [h1, h2, hd, ite_true, ite_false, mul_one, kVal, hrho, Nat.cast_ofNat]
      have hdiff_pos : 0 ≤ (3 : ℝ) / ((ℓ : ℝ) - 3) - 2 / ((ℓ : ℝ) - 2) := by
        rw [sub_nonneg, div_le_div_iff₀ hℓ2 hℓ3]
        linarith
      rw [max_eq_right hdiff_pos]
      have heq :
          1 + (3 / ((ℓ : ℝ) - 3) - 2 / ((ℓ : ℝ) - 2)) =
            (1 + 3 / (((ℓ : ℝ) - 3) * ((ℓ : ℝ) - 1))) * (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) := by
        field_simp [hℓ3.ne', hℓ2.ne', hℓ1.ne']
        ring
      linarith
  · by_cases h2 : ℓ ∣ n2
    · -- ¬ ℓ ∣ n1, ℓ ∣ n2, hence ¬ ℓ ∣ d, rho = 2
      have hd : ¬ ℓ ∣ d := by
        intro hd
        have hm2 : Nat.mod n2 ℓ = 0 := Nat.dvd_iff_mod_eq_zero.mp h2
        have hm12 : Nat.mod n1 ℓ = Nat.mod n2 ℓ := mod_eq_mod_iff_dvd_abs_diff.mpr hd
        exact h1 (Nat.dvd_iff_mod_eq_zero.mpr (hm12.trans hm2))
      have hrho : rho n1 n2 ℓ = 2 := hcases.2.2 (Or.inr (Or.inl ⟨h1, h2⟩))
      simp only [h1, h2, hd, ite_true, ite_false, mul_one, kVal, hrho, Nat.cast_ofNat]
      have hdiff_pos : 0 ≤ (3 : ℝ) / ((ℓ : ℝ) - 3) - 2 / ((ℓ : ℝ) - 2) := by
        rw [sub_nonneg, div_le_div_iff₀ hℓ2 hℓ3]
        linarith
      rw [max_eq_right hdiff_pos]
      have heq :
          1 + (3 / ((ℓ : ℝ) - 3) - 2 / ((ℓ : ℝ) - 2)) =
            (1 + 3 / (((ℓ : ℝ) - 3) * ((ℓ : ℝ) - 1))) * (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) := by
        field_simp [hℓ3.ne', hℓ2.ne', hℓ1.ne']
        ring
      linarith
    · by_cases hd : ℓ ∣ d
      · -- ¬ ℓ ∣ n1, ¬ ℓ ∣ n2, ℓ ∣ d, rho = 2
        have hrho : rho n1 n2 ℓ = 2 := hcases.2.2 (Or.inr (Or.inr ⟨h1, h2, hd⟩))
        simp only [h1, h2, hd, ite_true, ite_false, mul_one, kVal, hrho, Nat.cast_ofNat]
        have hdiff_pos : 0 ≤ (3 : ℝ) / ((ℓ : ℝ) - 3) - 2 / ((ℓ : ℝ) - 2) := by
          rw [sub_nonneg, div_le_div_iff₀ hℓ2 hℓ3]
          linarith
        rw [max_eq_right hdiff_pos]
        have heq :
            1 + (3 / ((ℓ : ℝ) - 3) - 2 / ((ℓ : ℝ) - 2)) =
              (1 + 3 / (((ℓ : ℝ) - 3) * ((ℓ : ℝ) - 1))) * (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) := by
          field_simp [hℓ3.ne', hℓ2.ne', hℓ1.ne']
          ring
        linarith
      · -- None divides: rho = 3, kVal = 0
        have hrho : rho n1 n2 ℓ = 3 := hcases.1 ⟨h1, h2, hd⟩
        simp only [h1, h2, hd, ite_false, mul_one, kVal, hrho, Nat.cast_ofNat, sub_self, max_self, add_zero]
        exact hquad_ge1

lemma H0_sum_le_G_mul_singular {n1 n2 z : ℕ} (hn1 : n1 ≠ 0) (hn2 : n2 ≠ 0) (hne : n1 ≠ n2) :
    let d := if n1 ≤ n2 then n2 - n1 else n1 - n2
    ∑ r ∈ sieveDivs z, H0Val r ≤
      Real.exp 2 * (singularFactor n1 * singularFactor n2 * singularFactor d) *
        ∑ a ∈ sieveDivs z, hVal n1 n2 a := by
  dsimp only
  set d := if n1 ≤ n2 then n2 - n1 else n1 - n2
  have hdne : d ≠ 0 := by
    simp only [d]
    split_ifs <;> omega
  set D := sieveDivs z
  set Pbad := (n1 * n2 * d).primeFactors.filter (fun ℓ => 5 ≤ ℓ)
  have hk_zero_outside : ∀ ℓ : ℕ, Nat.Prime ℓ → 5 ≤ ℓ → ℓ ∉ Pbad → kVal n1 n2 ℓ = 0 := by
    intro ℓ hℓp hℓ5 hnot
    have hndvd : ¬ ℓ ∣ n1 * n2 * d := by
      intro hdvd
      exact hnot (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hℓp, hdvd, mul_ne_zero (mul_ne_zero hn1 hn2) hdne⟩, hℓ5⟩)
    have h1 : ¬ ℓ ∣ n1 := fun h => hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h n2) d)
    have h2 : ¬ ℓ ∣ n2 := fun h => hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h n1) d)
    have h3 : ¬ ℓ ∣ d := fun h => hndvd (dvd_mul_of_dvd_right h (n1 * n2))
    have hrho : rho n1 n2 ℓ = 3 := (rho_exact_cases (n1 := n1) (n2 := n2) (ℓ := ℓ)).1 ⟨h1, h2, h3⟩
    simp [kVal, hrho]
  -- Step 1: Bound ∑ r ∈ D, H0Val r ≤ (∑ a ∈ D, hVal a) * ∏ ℓ ∈ Pbad, (1 + kVal ℓ)
  have hconv :
      ∑ r ∈ D, H0Val r ≤
        (∑ a ∈ D, hVal n1 n2 a) * ∏ ℓ ∈ Pbad, (1 + kVal n1 n2 ℓ) := by
    rw [Finset.prod_one_add, Finset.sum_mul_sum]
    have hterm_le : ∀ r ∈ D,
        H0Val r ≤
          ∑ T ∈ Pbad.powerset,
            if (∏ ℓ ∈ T, ℓ) ∣ r then
              hVal n1 n2 (r / ∏ ℓ ∈ T, ℓ) * ∏ ℓ ∈ T, kVal n1 n2 ℓ
            else 0 := by
      intro r hr
      rcases sieveDivs_mem_props hr with ⟨hr1, hrz, hrsq, hr5⟩
      have hprod_le :
          H0Val r ≤
            ∏ ℓ ∈ r.primeFactors,
              ((rho n1 n2 ℓ : ℝ) / ((ℓ : ℝ) - (rho n1 n2 ℓ : ℝ)) + kVal n1 n2 ℓ) := by
        unfold H0Val
        refine prod_le_prod_nonneg ?_ ?_
        · intro ℓ hℓ
          have hℓ5 : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hr5 ℓ hℓ
          have : (0 : ℝ) < (ℓ : ℝ) - 3 := by linarith
          positivity
        · intro ℓ _
          simp only [kVal]
          linarith [le_max_right (0 : ℝ)
            ((3 : ℝ) / ((ℓ : ℝ) - 3) - (rho n1 n2 ℓ : ℝ) / ((ℓ : ℝ) - (rho n1 n2 ℓ : ℝ)))]
      have hexp :
          ∏ ℓ ∈ r.primeFactors,
              ((rho n1 n2 ℓ : ℝ) / ((ℓ : ℝ) - (rho n1 n2 ℓ : ℝ)) + kVal n1 n2 ℓ) =
            ∑ T ∈ r.primeFactors.powerset,
              (∏ ℓ ∈ r.primeFactors \ T, (rho n1 n2 ℓ : ℝ) / ((ℓ : ℝ) - (rho n1 n2 ℓ : ℝ))) *
                (∏ ℓ ∈ T, kVal n1 n2 ℓ) := by
        have hswap_add :
            ∏ ℓ ∈ r.primeFactors,
                ((rho n1 n2 ℓ : ℝ) / ((ℓ : ℝ) - (rho n1 n2 ℓ : ℝ)) + kVal n1 n2 ℓ) =
              ∏ ℓ ∈ r.primeFactors,
                (kVal n1 n2 ℓ + (rho n1 n2 ℓ : ℝ) / ((ℓ : ℝ) - (rho n1 n2 ℓ : ℝ))) :=
          Finset.prod_congr rfl fun _ _ => add_comm _ _
        rw [hswap_add, Finset.prod_add]
        refine Finset.sum_congr rfl fun T _ => by ring
      have hrestrict :
          ∑ T ∈ r.primeFactors.powerset,
              (∏ ℓ ∈ r.primeFactors \ T, (rho n1 n2 ℓ : ℝ) / ((ℓ : ℝ) - (rho n1 n2 ℓ : ℝ))) *
                (∏ ℓ ∈ T, kVal n1 n2 ℓ) =
          ∑ T ∈ (r.primeFactors ∩ Pbad).powerset,
              (∏ ℓ ∈ r.primeFactors \ T, (rho n1 n2 ℓ : ℝ) / ((ℓ : ℝ) - (rho n1 n2 ℓ : ℝ))) *
                (∏ ℓ ∈ T, kVal n1 n2 ℓ) := by
        symm
        refine Finset.sum_subset (Finset.powerset_mono.mpr Finset.inter_subset_left) ?_
        intro T hTr hTnot
        rw [Finset.mem_powerset] at hTr hTnot
        have hex : ∃ ℓ ∈ T, ℓ ∉ Pbad := by
          by_contra hall
          apply hTnot
          intro ℓ hℓ
          exact Finset.mem_inter.mpr ⟨hTr hℓ, by
            by_contra hnp
            exact hall ⟨ℓ, hℓ, hnp⟩⟩
        rcases hex with ⟨ℓ, hℓT, hℓnot⟩
        have hℓr : ℓ ∈ r.primeFactors := hTr hℓT
        have hkz : kVal n1 n2 ℓ = 0 :=
          hk_zero_outside ℓ (Nat.prime_of_mem_primeFactors hℓr) (hr5 ℓ hℓr) hℓnot
        rw [Finset.prod_eq_zero hℓT hkz, mul_zero]
      have hrdiv : ∀ T ∈ (r.primeFactors ∩ Pbad).powerset,
          (∏ ℓ ∈ T, ℓ) ∣ r ∧
            (r / ∏ ℓ ∈ T, ℓ).primeFactors = r.primeFactors \ T := by
        intro T hT
        have hTsub : T ⊆ r.primeFactors :=
          Finset.Subset.trans (Finset.mem_powerset.mp hT) Finset.inter_subset_left
        have hprimeT : ∀ ℓ ∈ T, Nat.Prime ℓ :=
          fun ℓ hℓ => Nat.prime_of_mem_primeFactors (hTsub hℓ)
        have hprimeS : ∀ ℓ ∈ r.primeFactors \ T, Nat.Prime ℓ :=
          fun ℓ hℓ => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hℓ).1
        have hmul : (∏ ℓ ∈ T, ℓ) * (∏ ℓ ∈ r.primeFactors \ T, ℓ) = r := by
          rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hTsub]
          exact prod_primeFactors_of_squarefree hrsq
        have hTpos : 0 < ∏ ℓ ∈ T, ℓ := Finset.prod_pos fun ℓ hℓ => (hprimeT ℓ hℓ).pos
        have hdiv_eq : r / ∏ ℓ ∈ T, ℓ = ∏ ℓ ∈ r.primeFactors \ T, ℓ := by
          conv_lhs => rw [← hmul]
          exact Nat.mul_div_cancel_left _ hTpos
        refine ⟨⟨∏ ℓ ∈ r.primeFactors \ T, ℓ, hmul.symm⟩, ?_⟩
        rw [hdiv_eq, primeFactors_prod_primes hprimeS]
      rw [← Finset.sum_filter]
      have hfilt_eq : Pbad.powerset.filter (fun T => (∏ ℓ ∈ T, ℓ) ∣ r) =
          (r.primeFactors ∩ Pbad).powerset := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨hTP, hdvd⟩ ℓ hℓT
          have hℓP : ℓ ∈ Pbad := hTP hℓT
          have hℓp : Nat.Prime ℓ := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓP).1
          have hℓr : ℓ ∣ r := dvd_trans (Finset.dvd_prod_of_mem id hℓT) hdvd
          exact Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hℓp, hℓr, hrsq.ne_zero⟩, hℓP⟩
        · intro hT
          refine ⟨Finset.Subset.trans hT Finset.inter_subset_right, ?_⟩
          exact (hrdiv T (Finset.mem_powerset.mpr hT)).1
      rw [hfilt_eq]
      calc
        H0Val r
          ≤ ∑ T ∈ (r.primeFactors ∩ Pbad).powerset,
              (∏ ℓ ∈ r.primeFactors \ T, (rho n1 n2 ℓ : ℝ) / ((ℓ : ℝ) - (rho n1 n2 ℓ : ℝ))) *
                (∏ ℓ ∈ T, kVal n1 n2 ℓ) := by
            rw [← hrestrict, ← hexp]
            exact hprod_le
        _ = ∑ T ∈ (r.primeFactors ∩ Pbad).powerset,
              hVal n1 n2 (r / ∏ ℓ ∈ T, ℓ) * ∏ ℓ ∈ T, kVal n1 n2 ℓ := by
            refine Finset.sum_congr rfl fun T hT => ?_
            unfold hVal
            rw [(hrdiv T hT).2]
    calc
      ∑ r ∈ D, H0Val r
        ≤ ∑ r ∈ D, ∑ T ∈ Pbad.powerset,
            if (∏ ℓ ∈ T, ℓ) ∣ r then
              hVal n1 n2 (r / ∏ ℓ ∈ T, ℓ) * ∏ ℓ ∈ T, kVal n1 n2 ℓ
            else 0 := Finset.sum_le_sum hterm_le
      _ = ∑ T ∈ Pbad.powerset, ∑ r ∈ D,
            if (∏ ℓ ∈ T, ℓ) ∣ r then
              hVal n1 n2 (r / ∏ ℓ ∈ T, ℓ) * ∏ ℓ ∈ T, kVal n1 n2 ℓ
            else 0 := Finset.sum_comm
      _ ≤ ∑ T ∈ Pbad.powerset, ∑ a ∈ D, hVal n1 n2 a * ∏ ℓ ∈ T, kVal n1 n2 ℓ := by
          refine Finset.sum_le_sum fun T hT => ?_
          rw [← Finset.sum_filter]
          have hTpos : 0 < ∏ ℓ ∈ T, ℓ :=
            Finset.prod_pos fun ℓ hℓ =>
              (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hℓ)).1).pos
          have hk_nonneg : 0 ≤ ∏ ℓ ∈ T, kVal n1 n2 ℓ :=
            Finset.prod_nonneg fun ℓ _ => le_max_left _ _
          have hsub : (D.filter (fun r => (∏ ℓ ∈ T, ℓ) ∣ r)).image (fun r => r / ∏ ℓ ∈ T, ℓ) ⊆ D := by
            intro a ha
            rcases Finset.mem_image.mp ha with ⟨r, hr, rfl⟩
            rcases Finset.mem_filter.mp hr with ⟨hrD, hdvd⟩
            exact sieveDivs_dvd_mem hrD (Nat.div_dvd_of_dvd hdvd)
          have hinj : Set.InjOn (fun r => r / ∏ ℓ ∈ T, ℓ)
              (D.filter (fun r => (∏ ℓ ∈ T, ℓ) ∣ r) : Set ℕ) := by
            intro r1 hr1 r2 hr2 heq
            dsimp only at heq
            have h1 : (∏ ℓ ∈ T, ℓ) * (r1 / ∏ ℓ ∈ T, ℓ) = r1 :=
              Nat.mul_div_cancel' (Finset.mem_filter.mp hr1).2
            have h2 : (∏ ℓ ∈ T, ℓ) * (r2 / ∏ ℓ ∈ T, ℓ) = r2 :=
              Nat.mul_div_cancel' (Finset.mem_filter.mp hr2).2
            rw [← h1, ← h2, heq]
          rw [← Finset.sum_image (f := fun a => hVal n1 n2 a * ∏ ℓ ∈ T, kVal n1 n2 ℓ) hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ =>
            mul_nonneg (hVal_pos (sieveDivs_mem_props ha).2.2.2).le hk_nonneg
      _ = ∑ a ∈ D, ∑ T ∈ Pbad.powerset, hVal n1 n2 a * ∏ ℓ ∈ T, kVal n1 n2 ℓ := Finset.sum_comm
  -- Step 2: Bound ∏ ℓ ∈ Pbad, (1 + kVal n1 n2 ℓ)
  have hprod_bad :
      ∏ ℓ ∈ Pbad, (1 + kVal n1 n2 ℓ) ≤
        Real.exp 2 * (singularFactor n1 * singularFactor n2 * singularFactor d) := by
    have h1 :
        ∏ ℓ ∈ Pbad, (1 + kVal n1 n2 ℓ) ≤
          (∏ ℓ ∈ Pbad, (1 + (3 : ℝ) / (((ℓ : ℝ) - 3) * ((ℓ : ℝ) - 1)))) *
          (∏ ℓ ∈ Pbad, if ℓ ∣ n1 then ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) else 1) *
          (∏ ℓ ∈ Pbad, if ℓ ∣ n2 then ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) else 1) *
          (∏ ℓ ∈ Pbad, if ℓ ∣ d then ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) else 1) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine prod_le_prod_nonneg ?_ ?_
      · intro ℓ _
        have : 0 ≤ kVal n1 n2 ℓ := le_max_left _ _
        linarith
      · intro ℓ hℓ
        exact one_add_kVal_le (Finset.mem_filter.mp hℓ).2
    have hquad_prod :
        ∏ ℓ ∈ Pbad, (1 + (3 : ℝ) / (((ℓ : ℝ) - 3) * ((ℓ : ℝ) - 1))) ≤ Real.exp 2 := by
      set N := n1 * n2 * d
      have hsub : Pbad ⊆ Finset.Icc 5 N := by
        intro ℓ hℓ
        rcases Finset.mem_filter.mp hℓ with ⟨hpf, h5⟩
        have hdvd : ℓ ∣ N := Nat.dvd_of_mem_primeFactors hpf
        have hNpos : 0 < N := Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero hn1 hn2) hdne)
        exact Finset.mem_Icc.mpr ⟨h5, Nat.le_of_dvd hNpos hdvd⟩
      calc
        ∏ ℓ ∈ Pbad, (1 + (3 : ℝ) / (((ℓ : ℝ) - 3) * ((ℓ : ℝ) - 1)))
          ≤ ∏ ℓ ∈ Pbad, Real.exp ((3 : ℝ) / (((ℓ : ℝ) - 3) * ((ℓ : ℝ) - 1))) := by
            refine prod_le_prod_nonneg ?_ ?_
            · intro ℓ hℓ
              have hℓ5 : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hℓ).2
              have : (0 : ℝ) < ((ℓ : ℝ) - 3) * ((ℓ : ℝ) - 1) := by nlinarith
              positivity
            · intro ℓ _
              have heq : 1 + (3 : ℝ) / (((ℓ : ℝ) - 3) * ((ℓ : ℝ) - 1)) =
                  (3 : ℝ) / (((ℓ : ℝ) - 3) * ((ℓ : ℝ) - 1)) + 1 := by ring
              rw [heq]
              exact Real.add_one_le_exp _
        _ = Real.exp (∑ ℓ ∈ Pbad, (3 : ℝ) / (((ℓ : ℝ) - 3) * ((ℓ : ℝ) - 1))) := by
            rw [Real.exp_sum]
        _ ≤ Real.exp (∑ n ∈ Finset.Icc 5 N, (3 : ℝ) / (((n : ℝ) - 3) * ((n : ℝ) - 1))) := by
            apply Real.exp_le_exp.mpr
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => ?_
            have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
            have : (0 : ℝ) < ((n : ℝ) - 3) * ((n : ℝ) - 1) := by nlinarith
            positivity
        _ ≤ Real.exp 2 := Real.exp_le_exp.mpr (inv_sub_three_sub_one_sum_le N)
    have hsf_part : ∀ m : ℕ, m ≠ 0 →
        (∏ ℓ ∈ Pbad, if ℓ ∣ m then ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) else 1) ≤ singularFactor m := by
      intro m hmne
      rw [← Finset.prod_filter]
      unfold singularFactor
      have hsub : Pbad.filter (fun ℓ => ℓ ∣ m) ⊆ m.primeFactors.filter (fun p => 2 < p) := by
        intro ℓ hℓ
        rcases Finset.mem_filter.mp hℓ with ⟨hℓP, hdvd⟩
        rcases Finset.mem_filter.mp hℓP with ⟨hpf, h5⟩
        exact Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpf, hdvd, hmne⟩, by omega⟩
      have hsplit : m.primeFactors.filter (fun p => 2 < p) =
          Pbad.filter (fun ℓ => ℓ ∣ m) ∪
            (m.primeFactors.filter (fun p => 2 < p) \ Pbad.filter (fun ℓ => ℓ ∣ m)) :=
        (Finset.union_sdiff_of_subset hsub).symm
      rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
      have hge1 : (1 : ℝ) ≤
          ∏ p ∈ m.primeFactors.filter (fun p => 2 < p) \ Pbad.filter (fun ℓ => ℓ ∣ m),
            ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
        one_le_prod_real fun p hp =>
          singularFactor_factor_ge_one (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
      have hnonneg : 0 ≤ ∏ ℓ ∈ Pbad.filter (fun ℓ => ℓ ∣ m), ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) :=
        Finset.prod_nonneg fun ℓ hℓ =>
          le_trans zero_le_one (singularFactor_factor_ge_one (by
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).2
            omega))
      nlinarith
    have h1n := hsf_part n1 hn1
    have h2n := hsf_part n2 hn2
    have hdn := hsf_part d hdne
    have hnn1 : 0 ≤ ∏ ℓ ∈ Pbad, if ℓ ∣ n1 then ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) else 1 :=
      Finset.prod_nonneg fun ℓ hℓ => by
        split_ifs
        · exact le_trans zero_le_one
            (singularFactor_factor_ge_one (by have := (Finset.mem_filter.mp hℓ).2; omega))
        · exact zero_le_one
    have hnn2 : 0 ≤ ∏ ℓ ∈ Pbad, if ℓ ∣ n2 then ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) else 1 :=
      Finset.prod_nonneg fun ℓ hℓ => by
        split_ifs
        · exact le_trans zero_le_one
            (singularFactor_factor_ge_one (by have := (Finset.mem_filter.mp hℓ).2; omega))
        · exact zero_le_one
    have hnnd : 0 ≤ ∏ ℓ ∈ Pbad, if ℓ ∣ d then ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) else 1 :=
      Finset.prod_nonneg fun ℓ hℓ => by
        split_ifs
        · exact le_trans zero_le_one
            (singularFactor_factor_ge_one (by have := (Finset.mem_filter.mp hℓ).2; omega))
        · exact zero_le_one
    have hnnq : 0 ≤ ∏ ℓ ∈ Pbad, (1 + (3 : ℝ) / (((ℓ : ℝ) - 3) * ((ℓ : ℝ) - 1))) :=
      Finset.prod_nonneg fun ℓ hℓ => by
        have hℓ5 : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hℓ).2
        have : (0 : ℝ) < ((ℓ : ℝ) - 3) * ((ℓ : ℝ) - 1) := by nlinarith
        positivity
    have hm12 := mul_le_mul hquad_prod h1n hnn1 (Real.exp_nonneg 2)
    have hm123 := mul_le_mul hm12 h2n hnn2 (mul_nonneg (Real.exp_nonneg 2) (singularFactor_pos n1).le)
    have hm1234 := mul_le_mul hm123 hdn hnnd
      (mul_nonneg (mul_nonneg (Real.exp_nonneg 2) (singularFactor_pos n1).le) (singularFactor_pos n2).le)
    calc
      ∏ ℓ ∈ Pbad, (1 + kVal n1 n2 ℓ)
        ≤ (∏ ℓ ∈ Pbad, (1 + (3 : ℝ) / (((ℓ : ℝ) - 3) * ((ℓ : ℝ) - 1)))) *
          (∏ ℓ ∈ Pbad, if ℓ ∣ n1 then ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) else 1) *
          (∏ ℓ ∈ Pbad, if ℓ ∣ n2 then ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) else 1) *
          (∏ ℓ ∈ Pbad, if ℓ ∣ d then ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) else 1) := h1
      _ ≤ Real.exp 2 * singularFactor n1 * singularFactor n2 * singularFactor d := hm1234
      _ = Real.exp 2 * (singularFactor n1 * singularFactor n2 * singularFactor d) := by ring
  have hG_nonneg : 0 ≤ ∑ a ∈ D, hVal n1 n2 a :=
    Finset.sum_nonneg fun a ha => (hVal_pos (sieveDivs_mem_props ha).2.2.2).le
  calc
    ∑ r ∈ D, H0Val r
      ≤ (∑ a ∈ D, hVal n1 n2 a) * ∏ ℓ ∈ Pbad, (1 + kVal n1 n2 ℓ) := hconv
    _ ≤ (∑ a ∈ D, hVal n1 n2 a) *
          (Real.exp 2 * (singularFactor n1 * singularFactor n2 * singularFactor d)) :=
        mul_le_mul_of_nonneg_left hprod_bad hG_nonneg
    _ = Real.exp 2 * (singularFactor n1 * singularFactor n2 * singularFactor d) *
          ∑ a ∈ D, hVal n1 n2 a := by ring

/-! ### Elementary Lower Bound on `∑ r ∈ sieveDivs z, H0Val r` -/

lemma cube_geom_sub_one_le {p : ℕ} (hp5 : 5 ≤ p) (N : ℕ) :
    (∑ a ∈ Finset.range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ a) ^ 3 - 1 ≤
      (3 : ℝ) / ((p : ℝ) - 3) := by
  have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have h1p : (1 : ℝ) / (p : ℝ) ≠ 1 := by
    rw [one_div]
    exact ne_of_lt (inv_lt_one_of_one_lt₀ (by linarith))
  have hsum_le : ∑ a ∈ Finset.range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ a ≤
      (p : ℝ) / ((p : ℝ) - 1) := by
    rw [geom_sum_eq h1p (N + 1)]
    have hden : (1 : ℝ) / (p : ℝ) - 1 = -(((p : ℝ) - 1) / (p : ℝ)) := by
      field_simp
      ring
    have hpow_nn : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ (N + 1) := by positivity
    have hrew : (((1 : ℝ) / (p : ℝ)) ^ (N + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
        (1 - ((1 : ℝ) / (p : ℝ)) ^ (N + 1)) * ((p : ℝ) / ((p : ℝ) - 1)) := by
      rw [hden]
      field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
      ring
    rw [hrew]
    have hpos : (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    nlinarith
  have hsum_nn : 0 ≤ ∑ a ∈ Finset.range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ a :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hcube : (∑ a ∈ Finset.range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ a) ^ 3 ≤
      ((p : ℝ) / ((p : ℝ) - 1)) ^ 3 :=
    pow_le_pow_left₀ hsum_nn hsum_le 3
  have halg : ((p : ℝ) / ((p : ℝ) - 1)) ^ 3 - 1 ≤ (3 : ℝ) / ((p : ℝ) - 3) := by
    have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have h3 : (0 : ℝ) < (p : ℝ) - 3 := by linarith
    have heq : ((p : ℝ) / ((p : ℝ) - 1)) ^ 3 - 1 =
        (3 * (p : ℝ) ^ 2 - 3 * (p : ℝ) + 1) / ((p : ℝ) - 1) ^ 3 := by
      field_simp [h1.ne']
      ring
    rw [heq, div_le_div_iff₀ (by positivity) h3]
    nlinarith
  linarith

def radNat (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

lemma prime_dvd_finset_prod_nat {p : ℕ} (hp : Nat.Prime p) {S : Finset ℕ}
    (hdvd : p ∣ ∏ q ∈ S, q) : ∃ q ∈ S, p ∣ q := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd (Nat.dvd_one.mp hdvd) hp.ne_one
  | insert a s has ih =>
    rw [Finset.prod_insert has] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨q, hq, hpq⟩
      exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩

lemma radNat_squarefree (n : ℕ) : Squarefree (radNat n) := by
  unfold radNat
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpf : (∏ q ∈ n.primeFactors, q).primeFactors = n.primeFactors :=
    primeFactors_prod_primes fun q hq => Nat.prime_of_mem_primeFactors hq
  have hne : ∏ q ∈ n.primeFactors, q ≠ 0 :=
    (Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos).ne'
  by_cases hmem : p ∈ n.primeFactors
  · have hsplit : ∏ q ∈ n.primeFactors, q = p * ∏ q ∈ n.primeFactors.erase p, q :=
      (Finset.mul_prod_erase n.primeFactors id hmem).symm
    rw [hsplit] at hpp
    have hdvd : p ∣ ∏ q ∈ n.primeFactors.erase p, q :=
      (Nat.mul_dvd_mul_iff_left hp.pos).mp hpp
    obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod_nat hp hdvd
    have hqp : Nat.Prime q := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2
    have hne_pq : q ≠ p := (Finset.mem_erase.mp hq).1
    rcases hqp.eq_one_or_self_of_dvd p hpq with h1 | h2
    · exact hp.ne_one h1
    · exact hne_pq h2.symm
  · have hdvd : p ∣ ∏ q ∈ n.primeFactors, q := dvd_trans (dvd_mul_left p p) hpp
    have hmem2 : p ∈ (∏ q ∈ n.primeFactors, q).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hdvd, hne⟩
    rw [hpf] at hmem2
    exact hmem hmem2

lemma radNat_dvd {n : ℕ} (_hn : n ≠ 0) : radNat n ∣ n := by
  unfold radNat
  exact prod_primes_dvd_of_forall_dvd
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
    (fun p hp => Nat.dvd_of_mem_primeFactors hp)

lemma cube_coprime_six_harmonic_le_H0_sum {w z : ℕ} (hwz : w ^ 3 ≤ z) :
    let Sw := (Finset.Icc 1 w).filter (fun m => ¬ (2 ∣ m) ∧ ¬ (3 ∣ m))
    (∑ m ∈ Sw, (1 : ℝ) / (m : ℝ)) ^ 3 ≤ ∑ r ∈ sieveDivs z, H0Val r := by
  dsimp only
  set Sw := (Finset.Icc 1 w).filter (fun m => ¬ (2 ∣ m) ∧ ¬ (3 ∣ m))
  set T3 := Sw ×ˢ (Sw ×ˢ Sw)
  have hcube_eq :
      (∑ m ∈ Sw, (1 : ℝ) / (m : ℝ)) ^ 3 =
        ∑ t ∈ T3, (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) := by
    symm
    calc
      ∑ t ∈ T3, (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ))
        = ∑ a ∈ Sw, ∑ bc ∈ Sw ×ˢ Sw,
            (1 : ℝ) / (a : ℝ) * ((1 : ℝ) / (bc.1 : ℝ) * ((1 : ℝ) / (bc.2 : ℝ))) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun bc _ => by ring
      _ = ∑ a ∈ Sw, (1 : ℝ) / (a : ℝ) *
            ∑ b ∈ Sw, (1 : ℝ) / (b : ℝ) * ∑ c ∈ Sw, (1 : ℝ) / (c : ℝ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.mul_sum, Finset.sum_product]
          congr 1
          refine Finset.sum_congr rfl fun b _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
      _ = (∑ a ∈ Sw, (1 : ℝ) / (a : ℝ)) *
            ((∑ b ∈ Sw, (1 : ℝ) / (b : ℝ)) * (∑ c ∈ Sw, (1 : ℝ) / (c : ℝ))) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ = (∑ m ∈ Sw, (1 : ℝ) / (m : ℝ)) ^ 3 := by ring
  rw [hcube_eq]
  have hmaps : ∀ t ∈ T3, radNat (t.1 * t.2.1 * t.2.2) ∈ sieveDivs z := by
    intro t ht
    rcases Finset.mem_product.mp ht with ⟨h1, h23⟩
    rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
    rcases Finset.mem_filter.mp h1 with ⟨h1I, h1_2, h1_3⟩
    rcases Finset.mem_filter.mp h2 with ⟨h2I, h2_2, h2_3⟩
    rcases Finset.mem_filter.mp h3 with ⟨h3I, h3_2, h3_3⟩
    have hprod_pos : 0 < t.1 * t.2.1 * t.2.2 :=
      Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp h1I).1 (Finset.mem_Icc.mp h2I).1)
        (Finset.mem_Icc.mp h3I).1
    have hprod_le : t.1 * t.2.1 * t.2.2 ≤ z := by
      calc
        t.1 * t.2.1 * t.2.2 ≤ w * w * w :=
          Nat.mul_le_mul (Nat.mul_le_mul (Finset.mem_Icc.mp h1I).2 (Finset.mem_Icc.mp h2I).2)
            (Finset.mem_Icc.mp h3I).2
        _ = w ^ 3 := by ring
        _ ≤ z := hwz
    have hrad_sq : Squarefree (radNat (t.1 * t.2.1 * t.2.2)) := radNat_squarefree _
    have hrad_le : radNat (t.1 * t.2.1 * t.2.2) ≤ z :=
      le_trans (Nat.le_of_dvd hprod_pos (radNat_dvd hprod_pos.ne')) hprod_le
    have hrad_5 : ∀ ℓ ∈ (radNat (t.1 * t.2.1 * t.2.2)).primeFactors, 5 ≤ ℓ := by
      intro ℓ hℓ
      have hpf : (radNat (t.1 * t.2.1 * t.2.2)).primeFactors = (t.1 * t.2.1 * t.2.2).primeFactors :=
        primeFactors_prod_primes fun q hq => Nat.prime_of_mem_primeFactors hq
      rw [hpf] at hℓ
      have hℓp : Nat.Prime ℓ := Nat.prime_of_mem_primeFactors hℓ
      have hℓd : ℓ ∣ t.1 * t.2.1 * t.2.2 := Nat.dvd_of_mem_primeFactors hℓ
      have hne2 : ℓ ≠ 2 := by
        intro heq
        subst heq
        rcases hℓp.dvd_mul.mp hℓd with h12 | h3d
        · rcases hℓp.dvd_mul.mp h12 with h1d | h2d
          · exact h1_2 h1d
          · exact h2_2 h2d
        · exact h3_2 h3d
      have hne3 : ℓ ≠ 3 := by
        intro heq
        subst heq
        rcases hℓp.dvd_mul.mp hℓd with h12 | h3d
        · rcases hℓp.dvd_mul.mp h12 with h1d | h2d
          · exact h1_3 h1d
          · exact h2_3 h2d
        · exact h3_3 h3d
      have hne4 : ℓ ≠ 4 := by
        intro heq; rw [heq] at hℓp; norm_num at hℓp
      have h2le : 2 ≤ ℓ := hℓp.two_le
      omega
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hrad_sq.ne_zero, hrad_le⟩, hrad_sq, hrad_5⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun r hr => ?_
  rcases sieveDivs_mem_props hr with ⟨_, _, hrsq, hr5⟩
  set Fr := T3.filter (fun t => radNat (t.1 * t.2.1 * t.2.2) = r)
  set P := r.primeFactors
  set E := (Finset.range (w + 1) ×ˢ (Finset.range (w + 1) ×ˢ Finset.range (w + 1))).filter
    (fun e => 1 ≤ e.1 + e.2.1 + e.2.2)
  -- Map each t ∈ Fr to its exponent tuple function p ↦ (v_p(t.1), v_p(t.2.1), v_p(t.2.2))
  let phi : ℕ × ℕ × ℕ → (p : ℕ) → ℕ × ℕ × ℕ :=
    fun t p => (t.1.factorization p, t.2.1.factorization p, t.2.2.factorization p)
  have hpi_bound :
      ∑ t ∈ Fr, (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) ≤
        ∏ p ∈ P, ∑ e ∈ E, ((1 : ℝ) / (p : ℝ)) ^ (e.1 + e.2.1 + e.2.2) := by
    rw [Finset.prod_sum]
    set PiSet := P.pi (fun _ => E)
    -- Map t ∈ Fr into PiSet
    let psi : ℕ × ℕ × ℕ → (p : ℕ) → p ∈ P → ℕ × ℕ × ℕ := fun t p _ => phi t p
    have hpsi_mem : ∀ t ∈ Fr, psi t ∈ PiSet := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htT3, hrad⟩
      rcases Finset.mem_product.mp htT3 with ⟨h1, h23⟩
      rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
      have h1w : 1 ≤ t.1 ∧ t.1 ≤ w := Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1
      have h2w : 1 ≤ t.2.1 ∧ t.2.1 ≤ w := Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1
      have h3w : 1 ≤ t.2.2 ∧ t.2.2 ≤ w := Finset.mem_Icc.mp (Finset.mem_filter.mp h3).1
      rw [Finset.mem_pi]
      intro p hp
      have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hfac_le : ∀ m : ℕ, 1 ≤ m → m ≤ w → m.factorization p < w + 1 := by
        intro m hm1 hmw
        have hpow : p ^ (m.factorization p) ∣ m := Nat.ordProj_dvd m p
        have hle1 : p ^ (m.factorization p) ≤ m := Nat.le_of_dvd hm1 hpow
        have hlt : m.factorization p < p ^ (m.factorization p) :=
          Nat.lt_pow_self hpp.one_lt
        omega
      have hpf_eq : (t.1 * t.2.1 * t.2.2).primeFactors = P := by
        have h := primeFactors_prod_primes (S := (t.1 * t.2.1 * t.2.2).primeFactors)
          (fun q hq => Nat.prime_of_mem_primeFactors hq)
        change (radNat (t.1 * t.2.1 * t.2.2)).primeFactors = _ at h
        rw [hrad] at h
        exact h.symm
      have hp_dvd : p ∣ t.1 * t.2.1 * t.2.2 :=
        Nat.dvd_of_mem_primeFactors (hpf_eq.symm ▸ hp)
      have hpos_sum : 1 ≤ t.1.factorization p + t.2.1.factorization p + t.2.2.factorization p := by
        have h1ne : t.1 ≠ 0 := by omega
        have h2ne : t.2.1 ≠ 0 := by omega
        have h3ne : t.2.2 ≠ 0 := by omega
        have hmul : (t.1 * t.2.1 * t.2.2).factorization p =
            t.1.factorization p + t.2.1.factorization p + t.2.2.factorization p := by
          rw [Nat.factorization_mul (mul_ne_zero h1ne h2ne) h3ne,
            Nat.factorization_mul h1ne h2ne, Finsupp.add_apply, Finsupp.add_apply]
        rw [← hmul]
        exact (hpp.pow_dvd_iff_le_factorization (mul_ne_zero (mul_ne_zero h1ne h2ne) h3ne)).mp
          (by simpa using hp_dvd)
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hfac_le t.1 h1w.1 h1w.2),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hfac_le t.2.1 h2w.1 h2w.2),
          Finset.mem_range.mpr (hfac_le t.2.2 h3w.1 h3w.2)⟩⟩, hpos_sum⟩
    have hrecon : ∀ t ∈ Fr,
        t.1 = (∏ p ∈ P, p ^ (t.1.factorization p)) ∧
        t.2.1 = (∏ p ∈ P, p ^ (t.2.1.factorization p)) ∧
        t.2.2 = (∏ p ∈ P, p ^ (t.2.2.factorization p)) := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htT3, hrad⟩
      rcases Finset.mem_product.mp htT3 with ⟨h1, h23⟩
      rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
      have h1ne : t.1 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1; omega
      have h2ne : t.2.1 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1; omega
      have h3ne : t.2.2 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h3).1).1; omega
      have hpf_eq : (t.1 * t.2.1 * t.2.2).primeFactors = P := by
        have h := primeFactors_prod_primes (S := (t.1 * t.2.1 * t.2.2).primeFactors)
          (fun q hq => Nat.prime_of_mem_primeFactors hq)
        change (radNat (t.1 * t.2.1 * t.2.2)).primeFactors = _ at h
        rw [hrad] at h
        exact h.symm
      have hsub1 : t.1.primeFactors ⊆ P := by
        rw [← hpf_eq]
        exact Nat.primeFactors_mono (dvd_mul_of_dvd_left (dvd_mul_right t.1 t.2.1) t.2.2)
          (mul_ne_zero (mul_ne_zero h1ne h2ne) h3ne)
      have hsub2 : t.2.1.primeFactors ⊆ P := by
        rw [← hpf_eq]
        exact Nat.primeFactors_mono (dvd_mul_of_dvd_left (dvd_mul_left t.2.1 t.1) t.2.2)
          (mul_ne_zero (mul_ne_zero h1ne h2ne) h3ne)
      have hsub3 : t.2.2.primeFactors ⊆ P := by
        rw [← hpf_eq]
        exact Nat.primeFactors_mono (dvd_mul_left t.2.2 (t.1 * t.2.1))
          (mul_ne_zero (mul_ne_zero h1ne h2ne) h3ne)
      have hprod_of_sub : ∀ m : ℕ, m ≠ 0 → m.primeFactors ⊆ P →
          m = ∏ p ∈ P, p ^ (m.factorization p) := by
        intro m hmne hsub
        have hself : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m := by
          have h := Nat.prod_factorization_pow_eq_self hmne
          simpa [Finsupp.prod, Nat.support_factorization] using h
        have hsub_eq : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) =
            ∏ p ∈ P, p ^ (m.factorization p) := by
          refine Finset.prod_subset hsub fun p _ hpnot => ?_
          have h0 : m.factorization p = 0 := by
            rw [← Finsupp.notMem_support_iff]
            simpa [Nat.support_factorization] using hpnot
          rw [h0, pow_zero]
        exact hself.symm.trans hsub_eq
      exact ⟨hprod_of_sub t.1 h1ne hsub1, hprod_of_sub t.2.1 h2ne hsub2,
        hprod_of_sub t.2.2 h3ne hsub3⟩
    have hpsi_inj : Set.InjOn psi (Fr : Set (ℕ × ℕ × ℕ)) := by
      intro t1 ht1 t2 ht2 heq
      rcases hrecon t1 ht1 with ⟨r11, r12, r13⟩
      rcases hrecon t2 ht2 with ⟨r21, r22, r23⟩
      have hpt : ∀ p ∈ P, phi t1 p = phi t2 p := fun p hp => congrFun (congrFun heq p) hp
      have e1 : t1.1 = t2.1 := by
        rw [r11, r21]
        refine Finset.prod_congr rfl fun p hp => ?_
        have h := congrArg Prod.fst (hpt p hp)
        dsimp only [phi] at h
        rw [h]
      have e2 : t1.2.1 = t2.2.1 := by
        rw [r12, r22]
        refine Finset.prod_congr rfl fun p hp => ?_
        have h := congrArg (fun x => x.2.1) (hpt p hp)
        dsimp only [phi] at h
        rw [h]
      have e3 : t1.2.2 = t2.2.2 := by
        rw [r13, r23]
        refine Finset.prod_congr rfl fun p hp => ?_
        have h := congrArg (fun x => x.2.2) (hpt p hp)
        dsimp only [phi] at h
        rw [h]
      exact Prod.ext e1 (Prod.ext e2 e3)
    have hval_eq : ∀ t ∈ Fr,
        (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) =
          ∏ p ∈ P.attach,
            ((1 : ℝ) / (p.1 : ℝ)) ^
              ((psi t p.1 p.2).1 + (psi t p.1 p.2).2.1 + (psi t p.1 p.2).2.2) := by
      intro t ht
      rcases hrecon t ht with ⟨r1, r2, r3⟩
      have hmul : (t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ) =
          ∏ p ∈ P, (p : ℝ) ^ (t.1.factorization p + t.2.1.factorization p + t.2.2.factorization p) := by
        have hnat : t.1 * t.2.1 * t.2.2 =
            ∏ p ∈ P, p ^ (t.1.factorization p + t.2.1.factorization p + t.2.2.factorization p) := by
          conv_lhs => rw [r1, r2, r3]
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p _ => by rw [pow_add, pow_add]
        exact_mod_cast hnat
      rw [hmul, one_div, ← Finset.prod_inv_distrib, ← Finset.prod_attach (s := P)]
      refine Finset.prod_congr rfl fun p _ => ?_
      simp only [psi, phi, one_div, inv_pow]
    calc
      ∑ t ∈ Fr, (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ))
        = ∑ t ∈ Fr, ∏ p ∈ P.attach,
            ((1 : ℝ) / (p.1 : ℝ)) ^
              ((psi t p.1 p.2).1 + (psi t p.1 p.2).2.1 + (psi t p.1 p.2).2.2) :=
          Finset.sum_congr rfl hval_eq
      _ = ∑ f ∈ Fr.image psi, ∏ p ∈ P.attach,
            ((1 : ℝ) / (p.1 : ℝ)) ^ ((f p.1 p.2).1 + (f p.1 p.2).2.1 + (f p.1 p.2).2.2) := by
          rw [Finset.sum_image hpsi_inj]
      _ ≤ ∑ f ∈ PiSet, ∏ p ∈ P.attach,
            ((1 : ℝ) / (p.1 : ℝ)) ^ ((f p.1 p.2).1 + (f p.1 p.2).2.1 + (f p.1 p.2).2.2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
          intro f hf
          rcases Finset.mem_image.mp hf with ⟨t, ht, rfl⟩
          exact hpsi_mem t ht
  -- Bound each prime factor in the product by 3 / (p - 3)
  have hfactor : ∀ p ∈ P,
      ∑ e ∈ E, ((1 : ℝ) / (p : ℝ)) ^ (e.1 + e.2.1 + e.2.2) ≤ (3 : ℝ) / ((p : ℝ) - 3) := by
    intro p hp
    set R3 := Finset.range (w + 1) ×ˢ (Finset.range (w + 1) ×ˢ Finset.range (w + 1))
    have hsplit : R3 = insert (0, 0, 0) E := by
      ext e
      simp only [R3, E, Finset.mem_insert, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      constructor
      · intro h
        by_cases h0 : e.1 + e.2.1 + e.2.2 = 0
        · left
          rcases e with ⟨a, b, c⟩
          simp only [Prod.mk.injEq] at h0 ⊢
          exact ⟨by omega, by omega, by omega⟩
        · right
          exact ⟨h, by omega⟩
      · rintro (rfl | ⟨h, _⟩)
        · exact ⟨Nat.zero_lt_succ w, Nat.zero_lt_succ w, Nat.zero_lt_succ w⟩
        · exact h
    have hnotmem : (0, 0, 0) ∉ E := by
      simp [E]
    have hsum_R3 :
        ∑ e ∈ R3, ((1 : ℝ) / (p : ℝ)) ^ (e.1 + e.2.1 + e.2.2) =
          (∑ a ∈ Finset.range (w + 1), ((1 : ℝ) / (p : ℝ)) ^ a) ^ 3 := by
      calc
        ∑ e ∈ R3, ((1 : ℝ) / (p : ℝ)) ^ (e.1 + e.2.1 + e.2.2)
          = ∑ a ∈ Finset.range (w + 1), ∑ bc ∈ Finset.range (w + 1) ×ˢ Finset.range (w + 1),
              ((1 : ℝ) / (p : ℝ)) ^ a *
                (((1 : ℝ) / (p : ℝ)) ^ bc.1 * ((1 : ℝ) / (p : ℝ)) ^ bc.2) := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun bc _ => by
              rw [pow_add, pow_add]; ring
        _ = ∑ a ∈ Finset.range (w + 1), ((1 : ℝ) / (p : ℝ)) ^ a *
              ∑ b ∈ Finset.range (w + 1), ((1 : ℝ) / (p : ℝ)) ^ b *
                ∑ c ∈ Finset.range (w + 1), ((1 : ℝ) / (p : ℝ)) ^ c := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.mul_sum, Finset.sum_product]
            congr 1
            refine Finset.sum_congr rfl fun b _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
        _ = (∑ a ∈ Finset.range (w + 1), ((1 : ℝ) / (p : ℝ)) ^ a) *
              ((∑ b ∈ Finset.range (w + 1), ((1 : ℝ) / (p : ℝ)) ^ b) *
                (∑ c ∈ Finset.range (w + 1), ((1 : ℝ) / (p : ℝ)) ^ c)) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
        _ = (∑ a ∈ Finset.range (w + 1), ((1 : ℝ) / (p : ℝ)) ^ a) ^ 3 := by ring
    have hsum_E :
        ∑ e ∈ E, ((1 : ℝ) / (p : ℝ)) ^ (e.1 + e.2.1 + e.2.2) =
          (∑ a ∈ Finset.range (w + 1), ((1 : ℝ) / (p : ℝ)) ^ a) ^ 3 - 1 := by
      rw [← hsum_R3, hsplit, Finset.sum_insert hnotmem]
      simp
    rw [hsum_E]
    exact cube_geom_sub_one_le (hr5 p hp) w
  calc
    ∑ t ∈ Fr, (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ))
      ≤ ∏ p ∈ P, ∑ e ∈ E, ((1 : ℝ) / (p : ℝ)) ^ (e.1 + e.2.1 + e.2.2) := hpi_bound
    _ ≤ ∏ p ∈ P, (3 : ℝ) / ((p : ℝ) - 3) :=
        prod_le_prod_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hfactor
    _ = H0Val r := rfl

lemma coprime_six_harmonic_lower (w : ℕ) (hw : 12 ≤ w) :
    (1 : ℝ) / 6 * Real.log ((w : ℝ) / 6) ≤
      ∑ m ∈ (Finset.Icc 1 w).filter (fun m => ¬ (2 ∣ m) ∧ ¬ (3 ∣ m)), (1 : ℝ) / (m : ℝ) := by
  set M := (w - 1) / 6
  set Sw := (Finset.Icc 1 w).filter (fun m => ¬ (2 ∣ m) ∧ ¬ (3 ∣ m))
  have hM1 : 1 ≤ M := by omega
  have hmaps : (Finset.Icc 1 M).image (fun n : ℕ => 6 * n - 5) ⊆ Sw := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnM⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · intro h2; omega
    · intro h3; omega
  have hinj : Set.InjOn (fun n : ℕ => 6 * n - 5) (Finset.Icc 1 M : Set ℕ) := by
    intro n1 hn1 n2 hn2 heq
    dsimp only at heq
    have h1 := (Finset.mem_Icc.mp (Finset.mem_coe.mp hn1)).1
    have h2 := (Finset.mem_Icc.mp (Finset.mem_coe.mp hn2)).1
    omega
  have hle_sum :
      (1 : ℝ) / 6 * ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) ≤ ∑ m ∈ Sw, (1 : ℝ) / (m : ℝ) := by
    rw [Finset.mul_sum]
    calc
      ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / 6 * ((1 : ℝ) / (n : ℝ))
        ≤ ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / ((6 * n - 5 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hle : ((6 * n - 5 : ℕ) : ℝ) ≤ 6 * (n : ℝ) := by
            have : 6 * n - 5 ≤ 6 * n := by omega
            exact_mod_cast this
          have hpos : (0 : ℝ) < ((6 * n - 5 : ℕ) : ℝ) := by
            have : 1 ≤ 6 * n - 5 := by omega
            exact_mod_cast this
          have hrew : (1 : ℝ) / 6 * (1 / (n : ℝ)) = 1 / (6 * (n : ℝ)) := by ring
          rw [hrew]
          exact one_div_le_one_div_of_le hpos hle
      _ = ∑ m ∈ (Finset.Icc 1 M).image (fun n : ℕ => 6 * n - 5), (1 : ℝ) / (m : ℝ) := by
          rw [Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (m : ℝ)) hinj]
      _ ≤ ∑ m ∈ Sw, (1 : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => by positivity)
  have hlog_le : Real.log ((w : ℝ) / 6) ≤ Real.log ((M : ℝ) + 1) := by
    have hwpos : (0 : ℝ) < (w : ℝ) / 6 := by
      have : (12 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
      linarith
    apply Real.log_le_log hwpos
    have hdiv : w ≤ 6 * (M + 1) := by omega
    have hdivR : (w : ℝ) ≤ 6 * ((M : ℝ) + 1) := by exact_mod_cast hdiv
    linarith
  have hharm := harmonic_lower_bound M
  linarith

lemma cube_le_two_pow_half {j : ℕ} (hj : 96 ≤ j) : j ^ 3 ≤ 2 ^ (j / 2) := by
  have haux : ∀ m : ℕ, 48 ≤ m → (2 * m + 1) ^ 3 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hstep : (2 * (m + 1) + 1) ^ 3 ≤ 2 * (2 * m + 1) ^ 3 := by
        have h1 : (2 * (m + 1) + 1) ^ 3 = 8 * m ^ 3 + 36 * m ^ 2 + 54 * m + 27 := by ring
        have h2 : 2 * (2 * m + 1) ^ 3 = 16 * m ^ 3 + 24 * m ^ 2 + 12 * m + 2 := by ring
        rw [h1, h2]
        have hm2 : 48 * m ≤ m * m := Nat.mul_le_mul_right m hm
        have hm3 : 48 * m ^ 2 ≤ m ^ 3 := by
          calc
            48 * m ^ 2 = (48 * m) * m := by ring
            _ ≤ (m * m) * m := Nat.mul_le_mul_right m hm2
            _ = m ^ 3 := by ring
        nlinarith
      calc
        (2 * (m + 1) + 1) ^ 3 ≤ 2 * (2 * m + 1) ^ 3 := hstep
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
  have hjle : j ≤ 2 * (j / 2) + 1 := by omega
  exact le_trans (Nat.pow_le_pow_left hjle 3) (haux (j / 2) (by omega))

/-! ### Main Theorem 1: `triple_prime_overlap_bound` -/

lemma dyadic_block_rawWeight_le {k n1 n2 j p : ℕ}
    (hk : 2 ^ 96 ≤ k) (hj96 : 96 ≤ j)
    (hpS : p ∈ candPrimes k n1 ∩ candPrimes k n2)
    (hp_lo : 2 ^ j ≤ p) (hp_hi : p < 2 ^ (j + 1)) :
    rawWeight p ≤ 4 * (j : ℝ) * Real.log (Real.log (k : ℝ)) / ((2 ^ j : ℕ) : ℝ) := by
  have hk_ge_16 : 16 ≤ k := le_trans (by norm_num : 16 ≤ 2 ^ 96) hk
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlogk_pos : 0 < Real.log (k : ℝ) := by
    apply Real.log_pos
    have : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_16
    linarith
  have hlogk_ge_48 : (48 : ℝ) ≤ Real.log (k : ℝ) := by
    have hkR : (2 : ℝ) ^ 96 ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog := Real.log_le_log (by positivity) hkR
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith [log_two_ge_half]
  have hloglogk_ge_1 : (1 : ℝ) ≤ Real.log (Real.log (k : ℝ)) := by
    have h1 : Real.exp 1 ≤ Real.log (k : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h
  have hp_cand : p ∈ candPrimes k n1 := (Finset.mem_inter.mp hpS).1
  have hpk : k ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_cand).1).1
  have hp_le_k2 : p ≤ k ^ 2 :=
    le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_cand).1).2 (Nat.div_le_self _ _)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
    exact_mod_cast (by omega : 0 < p)
  have hlogp_ge : Real.log (k : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log hk_posR (by exact_mod_cast hpk)
  have hlogp_le : Real.log (p : ℝ) ≤ 2 * (j : ℝ) := by
    have h1 : (p : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast le_of_lt hp_hi
    have h2 := Real.log_le_log hp_pos h1
    rw [Real.log_pow] at h2
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
    push_cast at h2
    nlinarith
  have hloglogp_le : Real.log (Real.log (p : ℝ)) ≤ 2 * Real.log (Real.log (k : ℝ)) := by
    have h1 : (p : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hp_le_k2
    have h2 : Real.log (p : ℝ) ≤ 2 * Real.log (k : ℝ) := by
      have := Real.log_le_log hp_pos h1
      rwa [Real.log_pow] at this
    have h3 := Real.log_le_log (by linarith) h2
    rw [Real.log_mul (by norm_num) hlogk_pos.ne'] at h3
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith
  have hnum : Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ≤
      4 * (j : ℝ) * Real.log (Real.log (k : ℝ)) := by
    have h2 : 0 ≤ Real.log (Real.log (p : ℝ)) := Real.log_nonneg (by linarith)
    calc
      Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))
        ≤ (2 * (j : ℝ)) * (2 * Real.log (Real.log (k : ℝ))) :=
          mul_le_mul hlogp_le hloglogp_le h2 (by positivity)
      _ = 4 * (j : ℝ) * Real.log (Real.log (k : ℝ)) := by ring
  unfold rawWeight
  have h2j_le : ((2 ^ j : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_lo
  have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
  calc
    Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) / (p : ℝ)
      ≤ (4 * (j : ℝ) * Real.log (Real.log (k : ℝ))) / (p : ℝ) :=
        div_le_div_of_nonneg_right hnum hp_pos.le
    _ ≤ (4 * (j : ℝ) * Real.log (Real.log (k : ℝ))) / ((2 ^ j : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) h2j_pos h2j_le

lemma dyadic_block_card_bound {k n1 n2 j : ℕ}
    (hk : 2 ^ 96 ≤ k)
    (hn1 : n1 ∈ squareEvenWindow k) (hn2 : n2 ∈ squareEvenWindow k) (hne : n1 ≠ n2)
    (hjlo : Nat.log 2 k ≤ j) (hjhi : j ≤ Nat.log 2 (k ^ 2 / 2)) :
    let d := if n1 ≤ n2 then n2 - n1 else n1 - n2
    ((((candPrimes k n1 ∩ candPrimes k n2).filter
        (fun p => 2 ^ j ≤ p ∧ p < 2 ^ (j + 1))).card : ℝ)) ≤
      (Real.exp 2 * (1440 : ℝ) ^ 3 + 1) *
        (singularFactor n1 * singularFactor n2 * singularFactor d) *
        (((2 ^ j : ℕ) : ℝ) / ((j : ℝ) ^ 3)) := by
  dsimp only
  set d := if n1 ≤ n2 then n2 - n1 else n1 - n2
  have hn1_bounds : k ^ 2 < n1 ∧ n1 ≤ (k + 1) ^ 2 :=
    Finset.mem_Ioc.mp (Finset.mem_filter.mp hn1).1
  have hn2_bounds : k ^ 2 < n2 ∧ n2 ≤ (k + 1) ^ 2 :=
    Finset.mem_Ioc.mp (Finset.mem_filter.mp hn2).1
  have hk_ge_16 : 16 ≤ k := le_trans (by norm_num : 16 ≤ 2 ^ 96) hk
  have hn1_ne : n1 ≠ 0 := by nlinarith
  have hn2_ne : n2 ≠ 0 := by nlinarith
  set Jlo := Nat.log 2 k
  have hJlo96 : 96 ≤ Jlo := Nat.le_log_of_pow_le (by norm_num) hk
  have hj96 : 96 ≤ j := le_trans hJlo96 hjlo
  set Bj := (candPrimes k n1 ∩ candPrimes k n2).filter (fun p => 2 ^ j ≤ p ∧ p < 2 ^ (j + 1))
  set Y := 2 ^ j
  set z := 2 ^ (j / 8)
  set w := 2 ^ (j / 24)
  have hz1 : 1 ≤ z := Nat.one_le_pow _ 2 (by norm_num)
  have hz_lt_k : z < k := by
    have hk2_half_ne : k ^ 2 / 2 ≠ 0 := by
      have hk2 : 2 ≤ k ^ 2 := by nlinarith
      omega
    have hj_le_2J : j ≤ 2 * Jlo + 1 := by
      have h2j : 2 ^ j ≤ k ^ 2 / 2 := le_trans (Nat.pow_le_pow_right (by norm_num : 0 < 2) hjhi)
        (Nat.pow_log_le_self 2 hk2_half_ne)
      have hklt : k < 2 ^ (Jlo + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
      have hlt : 2 ^ j < 2 ^ (2 * Jlo + 2) := by
        calc
          2 ^ j ≤ k ^ 2 / 2 := h2j
          _ ≤ k ^ 2 := Nat.div_le_self _ _
          _ < (2 ^ (Jlo + 1)) ^ 2 := Nat.pow_lt_pow_left hklt (by norm_num)
          _ = 2 ^ (2 * Jlo + 2) := by rw [← pow_mul]; ring_nf
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
      omega
    have hexp : j / 8 < Jlo := by omega
    calc
      z = 2 ^ (j / 8) := rfl
      _ < 2 ^ Jlo := Nat.pow_lt_pow_right (by norm_num) hexp
      _ ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hBj_sub : Bj ⊆ (Finset.Ico Y (Y + Y)).filter (unsiftedMod n1 n2 z) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hp_lo, hp_hi⟩
    have h2Y : Y + Y = 2 ^ (j + 1) := by simp only [Y, pow_succ]; ring
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp_lo, h2Y.symm ▸ hp_hi⟩, ?_⟩
    intro ℓ hℓz _ hℓp
    have hp1 := Finset.mem_filter.mp (Finset.mem_inter.mp hpS).1
    have hp2 := Finset.mem_filter.mp (Finset.mem_inter.mp hpS).2
    have hpk : k ≤ p := (Finset.mem_Icc.mp hp1.1).1
    have hpk2 : p ≤ k ^ 2 / 2 := (Finset.mem_Icc.mp hp1.1).2
    have hp_prime : Nat.Prime p := hp1.2.1
    have hn1p_prime : Nat.Prime (n1 - p) := hp1.2.2
    have hn2p_prime : Nat.Prime (n2 - p) := hp2.2.2
    have h2p_le : 2 * p ≤ k ^ 2 := by
      have hdiv := Nat.div_mul_le_self (k ^ 2) 2
      omega
    have h2k_le : 2 * k ≤ k ^ 2 := by nlinarith
    have hp_le_n1 : p ≤ n1 := by omega
    have hp_le_n2 : p ≤ n2 := by omega
    have hk_le_n1p : k ≤ n1 - p := by omega
    have hk_le_n2p : k ≤ n2 - p := by omega
    have hℓ_lt_p : ℓ < p := lt_of_le_of_lt hℓz (lt_of_lt_of_le hz_lt_k hpk)
    have hℓ_lt_n1p : ℓ < n1 - p := lt_of_le_of_lt hℓz (lt_of_lt_of_le hz_lt_k hk_le_n1p)
    have hℓ_lt_n2p : ℓ < n2 - p := lt_of_le_of_lt hℓz (lt_of_lt_of_le hz_lt_k hk_le_n2p)
    rintro (h0 | h1 | h2)
    · have hdvd : ℓ ∣ p := Nat.dvd_iff_mod_eq_zero.mpr h0
      rcases hp_prime.eq_one_or_self_of_dvd ℓ hdvd with he | he
      · exact hℓp.ne_one he
      · omega
    · have hdvd : ℓ ∣ (n1 - p) := (Nat.modEq_iff_dvd' hp_le_n1).mp h1
      rcases hn1p_prime.eq_one_or_self_of_dvd ℓ hdvd with he | he
      · exact hℓp.ne_one he
      · omega
    · have hdvd : ℓ ∣ (n2 - p) := (Nat.modEq_iff_dvd' hp_le_n2).mp h2
      rcases hn2p_prime.eq_one_or_self_of_dvd ℓ hdvd with he | he
      · exact hℓp.ne_one he
      · omega
  set G := selbergG n1 n2 z
  have hG_pos : 0 < G := lt_of_lt_of_le zero_lt_one (selbergG_ge_one hz1)
  have hwz : w ^ 3 ≤ z := by
    have : 3 * (j / 24) ≤ j / 8 := by omega
    calc
      w ^ 3 = 2 ^ (3 * (j / 24)) := by simp only [w, ← pow_mul]; ring_nf
      _ ≤ 2 ^ (j / 8) := Nat.pow_le_pow_right (by norm_num : 0 < 2) this
  have hw12 : 12 ≤ w := by
    have : 4 ≤ j / 24 := by omega
    have : 16 ≤ 2 ^ (j / 24) := Nat.pow_le_pow_right (by norm_num : 0 < 2) this
    omega
  have hlogw_ge : (j : ℝ) / 240 ≤ Real.log ((w : ℝ) / 6) := by
    have hpow_ge : (2 : ℝ) ^ (j / 24 - 3) ≤ (w : ℝ) / 6 := by
      have hrew : (w : ℝ) = (2 : ℝ) ^ (j / 24 - 3) * 8 := by
        have : j / 24 = (j / 24 - 3) + 3 := by omega
        simp only [w]
        conv_lhs => rw [this]
        rw [pow_add]
        push_cast
        ring
      rw [hrew]
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (j / 24 - 3) := by positivity
      linarith
    have hlog := Real.log_le_log (by positivity) hpow_ge
    rw [Real.log_pow] at hlog
    have hj_div : (j : ℝ) / 120 ≤ ((j / 24 - 3 : ℕ) : ℝ) := by
      have hnat : j ≤ 120 * (j / 24 - 3) := by omega
      have hnatR : (j : ℝ) ≤ 120 * ((j / 24 - 3 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hhalf := log_two_ge_half
    have hnn : (0 : ℝ) ≤ ((j / 24 - 3 : ℕ) : ℝ) := by positivity
    nlinarith
  have hH0_lower : ((j : ℝ) / 1440) ^ 3 ≤ ∑ r ∈ sieveDivs z, H0Val r := by
    have h1 := coprime_six_harmonic_lower w hw12
    have h2 := cube_coprime_six_harmonic_le_H0_sum hwz
    have h3 : (j : ℝ) / 1440 ≤ (1 : ℝ) / 6 * Real.log ((w : ℝ) / 6) := by linarith
    have h4 : ((j : ℝ) / 1440) ^ 3 ≤
        (∑ m ∈ (Finset.Icc 1 w).filter (fun m => ¬ (2 ∣ m) ∧ ¬ (3 ∣ m)), (1 : ℝ) / (m : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (le_trans h3 h1) 3
    exact le_trans h4 h2
  have hG_lower := H0_sum_le_G_mul_singular (z := z) hn1_ne hn2_ne hne
  have hY_div_G :
      (Y : ℝ) / G ≤
        Real.exp 2 * (1440 : ℝ) ^ 3 * (singularFactor n1 * singularFactor n2 * singularFactor d) *
          ((Y : ℝ) / ((j : ℝ) ^ 3)) := by
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have h1 : ((j : ℝ) / 1440) ^ 3 ≤
        Real.exp 2 * (singularFactor n1 * singularFactor n2 * singularFactor d) * G :=
      le_trans hH0_lower hG_lower
    rw [div_le_iff₀ hG_pos]
    have hrew :
        Real.exp 2 * (1440 : ℝ) ^ 3 * (singularFactor n1 * singularFactor n2 * singularFactor d) *
          ((Y : ℝ) / (j : ℝ) ^ 3) * G =
        (Y : ℝ) * (Real.exp 2 * (singularFactor n1 * singularFactor n2 * singularFactor d) * G) /
          ((j : ℝ) / 1440) ^ 3 := by
      field_simp [hjpos.ne']
    rw [hrew, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hz4_le : (z : ℝ) ^ 4 ≤ (Y : ℝ) / ((j : ℝ) ^ 3) := by
    have h1 : z ^ 4 ≤ 2 ^ (j / 2) := by
      have : 4 * (j / 8) ≤ j / 2 := by omega
      calc
        z ^ 4 = 2 ^ (4 * (j / 8)) := by simp only [z, ← pow_mul]; ring_nf
        _ ≤ 2 ^ (j / 2) := Nat.pow_le_pow_right (by norm_num : 0 < 2) this
    have h2 : j ^ 3 ≤ 2 ^ (j / 2) := cube_le_two_pow_half hj96
    have hmul : z ^ 4 * j ^ 3 ≤ Y := by
      calc
        z ^ 4 * j ^ 3 ≤ 2 ^ (j / 2) * 2 ^ (j / 2) := Nat.mul_le_mul h1 h2
        _ = 2 ^ (j / 2 + j / 2) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)
    have hmulR : (z : ℝ) ^ 4 * (j : ℝ) ^ 3 ≤ (Y : ℝ) := by exact_mod_cast hmul
    have hjpos : (0 : ℝ) < (j : ℝ) ^ 3 := by
      have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      positivity
    exact (le_div_iff₀ hjpos).mpr hmulR
  have hsf_ge1 : (1 : ℝ) ≤ singularFactor n1 * singularFactor n2 * singularFactor d := by
    have h1 := singularFactor_ge_one n1
    have h2 := singularFactor_ge_one n2
    have h3 := singularFactor_ge_one d
    have h12 : (1 : ℝ) ≤ singularFactor n1 * singularFactor n2 := by nlinarith
    nlinarith
  have hcard_le : (Bj.card : ℝ) ≤
      (((Finset.Ico Y (Y + Y)).filter (unsiftedMod n1 n2 z)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hBj_sub
  have hsel := selberg_upper_bound (n1 := n1) (n2 := n2) (A := Y) (Y := Y) hz1
  have hYdiv_nn : (0 : ℝ) ≤ (Y : ℝ) / ((j : ℝ) ^ 3) := by positivity
  calc
    (Bj.card : ℝ) ≤ (Y : ℝ) / G + (z : ℝ) ^ 4 := le_trans hcard_le hsel
    _ ≤ Real.exp 2 * (1440 : ℝ) ^ 3 * (singularFactor n1 * singularFactor n2 * singularFactor d) *
          ((Y : ℝ) / ((j : ℝ) ^ 3)) +
        1 * (singularFactor n1 * singularFactor n2 * singularFactor d) *
          ((Y : ℝ) / ((j : ℝ) ^ 3)) := by
        have hz_sf : (z : ℝ) ^ 4 ≤
            1 * (singularFactor n1 * singularFactor n2 * singularFactor d) *
              ((Y : ℝ) / ((j : ℝ) ^ 3)) := by
          nlinarith
        linarith
    _ = (Real.exp 2 * (1440 : ℝ) ^ 3 + 1) *
          (singularFactor n1 * singularFactor n2 * singularFactor d) *
          ((Y : ℝ) / ((j : ℝ) ^ 3)) := by ring

theorem triple_prime_overlap_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ K0 : ℕ, ∀ k : ℕ, K0 ≤ k →
      ∀ n1 ∈ squareEvenWindow k, ∀ n2 ∈ squareEvenWindow k, n1 ≠ n2 →
        let d := if n1 ≤ n2 then n2 - n1 else n1 - n2
        (∑ p ∈ candPrimes k n1 ∩ candPrimes k n2, rawWeight p) ≤
          C * (singularFactor n1 * singularFactor n2 * singularFactor d) *
            (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) := by
  set C_blk : ℝ := Real.exp 2 * (1440 : ℝ) ^ 3 + 1
  refine ⟨8 * C_blk, by positivity, 2 ^ 96, ?_⟩
  intro k hk n1 hn1 n2 hn2 hne
  dsimp only
  set d := if n1 ≤ n2 then n2 - n1 else n1 - n2
  have hk_ge_16 : 16 ≤ k := le_trans (by norm_num : 16 ≤ 2 ^ 96) hk
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set S := candPrimes k n1 ∩ candPrimes k n2
  set Jlo := Nat.log 2 k
  set Jhi := Nat.log 2 (k ^ 2 / 2)
  have hJlo96 : 96 ≤ Jlo := Nat.le_log_of_pow_le (by norm_num) hk
  have hlogk_pos : 0 < Real.log (k : ℝ) := by
    apply Real.log_pos
    have : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_16
    linarith
  have hlogk_ge_48 : (48 : ℝ) ≤ Real.log (k : ℝ) := by
    have hkR : (2 : ℝ) ^ 96 ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog := Real.log_le_log (by positivity) hkR
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith [log_two_ge_half]
  have hloglogk_ge_1 : (1 : ℝ) ≤ Real.log (Real.log (k : ℝ)) := by
    have h1 : Real.exp 1 ≤ Real.log (k : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h
  have hcover : S ⊆ (Finset.Icc Jlo Jhi).biUnion
      (fun j => S.filter (fun p => 2 ^ j ≤ p ∧ p < 2 ^ (j + 1))) := by
    intro p hp
    have hp_cand : p ∈ candPrimes k n1 := (Finset.mem_inter.mp hp).1
    have hp_Icc : k ≤ p ∧ p ≤ k ^ 2 / 2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp_cand).1
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 p, ?_, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨Nat.log_mono_right hp_Icc.1, Nat.log_mono_right hp_Icc.2⟩
    · refine Finset.mem_filter.mpr ⟨hp, ?_, ?_⟩
      · exact Nat.pow_log_le_self 2 (by omega)
      · exact Nat.lt_pow_succ_log_self (by norm_num) p
  have hpair : ((Finset.Icc Jlo Jhi : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun j => S.filter (fun p => 2 ^ j ≤ p ∧ p < 2 ^ (j + 1))) := by
    intro j1 _ j2 _ hnej
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases (Finset.mem_filter.mp hp1).2 with ⟨h1lo, h1hi⟩
    rcases (Finset.mem_filter.mp hp2).2 with ⟨h2lo, h2hi⟩
    rcases lt_or_gt_of_ne hnej with hlt | hgt
    · have : 2 ^ (j1 + 1) ≤ 2 ^ j2 := Nat.pow_le_pow_right (by norm_num : 0 < 2) hlt
      omega
    · have : 2 ^ (j2 + 1) ≤ 2 ^ j1 := Nat.pow_le_pow_right (by norm_num : 0 < 2) hgt
      omega
  have hraw_nonneg : ∀ p ∈ S, 0 ≤ rawWeight p := by
    intro p hp
    have hp_cand : p ∈ candPrimes k n1 := (Finset.mem_inter.mp hp).1
    have hpk : k ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_cand).1).1
    have hpR : (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpk
    have hlogp : Real.log (k : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hk_posR hpR
    have hloglogp : (0 : ℝ) ≤ Real.log (Real.log (p : ℝ)) := Real.log_nonneg (by linarith)
    unfold rawWeight
    have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le hk_posR hpR
    have hlogp_pos : (0 : ℝ) ≤ Real.log (p : ℝ) := by linarith
    positivity
  have hblock_bound : ∀ j ∈ Finset.Icc Jlo Jhi,
      ∑ p ∈ S.filter (fun p => 2 ^ j ≤ p ∧ p < 2 ^ (j + 1)), rawWeight p ≤
        4 * C_blk * (singularFactor n1 * singularFactor n2 * singularFactor d) *
          Real.log (Real.log (k : ℝ)) * (1 / ((j : ℝ) ^ 2)) := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hjlo, hjhi⟩
    have hj96 : 96 ≤ j := le_trans hJlo96 hjlo
    set Bj := S.filter (fun p => 2 ^ j ≤ p ∧ p < 2 ^ (j + 1))
    have hcard := dyadic_block_card_bound hk hn1 hn2 hne hjlo hjhi
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hYpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    calc
      ∑ p ∈ Bj, rawWeight p
        ≤ ∑ _p ∈ Bj, 4 * (j : ℝ) * Real.log (Real.log (k : ℝ)) / ((2 ^ j : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rcases Finset.mem_filter.mp hp with ⟨hpS, hlo, hhi⟩
          exact dyadic_block_rawWeight_le hk hj96 hpS hlo hhi
      _ = (Bj.card : ℝ) * (4 * (j : ℝ) * Real.log (Real.log (k : ℝ)) / ((2 ^ j : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_blk * (singularFactor n1 * singularFactor n2 * singularFactor d) *
            (((2 ^ j : ℕ) : ℝ) / ((j : ℝ) ^ 3))) *
            (4 * (j : ℝ) * Real.log (Real.log (k : ℝ)) / ((2 ^ j : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 * C_blk * (singularFactor n1 * singularFactor n2 * singularFactor d) *
            Real.log (Real.log (k : ℝ)) * (1 / ((j : ℝ) ^ 2)) := by
          field_simp [hjpos.ne', hYpos.ne']
  have hJlo_lower : Real.log (k : ℝ) / 2 ≤ (Jlo : ℝ) - 1 := by
    have hklt : (k : ℝ) < (2 : ℝ) ^ (Jlo + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
    have hlog := Real.log_le_log hk_posR hklt.le
    rw [Real.log_pow] at hlog
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hJlo96R : (96 : ℝ) ≤ (Jlo : ℝ) := by exact_mod_cast hJlo96
    push_cast at hlog
    nlinarith
  have hinv_sum :
      ∑ j ∈ Finset.Icc Jlo Jhi, (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 2 / Real.log (k : ℝ) := by
    calc
      ∑ j ∈ Finset.Icc Jlo Jhi, (1 : ℝ) / ((j : ℝ) ^ 2)
        ≤ 1 / ((Jlo : ℝ) - 1) := inv_sq_sum_le Jlo Jhi (by omega)
      _ ≤ 1 / (Real.log (k : ℝ) / 2) :=
          one_div_le_one_div_of_le (by positivity) hJlo_lower
      _ = 2 / Real.log (k : ℝ) := by field_simp
  calc
    ∑ p ∈ S, rawWeight p
      ≤ ∑ p ∈ (Finset.Icc Jlo Jhi).biUnion
          (fun j => S.filter (fun p => 2 ^ j ≤ p ∧ p < 2 ^ (j + 1))), rawWeight p :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun p hp _ => by
          rcases Finset.mem_biUnion.mp hp with ⟨_, _, hpS⟩
          exact hraw_nonneg p (Finset.mem_filter.mp hpS).1
    _ = ∑ j ∈ Finset.Icc Jlo Jhi,
          ∑ p ∈ S.filter (fun p => 2 ^ j ≤ p ∧ p < 2 ^ (j + 1)), rawWeight p :=
        Finset.sum_biUnion hpair
    _ ≤ ∑ j ∈ Finset.Icc Jlo Jhi,
          4 * C_blk * (singularFactor n1 * singularFactor n2 * singularFactor d) *
            Real.log (Real.log (k : ℝ)) * (1 / ((j : ℝ) ^ 2)) :=
        Finset.sum_le_sum hblock_bound
    _ = 4 * C_blk * (singularFactor n1 * singularFactor n2 * singularFactor d) *
          Real.log (Real.log (k : ℝ)) *
          ∑ j ∈ Finset.Icc Jlo Jhi, (1 : ℝ) / ((j : ℝ) ^ 2) := by
        rw [← Finset.mul_sum]
    _ ≤ 4 * C_blk * (singularFactor n1 * singularFactor n2 * singularFactor d) *
          Real.log (Real.log (k : ℝ)) * (2 / Real.log (k : ℝ)) := by
        refine mul_le_mul_of_nonneg_left hinv_sum ?_
        have := singularFactor_pos n1
        have := singularFactor_pos n2
        have := singularFactor_pos d
        positivity
    _ = (8 * C_blk) * (singularFactor n1 * singularFactor n2 * singularFactor d) *
          (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) := by ring


end Part2
end Part2Sec

section Part3Sec
namespace Part3
open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal Sym2

/-! ### Section 1: Elementary Real, Exponential, and Holder Inequalities -/

private lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (Nat.factorial n : ℝ) ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (n + 1)
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  have hterm : x ^ n / (Nat.factorial n : ℝ) ≤
      ∑ i ∈ Finset.range (n + 1), x ^ i / (Nat.factorial i : ℝ) :=
    Finset.single_le_sum (f := fun i => x ^ i / (Nat.factorial i : ℝ)) (fun i _ => by positivity) hmem
  exact le_trans hterm hsum

private lemma mul_mul_le_cube_avg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z ≤ (x ^ 3 + y ^ 3 + z ^ 3) / 3 := by
  have h : 0 ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by positivity
  linarith

private lemma singularFactor_nonneg (d : ℕ) : 0 ≤ singularFactor d := by
  unfold singularFactor
  refine Finset.prod_nonneg ?_
  intro p hp
  have hp2 : 2 < p := (Finset.mem_filter.mp hp).2
  have hp2r : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  exact div_nonneg (by linarith) (by linarith)

private lemma rawWeight_le_six_div_log {p : ℕ} (hp : 3 ≤ p) :
    rawWeight p ≤ 6 / Real.log (p : ℝ) := by
  unfold rawWeight
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hlog3 : (1 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hu : 1 < Real.log (p : ℝ) := lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) hp3)
  have hupos : 0 < Real.log (p : ℝ) := by linarith
  have hlogu : Real.log (Real.log (p : ℝ)) ≤ Real.log (p : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hupos
    linarith
  have hfac : Real.log (p : ℝ) ^ 3 / 6 ≤ (p : ℝ) := by
    have h1 := pow_div_factorial_le_exp hupos.le 3
    rw [Real.exp_log (by linarith)] at h1
    simpa [Nat.factorial] using h1
  have hnum : Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ≤ Real.log (p : ℝ) ^ 2 := by
    nlinarith
  rw [div_le_div_iff₀ (by linarith) hupos]
  nlinarith

private lemma rawWeight_nonneg {p : ℕ} (hp : 3 ≤ p) : 0 ≤ rawWeight p := by
  unfold rawWeight
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hlog3 : (1 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hu : 1 < Real.log (p : ℝ) := lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) hp3)
  have hlogu : 0 ≤ Real.log (Real.log (p : ℝ)) := Real.log_nonneg hu.le
  exact div_nonneg (mul_nonneg (by linarith) hlogu) (by linarith)

private lemma bernoulli_factor_le_pow_mul_exp {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) (c : ℕ) :
    1 - w + w * Real.exp (-(c : ℝ)) ≤
      (1 - (1 - Real.exp (-1)) * w) ^ c * Real.exp (2 * w * ((c : ℝ) * ((c : ℝ) - 1))) := by
  match c with
  | 0 =>
    simp
  | 1 =>
    simp
    ring_nf
    exact le_rfl
  | c + 2 =>
    have hq1 : 1 - Real.exp (-1) ≤ 1 := by
      have := Real.exp_pos (-1 : ℝ)
      linarith
    have hbase_ge : 1 - w ≤ 1 - (1 - Real.exp (-1)) * w := by nlinarith
    have hexp2w : Real.exp (-(2 * w)) ≤ 1 - w := by
      have h1 : 1 + 2 * w ≤ Real.exp (2 * w) := by
        linarith [Real.add_one_le_exp (2 * w)]
      have h2 : 1 ≤ (1 + 2 * w) * (1 - w) := by nlinarith
      have h3 : 1 ≤ Real.exp (2 * w) * (1 - w) :=
        le_trans h2 (mul_le_mul_of_nonneg_right h1 (by linarith))
      rw [Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀' (Real.exp_pos (2 * w))).mpr h3
    have hpow : Real.exp (-(2 * w) * ((c + 2 : ℕ) : ℝ)) ≤
        (1 - (1 - Real.exp (-1)) * w) ^ (c + 2) := by
      have hmul : Real.exp (-(2 * w) * ((c + 2 : ℕ) : ℝ)) = Real.exp (-(2 * w)) ^ (c + 2) := by
        rw [mul_comm, Real.exp_nat_mul]
      rw [hmul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (le_trans hexp2w hbase_ge) (c + 2)
    have hcc : ((c + 2 : ℕ) : ℝ) ≤ ((c + 2 : ℕ) : ℝ) * (((c + 2 : ℕ) : ℝ) - 1) := by
      have hc2 : (2 : ℝ) ≤ ((c + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ c + 2)
      nlinarith
    have hexp_le : Real.exp (2 * w * ((c + 2 : ℕ) : ℝ)) ≤
        Real.exp (2 * w * (((c + 2 : ℕ) : ℝ) * (((c + 2 : ℕ) : ℝ) - 1))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcc (by linarith))
    have hlhs : 1 - w + w * Real.exp (-((c + 2 : ℕ) : ℝ)) ≤ 1 := by
      have hexp1 : Real.exp (-((c + 2 : ℕ) : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
      nlinarith
    have hprod : 1 ≤ (1 - (1 - Real.exp (-1)) * w) ^ (c + 2) *
        Real.exp (2 * w * (((c + 2 : ℕ) : ℝ) * (((c + 2 : ℕ) : ℝ) - 1))) := by
      calc (1 : ℝ)
          = Real.exp (-(2 * w) * ((c + 2 : ℕ) : ℝ)) * Real.exp (2 * w * ((c + 2 : ℕ) : ℝ)) := by
            rw [← Real.exp_add]
            ring_nf
            simp
        _ ≤ (1 - (1 - Real.exp (-1)) * w) ^ (c + 2) *
            Real.exp (2 * w * (((c + 2 : ℕ) : ℝ) * (((c + 2 : ℕ) : ℝ) - 1))) :=
            mul_le_mul hpow hexp_le (Real.exp_pos _).le
              (pow_nonneg (le_trans (Real.exp_pos _).le (le_trans hexp2w hbase_ge)) _)
    exact le_trans hlhs hprod

private lemma generalized_holder_pow {ι Ω : Type*} [DecidableEq ι]
    (L : Finset ι) (S : Finset Ω) (hL : L.Nonempty)
    (μ : Ω → ℝ) (g : ι → Ω → ℝ)
    (hμ : ∀ ω ∈ S, 0 ≤ μ ω) (hg : ∀ ℓ ∈ L, ∀ ω ∈ S, 0 ≤ g ℓ ω) :
    (∑ ω ∈ S, μ ω * ∏ ℓ ∈ L, g ℓ ω) ^ L.card ≤
      ∏ ℓ ∈ L, ∑ ω ∈ S, μ ω * (g ℓ ω) ^ L.card := by
  set m : ℕ := L.card
  have hm_pos : 0 < m := hL.card_pos
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  let T : ι → ℝ := fun ℓ => ∑ ω ∈ S, μ ω * (g ℓ ω) ^ m
  have hT_nonneg : ∀ ℓ ∈ L, 0 ≤ T ℓ := fun ℓ hℓ =>
    Finset.sum_nonneg (fun ω hω => mul_nonneg (hμ ω hω) (pow_nonneg (hg ℓ hℓ ω hω) m))
  by_cases hzero : ∃ ℓ ∈ L, T ℓ = 0
  · obtain ⟨ℓ0, hℓ0, hT0⟩ := hzero
    have hsum0 : ∑ ω ∈ S, μ ω * ∏ ℓ ∈ L, g ℓ ω = 0 := by
      refine Finset.sum_eq_zero (fun ω hω => ?_)
      have hterm0 : μ ω * (g ℓ0 ω) ^ m = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun ω' hω' => mul_nonneg (hμ ω' hω') (pow_nonneg (hg ℓ0 hℓ0 ω' hω') m))).mp hT0 ω hω
      rcases mul_eq_zero.mp hterm0 with hμ0 | hg0
      · simp [hμ0]
      · have hg0' : g ℓ0 ω = 0 := eq_zero_of_pow_eq_zero hg0
        have hprod0 : ∏ ℓ ∈ L, g ℓ ω = 0 := Finset.prod_eq_zero hℓ0 hg0'
        simp [hprod0]
    rw [hsum0, zero_pow (Nat.pos_iff_ne_zero.mp hm_pos)]
    exact Finset.prod_nonneg hT_nonneg
  · push Not at hzero
    have hT_pos : ∀ ℓ ∈ L, 0 < T ℓ := fun ℓ hℓ =>
      lt_of_le_of_ne (hT_nonneg ℓ hℓ) (Ne.symm (hzero ℓ hℓ))
    let p : ℝ := (1 : ℝ) / (m : ℝ)
    have hp_nonneg : 0 ≤ p := by positivity
    have hw_sum : ∑ _ℓ ∈ L, p = 1 := by
      simp only [Finset.sum_const, nsmul_eq_mul, p, m]
      field_simp
    have hpt : ∀ ω ∈ S,
        (∏ ℓ ∈ L, g ℓ ω) / (∏ ℓ ∈ L, (T ℓ) ^ p) ≤
          ∑ ℓ ∈ L, p * ((g ℓ ω) ^ m / T ℓ) := by
      intro ω hω
      have hgm := Real.geom_mean_le_arith_mean_weighted L (fun _ => p)
        (fun ℓ => (g ℓ ω) ^ m / T ℓ)
        (fun _ _ => hp_nonneg) hw_sum
        (fun ℓ hℓ => div_nonneg (pow_nonneg (hg ℓ hℓ ω hω) m) (hT_nonneg ℓ hℓ))
      have hprod_eq : ∏ ℓ ∈ L, ((g ℓ ω) ^ m / T ℓ) ^ p =
          (∏ ℓ ∈ L, g ℓ ω) / (∏ ℓ ∈ L, (T ℓ) ^ p) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl (fun ℓ hℓ => ?_)
        rw [Real.div_rpow (pow_nonneg (hg ℓ hℓ ω hω) m) (hT_nonneg ℓ hℓ)]
        congr 1
        rw [← Real.rpow_natCast (g ℓ ω) m, ← Real.rpow_mul (hg ℓ hℓ ω hω)]
        have hmp : (m : ℝ) * p = 1 := by
          simp only [p]
          field_simp
        rw [hmp, Real.rpow_one]
      rw [← hprod_eq]
      exact hgm
    have hdenom_pos : 0 < ∏ ℓ ∈ L, (T ℓ) ^ p :=
      Finset.prod_pos (fun ℓ hℓ => Real.rpow_pos_of_pos (hT_pos ℓ hℓ) p)
    have hsum_le : (∑ ω ∈ S, μ ω * ∏ ℓ ∈ L, g ℓ ω) / (∏ ℓ ∈ L, (T ℓ) ^ p) ≤ 1 := by
      calc (∑ ω ∈ S, μ ω * ∏ ℓ ∈ L, g ℓ ω) / (∏ ℓ ∈ L, (T ℓ) ^ p)
          = ∑ ω ∈ S, μ ω * ((∏ ℓ ∈ L, g ℓ ω) / (∏ ℓ ∈ L, (T ℓ) ^ p)) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl (fun ω _ => ?_)
            ring
        _ ≤ ∑ ω ∈ S, μ ω * ∑ ℓ ∈ L, p * ((g ℓ ω) ^ m / T ℓ) :=
            Finset.sum_le_sum (fun ω hω => mul_le_mul_of_nonneg_left (hpt ω hω) (hμ ω hω))
        _ = ∑ ω ∈ S, ∑ ℓ ∈ L, (p / T ℓ) * (μ ω * (g ℓ ω) ^ m) := by
            refine Finset.sum_congr rfl (fun ω _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun ℓ _ => ?_)
            ring
        _ = ∑ ℓ ∈ L, ∑ ω ∈ S, (p / T ℓ) * (μ ω * (g ℓ ω) ^ m) := Finset.sum_comm
        _ = ∑ ℓ ∈ L, (p / T ℓ) * T ℓ := by
            refine Finset.sum_congr rfl (fun ℓ _ => ?_)
            rw [← Finset.mul_sum]
        _ = ∑ ℓ ∈ L, p := by
            refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
            have hne : T ℓ ≠ 0 := (hT_pos ℓ hℓ).ne'
            field_simp
        _ = 1 := hw_sum
    have hmain : ∑ ω ∈ S, μ ω * ∏ ℓ ∈ L, g ℓ ω ≤ ∏ ℓ ∈ L, (T ℓ) ^ p :=
      (div_le_one hdenom_pos).mp hsum_le
    have hlhs_nonneg : 0 ≤ ∑ ω ∈ S, μ ω * ∏ ℓ ∈ L, g ℓ ω :=
      Finset.sum_nonneg (fun ω hω => mul_nonneg (hμ ω hω) (Finset.prod_nonneg (fun ℓ hℓ => hg ℓ hℓ ω hω)))
    calc (∑ ω ∈ S, μ ω * ∏ ℓ ∈ L, g ℓ ω) ^ m
        ≤ (∏ ℓ ∈ L, (T ℓ) ^ p) ^ m := pow_le_pow_left₀ hlhs_nonneg hmain m
      _ = ∏ ℓ ∈ L, ((T ℓ) ^ p) ^ m := (Finset.prod_pow _ _ _).symm
      _ = ∏ ℓ ∈ L, T ℓ := by
          refine Finset.prod_congr rfl (fun ℓ hℓ => ?_)
          rw [← Real.rpow_natCast ((T ℓ) ^ p) m, ← Real.rpow_mul (hT_nonneg ℓ hℓ)]
          have hpm : p * (m : ℝ) = 1 := by
            simp only [p]
            field_simp
          rw [hpm, Real.rpow_one]

private lemma holder_three {Ω : Type*} (S : Finset Ω) (f1 f2 f3 : Ω → ℝ)
    (hf1 : ∀ ω ∈ S, 0 ≤ f1 ω) (hf2 : ∀ ω ∈ S, 0 ≤ f2 ω) (hf3 : ∀ ω ∈ S, 0 ≤ f3 ω) :
    (∑ ω ∈ S, f1 ω * f2 ω * f3 ω) ^ 3 ≤
      (∑ ω ∈ S, f1 ω ^ 3) * (∑ ω ∈ S, f2 ω ^ 3) * (∑ ω ∈ S, f3 ω ^ 3) := by
  let g : Fin 3 → Ω → ℝ := ![f1, f2, f3]
  have hg : ∀ ℓ ∈ (Finset.univ : Finset (Fin 3)), ∀ ω ∈ S, 0 ≤ g ℓ ω := by
    intro ℓ _ ω hω
    fin_cases ℓ
    · exact hf1 ω hω
    · exact hf2 ω hω
    · exact hf3 ω hω
  have h := generalized_holder_pow (Finset.univ : Finset (Fin 3)) S Finset.univ_nonempty
    (fun _ => (1 : ℝ)) g (fun _ _ => zero_le_one) hg
  simpa [g, Fin.prod_univ_three, mul_assoc] using h

/-! ### Section 2: Tuple Deduplication and Injective Tuples -/

private def injTuples (W : Finset ℕ) (t : ℕ) : Finset (Fin t → ↥W) :=
  Finset.univ.filter Function.Injective

private lemma card_inj_fiber_eq_factorial (W : Finset ℕ) (t : ℕ)
    (U : Finset ℕ) (hUW : U ⊆ W) (hUcard : U.card = t) :
    ((injTuples W t).filter (fun x => Finset.image (fun a => (x a : ℕ)) Finset.univ = U)).card =
      Nat.factorial t := by
  classical
  have hcard_eq : Fintype.card (Fin t ≃ ↥U) = Nat.factorial t := by
    have eU : ↥U ≃ Fin t := Fintype.equivFinOfCardEq (by simp [hUcard])
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin t)) eU)]
    simp [Fintype.card_perm]
  rw [← hcard_eq, ← Fintype.card_coe]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun x =>
        let f : Fin t → ↥U := fun a =>
          ⟨(x.1 a : ℕ),
            Eq.mp (congrArg (fun S : Finset ℕ => (x.1 a : ℕ) ∈ S) (Finset.mem_filter.mp x.2).2)
              (Finset.mem_image_of_mem (fun b => (x.1 b : ℕ)) (Finset.mem_univ a))⟩
        have hf_inj : Function.Injective f := by
          intro a b hab
          have hval : (x.1 a : ℕ) = (x.1 b : ℕ) := congrArg (fun z : ↥U => (z : ℕ)) hab
          have hx_inj : Function.Injective x.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2
          exact hx_inj (Subtype.ext hval)
        have hf_bij : Function.Bijective f := by
          refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, ?_⟩
          simp [hUcard]
        Equiv.ofBijective f hf_bij
      invFun := fun e =>
        ⟨fun a => ⟨(e a : ℕ), hUW (e a).2⟩, by
          simp only [injTuples, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · intro a b hab
            have hval : (e a : ℕ) = (e b : ℕ) := congrArg (fun z : ↥W => (z : ℕ)) hab
            exact e.injective (Subtype.ext hval)
          · ext n
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨a, rfl⟩
              exact (e a).2
            · intro hn
              refine ⟨e.symm ⟨n, hn⟩, ?_⟩
              simp⟩
      left_inv := fun x => by
        ext a
        rfl
      right_inv := fun e => by
        ext a
        rfl }

private lemma tuple_moment_dedup
    (w : ℕ → Set.Icc (0 : ℝ) 1) (S W : Finset ℕ) (D : ℕ → Finset ℕ)
    (r : ℕ) (hr : 1 ≤ r) :
    (∑ v : Fin r → ↥W, ∏ p ∈ S,
      (1 - (w p : ℝ) + (w p : ℝ) * Real.exp
        (-(∑ j : Fin r, if p ∈ D (v j) then (1 : ℝ) else 0)))) ≤
      ∑ t ∈ Finset.Icc 1 r,
        ((r : ℝ) ^ (r - t) * Real.exp (t : ℝ)) *
          ∑ x ∈ injTuples W t, ∏ p ∈ S,
            (1 - (w p : ℝ) + (w p : ℝ) * Real.exp
              (-(((Finset.univ : Finset (Fin t)).filter (fun a => p ∈ D (x a))).card : ℝ))) := by
  classical
  let F : Finset ℕ → ℝ := fun U =>
    ∏ p ∈ S, (1 - (w p : ℝ) + (w p : ℝ) * Real.exp (-((U.filter (fun n => p ∈ D n)).card : ℝ)))
  have hF_nonneg : ∀ U : Finset ℕ, 0 ≤ F U := fun U =>
    Finset.prod_nonneg (fun p _ => by
      have hw0 : 0 ≤ (w p : ℝ) := (w p).2.1
      have hw1 : (w p : ℝ) ≤ 1 := (w p).2.2
      have he : 0 ≤ Real.exp (-((U.filter (fun n => p ∈ D n)).card : ℝ)) := (Real.exp_pos _).le
      nlinarith)
  let img : (Fin r → ↥W) → Finset ℕ := fun v => Finset.image (fun j => (v j : ℕ)) Finset.univ
  have hv_le : ∀ v : Fin r → ↥W,
      (∏ p ∈ S, (1 - (w p : ℝ) + (w p : ℝ) * Real.exp
        (-(∑ j : Fin r, if p ∈ D (v j) then (1 : ℝ) else 0)))) ≤ F (img v) := by
    intro v
    refine Finset.prod_le_prod₀ (fun p _ => ?_) (fun p _ => ?_)
    · have hw0 : 0 ≤ (w p : ℝ) := (w p).2.1
      have hw1 : (w p : ℝ) ≤ 1 := (w p).2.2
      have he : 0 ≤ Real.exp (-(∑ j : Fin r, if p ∈ D (v j) then (1 : ℝ) else 0)) :=
        (Real.exp_pos _).le
      nlinarith
    · have hsub : (img v).filter (fun n => p ∈ D n) ⊆
          ((Finset.univ : Finset (Fin r)).filter (fun j => p ∈ D (v j))).image (fun j => (v j : ℕ)) := by
        intro n hn
        obtain ⟨hn_img, hpn⟩ := Finset.mem_filter.mp hn
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hn_img
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpn⟩, rfl⟩
      have hcard : ((img v).filter (fun n => p ∈ D n)).card ≤
          ((Finset.univ : Finset (Fin r)).filter (fun j => p ∈ D (v j))).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_image_le
      have hcard_r : (((img v).filter (fun n => p ∈ D n)).card : ℝ) ≤
          ∑ j : Fin r, if p ∈ D (v j) then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]
        exact_mod_cast hcard
      have hexp : Real.exp (-(∑ j : Fin r, if p ∈ D (v j) then (1 : ℝ) else 0)) ≤
          Real.exp (-(((img v).filter (fun n => p ∈ D n)).card : ℝ)) :=
        Real.exp_le_exp.mpr (neg_le_neg hcard_r)
      have hw0 : 0 ≤ (w p : ℝ) := (w p).2.1
      nlinarith
  have hmaps : ∀ v ∈ (Finset.univ : Finset (Fin r → ↥W)),
      img v ∈ W.powerset.filter (fun U => 1 ≤ U.card ∧ U.card ≤ r) := by
    intro v _
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
    · intro n hn
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hn
      exact (v j).2
    · have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
        ⟨⟨0, hr⟩, Finset.mem_univ _⟩
      exact (hne.image _).card_pos
    · exact le_trans Finset.card_image_le (by simp)
  have hstep1 : (∑ v : Fin r → ↥W, F (img v)) ≤
      ∑ U ∈ W.powerset.filter (fun U => 1 ≤ U.card ∧ U.card ≤ r), ((U.card : ℝ) ^ r) * F U := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun v => F (img v))]
    refine Finset.sum_le_sum (fun U hU => ?_)
    have hconst : ∑ v ∈ Finset.univ.filter (fun v : Fin r → ↥W => img v = U), F (img v) =
        (((Finset.univ : Finset (Fin r → ↥W)).filter (fun v => img v = U)).card : ℝ) * F U := by
      have h1 : ∑ v ∈ Finset.univ.filter (fun v : Fin r → ↥W => img v = U), F (img v) =
          ∑ _v ∈ Finset.univ.filter (fun v : Fin r → ↥W => img v = U), F U :=
        Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2])
      rw [h1, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    refine mul_le_mul_of_nonneg_right ?_ (hF_nonneg U)
    have hcard_le : ((Finset.univ : Finset (Fin r → ↥W)).filter (fun v => img v = U)).card ≤ U.card ^ r := by
      let g : {v : Fin r → ↥W // img v = U} → (Fin r → ↥U) := fun v j =>
        ⟨(v.1 j : ℕ),
          Eq.mp (congrArg (fun S : Finset ℕ => (v.1 j : ℕ) ∈ S) v.2)
            (Finset.mem_image_of_mem (fun b => (v.1 b : ℕ)) (Finset.mem_univ j))⟩
      have hg_inj : Function.Injective g := by
        intro v1 v2 h12
        apply Subtype.ext
        funext j
        apply Subtype.ext
        exact congrArg (fun z : ↥U => (z : ℕ)) (congrFun h12 j)
      have hcard1 : ((Finset.univ : Finset (Fin r → ↥W)).filter (fun v => img v = U)).card =
          Fintype.card {v : Fin r → ↥W // img v = U} := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr ?_
        exact
          { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
            invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hcard1]
      calc Fintype.card {v : Fin r → ↥W // img v = U}
          ≤ Fintype.card (Fin r → ↥U) := Fintype.card_le_of_injective g hg_inj
        _ = U.card ^ r := by simp
    exact_mod_cast hcard_le
  have hstep2 : (∑ U ∈ W.powerset.filter (fun U => 1 ≤ U.card ∧ U.card ≤ r), ((U.card : ℝ) ^ r) * F U) =
      ∑ t ∈ Finset.Icc 1 r, ((t : ℝ) ^ r) * ∑ U ∈ W.powersetCard t, F U := by
    have hmaps_card : ∀ U ∈ W.powerset.filter (fun U => 1 ≤ U.card ∧ U.card ≤ r),
        U.card ∈ Finset.Icc 1 r := by
      intro U hU
      exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hU).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_card (fun U => ((U.card : ℝ) ^ r) * F U)]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have hset : (W.powerset.filter (fun U => 1 ≤ U.card ∧ U.card ≤ r)).filter (fun U => U.card = t) =
        W.powersetCard t := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hUW, _⟩, hcard⟩
        exact ⟨hUW, hcard⟩
      · rintro ⟨hUW, hcard⟩
        refine ⟨⟨hUW, ?_⟩, hcard⟩
        rw [hcard]
        exact Finset.mem_Icc.mp ht
    rw [hset, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun U hU => ?_)
    rw [(Finset.mem_powersetCard.mp hU).2]
  have hstep3 : ∀ t ∈ Finset.Icc 1 r,
      ((t : ℝ) ^ r) * (∑ U ∈ W.powersetCard t, F U) ≤
        ((r : ℝ) ^ (r - t) * Real.exp (t : ℝ)) *
          ∑ x ∈ injTuples W t, ∏ p ∈ S,
            (1 - (w p : ℝ) + (w p : ℝ) * Real.exp
              (-(((Finset.univ : Finset (Fin t)).filter (fun a => p ∈ D (x a))).card : ℝ))) := by
    intro t ht
    have htr : t ≤ r := (Finset.mem_Icc.mp ht).2
    have hfact_pos : (0 : ℝ) < (Nat.factorial t : ℝ) := by exact_mod_cast Nat.factorial_pos t
    have hmaps_inj : ∀ x ∈ injTuples W t,
        Finset.image (fun a => (x a : ℕ)) Finset.univ ∈ W.powersetCard t := by
      intro x hx
      have hx_inj : Function.Injective x := (Finset.mem_filter.mp hx).2
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro n hn
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hn
        exact (x a).2
      · have hval_inj : Function.Injective (fun a : Fin t => (x a : ℕ)) :=
          fun a b hab => hx_inj (Subtype.ext hab)
        rw [Finset.card_image_of_injective _ hval_inj]
        simp
    have hinj_eq : ∑ x ∈ injTuples W t,
          ∏ p ∈ S, (1 - (w p : ℝ) + (w p : ℝ) * Real.exp
            (-(((Finset.univ : Finset (Fin t)).filter (fun a => p ∈ D (x a))).card : ℝ))) =
        (Nat.factorial t : ℝ) * ∑ U ∈ W.powersetCard t, F U := by
      have hterm_eq : ∀ x ∈ injTuples W t,
          ∏ p ∈ S, (1 - (w p : ℝ) + (w p : ℝ) * Real.exp
            (-(((Finset.univ : Finset (Fin t)).filter (fun a => p ∈ D (x a))).card : ℝ))) =
          F (Finset.image (fun a => (x a : ℕ)) Finset.univ) := by
        intro x hx
        have hx_inj : Function.Injective x := (Finset.mem_filter.mp hx).2
        have hval_inj : Function.Injective (fun a : Fin t => (x a : ℕ)) :=
          fun a b hab => hx_inj (Subtype.ext hab)
        refine Finset.prod_congr rfl (fun p _ => ?_)
        congr 3
        have hfilt : (Finset.image (fun a => (x a : ℕ)) Finset.univ).filter (fun n => p ∈ D n) =
            Finset.image (fun a => (x a : ℕ)) ((Finset.univ : Finset (Fin t)).filter (fun a => p ∈ D (x a))) := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨a, rfl⟩, hpa⟩
            exact ⟨a, hpa, rfl⟩
          · rintro ⟨a, hpa, rfl⟩
            exact ⟨⟨a, rfl⟩, hpa⟩
        rw [hfilt, Finset.card_image_of_injective _ hval_inj]
      rw [Finset.sum_congr rfl hterm_eq]
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_inj (fun x => F (Finset.image (fun a => (x a : ℕ)) Finset.univ))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun U hU => ?_)
      have hconst : ∑ x ∈ (injTuples W t).filter (fun x => Finset.image (fun a => (x a : ℕ)) Finset.univ = U),
            F (Finset.image (fun a => (x a : ℕ)) Finset.univ) =
          (((injTuples W t).filter (fun x => Finset.image (fun a => (x a : ℕ)) Finset.univ = U)).card : ℝ) * F U := by
        have h1 : ∑ x ∈ (injTuples W t).filter (fun x => Finset.image (fun a => (x a : ℕ)) Finset.univ = U),
              F (Finset.image (fun a => (x a : ℕ)) Finset.univ) =
            ∑ _x ∈ (injTuples W t).filter (fun x => Finset.image (fun a => (x a : ℕ)) Finset.univ = U), F U :=
          Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
        rw [h1, Finset.sum_const, nsmul_eq_mul]
      rw [hconst, card_inj_fiber_eq_factorial W t U (Finset.mem_powersetCard.mp hU).1 (Finset.mem_powersetCard.mp hU).2]
    rw [hinj_eq, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg (fun U _ => hF_nonneg U))
    have hpow_split : (t : ℝ) ^ r = (t : ℝ) ^ (r - t) * (t : ℝ) ^ t := by
      rw [← pow_add, Nat.sub_add_cancel htr]
    have htr_r : (t : ℝ) ^ (r - t) ≤ (r : ℝ) ^ (r - t) :=
      pow_le_pow_left₀ (Nat.cast_nonneg t) (by exact_mod_cast htr) (r - t)
    have hfact_le : (t : ℝ) ^ t ≤ Real.exp (t : ℝ) * (Nat.factorial t : ℝ) := by
      have h1 := pow_div_factorial_le_exp (Nat.cast_nonneg t) t
      exact (div_le_iff₀ hfact_pos).mp h1
    calc (t : ℝ) ^ r
        = (t : ℝ) ^ (r - t) * (t : ℝ) ^ t := hpow_split
      _ ≤ (r : ℝ) ^ (r - t) * (Real.exp (t : ℝ) * (Nat.factorial t : ℝ)) :=
          mul_le_mul htr_r hfact_le (by positivity) (by positivity)
      _ = (r : ℝ) ^ (r - t) * Real.exp (t : ℝ) * (Nat.factorial t : ℝ) := by ring
  calc (∑ v : Fin r → ↥W, ∏ p ∈ S,
          (1 - (w p : ℝ) + (w p : ℝ) * Real.exp
            (-(∑ j : Fin r, if p ∈ D (v j) then (1 : ℝ) else 0))))
      ≤ ∑ v : Fin r → ↥W, F (img v) := Finset.sum_le_sum (fun v _ => hv_le v)
    _ ≤ ∑ U ∈ W.powerset.filter (fun U => 1 ≤ U.card ∧ U.card ≤ r), ((U.card : ℝ) ^ r) * F U := hstep1
    _ = ∑ t ∈ Finset.Icc 1 r, ((t : ℝ) ^ r) * ∑ U ∈ W.powersetCard t, F U := hstep2
    _ ≤ _ := Finset.sum_le_sum hstep3

/-! ### Section 3: Pairwise Decoupling and 1-Factorization on Complete Graphs -/

private def offDiagSym2 (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (Sym2 ι) :=
  Finset.univ.filter (fun e => ¬ e.IsDiag)

private lemma card_pairs_filter {t : ℕ} (P : Fin t → Prop) [DecidablePred P] :
    ((offDiagSym2 (Fin t)).filter (fun e =>
      Sym2.lift ⟨fun a b => decide (P a ∧ P b), fun _ _ => by simp [and_comm]⟩ e = true)).card * 2 =
      ((Finset.univ : Finset (Fin t)).filter P).card *
        (((Finset.univ : Finset (Fin t)).filter P).card - 1) := by
  classical
  let A : Finset (Fin t) := Finset.univ.filter P
  have h1 : ((offDiagSym2 (Fin t)).filter (fun e =>
      Sym2.lift ⟨fun a b => decide (P a ∧ P b), fun _ _ => by simp [and_comm]⟩ e = true)).card =
      (A.powersetCard 2).card := by
    refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
    · intro e he
      obtain ⟨he_off, he_P⟩ := Finset.mem_filter.mp he
      have hnd : ¬ e.IsDiag := (Finset.mem_filter.mp he_off).2
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
        have hPab : P a ∧ P b := by simpa [Sym2.lift_mk] using he_P
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro x hx
          have hmem : x = a ∨ x = b := by
            simpa [Sym2.mem_toFinset, Sym2.mem_iff] using hx
          rcases hmem with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPab.1⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPab.2⟩
        · rw [Sym2.toFinset_mk_eq]
          exact Finset.card_pair hab
    · intro e1 he1 e2 he2 hEq
      have hnd1 : ¬ e1.IsDiag := (Finset.mem_filter.mp (Finset.mem_filter.mp he1).1).2
      induction e1 using Sym2.ind with
      | _ a1 b1 =>
        induction e2 using Sym2.ind with
        | _ a2 b2 =>
          rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at hEq
          have ha1 : a1 ∈ ({a2, b2} : Finset (Fin t)) := by rw [← hEq]; simp
          have hb1 : b1 ∈ ({a2, b2} : Finset (Fin t)) := by rw [← hEq]; simp
          have hab1 : a1 ≠ b1 := by simpa [Sym2.mk_isDiag_iff] using hnd1
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 hb1
          rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
          · exact absurd rfl hab1
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hab1
    · intro s hs
      obtain ⟨hsA, hscard⟩ := Finset.mem_powersetCard.mp hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hscard
      refine ⟨s(a, b), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa [Sym2.mk_isDiag_iff] using hab
        · simp only [Sym2.lift_mk, decide_eq_true_eq]
          exact ⟨(Finset.mem_filter.mp (hsA (by simp))).2,
            (Finset.mem_filter.mp (hsA (by simp))).2⟩
      · exact Sym2.toFinset_mk_eq
  rw [h1, Finset.card_powersetCard, Nat.choose_two_right]
  exact Nat.div_mul_cancel (Nat.even_mul_pred_self A.card).two_dvd

private lemma inj_tuple_prod_le
    (S W : Finset ℕ) (w : ℕ → ℝ) (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∀ p ∈ S, w p ≤ 1 / 2)
    (D : ℕ → Finset ℕ) (hS : ∀ n ∈ W, D n ⊆ S)
    (t : ℕ) (x : Fin t → ↥W) (hx : Function.Injective x) :
    (∏ p ∈ S, (1 - w p + w p * Real.exp
        (-(((Finset.univ : Finset (Fin t)).filter (fun a => p ∈ D (x a))).card : ℝ)))) ≤
      (∏ a : Fin t, ∏ p ∈ D (x a), (1 - (1 - Real.exp (-1)) * w p)) *
      (∏ e ∈ offDiagSym2 (Fin t),
        Sym2.lift ⟨fun u v => if u = v then 0 else Real.exp (4 * ∑ p ∈ D u ∩ D v, w p),
          fun u v => by
            by_cases huv : u = v
            · subst huv; simp
            · have hvu : v ≠ u := Ne.symm huv
              simp [huv, hvu, Finset.inter_comm]⟩ (Sym2.map (fun a => (x a : ℕ)) e)) := by
  classical
  let q : ℝ := 1 - Real.exp (-1)
  let c : ℕ → ℕ := fun p => ((Finset.univ : Finset (Fin t)).filter (fun a => p ∈ D (x a))).card
  have hstep1 :
      (∏ p ∈ S, (1 - w p + w p * Real.exp (-(c p : ℝ)))) ≤
      (∏ p ∈ S, (1 - q * w p) ^ (c p)) *
      (∏ p ∈ S, Real.exp (2 * w p * ((c p : ℝ) * ((c p : ℝ) - 1)))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · have hwp0 := hw0 p
      have hwp1 := hw1 p hp
      have he : 0 ≤ Real.exp (-(c p : ℝ)) := (Real.exp_pos _).le
      nlinarith
    · exact bernoulli_factor_le_pow_mul_exp (hw0 p) (hw1 p hp) (c p)
  have hpart1 :
      (∏ p ∈ S, (1 - q * w p) ^ (c p)) =
        ∏ a : Fin t, ∏ p ∈ D (x a), (1 - q * w p) := by
    have h1 : ∀ p ∈ S, (1 - q * w p) ^ (c p) =
        ∏ a : Fin t, if p ∈ D (x a) then (1 - q * w p) else 1 := by
      intro p _
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [Finset.prod_congr rfl h1, Finset.prod_comm]
    refine Finset.prod_congr rfl (fun a _ => ?_)
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨hS (x a) (x a).2 h, h⟩
  have hpart2 :
      (∏ p ∈ S, Real.exp (2 * w p * ((c p : ℝ) * ((c p : ℝ) - 1)))) =
        ∏ e ∈ offDiagSym2 (Fin t),
          Sym2.lift ⟨fun u v => if u = v then 0 else Real.exp (4 * ∑ p ∈ D u ∩ D v, w p),
            fun u v => by
              by_cases huv : u = v
              · subst huv; simp
              · have hvu : v ≠ u := Ne.symm huv
                simp [huv, hvu, Finset.inter_comm]⟩ (Sym2.map (fun a => (x a : ℕ)) e) := by
    have hrhs_eq :
        ∏ e ∈ offDiagSym2 (Fin t),
          Sym2.lift ⟨fun u v => if u = v then 0 else Real.exp (4 * ∑ p ∈ D u ∩ D v, w p),
            fun u v => by
              by_cases huv : u = v
              · subst huv; simp
              · have hvu : v ≠ u := Ne.symm huv
                simp [huv, hvu, Finset.inter_comm]⟩ (Sym2.map (fun a => (x a : ℕ)) e) =
        ∏ e ∈ offDiagSym2 (Fin t),
          Real.exp (4 * ∑ p ∈ S, if Sym2.lift ⟨fun a b => decide (p ∈ D (x a) ∧ p ∈ D (x b)),
              fun _ _ => by simp [and_comm]⟩ e = true then w p else 0) := by
      refine Finset.prod_congr rfl (fun e he => ?_)
      have hnd : ¬ e.IsDiag := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
        have hxab : (x a : ℕ) ≠ (x b : ℕ) := fun h => hab (hx (Subtype.ext h))
        simp only [Sym2.map_mk, Sym2.lift_mk, hxab, ↓reduceIte, decide_eq_true_eq]
        congr 2
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext p
        simp only [Finset.mem_filter, Finset.mem_inter]
        constructor
        · intro h
          exact ⟨hS (x a) (x a).2 h.1, h⟩
        · exact fun h => h.2
    rw [hrhs_eq, ← Real.exp_sum, ← Real.exp_sum]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hpair := card_pairs_filter (fun a : Fin t => p ∈ D (x a))
    have hpair' : ((offDiagSym2 (Fin t)).filter
        (fun e => Sym2.lift ⟨fun a b => decide (p ∈ D (x a) ∧ p ∈ D (x b)),
          fun _ _ => by simp [and_comm]⟩ e = true)).card * 2 = c p * (c p - 1) := hpair
    have hpair_r : (((offDiagSym2 (Fin t)).filter
        (fun e => Sym2.lift ⟨fun a b => decide (p ∈ D (x a) ∧ p ∈ D (x b)),
          fun _ _ => by simp [and_comm]⟩ e = true)).card : ℝ) * 2 =
        (c p : ℝ) * ((c p : ℝ) - 1) := by
      by_cases hc0 : c p = 0
      · have h0 : ((offDiagSym2 (Fin t)).filter
            (fun e => Sym2.lift ⟨fun a b => decide (p ∈ D (x a) ∧ p ∈ D (x b)),
              fun _ _ => by simp [and_comm]⟩ e = true)).card = 0 := by
          rw [hc0] at hpair'
          omega
        rw [h0, hc0]
        simp
      · have h1 : 1 ≤ c p := Nat.pos_of_ne_zero hc0
        have hcast : (((c p - 1 : ℕ) : ℝ)) = (c p : ℝ) - 1 := Nat.cast_sub h1
        rw [← hcast]
        exact_mod_cast hpair'
    rw [← hpair_r]
    ring
  rw [← hpart1, ← hpart2]
  exact hstep1

private lemma sym2_prod_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (f : Sym2 κ → ℝ) :
    ∏ p ∈ offDiagSym2 ι, f (Sym2.map e p) = ∏ q ∈ offDiagSym2 κ, f q := by
  refine Finset.prod_bij (fun p _ => Sym2.map e p) ?_ ?_ ?_ ?_
  · intro p hp
    have hnd : ¬ p.IsDiag := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    induction p using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
      simpa [Sym2.map_mk, Sym2.mk_isDiag_iff] using e.injective.ne hab
  · intro p1 _ p2 _ h
    exact Sym2.map.injective e.injective h
  · intro q hq
    have hnd : ¬ q.IsDiag := (Finset.mem_filter.mp hq).2
    refine ⟨Sym2.map e.symm q, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      induction q using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
        simpa [Sym2.map_mk, Sym2.mk_isDiag_iff] using e.symm.injective.ne hab
    · rw [Sym2.map_map]
      have hcomp : (e ∘ e.symm) = id := funext (fun x => e.apply_symm_apply x)
      rw [hcomp, Sym2.map_id]
      rfl
  · intro _ _
    rfl

private lemma zmod_odd_two_mul_inv (s : ℕ) :
    ((s + 1 : ℕ) : ZMod (2 * s + 1)) * (2 : ZMod (2 * s + 1)) = 1 := by
  have h : ((s + 1) * 2 : ℕ) = (2 * s + 1) + 1 := by omega
  have h1 : (((s + 1) * 2 : ℕ) : ZMod (2 * s + 1)) = 1 := by
    rw [h, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  simpa [Nat.cast_mul] using h1

private lemma zmod_odd_edge_bij (s : ℕ) :
    ∀ f : Sym2 (ZMod (2 * s + 1)) → ℝ,
      ∏ p ∈ offDiagSym2 (ZMod (2 * s + 1)), f p =
        ∏ ℓ : ZMod (2 * s + 1), ∏ j : Fin s,
          f s(ℓ + ((j.1 + 1 : ℕ) : ZMod (2 * s + 1)),
              ℓ - ((j.1 + 1 : ℕ) : ZMod (2 * s + 1))) := by
  intro f
  rw [← Fintype.prod_prod_type']
  symm
  let m := 2 * s + 1
  let d : Fin s → ZMod m := fun j => ((j.1 + 1 : ℕ) : ZMod m)
  refine Finset.prod_bij (fun (p : ZMod m × Fin s) _ => s(p.1 + d p.2, p.1 - d p.2)) ?_ ?_ ?_ ?_
  · intro ⟨ℓ, j⟩ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Sym2.mk_isDiag_iff]
    intro heq
    have h2d : (2 : ZMod m) * d j = 0 := by
      have hsub : (ℓ + d j) - (ℓ - d j) = 0 := sub_eq_zero.mpr heq
      ring_nf at hsub ⊢
      exact hsub
    have hd0 : d j = 0 := by
      have hmul := congrArg (fun z : ZMod m => ((s + 1 : ℕ) : ZMod m) * z) h2d
      simp only [mul_zero, ← mul_assoc, zmod_odd_two_mul_inv s, one_mul] at hmul
      exact hmul
    have hdvd : m ∣ j.1 + 1 := (ZMod.natCast_eq_zero_iff (j.1 + 1) m).mp hd0
    have hlt : j.1 + 1 < m := by omega
    have hpos : 0 < j.1 + 1 := by omega
    exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt hlt)
  · intro ⟨ℓ1, j1⟩ _ ⟨ℓ2, j2⟩ _ heq
    have hcases := Sym2.eq_iff.mp heq
    have h2ℓ : (2 : ZMod m) * ℓ1 = (2 : ZMod m) * ℓ2 := by
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := congrArg₂ (· + ·) h1 h2
        ring_nf at this ⊢
        exact this
      · have := congrArg₂ (· + ·) h1 h2
        ring_nf at this ⊢
        exact this
    have hℓ : ℓ1 = ℓ2 := by
      have hmul := congrArg (fun z : ZMod m => ((s + 1 : ℕ) : ZMod m) * z) h2ℓ
      simp only [← mul_assoc, zmod_odd_two_mul_inv s, one_mul] at hmul
      exact hmul
    subst hℓ
    have hj : j1 = j2 := by
      rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hd : d j1 = d j2 := add_left_cancel h1
        have hval1 : (d j1).val = j1.1 + 1 := ZMod.val_natCast_of_lt (by omega)
        have hval2 : (d j2).val = j2.1 + 1 := ZMod.val_natCast_of_lt (by omega)
        have hv : j1.1 + 1 = j2.1 + 1 := by rw [← hval1, ← hval2, hd]
        exact Fin.ext (by omega)
      · have hd : d j1 + d j2 = 0 := by
          have h2 : d j1 = -d j2 := by
            exact add_left_cancel (show ℓ1 + d j1 = ℓ1 + (-d j2) by simpa [sub_eq_add_neg] using h1)
          rw [h2, neg_add_cancel]
        have hcast : (((j1.1 + 1) + (j2.1 + 1) : ℕ) : ZMod m) = 0 := by
          simpa [d, Nat.cast_add] using hd
        have hdvd : m ∣ (j1.1 + 1) + (j2.1 + 1) := (ZMod.natCast_eq_zero_iff _ m).mp hcast
        have hlt : (j1.1 + 1) + (j2.1 + 1) < m := by omega
        have hpos : 0 < (j1.1 + 1) + (j2.1 + 1) := by omega
        exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt hlt)
    subst hj
    rfl
  · intro q hq
    have hnd : ¬ q.IsDiag := (Finset.mem_filter.mp hq).2
    induction q using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
      let inv2 : ZMod m := ((s + 1 : ℕ) : ZMod m)
      have hinv2 : inv2 * 2 = 1 := zmod_odd_two_mul_inv s
      let ℓ : ZMod m := inv2 * (a + b)
      let δ : ZMod m := inv2 * (a - b)
      have hsum : ℓ + δ = a := by
        calc ℓ + δ = inv2 * (2 * a) := by ring
          _ = (inv2 * 2) * a := by ring
          _ = a := by rw [hinv2, one_mul]
      have hdiff : ℓ - δ = b := by
        calc ℓ - δ = inv2 * (2 * b) := by ring
          _ = (inv2 * 2) * b := by ring
          _ = b := by rw [hinv2, one_mul]
      have hδne : δ ≠ 0 := by
        intro h0
        have : a = b := by rw [← hsum, ← hdiff, h0, add_zero, sub_zero]
        exact hab this
      have hδval_pos : 0 < δ.val := by
        by_contra h0
        have hv0 : δ.val = 0 := by omega
        have : δ = 0 := by
          have := ZMod.natCast_zmod_val δ
          rw [hv0, Nat.cast_zero] at this
          exact this.symm
        exact hδne this
      have hδval_lt : δ.val < m := ZMod.val_lt δ
      by_cases hle : δ.val ≤ s
      · let j : Fin s := ⟨δ.val - 1, by omega⟩
        refine ⟨(ℓ, j), Finset.mem_univ _, ?_⟩
        have hdj : d j = δ := by
          have h1 : j.1 + 1 = δ.val := by
            change (δ.val - 1) + 1 = δ.val
            omega
          simp only [d, h1, ZMod.natCast_zmod_val]
        rw [hdj, hsum, hdiff]
      · let j : Fin s := ⟨2 * s - δ.val, by omega⟩
        refine ⟨(ℓ, j), Finset.mem_univ _, ?_⟩
        have hdj : d j = -δ := by
          have h1 : (j.1 + 1) + δ.val = m := by
            change ((2 * s - δ.val) + 1) + δ.val = 2 * s + 1
            omega
          have h2 : d j + δ = 0 := by
            calc d j + δ = ((j.1 + 1 : ℕ) : ZMod m) + ((δ.val : ℕ) : ZMod m) := by
                  simp [d]
              _ = (((j.1 + 1) + δ.val : ℕ) : ZMod m) := by push_cast; rfl
              _ = (m : ZMod m) := by rw [h1]
              _ = 0 := ZMod.natCast_self m
          exact eq_neg_of_add_eq_zero_left h2
        rw [hdj, sub_neg_eq_add, ← sub_eq_add_neg, hdiff, hsum, Sym2.eq_swap]
  · intro _ _
    rfl

private noncomputable def zmodOddMatchEquiv (s : ℕ) (ℓ : ZMod (2 * s + 1)) :
    (Unit ⊕ (Fin s × Bool)) ≃ ZMod (2 * s + 1) := by
  let m := 2 * s + 1
  let d : Fin s → ZMod m := fun j => ((j.1 + 1 : ℕ) : ZMod m)
  let f : Unit ⊕ (Fin s × Bool) → ZMod m := fun x =>
    match x with
    | Sum.inl () => ℓ
    | Sum.inr (j, false) => ℓ + d j
    | Sum.inr (j, true) => ℓ - d j
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hd_ne0 : ∀ j : Fin s, d j ≠ 0 := by
      intro j h0
      have hdvd : m ∣ j.1 + 1 := (ZMod.natCast_eq_zero_iff (j.1 + 1) m).mp h0
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    have hd_add_ne0 : ∀ j1 j2 : Fin s, d j1 + d j2 ≠ 0 := by
      intro j1 j2 h0
      have hcast : (((j1.1 + 1) + (j2.1 + 1) : ℕ) : ZMod m) = 0 := by
        simpa [d, Nat.cast_add] using h0
      have hdvd : m ∣ (j1.1 + 1) + (j2.1 + 1) := (ZMod.natCast_eq_zero_iff _ m).mp hcast
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    have hd_inj : Function.Injective d := by
      intro j1 j2 h
      have hv1 : (d j1).val = j1.1 + 1 := ZMod.val_natCast_of_lt (by omega)
      have hv2 : (d j2).val = j2.1 + 1 := ZMod.val_natCast_of_lt (by omega)
      have hv : j1.1 + 1 = j2.1 + 1 := by rw [← hv1, ← hv2, h]
      exact Fin.ext (by omega)
    match x, y with
    | Sum.inl (), Sum.inl () => rfl
    | Sum.inl (), Sum.inr (j, false) =>
      simp only [f] at hxy
      have : d j = 0 := by
        have := add_left_cancel (show ℓ + 0 = ℓ + d j by simpa using hxy)
        exact this.symm
      exact absurd this (hd_ne0 j)
    | Sum.inl (), Sum.inr (j, true) =>
      simp only [f] at hxy
      have : d j = 0 := by
        have h1 : ℓ + 0 = ℓ + (-d j) := by simpa [sub_eq_add_neg] using hxy
        have h2 := add_left_cancel h1
        exact neg_eq_zero.mp h2.symm
      exact absurd this (hd_ne0 j)
    | Sum.inr (j, false), Sum.inl () =>
      simp only [f] at hxy
      have : d j = 0 := add_left_cancel (show ℓ + d j = ℓ + 0 by simpa using hxy)
      exact absurd this (hd_ne0 j)
    | Sum.inr (j, true), Sum.inl () =>
      simp only [f] at hxy
      have h1 : ℓ + (-d j) = ℓ + 0 := by simpa [sub_eq_add_neg] using hxy
      have h2 := add_left_cancel h1
      exact absurd (neg_eq_zero.mp h2) (hd_ne0 j)
    | Sum.inr (j1, false), Sum.inr (j2, false) =>
      simp only [f] at hxy
      exact congrArg (fun j => Sum.inr (j, false)) (hd_inj (add_left_cancel hxy))
    | Sum.inr (j1, true), Sum.inr (j2, true) =>
      simp only [f] at hxy
      have h1 : ℓ + (-d j1) = ℓ + (-d j2) := by simpa [sub_eq_add_neg] using hxy
      have h2 := neg_inj.mp (add_left_cancel h1)
      exact congrArg (fun j => Sum.inr (j, true)) (hd_inj h2)
    | Sum.inr (j1, false), Sum.inr (j2, true) =>
      simp only [f] at hxy
      have h1 : ℓ + d j1 = ℓ + (-d j2) := by simpa [sub_eq_add_neg] using hxy
      have h2 : d j1 + d j2 = 0 := by
        rw [add_left_cancel h1, neg_add_cancel]
      exact absurd h2 (hd_add_ne0 j1 j2)
    | Sum.inr (j1, true), Sum.inr (j2, false) =>
      simp only [f] at hxy
      have h1 : ℓ + (-d j1) = ℓ + d j2 := by simpa [sub_eq_add_neg] using hxy
      have h2 : d j1 + d j2 = 0 := by
        rw [← add_left_cancel h1, add_neg_cancel]
      exact absurd h2 (hd_add_ne0 j1 j2)
  have hf_bij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, ?_⟩
    simp [m]
    omega
  exact Equiv.ofBijective f hf_bij

private def boolFnEquivProd (α : Type*) : (Bool → α) ≃ α × α where
  toFun f := (f false, f true)
  invFun p b := if b then p.2 else p.1
  left_inv f := by funext b; cases b <;> rfl
  right_inv _ := rfl

private def boolSumEquivOptionUnitSum (α : Type*) : (Bool ⊕ α) ≃ Option (Unit ⊕ α) where
  toFun
    | Sum.inl false => none
    | Sum.inl true => some (Sum.inl ())
    | Sum.inr x => some (Sum.inr x)
  invFun
    | none => Sum.inl false
    | some (Sum.inl ()) => Sum.inl true
    | some (Sum.inr x) => Sum.inr x
  left_inv x := by
    rcases x with (b | x)
    · cases b <;> rfl
    · rfl
  right_inv y := by
    rcases y with (_ | (u | x))
    · rfl
    · cases u; rfl
    · rfl

private lemma one_factorization_odd
    (W : Finset ℕ) (α : ℕ → ℝ) (hα : ∀ n ∈ W, 0 ≤ α n)
    (A : ℕ → ℕ → ℝ) (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_symm : ∀ u v, A u v = A v u)
    (s : ℕ) :
    let t := 2 * s + 1
    (∑ x : Fin t → ↥W, (∏ a : Fin t, α (x a)) *
        ∏ e ∈ offDiagSym2 (Fin t), Sym2.lift ⟨A, hA_symm⟩ (Sym2.map (fun a => (x a : ℕ)) e)) ≤
      (∑ u ∈ W, α u) * (∑ u ∈ W, ∑ v ∈ W, α u * α v * (A u v) ^ t) ^ s := by
  intro t
  let eFin : Fin t ≃ ZMod t := Fintype.equivOfCardEq (by simp [t])
  let S1 : ℝ := ∑ u ∈ W, α u
  let S2 : ℝ := ∑ u ∈ W, ∑ v ∈ W, α u * α v * (A u v) ^ t
  have hS1 : 0 ≤ S1 := Finset.sum_nonneg hα
  have hS2 : 0 ≤ S2 :=
    Finset.sum_nonneg (fun u hu => Finset.sum_nonneg (fun v hv =>
      mul_nonneg (mul_nonneg (hα u hu) (hα v hv)) (pow_nonneg (hA_nonneg u v) t)))
  have hreindex :
      (∑ x : Fin t → ↥W, (∏ a : Fin t, α (x a)) *
          ∏ e ∈ offDiagSym2 (Fin t), Sym2.lift ⟨A, hA_symm⟩ (Sym2.map (fun a => (x a : ℕ)) e)) =
      (∑ x : ZMod t → ↥W, (∏ a : ZMod t, α (x a)) *
          ∏ e ∈ offDiagSym2 (ZMod t), Sym2.lift ⟨A, hA_symm⟩ (Sym2.map (fun a => (x a : ℕ)) e)) := by
    refine Fintype.sum_equiv (Equiv.arrowCongr eFin (Equiv.refl ↥W)) _ _ (fun x => ?_)
    congr 1
    · exact Fintype.prod_equiv eFin (fun a => α (x a))
        (fun b => α ((Equiv.arrowCongr eFin (Equiv.refl ↥W) x) b))
        (fun a => by simp)
    · have h1 := sym2_prod_equiv eFin (fun q => Sym2.lift ⟨A, hA_symm⟩
        (Sym2.map (fun b => ((Equiv.arrowCongr eFin (Equiv.refl ↥W) x b) : ℕ)) q))
      rw [← h1]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      rw [Sym2.map_map]
      have hfun : (fun b => ((Equiv.arrowCongr eFin (Equiv.refl ↥W) x b) : ℕ)) ∘ eFin =
          (fun a => (x a : ℕ)) := funext (fun a => by simp)
      rw [hfun]
  rw [hreindex]
  let g : ZMod t → (ZMod t → ↥W) → ℝ := fun ℓ x =>
    ∏ j : Fin s, A (x (ℓ + ((j.1 + 1 : ℕ) : ZMod t))) (x (ℓ - ((j.1 + 1 : ℕ) : ZMod t)))
  have hfactor_prod : ∀ x : ZMod t → ↥W,
      (∏ e ∈ offDiagSym2 (ZMod t), Sym2.lift ⟨A, hA_symm⟩ (Sym2.map (fun a => (x a : ℕ)) e)) =
        ∏ ℓ : ZMod t, g ℓ x := by
    intro x
    have h := zmod_odd_edge_bij s (fun e => Sym2.lift ⟨A, hA_symm⟩ (Sym2.map (fun a => (x a : ℕ)) e))
    simpa [g, t, Sym2.map_mk, Sym2.lift_mk] using h
  simp_rw [hfactor_prod]
  have hmatch_sum : ∀ ℓ : ZMod t,
      (∑ x : ZMod t → ↥W, (∏ a : ZMod t, α (x a)) * (g ℓ x) ^ t) = S1 * S2 ^ s := by
    intro ℓ
    let σ := zmodOddMatchEquiv s ℓ
    let Ψ : (ZMod t → ↥W) ≃ (↥W × (Fin s → (↥W × ↥W))) :=
      (Equiv.arrowCongr σ.symm (Equiv.refl ↥W)).trans
        ((Equiv.sumArrowEquivProdArrow Unit (Fin s × Bool) ↥W).trans
          (Equiv.prodCongr (Equiv.punitArrowEquiv ↥W)
            ((Equiv.curry (Fin s) Bool ↥W).trans
              (Equiv.arrowCongr (Equiv.refl (Fin s)) (boolFnEquivProd ↥W)))))
    have hsum_eq :
        (∑ x : ZMod t → ↥W, (∏ a : ZMod t, α (x a)) * (g ℓ x) ^ t) =
        ∑ y : ↥W × (Fin s → (↥W × ↥W)),
          (α y.1) * (∏ j : Fin s, α (y.2 j).1 * α (y.2 j).2 * (A (y.2 j).1 (y.2 j).2) ^ t) := by
      refine Fintype.sum_equiv Ψ _ _ (fun x => ?_)
      have hprod_α : (∏ a : ZMod t, α (x a)) =
          α (x (σ (Sum.inl ()))) *
            ∏ j : Fin s, (α (x (σ (Sum.inr (j, false)))) * α (x (σ (Sum.inr (j, true))))) := by
        rw [← Fintype.prod_equiv σ (fun z => α (x (σ z))) (fun a => α (x a)) (fun _ => rfl)]
        rw [Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_prod_type]
        congr 1
        refine Finset.prod_congr rfl (fun j _ => ?_)
        rw [Fintype.prod_bool]
        ring
      have hpow_g : (g ℓ x) ^ t =
          ∏ j : Fin s, (A (x (σ (Sum.inr (j, false)))) (x (σ (Sum.inr (j, true))))) ^ t := by
        simp only [g, σ, zmodOddMatchEquiv, Equiv.ofBijective_apply, Finset.prod_pow]
      rw [hprod_α, hpow_g, mul_assoc, ← Finset.prod_mul_distrib]
      rfl
    rw [hsum_eq, Fintype.sum_prod_type]
    have hpull : (∑ u : ↥W, ∑ f : Fin s → (↥W × ↥W),
        α u * ∏ j : Fin s, α (f j).1 * α (f j).2 * (A (f j).1 (f j).2) ^ t) =
        (∑ u : ↥W, α u) * ∑ f : Fin s → (↥W × ↥W),
          ∏ j : Fin s, α (f j).1 * α (f j).2 * (A (f j).1 (f j).2) ^ t := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [← Finset.mul_sum]
    rw [hpull]
    have hS1_eq : (∑ u : ↥W, α u) = S1 := Finset.sum_coe_sort W α
    have hS2_eq : (∑ p : ↥W × ↥W, α p.1 * α p.2 * (A p.1 p.2) ^ t) = S2 := by
      rw [Fintype.sum_prod_type]
      calc (∑ u : ↥W, ∑ v : ↥W, α u * α v * (A u v) ^ t)
          = ∑ u : ↥W, ∑ v ∈ W, α u * α v * (A u v) ^ t := by
            refine Finset.sum_congr rfl (fun u _ => Finset.sum_coe_sort W (fun v => α u * α v * (A u v) ^ t))
        _ = S2 := Finset.sum_coe_sort W (fun u => ∑ v ∈ W, α u * α v * (A u v) ^ t)
    have hprod_sum : (∑ f : Fin s → (↥W × ↥W),
        ∏ j : Fin s, α (f j).1 * α (f j).2 * (A (f j).1 (f j).2) ^ t) = S2 ^ s := by
      rw [← Fintype.prod_sum (fun (_ : Fin s) (p : ↥W × ↥W) => α p.1 * α p.2 * (A p.1 p.2) ^ t)]
      simp only [hS2_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hS1_eq, hprod_sum]
  have hholder := generalized_holder_pow (Finset.univ : Finset (ZMod t))
    (Finset.univ : Finset (ZMod t → ↥W)) Finset.univ_nonempty
    (fun x => ∏ a : ZMod t, α (x a)) g
    (fun x _ => Finset.prod_nonneg (fun a _ => hα (x a) (x a).2))
    (fun ℓ _ x _ => Finset.prod_nonneg (fun j _ => hA_nonneg _ _))
  have hcard_zmod : (Finset.univ : Finset (ZMod t)).card = t := by simp [t]
  rw [hcard_zmod] at hholder
  have hrhs_eval : (∏ ℓ : ZMod t, ∑ x : ZMod t → ↥W, (∏ a : ZMod t, α (x a)) * (g ℓ x) ^ t) =
      (S1 * S2 ^ s) ^ t := by
    simp only [hmatch_sum, Finset.prod_const, hcard_zmod]
  rw [hrhs_eval] at hholder
  exact le_of_pow_le_pow_left₀ (by omega : t ≠ 0) (mul_nonneg hS1 (pow_nonneg hS2 s)) hholder

private lemma one_factorization_even
    (W : Finset ℕ) (α : ℕ → ℝ) (hα : ∀ n ∈ W, 0 ≤ α n)
    (A : ℕ → ℕ → ℝ) (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_symm : ∀ u v, A u v = A v u)
    (s : ℕ) (hs : 1 ≤ s) :
    let t := 2 * s
    (∑ x : Fin t → ↥W, (∏ a : Fin t, α (x a)) *
        ∏ e ∈ offDiagSym2 (Fin t), Sym2.lift ⟨A, hA_symm⟩ (Sym2.map (fun a => (x a : ℕ)) e)) ≤
      (∑ u ∈ W, ∑ v ∈ W, α u * α v * (A u v) ^ (t - 1)) ^ s := by
  intro t
  let s' : ℕ := s - 1
  let m : ℕ := 2 * s' + 1
  have hm_eq : m = t - 1 := by omega
  have ht_eq : m + 1 = t := by omega
  let eFin : Fin t ≃ Option (ZMod m) := Fintype.equivOfCardEq (by simp [m, t]; omega)
  let S2 : ℝ := ∑ u ∈ W, ∑ v ∈ W, α u * α v * (A u v) ^ m
  have hS2 : 0 ≤ S2 :=
    Finset.sum_nonneg (fun u hu => Finset.sum_nonneg (fun v hv =>
      mul_nonneg (mul_nonneg (hα u hu) (hα v hv)) (pow_nonneg (hA_nonneg u v) m)))
  have hreindex :
      (∑ x : Fin t → ↥W, (∏ a : Fin t, α (x a)) *
          ∏ e ∈ offDiagSym2 (Fin t), Sym2.lift ⟨A, hA_symm⟩ (Sym2.map (fun a => (x a : ℕ)) e)) =
      (∑ x : Option (ZMod m) → ↥W, (∏ a : Option (ZMod m), α (x a)) *
          ∏ e ∈ offDiagSym2 (Option (ZMod m)), Sym2.lift ⟨A, hA_symm⟩ (Sym2.map (fun a => (x a : ℕ)) e)) := by
    refine Fintype.sum_equiv (Equiv.arrowCongr eFin (Equiv.refl ↥W)) _ _ (fun x => ?_)
    congr 1
    · exact Fintype.prod_equiv eFin (fun a => α (x a))
        (fun b => α ((Equiv.arrowCongr eFin (Equiv.refl ↥W) x) b))
        (fun a => by simp)
    · have h1 := sym2_prod_equiv eFin (fun q => Sym2.lift ⟨A, hA_symm⟩
        (Sym2.map (fun b => ((Equiv.arrowCongr eFin (Equiv.refl ↥W) x b) : ℕ)) q))
      rw [← h1]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      rw [Sym2.map_map]
      have hfun : (fun b => ((Equiv.arrowCongr eFin (Equiv.refl ↥W) x b) : ℕ)) ∘ eFin =
          (fun a => (x a : ℕ)) := funext (fun a => by simp)
      rw [hfun]
  rw [hreindex]
  let g : ZMod m → (Option (ZMod m) → ↥W) → ℝ := fun ℓ x =>
    A (x none) (x (some ℓ)) *
      ∏ j : Fin s', A (x (some (ℓ + ((j.1 + 1 : ℕ) : ZMod m)))) (x (some (ℓ - ((j.1 + 1 : ℕ) : ZMod m))))
  have hfactor_prod : ∀ x : Option (ZMod m) → ↥W,
      (∏ e ∈ offDiagSym2 (Option (ZMod m)), Sym2.lift ⟨A, hA_symm⟩ (Sym2.map (fun a => (x a : ℕ)) e)) =
        ∏ ℓ : ZMod m, g ℓ x := by
    intro x
    let F : Sym2 (Option (ZMod m)) → ℝ :=
      fun e => Sym2.lift ⟨A, hA_symm⟩ (Sym2.map (fun a => (x a : ℕ)) e)
    let E1 : Finset (Sym2 (Option (ZMod m))) :=
      Finset.image (fun ℓ : ZMod m => s((none : Option (ZMod m)), some ℓ)) Finset.univ
    let E2 : Finset (Sym2 (Option (ZMod m))) :=
      Finset.image (Sym2.map (some : ZMod m → Option (ZMod m))) (offDiagSym2 (ZMod m))
    have hdisj : Disjoint E1 E2 := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp he2
      induction q using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk] at hq
        have hcases := Sym2.eq_iff.mp hq
        rcases hcases with ⟨h1, _⟩ | ⟨_, h2⟩
        · cases h1
        · cases h2
    have hunion : offDiagSym2 (Option (ZMod m)) = E1 ∪ E2 := by
      ext e
      simp only [offDiagSym2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        E1, E2, Finset.mem_image]
      induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.mk_isDiag_iff]
        cases a with
        | none =>
          cases b with
          | none =>
            constructor
            · intro h; exact absurd rfl h
            · rintro (⟨ℓ, h⟩ | ⟨q, _, h⟩)
              · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
              · induction q using Sym2.ind with
                | _ u v =>
                  rw [Sym2.map_mk] at h
                  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
          | some b =>
            constructor
            · intro _
              exact Or.inl ⟨b, rfl⟩
            · intro _
              simp
        | some a =>
          cases b with
          | none =>
            constructor
            · intro _
              exact Or.inl ⟨a, Sym2.eq_swap⟩
            · intro _
              simp
          | some b =>
            constructor
            · intro hab
              have hab' : a ≠ b := fun h => hab (congrArg some h)
              exact Or.inr ⟨s(a, b), by simpa [Sym2.mk_isDiag_iff] using hab', rfl⟩
            · rintro (⟨ℓ, h⟩ | ⟨q, hq, h⟩)
              · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
              · induction q using Sym2.ind with
                | _ u v =>
                  rw [Sym2.map_mk] at h
                  have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hq
                  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · injection h1 with h1'; injection h2 with h2'
                    subst h1'; subst h2'
                    intro heq; injection heq with heq'; exact huv heq'
                  · injection h1 with h1'; injection h2 with h2'
                    subst h1'; subst h2'
                    intro heq; injection heq with heq'; exact huv heq'.symm
    have hE1_prod : ∏ e ∈ E1, F e = ∏ ℓ : ZMod m, F s(none, some ℓ) := by
      refine Finset.prod_image (fun ℓ1 _ ℓ2 _ heq => ?_)
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · injection h2
      · cases h1
    have hE2_prod : ∏ e ∈ E2, F e = ∏ q ∈ offDiagSym2 (ZMod m), F (Sym2.map some q) := by
      refine Finset.prod_image (fun q1 _ q2 _ heq => ?_)
      exact Sym2.map.injective (Option.some_injective _) heq
    calc ∏ e ∈ offDiagSym2 (Option (ZMod m)), F e
        = (∏ e ∈ E1, F e) * (∏ e ∈ E2, F e) := by rw [hunion, Finset.prod_union hdisj]
      _ = (∏ ℓ : ZMod m, F s(none, some ℓ)) *
            (∏ q ∈ offDiagSym2 (ZMod m), F (Sym2.map some q)) := by rw [hE1_prod, hE2_prod]
      _ = (∏ ℓ : ZMod m, F s(none, some ℓ)) *
            (∏ ℓ : ZMod m, ∏ j : Fin s',
              F (Sym2.map some s(ℓ + ((j.1 + 1 : ℕ) : ZMod m), ℓ - ((j.1 + 1 : ℕ) : ZMod m)))) := by
          rw [zmod_odd_edge_bij s' (fun q => F (Sym2.map some q))]
      _ = ∏ ℓ : ZMod m, g ℓ x := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl (fun ℓ _ => ?_)
          simp only [g, F, Sym2.map_mk, Sym2.lift_mk]
  simp_rw [hfactor_prod]
  have hmatch_sum : ∀ ℓ : ZMod m,
      (∑ x : Option (ZMod m) → ↥W, (∏ a : Option (ZMod m), α (x a)) * (g ℓ x) ^ m) = S2 ^ s := by
    intro ℓ
    let σ0 := zmodOddMatchEquiv s' ℓ
    let σ : (Bool ⊕ (Fin s' × Bool)) ≃ Option (ZMod m) :=
      (boolSumEquivOptionUnitSum (Fin s' × Bool)).trans (Equiv.optionCongr σ0)
    let Ψ : (Option (ZMod m) → ↥W) ≃ ((↥W × ↥W) × (Fin s' → (↥W × ↥W))) :=
      (Equiv.arrowCongr σ.symm (Equiv.refl ↥W)).trans
        ((Equiv.sumArrowEquivProdArrow Bool (Fin s' × Bool) ↥W).trans
          (Equiv.prodCongr (boolFnEquivProd ↥W)
            ((Equiv.curry (Fin s') Bool ↥W).trans
              (Equiv.arrowCongr (Equiv.refl (Fin s')) (boolFnEquivProd ↥W)))))
    have hsum_eq :
        (∑ x : Option (ZMod m) → ↥W, (∏ a : Option (ZMod m), α (x a)) * (g ℓ x) ^ m) =
        ∑ y : (↥W × ↥W) × (Fin s' → (↥W × ↥W)),
          (α y.1.1 * α y.1.2 * (A y.1.1 y.1.2) ^ m) *
            (∏ j : Fin s', α (y.2 j).1 * α (y.2 j).2 * (A (y.2 j).1 (y.2 j).2) ^ m) := by
      refine Fintype.sum_equiv Ψ _ _ (fun x => ?_)
      have hprod_α : (∏ a : Option (ZMod m), α (x a)) =
          (α (x (σ (Sum.inl false))) * α (x (σ (Sum.inl true)))) *
            ∏ j : Fin s', (α (x (σ (Sum.inr (j, false)))) * α (x (σ (Sum.inr (j, true))))) := by
        rw [← Fintype.prod_equiv σ (fun z => α (x (σ z))) (fun a => α (x a)) (fun _ => rfl)]
        rw [Fintype.prod_sum_type, Fintype.prod_bool, Fintype.prod_prod_type]
        congr 1
        · ring
        · refine Finset.prod_congr rfl (fun j _ => ?_)
          rw [Fintype.prod_bool]
          ring
      have hσ_if : σ (Sum.inl false) = none := rfl
      have hσ_it : σ (Sum.inl true) = some ℓ := rfl
      have hσ_rf : ∀ j : Fin s', σ (Sum.inr (j, false)) = some (ℓ + ((j.1 + 1 : ℕ) : ZMod m)) :=
        fun _ => rfl
      have hσ_rt : ∀ j : Fin s', σ (Sum.inr (j, true)) = some (ℓ - ((j.1 + 1 : ℕ) : ZMod m)) :=
        fun _ => rfl
      have hpow_g : (g ℓ x) ^ m =
          (A (x (σ (Sum.inl false))) (x (σ (Sum.inl true)))) ^ m *
            ∏ j : Fin s', (A (x (σ (Sum.inr (j, false)))) (x (σ (Sum.inr (j, true))))) ^ m := by
        rw [hσ_if, hσ_it]
        simp_rw [hσ_rf, hσ_rt]
        simp only [g, mul_pow, Finset.prod_pow]
      rw [hprod_α, hpow_g]
      have hrearr :
          (α (x (σ (Sum.inl false))) * α (x (σ (Sum.inl true)))) *
            (∏ j : Fin s', α (x (σ (Sum.inr (j, false)))) * α (x (σ (Sum.inr (j, true))))) *
            ((A (x (σ (Sum.inl false))) (x (σ (Sum.inl true)))) ^ m *
              ∏ j : Fin s', (A (x (σ (Sum.inr (j, false)))) (x (σ (Sum.inr (j, true))))) ^ m) =
          (α (x (σ (Sum.inl false))) * α (x (σ (Sum.inl true))) *
            (A (x (σ (Sum.inl false))) (x (σ (Sum.inl true)))) ^ m) *
            ∏ j : Fin s', (α (x (σ (Sum.inr (j, false)))) * α (x (σ (Sum.inr (j, true)))) *
              (A (x (σ (Sum.inr (j, false)))) (x (σ (Sum.inr (j, true))))) ^ m) := by
        calc (α (x (σ (Sum.inl false))) * α (x (σ (Sum.inl true)))) *
              (∏ j : Fin s', α (x (σ (Sum.inr (j, false)))) * α (x (σ (Sum.inr (j, true))))) *
              ((A (x (σ (Sum.inl false))) (x (σ (Sum.inl true)))) ^ m *
                ∏ j : Fin s', (A (x (σ (Sum.inr (j, false)))) (x (σ (Sum.inr (j, true))))) ^ m)
            = (α (x (σ (Sum.inl false))) * α (x (σ (Sum.inl true))) *
                (A (x (σ (Sum.inl false))) (x (σ (Sum.inl true)))) ^ m) *
              ((∏ j : Fin s', α (x (σ (Sum.inr (j, false)))) * α (x (σ (Sum.inr (j, true))))) *
                (∏ j : Fin s', (A (x (σ (Sum.inr (j, false)))) (x (σ (Sum.inr (j, true))))) ^ m)) := by ring
          _ = _ := by rw [← Finset.prod_mul_distrib]
      rw [hrearr]
      rfl
    rw [hsum_eq, Fintype.sum_prod_type]
    have hpull : (∑ p : ↥W × ↥W, ∑ f : Fin s' → (↥W × ↥W),
        (α p.1 * α p.2 * (A p.1 p.2) ^ m) *
          ∏ j : Fin s', α (f j).1 * α (f j).2 * (A (f j).1 (f j).2) ^ m) =
        (∑ p : ↥W × ↥W, α p.1 * α p.2 * (A p.1 p.2) ^ m) *
          ∑ f : Fin s' → (↥W × ↥W),
            ∏ j : Fin s', α (f j).1 * α (f j).2 * (A (f j).1 (f j).2) ^ m := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [← Finset.mul_sum]
    rw [hpull]
    have hS2_eq : (∑ p : ↥W × ↥W, α p.1 * α p.2 * (A p.1 p.2) ^ m) = S2 := by
      rw [Fintype.sum_prod_type]
      calc (∑ u : ↥W, ∑ v : ↥W, α u * α v * (A u v) ^ m)
          = ∑ u : ↥W, ∑ v ∈ W, α u * α v * (A u v) ^ m := by
            refine Finset.sum_congr rfl (fun u _ => Finset.sum_coe_sort W (fun v => α u * α v * (A u v) ^ m))
        _ = S2 := Finset.sum_coe_sort W (fun u => ∑ v ∈ W, α u * α v * (A u v) ^ m)
    have hprod_sum : (∑ f : Fin s' → (↥W × ↥W),
        ∏ j : Fin s', α (f j).1 * α (f j).2 * (A (f j).1 (f j).2) ^ m) = S2 ^ s' := by
      rw [← Fintype.prod_sum (fun (_ : Fin s') (p : ↥W × ↥W) => α p.1 * α p.2 * (A p.1 p.2) ^ m)]
      simp only [hS2_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hS2_eq, hprod_sum, ← pow_succ']
    have hs_eq : s' + 1 = s := by omega
    rw [hs_eq]
  have hholder := generalized_holder_pow (Finset.univ : Finset (ZMod m))
    (Finset.univ : Finset (Option (ZMod m) → ↥W)) Finset.univ_nonempty
    (fun x => ∏ a : Option (ZMod m), α (x a)) g
    (fun x _ => Finset.prod_nonneg (fun a _ => hα (x a) (x a).2))
    (fun ℓ _ x _ => mul_nonneg (hA_nonneg _ _) (Finset.prod_nonneg (fun j _ => hA_nonneg _ _)))
  have hcard_zmod : (Finset.univ : Finset (ZMod m)).card = m := by simp [m]
  rw [hcard_zmod] at hholder
  have hrhs_eval : (∏ ℓ : ZMod m, ∑ x : Option (ZMod m) → ↥W,
      (∏ a : Option (ZMod m), α (x a)) * (g ℓ x) ^ m) = (S2 ^ s) ^ m := by
    simp only [hmatch_sum, Finset.prod_const, hcard_zmod]
  rw [hrhs_eval] at hholder
  have hres := le_of_pow_le_pow_left₀ (by omega : m ≠ 0) (pow_nonneg hS2 s) hholder
  simpa only [S2, hm_eq] using hres

private lemma inj_tuple_sum_le
    (W : Finset ℕ) (α : ℕ → ℝ) (hα : ∀ n ∈ W, 0 ≤ α n)
    (A : ℕ → ℕ → ℝ) (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_symm : ∀ u v, A u v = A v u)
    (M Cpair : ℝ) (hM : 0 ≤ M) (hCpair : 1 ≤ Cpair) (r : ℕ)
    (hS1 : ∑ u ∈ W, α u ≤ M)
    (hS2 : ∀ m : ℕ, 1 ≤ m → m ≤ r →
      ∑ u ∈ W, ∑ v ∈ W, α u * α v * (A u v) ^ m ≤ Cpair * M ^ 2)
    (t : ℕ) (ht1 : 1 ≤ t) (htr : t ≤ r) :
    (∑ x ∈ injTuples W t, (∏ a : Fin t, α (x a)) *
        ∏ e ∈ offDiagSym2 (Fin t), Sym2.lift ⟨A, hA_symm⟩ (Sym2.map (fun a => (x a : ℕ)) e)) ≤
      (Cpair * M) ^ t := by
  have hsub :
      (∑ x ∈ injTuples W t, (∏ a : Fin t, α (x a)) *
        ∏ e ∈ offDiagSym2 (Fin t), Sym2.lift ⟨A, hA_symm⟩ (Sym2.map (fun a => (x a : ℕ)) e)) ≤
      (∑ x : Fin t → ↥W, (∏ a : Fin t, α (x a)) *
        ∏ e ∈ offDiagSym2 (Fin t), Sym2.lift ⟨A, hA_symm⟩ (Sym2.map (fun a => (x a : ℕ)) e)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x _ _ => ?_)
    refine mul_nonneg (Finset.prod_nonneg (fun a _ => hα (x a) (x a).2))
      (Finset.prod_nonneg (fun e _ => ?_))
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, Sym2.lift_mk]
      exact hA_nonneg _ _
  refine le_trans hsub ?_
  rcases Nat.even_or_odd t with ⟨s, hs⟩ | ⟨s, hs⟩
  · have ht2s : t = 2 * s := by omega
    subst ht2s
    have hs1 : 1 ≤ s := by omega
    have h1 := one_factorization_even W α hα A hA_nonneg hA_symm s hs1
    have h2 : ∑ u ∈ W, ∑ v ∈ W, α u * α v * (A u v) ^ (2 * s - 1) ≤ Cpair * M ^ 2 :=
      hS2 (2 * s - 1) (by omega) (by omega)
    have hS2_nonneg : 0 ≤ ∑ u ∈ W, ∑ v ∈ W, α u * α v * (A u v) ^ (2 * s - 1) :=
      Finset.sum_nonneg (fun u hu => Finset.sum_nonneg (fun v hv =>
        mul_nonneg (mul_nonneg (hα u hu) (hα v hv)) (pow_nonneg (hA_nonneg u v) _)))
    have hCs : Cpair ^ s ≤ Cpair ^ (2 * s) :=
      pow_le_pow_right₀ hCpair (by omega)
    calc (∑ x : Fin (2 * s) → ↥W, (∏ a : Fin (2 * s), α (x a)) *
            ∏ e ∈ offDiagSym2 (Fin (2 * s)), Sym2.lift ⟨A, hA_symm⟩ (Sym2.map (fun a => (x a : ℕ)) e))
        ≤ (∑ u ∈ W, ∑ v ∈ W, α u * α v * (A u v) ^ (2 * s - 1)) ^ s := h1
      _ ≤ (Cpair * M ^ 2) ^ s := pow_le_pow_left₀ hS2_nonneg h2 s
      _ = Cpair ^ s * M ^ (2 * s) := by rw [mul_pow, ← pow_mul]
      _ ≤ Cpair ^ (2 * s) * M ^ (2 * s) := mul_le_mul_of_nonneg_right hCs (pow_nonneg hM _)
      _ = (Cpair * M) ^ (2 * s) := (mul_pow Cpair M (2 * s)).symm
  · subst hs
    have h1 := one_factorization_odd W α hα A hA_nonneg hA_symm s
    have h2 : ∑ u ∈ W, ∑ v ∈ W, α u * α v * (A u v) ^ (2 * s + 1) ≤ Cpair * M ^ 2 :=
      hS2 (2 * s + 1) (by omega) htr
    have hS1_nonneg : 0 ≤ ∑ u ∈ W, α u := Finset.sum_nonneg hα
    have hS2_nonneg : 0 ≤ ∑ u ∈ W, ∑ v ∈ W, α u * α v * (A u v) ^ (2 * s + 1) :=
      Finset.sum_nonneg (fun u hu => Finset.sum_nonneg (fun v hv =>
        mul_nonneg (mul_nonneg (hα u hu) (hα v hv)) (pow_nonneg (hA_nonneg u v) _)))
    have hCs : Cpair ^ s ≤ Cpair ^ (2 * s + 1) :=
      pow_le_pow_right₀ hCpair (by omega)
    calc (∑ x : Fin (2 * s + 1) → ↥W, (∏ a : Fin (2 * s + 1), α (x a)) *
            ∏ e ∈ offDiagSym2 (Fin (2 * s + 1)), Sym2.lift ⟨A, hA_symm⟩ (Sym2.map (fun a => (x a : ℕ)) e))
        ≤ (∑ u ∈ W, α u) * (∑ u ∈ W, ∑ v ∈ W, α u * α v * (A u v) ^ (2 * s + 1)) ^ s := h1
      _ ≤ M * (Cpair * M ^ 2) ^ s :=
          mul_le_mul hS1 (pow_le_pow_left₀ hS2_nonneg h2 s) (pow_nonneg hS2_nonneg s) hM
      _ = Cpair ^ s * M ^ (2 * s + 1) := by
          rw [mul_pow, ← pow_mul, pow_succ]
          ring
      _ ≤ Cpair ^ (2 * s + 1) * M ^ (2 * s + 1) := mul_le_mul_of_nonneg_right hCs (pow_nonneg hM _)
      _ = (Cpair * M) ^ (2 * s + 1) := (mul_pow Cpair M (2 * s + 1)).symm

/-! ### Section 4: Single Pair Sum Bound via Overlap and Exponential Cube -/

private lemma pair_sum_exp_bound
    (lam0 Cexp : ℝ) (hlam0 : 0 < lam0) (hCexp : 0 < Cexp) (k : ℕ)
    (hExp1 : ∑ n ∈ Finset.Ioc (k ^ 2) ((k + 1) ^ 2), Real.exp (lam0 * (singularFactor n) ^ 3) ≤
      Cexp * ((((k + 1) ^ 2 - k ^ 2 : ℕ) : ℝ)))
    (hExp2 : ∑ d ∈ Finset.Ioc 0 (2 * k), Real.exp (lam0 * (singularFactor d) ^ 3) ≤
      Cexp * (((2 * k - 0 : ℕ) : ℝ)))
    (B : ℕ → ℕ → ℝ) (_hB_nonneg : ∀ u v, 0 ≤ B u v)
    (hB_diag : ∀ u, B u u = 0)
    (hB_le : ∀ u ∈ squareEvenWindow k, ∀ v ∈ squareEvenWindow k, u ≠ v →
      let d := if u ≤ v then v - u else u - v
      B u v ≤ Real.exp (lam0 * (singularFactor u * singularFactor v * singularFactor d)))
    (G : Finset ℕ) (hG : G ⊆ squareEvenWindow k) :
    (∑ u ∈ G, ∑ v ∈ G, B u v) ≤ 2 * Cexp * (2 * (k : ℝ) + 1) ^ 2 := by
  let J : Finset ℕ := Finset.Ioc (k ^ 2) ((k + 1) ^ 2)
  have hGJ : G ⊆ J := Finset.Subset.trans hG (Finset.filter_subset _ _)
  have hJcard : (J.card : ℝ) = 2 * (k : ℝ) + 1 := by
    have h1 : J.card = (k + 1) ^ 2 - k ^ 2 := Nat.card_Ioc (k ^ 2) ((k + 1) ^ 2)
    have h2 : (k + 1) ^ 2 - k ^ 2 = 2 * k + 1 := by
      have : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      omega
    rw [h1, h2]
    push_cast
    ring
  have hExp1' : ∑ n ∈ J, Real.exp (lam0 * (singularFactor n) ^ 3) ≤ Cexp * (2 * (k : ℝ) + 1) := by
    have h2 : (k + 1) ^ 2 - k ^ 2 = 2 * k + 1 := by
      have : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      omega
    rw [h2] at hExp1
    simpa [J, Nat.cast_add, Nat.cast_mul] using hExp1
  have hExp2' : ∑ d ∈ Finset.Ioc 0 (2 * k), Real.exp (lam0 * (singularFactor d) ^ 3) ≤
      Cexp * (2 * (k : ℝ) + 1) := by
    have h1 : ((2 * k - 0 : ℕ) : ℝ) ≤ 2 * (k : ℝ) + 1 := by
      simp only [Nat.sub_zero, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    exact le_trans hExp2 (mul_le_mul_of_nonneg_left h1 hCexp.le)
  let f1 : ℕ × ℕ → ℝ := fun p => Real.exp ((lam0 / 3) * (singularFactor p.1) ^ 3)
  let f2 : ℕ × ℕ → ℝ := fun p => Real.exp ((lam0 / 3) * (singularFactor p.2) ^ 3)
  let f3 : ℕ × ℕ → ℝ := fun p =>
    if p.1 = p.2 then 0
    else Real.exp ((lam0 / 3) * (singularFactor (if p.1 ≤ p.2 then p.2 - p.1 else p.1 - p.2)) ^ 3)
  have hf3_nn : ∀ p : ℕ × ℕ, 0 ≤ f3 p := fun p => by
    dsimp only [f3]
    by_cases huv : p.1 = p.2
    · simp [huv]
    · simp only [huv, ↓reduceIte]
      exact (Real.exp_pos _).le
  have hB_prod : ∑ u ∈ G, ∑ v ∈ G, B u v ≤ ∑ p ∈ J ×ˢ J, f1 p * f2 p * f3 p := by
    calc (∑ u ∈ G, ∑ v ∈ G, B u v)
        = ∑ p ∈ G ×ˢ G, B p.1 p.2 := (Finset.sum_product G G (fun p => B p.1 p.2)).symm
      _ ≤ ∑ p ∈ G ×ˢ G, f1 p * f2 p * f3 p := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          obtain ⟨huG, hvG⟩ := Finset.mem_product.mp hp
          by_cases huv : p.1 = p.2
          · rw [huv, hB_diag]
            exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (hf3_nn p)
          · have hle := hB_le p.1 (hG huG) p.2 (hG hvG) huv
            let d := if p.1 ≤ p.2 then p.2 - p.1 else p.1 - p.2
            have ham := mul_mul_le_cube_avg (singularFactor_nonneg p.1)
              (singularFactor_nonneg p.2) (singularFactor_nonneg d)
            have hexp_arg : lam0 * (singularFactor p.1 * singularFactor p.2 * singularFactor d) ≤
                (lam0 / 3) * (singularFactor p.1) ^ 3 + (lam0 / 3) * (singularFactor p.2) ^ 3 +
                  (lam0 / 3) * (singularFactor d) ^ 3 := by
              nlinarith
            calc B p.1 p.2
                ≤ Real.exp (lam0 * (singularFactor p.1 * singularFactor p.2 * singularFactor d)) := hle
              _ ≤ Real.exp ((lam0 / 3) * (singularFactor p.1) ^ 3 +
                    (lam0 / 3) * (singularFactor p.2) ^ 3 +
                    (lam0 / 3) * (singularFactor d) ^ 3) := Real.exp_le_exp.mpr hexp_arg
              _ = f1 p * f2 p * f3 p := by
                  simp only [f1, f2, f3, huv, ↓reduceIte, d, Real.exp_add]
      _ ≤ ∑ p ∈ J ×ˢ J, f1 p * f2 p * f3 p := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.product_subset_product hGJ hGJ)
            (fun p _ _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (hf3_nn p))
  have hholder := holder_three (J ×ˢ J) f1 f2 f3
    (fun _ _ => (Real.exp_pos _).le)
    (fun _ _ => (Real.exp_pos _).le)
    (fun p _ => hf3_nn p)
  have hexp3 : ∀ x : ℝ, (Real.exp ((lam0 / 3) * x)) ^ 3 = Real.exp (lam0 * x) := by
    intro x
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hS1_bound : ∑ p ∈ J ×ˢ J, f1 p ^ 3 ≤ Cexp * (2 * (k : ℝ) + 1) ^ 2 := by
    rw [Finset.sum_product]
    simp_rw [f1, hexp3, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hJcard]
    nlinarith [hExp1']
  have hS2_bound : ∑ p ∈ J ×ˢ J, f2 p ^ 3 ≤ Cexp * (2 * (k : ℝ) + 1) ^ 2 := by
    rw [Finset.sum_product]
    simp_rw [f2, hexp3, Finset.sum_const, nsmul_eq_mul, hJcard]
    nlinarith [hExp1']
  have hS3_bound : ∑ p ∈ J ×ˢ J, f3 p ^ 3 ≤ 2 * Cexp * (2 * (k : ℝ) + 1) ^ 2 := by
    rw [Finset.sum_product]
    have hinner : ∀ u ∈ J, ∑ v ∈ J, f3 (u, v) ^ 3 ≤ 2 * Cexp * (2 * (k : ℝ) + 1) := by
      intro u hu
      have hu1 : k ^ 2 < u := (Finset.mem_Ioc.mp hu).1
      have hu2 : u ≤ (k + 1) ^ 2 := (Finset.mem_Ioc.mp hu).2
      have hsplit : ∑ v ∈ J, f3 (u, v) ^ 3 =
          (∑ v ∈ J.filter (fun v => u < v), Real.exp (lam0 * (singularFactor (v - u)) ^ 3)) +
          (∑ v ∈ J.filter (fun v => v < u), Real.exp (lam0 * (singularFactor (u - v)) ^ 3)) := by
        have hdisj : Disjoint (J.filter (fun v => u < v)) (J.filter (fun v => v < u)) := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have h1 := (Finset.mem_filter.mp hv1).2
          have h2 := (Finset.mem_filter.mp hv2).2
          omega
        have hne : ∑ v ∈ J, f3 (u, v) ^ 3 =
            ∑ v ∈ J.filter (fun v => u ≠ v), f3 (u, v) ^ 3 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          by_cases huv : u = v
          · simp [f3, huv]
          · simp [huv]
        have hunion : J.filter (fun v => u ≠ v) =
            J.filter (fun v => u < v) ∪ J.filter (fun v => v < u) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hv, hne⟩
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inl ⟨hv, hlt⟩
            · exact Or.inr ⟨hv, hgt⟩
          · rintro (⟨hv, hlt⟩ | ⟨hv, hgt⟩)
            · exact ⟨hv, ne_of_lt hlt⟩
            · exact ⟨hv, ne_of_gt hgt⟩
        rw [hne, hunion, Finset.sum_union hdisj]
        congr 1
        · refine Finset.sum_congr rfl (fun v hv => ?_)
          have huv : u < v := (Finset.mem_filter.mp hv).2
          have hne' : u ≠ v := ne_of_lt huv
          have hle' : u ≤ v := le_of_lt huv
          simp only [f3, hne', hle', ↓reduceIte, hexp3]
        · refine Finset.sum_congr rfl (fun v hv => ?_)
          have hvu : v < u := (Finset.mem_filter.mp hv).2
          have hne' : u ≠ v := ne_of_gt hvu
          have hnotle : ¬ u ≤ v := not_le_of_gt hvu
          simp only [f3, hne', hnotle, ↓reduceIte, hexp3]
      have hgt_bound :
          ∑ v ∈ J.filter (fun v => u < v), Real.exp (lam0 * (singularFactor (v - u)) ^ 3) ≤
            ∑ d ∈ Finset.Ioc 0 (2 * k), Real.exp (lam0 * (singularFactor d) ^ 3) := by
        have hinj : Set.InjOn (fun v => v - u) (J.filter (fun v => u < v) : Set ℕ) := by
          intro v1 hv1 v2 hv2 heq
          dsimp only at heq
          have h1 : u < v1 := (Finset.mem_filter.mp hv1).2
          have h2 : u < v2 := (Finset.mem_filter.mp hv2).2
          omega
        have himg : (J.filter (fun v => u < v)).image (fun v => v - u) ⊆ Finset.Ioc 0 (2 * k) := by
          intro d hd
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hd
          have hvJ := (Finset.mem_filter.mp hv).1
          have huv := (Finset.mem_filter.mp hv).2
          have hv2 : v ≤ (k + 1) ^ 2 := (Finset.mem_Ioc.mp hvJ).2
          have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
          exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        rw [← Finset.sum_image (f := fun d => Real.exp (lam0 * (singularFactor d) ^ 3))
          (by intro v1 hv1 v2 hv2 heq; exact hinj hv1 hv2 heq)]
        exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => (Real.exp_pos _).le)
      have hlt_bound :
          ∑ v ∈ J.filter (fun v => v < u), Real.exp (lam0 * (singularFactor (u - v)) ^ 3) ≤
            ∑ d ∈ Finset.Ioc 0 (2 * k), Real.exp (lam0 * (singularFactor d) ^ 3) := by
        have hinj : Set.InjOn (fun v => u - v) (J.filter (fun v => v < u) : Set ℕ) := by
          intro v1 hv1 v2 hv2 heq
          dsimp only at heq
          have h1 : v1 < u := (Finset.mem_filter.mp hv1).2
          have h2 : v2 < u := (Finset.mem_filter.mp hv2).2
          omega
        have himg : (J.filter (fun v => v < u)).image (fun v => u - v) ⊆ Finset.Ioc 0 (2 * k) := by
          intro d hd
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hd
          have hvJ := (Finset.mem_filter.mp hv).1
          have hvu := (Finset.mem_filter.mp hv).2
          have hv1 : k ^ 2 < v := (Finset.mem_Ioc.mp hvJ).1
          have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
          exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        rw [← Finset.sum_image (f := fun d => Real.exp (lam0 * (singularFactor d) ^ 3))
          (by intro v1 hv1 v2 hv2 heq; exact hinj hv1 hv2 heq)]
        exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => (Real.exp_pos _).le)
      linarith
    calc (∑ u ∈ J, ∑ v ∈ J, f3 (u, v) ^ 3)
        ≤ ∑ _u ∈ J, (2 * Cexp * (2 * (k : ℝ) + 1)) := Finset.sum_le_sum hinner
      _ = (J.card : ℝ) * (2 * Cexp * (2 * (k : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 2 * Cexp * (2 * (k : ℝ) + 1) ^ 2 := by rw [hJcard]; ring
  have hS1_nn : 0 ≤ ∑ p ∈ J ×ˢ J, f1 p ^ 3 := Finset.sum_nonneg (fun _ _ => by positivity)
  have hS2_nn : 0 ≤ ∑ p ∈ J ×ˢ J, f2 p ^ 3 := Finset.sum_nonneg (fun _ _ => by positivity)
  have hS3_nn : 0 ≤ ∑ p ∈ J ×ˢ J, f3 p ^ 3 :=
    Finset.sum_nonneg (fun p _ => pow_nonneg (hf3_nn p) 3)
  have hcube : (∑ p ∈ J ×ˢ J, f1 p * f2 p * f3 p) ^ 3 ≤ (2 * Cexp * (2 * (k : ℝ) + 1) ^ 2) ^ 3 := by
    have hmul : (∑ p ∈ J ×ˢ J, f1 p ^ 3) * (∑ p ∈ J ×ˢ J, f2 p ^ 3) * (∑ p ∈ J ×ˢ J, f3 p ^ 3) ≤
        (Cexp * (2 * (k : ℝ) + 1) ^ 2) * (Cexp * (2 * (k : ℝ) + 1) ^ 2) *
          (2 * Cexp * (2 * (k : ℝ) + 1) ^ 2) := by
      refine mul_le_mul (mul_le_mul hS1_bound hS2_bound hS2_nn (by positivity)) hS3_bound hS3_nn (by positivity)
    have h28 : (Cexp * (2 * (k : ℝ) + 1) ^ 2) * (Cexp * (2 * (k : ℝ) + 1) ^ 2) *
          (2 * Cexp * (2 * (k : ℝ) + 1) ^ 2) ≤ (2 * Cexp * (2 * (k : ℝ) + 1) ^ 2) ^ 3 := by
      have hpos : 0 ≤ Cexp ^ 3 * (2 * (k : ℝ) + 1) ^ 6 := by positivity
      linarith
    exact le_trans hholder (le_trans hmul h28)
  have hroot := le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hcube
  exact le_trans hB_prod hroot

/-! ### Section 5: Tail Bound, Borel-Cantelli, and Almost-Sure Square Block Decay -/

private noncomputable def momentOrder (k : ℕ) : ℕ :=
  max 2 (Nat.ceil (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))))

private noncomputable def bernParam (K : ℝ) (p : ℕ) : Set.Icc (0 : ℝ) 1 :=
  Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one
    (K * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) / (p : ℝ))

set_option maxHeartbeats 1200000 in
private lemma ae_square_block_decay
    (hPart1 :
      ∃ c0 : ℝ, 0 < c0 ∧ ∃ C : ℝ, 0 < C ∧ ∃ K0 : ℕ, ∀ k : ℕ, K0 ≤ k →
        ((squareEvenWindow k \ dyadicGoodSet c0 k).card : ℝ) ≤
          C * ((2 * (k : ℝ) + 1) / (Real.log ((k ^ 2 : ℕ) : ℝ)) ^ 4))
    (hOverlap :
      ∃ C : ℝ, 0 < C ∧ ∃ K0 : ℕ, ∀ k : ℕ, K0 ≤ k →
        ∀ n1 ∈ squareEvenWindow k, ∀ n2 ∈ squareEvenWindow k, n1 ≠ n2 →
          let d := if n1 ≤ n2 then n2 - n1 else n1 - n2
          (∑ p ∈ candPrimes k n1 ∩ candPrimes k n2, rawWeight p) ≤
            C * (singularFactor n1 * singularFactor n2 * singularFactor d) *
              (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)))
    (hExpCube :
      ∀ lam : ℝ, 0 < lam →
        ∃ C : ℝ, 0 < C ∧ ∃ K0 : ℕ, ∀ k : ℕ, K0 ≤ k →
          ∀ a b : ℕ, 2 * k ≤ b - a → b ≤ (k + 1) ^ 2 →
            ∑ n ∈ Finset.Ioc a b, Real.exp (lam * (singularFactor n) ^ 3) ≤
              C * ((b - a : ℕ) : ℝ)) :
    ∃ (K : ℝ), (0 : ℝ) < K ∧
      ∀ᵐ (u : ℕ → Bool) ∂MeasureTheory.Measure.infinitePi (fun p =>
        ProbabilityTheory.bernoulliMeasure Bool.true Bool.false (bernParam K p)),
      ∃ (B : ℝ), (0 : ℝ) < B ∧ ∃ (K0 : ℕ),
        ∀ (k : ℕ), K0 ≤ k →
          let r := fun n : ℕ =>
            {p ∈ Finset.Icc (1 : ℕ) n | (Nat.Prime p ∧ u p = Bool.true) ∧ Nat.Prime (n - p)}.card
          ∑ n ∈ Finset.Ioc (k ^ 2) ((k + 1) ^ 2) with Even n, Real.exp (-(r n : ℝ)) ≤
            B * (2 * (k : ℝ) + 1) / Real.log ((k ^ 2 : ℕ) : ℝ) ^ 3 := by
  obtain ⟨c0, hc0, C1, hC1, K1, hP1⟩ := hPart1
  obtain ⟨Cov, hCov, K2, hOv⟩ := hOverlap
  let q : ℝ := 1 - Real.exp (-1)
  have hq_pos : 0 < q := by
    have h1 : Real.exp (-1 : ℝ) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    simp only [Real.exp_zero] at h1
    linarith
  have hq_le1 : q ≤ 1 := by
    have := Real.exp_pos (-1 : ℝ)
    linarith
  let K : ℝ := 10 / (q * c0)
  have hK_pos : 0 < K := by positivity
  have hqKc : q * K * c0 = 10 := by
    simp only [K]
    field_simp
  let lam0 : ℝ := 8 * K * Cov
  have hlam0_pos : 0 < lam0 := by positivity
  obtain ⟨Cexp, hCexp, K3, hExp⟩ := hExpCube lam0 hlam0_pos
  let Cpair : ℝ := max 1 (2 * Cexp)
  have hCpair_ge1 : 1 ≤ Cpair := le_max_left _ _
  have hCpair_ge2 : 2 * Cexp ≤ Cpair := le_max_right _ _
  let Lthr : ℝ := max 20 (max (12 * K) (max (8 * Real.exp 1 * Cpair) (16 * (Nat.factorial 11 : ℝ))))
  let Ktail : ℕ := max (max (max K1 K2) K3) (Nat.ceil (Real.exp Lthr) + 20)
  let P := MeasureTheory.Measure.infinitePi (fun p =>
    ProbabilityTheory.bernoulliMeasure Bool.true Bool.false (bernParam K p))
  have htail : ∀ k : ℕ, Ktail ≤ k →
      let z := (2 * (k : ℝ) + 1) / Real.log ((k ^ 2 : ℕ) : ℝ) ^ 3
      P {u : ℕ → Bool | z < ∑ n ∈ dyadicGoodSet c0 k,
        Real.exp (-(((candPrimes k n).filter (fun p => u p = Bool.true)).card : ℝ))} ≤
      ENNReal.ofReal (1 / (k : ℝ) ^ 2) := by
    intro k hk
    dsimp only
    have hk1 : K1 ≤ k := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hk
    have hk2 : K2 ≤ k := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hk
    have hk3 : K3 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
    have hk_big : Nat.ceil (Real.exp Lthr) + 20 ≤ k := le_trans (le_max_right _ _) hk
    have hk20 : 20 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hexp_le_k : Real.exp Lthr ≤ (k : ℝ) := by
      have h1 : Real.exp Lthr ≤ ((Nat.ceil (Real.exp Lthr) : ℕ) : ℝ) := Nat.le_ceil _
      have h2 : ((Nat.ceil (Real.exp Lthr) : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : Nat.ceil (Real.exp Lthr) ≤ k)
      exact le_trans h1 h2
    have hlogk_ge : Lthr ≤ Real.log (k : ℝ) := by
      have h1 := Real.log_le_log (Real.exp_pos Lthr) hexp_le_k
      rwa [Real.log_exp] at h1
    have hlogk_ge20 : 20 ≤ Real.log (k : ℝ) := le_trans (le_max_left _ _) hlogk_ge
    have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
    have hlogk_ge12K : 12 * K ≤ Real.log (k : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogk_ge
    have hlogk_ge8eC : 8 * Real.exp 1 * Cpair ≤ Real.log (k : ℝ) :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hlogk_ge
    have hlogk_ge16f : 16 * (Nat.factorial 11 : ℝ) ≤ Real.log (k : ℝ) :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hlogk_ge
    have hloglog_ge1 : 1 ≤ Real.log (Real.log (k : ℝ)) := by
      have h3 : (1 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
      have h20 : Real.log 3 ≤ Real.log (Real.log (k : ℝ)) :=
        Real.log_le_log (by norm_num) (by linarith)
      linarith
    have hloglog_pos : 0 < Real.log (Real.log (k : ℝ)) := by linarith
    have hloglog_le : Real.log (Real.log (k : ℝ)) ≤ Real.log (k : ℝ) / 2 := by
      have h1 : Real.log (Real.log (k : ℝ) / 2) ≤ Real.log (k : ℝ) / 2 - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
      have h2 : Real.log (Real.log (k : ℝ)) = Real.log (Real.log (k : ℝ) / 2) + Real.log 2 := by
        rw [← Real.log_mul (by linarith) (by norm_num)]
        congr 1
        ring
      have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      linarith
    have hlogk2 : Real.log ((k ^ 2 : ℕ) : ℝ) = 2 * Real.log (k : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
      ring
    let S : Finset ℕ := Finset.Icc k (k ^ 2 / 2)
    let W : Finset ℕ := dyadicGoodSet c0 k
    let r : ℕ := momentOrder k
    let z : ℝ := (2 * (k : ℝ) + 1) / Real.log ((k ^ 2 : ℕ) : ℝ) ^ 3
    have hz_eq : z = (2 * (k : ℝ) + 1) / (8 * Real.log (k : ℝ) ^ 3) := by
      simp only [z, hlogk2]
      ring
    have hz_pos : 0 < z := by
      rw [hz_eq]
      positivity
    have hr_ge2 : 2 ≤ r := le_max_left _ _
    have hr_ge1 : 1 ≤ r := by omega
    have hr_lb : Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) ≤ (r : ℝ) := by
      have h1 : Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) ≤
          ((Nat.ceil (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) : ℕ) : ℝ) := Nat.le_ceil _
      have h2 : ((Nat.ceil (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) : ℕ) : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast le_max_right 2 (Nat.ceil (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))))
      exact le_trans h1 h2
    have hratio_ge2 : 2 ≤ Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) := by
      rw [le_div_iff₀ hloglog_pos]
      linarith
    have hr_ub : (r : ℝ) ≤ 2 * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) := by
      have hceil_lt : ((Nat.ceil (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) : ℕ) : ℝ) <
          Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hmax_le : r ≤ Nat.ceil (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) := by
        refine max_le ?_ le_rfl
        have h2 : (2 : ℝ) ≤ ((Nat.ceil (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) : ℕ) : ℝ) :=
          le_trans hratio_ge2 (Nat.le_ceil _)
        exact_mod_cast h2
      have hr_le_ceil : (r : ℝ) ≤ ((Nat.ceil (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) : ℕ) : ℝ) := by
        exact_mod_cast hmax_le
      linarith
    have hr_le_2logk : (r : ℝ) ≤ 2 * Real.log (k : ℝ) := by
      have h1 : Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) ≤ Real.log (k : ℝ) :=
        div_le_self hlogk_pos.le hloglog_ge1
      linarith
    have hD_sub : ∀ n ∈ W, candPrimes k n ⊆ S := fun _ _ => Finset.filter_subset _ _
    have hbase := Conjectures.Cuts.Taskace6e0920f991fa2ec0ca46e (bernParam K) S W (candPrimes k) hD_sub r z hz_pos
    refine le_trans hbase (ENNReal.ofReal_le_ofReal ?_)
    have hdedup := tuple_moment_dedup (bernParam K) S W (candPrimes k) r hr_ge1
    have hw_eq : ∀ p ∈ S, (bernParam K p : ℝ) = K * rawWeight p := by
      intro p hp
      have hpk : k ≤ p := (Finset.mem_Icc.mp hp).1
      have hp3 : 3 ≤ p := by omega
      have hraw_nn : 0 ≤ rawWeight p := rawWeight_nonneg hp3
      have hraw_ub : rawWeight p ≤ 6 / Real.log (p : ℝ) := rawWeight_le_six_div_log hp3
      have hlogp_ge : Real.log (k : ℝ) ≤ Real.log (p : ℝ) :=
        Real.log_le_log hk_pos (by exact_mod_cast hpk)
      have hKw_le : K * rawWeight p ≤ 1 / 2 := by
        calc K * rawWeight p
            ≤ K * (6 / Real.log (p : ℝ)) := mul_le_mul_of_nonneg_left hraw_ub hK_pos.le
          _ ≤ K * (6 / Real.log (k : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ hK_pos.le
              exact div_le_div_of_nonneg_left (by norm_num) hlogk_pos hlogp_ge
          _ ≤ 1 / 2 := by
              rw [mul_div_assoc', div_le_iff₀ hlogk_pos]
              linarith
      have hval_eq : K * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) / (p : ℝ) = K * rawWeight p := by
        unfold rawWeight
        ring
      simp only [bernParam, hval_eq]
      exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨mul_nonneg hK_pos.le hraw_nn, by linarith⟩)
    have hw_le_half : ∀ p ∈ S, (bernParam K p : ℝ) ≤ 1 / 2 := by
      intro p hp
      rw [hw_eq p hp]
      have hpk : k ≤ p := (Finset.mem_Icc.mp hp).1
      have hp3 : 3 ≤ p := by omega
      have hraw_ub : rawWeight p ≤ 6 / Real.log (p : ℝ) := rawWeight_le_six_div_log hp3
      have hlogp_ge : Real.log (k : ℝ) ≤ Real.log (p : ℝ) :=
        Real.log_le_log hk_pos (by exact_mod_cast hpk)
      calc K * rawWeight p
          ≤ K * (6 / Real.log (p : ℝ)) := mul_le_mul_of_nonneg_left hraw_ub hK_pos.le
        _ ≤ K * (6 / Real.log (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hlogk_pos hlogp_ge) hK_pos.le
        _ ≤ 1 / 2 := by
            rw [mul_div_assoc', div_le_iff₀ hlogk_pos]
            linarith
    let α : ℕ → ℝ := fun n => ∏ p ∈ candPrimes k n, (1 - q * (bernParam K p : ℝ))
    let A : ℕ → ℕ → ℝ := fun u v =>
      if u = v then 0 else Real.exp (4 * ∑ p ∈ candPrimes k u ∩ candPrimes k v, (bernParam K p : ℝ))
    have hA_symm : ∀ u v, A u v = A v u := by
      intro u v
      by_cases huv : u = v
      · subst huv; simp [A]
      · have hvu : v ≠ u := Ne.symm huv
        simp [A, huv, hvu, Finset.inter_comm]
    have hA_nonneg : ∀ u v, 0 ≤ A u v := by
      intro u v
      dsimp only [A]
      split_ifs
      · exact le_rfl
      · exact (Real.exp_pos _).le
    have hα_nonneg : ∀ n ∈ W, 0 ≤ α n := by
      intro n hn
      refine Finset.prod_nonneg (fun p hp => ?_)
      have hpS : p ∈ S := hD_sub n hn hp
      have hw1 := hw_le_half p hpS
      have hw0 : 0 ≤ (bernParam K p : ℝ) := (bernParam K p).2.1
      nlinarith
    have hα_ub : ∀ n ∈ W, α n ≤ 1 / Real.log (k : ℝ) ^ 10 := by
      intro n hn
      have hgood : c0 * Real.log (Real.log (k : ℝ)) ≤ ∑ p ∈ candPrimes k n, rawWeight p :=
        (Finset.mem_filter.mp hn).2
      have h1 : α n ≤ ∏ p ∈ candPrimes k n, Real.exp (-(q * (bernParam K p : ℝ))) := by
        refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p _ => ?_)
        · have hw1 := hw_le_half p (hD_sub n hn hp)
          have hw0 : 0 ≤ (bernParam K p : ℝ) := (bernParam K p).2.1
          nlinarith
        · linarith [Real.add_one_le_exp (-(q * (bernParam K p : ℝ)))]
      have hsum_eq : ∑ p ∈ candPrimes k n, (-(q * (bernParam K p : ℝ))) =
          -(q * K * ∑ p ∈ candPrimes k n, rawWeight p) := by
        rw [Finset.sum_neg_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun p hp => ?_)
        rw [hw_eq p (hD_sub n hn hp)]
        ring
      have hexp_arg : -(q * K * ∑ p ∈ candPrimes k n, rawWeight p) ≤
          -((10 : ℕ) * Real.log (Real.log (k : ℝ))) := by
        have hmul : q * K * (c0 * Real.log (Real.log (k : ℝ))) ≤
            q * K * ∑ p ∈ candPrimes k n, rawWeight p :=
          mul_le_mul_of_nonneg_left hgood (mul_nonneg hq_pos.le hK_pos.le)
        have h10 : q * K * (c0 * Real.log (Real.log (k : ℝ))) =
            (10 : ℕ) * Real.log (Real.log (k : ℝ)) := by
          have : q * K * (c0 * Real.log (Real.log (k : ℝ))) =
              (q * K * c0) * Real.log (Real.log (k : ℝ)) := by ring
          rw [this, hqKc]
          norm_num
        linarith
      calc α n
          ≤ ∏ p ∈ candPrimes k n, Real.exp (-(q * (bernParam K p : ℝ))) := h1
        _ = Real.exp (∑ p ∈ candPrimes k n, (-(q * (bernParam K p : ℝ)))) := (Real.exp_sum _ _).symm
        _ = Real.exp (-(q * K * ∑ p ∈ candPrimes k n, rawWeight p)) := by rw [hsum_eq]
        _ ≤ Real.exp (-((10 : ℕ) * Real.log (Real.log (k : ℝ)))) := Real.exp_le_exp.mpr hexp_arg
        _ = 1 / Real.log (k : ℝ) ^ 10 := by
            rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hlogk_pos, one_div]
    let β : ℝ := 1 / Real.log (k : ℝ) ^ 10
    have hβ_nonneg : 0 ≤ β := by positivity
    let M : ℝ := (2 * (k : ℝ) + 1) * β
    have hM_nonneg : 0 ≤ M := by positivity
    have hW_card : (W.card : ℝ) ≤ 2 * (k : ℝ) + 1 := by
      have hWJ : W ⊆ Finset.Ioc (k ^ 2) ((k + 1) ^ 2) :=
        Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hcard : W.card ≤ (k + 1) ^ 2 - k ^ 2 := by
        have := Finset.card_le_card hWJ
        rwa [Nat.card_Ioc] at this
      have h2 : (k + 1) ^ 2 - k ^ 2 = 2 * k + 1 := by
        have : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
        omega
      rw [h2] at hcard
      have : (W.card : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      simpa [Nat.cast_add, Nat.cast_mul] using this
    have hS1_bound : ∑ u ∈ W, α u ≤ M := by
      calc ∑ u ∈ W, α u
          ≤ ∑ _u ∈ W, β := Finset.sum_le_sum (fun u hu => hα_ub u hu)
        _ = (W.card : ℝ) * β := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (k : ℝ) + 1) * β := mul_le_mul_of_nonneg_right hW_card hβ_nonneg
    have hS2_bound : ∀ m : ℕ, 1 ≤ m → m ≤ r →
        ∑ u ∈ W, ∑ v ∈ W, α u * α v * (A u v) ^ m ≤ Cpair * M ^ 2 := by
      intro m hm1 hmr
      have hB_diag : ∀ u, (A u u) ^ m = 0 := fun u => by
        simp only [A, ↓reduceIte, zero_pow (by omega : m ≠ 0)]
      have hB_le : ∀ u ∈ squareEvenWindow k, ∀ v ∈ squareEvenWindow k, u ≠ v →
          let d := if u ≤ v then v - u else u - v
          (A u v) ^ m ≤ Real.exp (lam0 * (singularFactor u * singularFactor v * singularFactor d)) := by
        intro u hu v hv huv
        dsimp only
        simp only [A, huv, ↓reduceIte]
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have hsum_w : ∑ p ∈ candPrimes k u ∩ candPrimes k v, (bernParam K p : ℝ) =
            K * ∑ p ∈ candPrimes k u ∩ candPrimes k v, rawWeight p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun p hp => ?_)
          have hpS : p ∈ S := (Finset.filter_subset _ _) (Finset.mem_inter.mp hp).1
          exact hw_eq p hpS
        rw [hsum_w]
        have hov := hOv k hk2 u hu v hv huv
        have hm_le : (m : ℝ) * (4 * K * Cov * (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ))) ≤ lam0 := by
          have hmr_r : (m : ℝ) ≤ 2 * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) :=
            le_trans (by exact_mod_cast hmr) hr_ub
          have hfac_nn : 0 ≤ 4 * K * Cov * (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) := by positivity
          calc (m : ℝ) * (4 * K * Cov * (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)))
              ≤ (2 * (Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))) *
                  (4 * K * Cov * (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ))) :=
                mul_le_mul_of_nonneg_right hmr_r hfac_nn
            _ = lam0 := by
                simp only [lam0]
                have hne1 : Real.log (k : ℝ) ≠ 0 := hlogk_pos.ne'
                have hne2 : Real.log (Real.log (k : ℝ)) ≠ 0 := hloglog_pos.ne'
                field_simp
                ring
        have hsf_nn : 0 ≤ singularFactor u * singularFactor v *
            singularFactor (if u ≤ v then v - u else u - v) :=
          mul_nonneg (mul_nonneg (singularFactor_nonneg u) (singularFactor_nonneg v))
            (singularFactor_nonneg _)
        calc (m : ℝ) * (4 * (K * ∑ p ∈ candPrimes k u ∩ candPrimes k v, rawWeight p))
            = (m : ℝ) * (4 * K) * ∑ p ∈ candPrimes k u ∩ candPrimes k v, rawWeight p := by ring
          _ ≤ (m : ℝ) * (4 * K) * (Cov * (singularFactor u * singularFactor v *
                singularFactor (if u ≤ v then v - u else u - v)) *
                (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hov (by positivity)
          _ = ((m : ℝ) * (4 * K * Cov * (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)))) *
                (singularFactor u * singularFactor v *
                  singularFactor (if u ≤ v then v - u else u - v)) := by ring
          _ ≤ lam0 * (singularFactor u * singularFactor v *
                singularFactor (if u ≤ v then v - u else u - v)) :=
              mul_le_mul_of_nonneg_right hm_le hsf_nn
      have hExp1 := hExp k hk3 (k ^ 2) ((k + 1) ^ 2) (by
        have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
        omega) le_rfl
      have hExp2 := hExp k hk3 0 (2 * k) (by omega) (by
        have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
        omega)
      have hpair := pair_sum_exp_bound lam0 Cexp hlam0_pos hCexp k hExp1 hExp2
        (fun u v => (A u v) ^ m) (fun u v => pow_nonneg (hA_nonneg u v) m)
        hB_diag hB_le W (Finset.filter_subset _ _)
      calc ∑ u ∈ W, ∑ v ∈ W, α u * α v * (A u v) ^ m
          ≤ ∑ u ∈ W, ∑ v ∈ W, β * β * (A u v) ^ m := by
            refine Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (fun v hv => ?_))
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (hA_nonneg u v) m)
            exact mul_le_mul (hα_ub u hu) (hα_ub v hv) (hα_nonneg v hv) hβ_nonneg
        _ = β ^ 2 * ∑ u ∈ W, ∑ v ∈ W, (A u v) ^ m := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun v _ => ?_)
            ring
        _ ≤ β ^ 2 * (2 * Cexp * (2 * (k : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hpair (sq_nonneg β)
        _ = (2 * Cexp) * M ^ 2 := by simp only [M]; ring
        _ ≤ Cpair * M ^ 2 := mul_le_mul_of_nonneg_right hCpair_ge2 (sq_nonneg M)
    have hterm_le : ∀ t ∈ Finset.Icc 1 r,
        ((r : ℝ) ^ (r - t) * Real.exp (t : ℝ)) *
          (∑ x ∈ injTuples W t, ∏ p ∈ S,
            (1 - (bernParam K p : ℝ) + (bernParam K p : ℝ) * Real.exp
              (-(((Finset.univ : Finset (Fin t)).filter (fun a => p ∈ candPrimes k (x a))).card : ℝ)))) ≤
          (1 / Real.log (k : ℝ) ^ 6) ^ r * z ^ r := by
      intro t ht
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have htr : t ≤ r := (Finset.mem_Icc.mp ht).2
      have hinj_le :
          (∑ x ∈ injTuples W t, ∏ p ∈ S,
            (1 - (bernParam K p : ℝ) + (bernParam K p : ℝ) * Real.exp
              (-(((Finset.univ : Finset (Fin t)).filter (fun a => p ∈ candPrimes k (x a))).card : ℝ)))) ≤
          (Cpair * M) ^ t := by
        calc _ ≤ ∑ x ∈ injTuples W t, (∏ a : Fin t, α (x a)) *
              ∏ e ∈ offDiagSym2 (Fin t), Sym2.lift ⟨A, hA_symm⟩ (Sym2.map (fun a => (x a : ℕ)) e) := by
              refine Finset.sum_le_sum (fun x hx => ?_)
              exact inj_tuple_prod_le S W (fun p => (bernParam K p : ℝ))
                (fun p => (bernParam K p).2.1) hw_le_half (candPrimes k) hD_sub
                t x (Finset.mem_filter.mp hx).2
          _ ≤ (Cpair * M) ^ t :=
              inj_tuple_sum_le W α hα_nonneg A hA_nonneg hA_symm M Cpair hM_nonneg
                hCpair_ge1 r hS1_bound hS2_bound t ht1 htr
      have hbase1 : (r : ℝ) / z ≤ 1 / Real.log (k : ℝ) ^ 6 := by
        rw [hz_eq, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hfac11 : Real.log (k : ℝ) ^ 11 / (Nat.factorial 11 : ℝ) ≤ (k : ℝ) := by
          have h1 := pow_div_factorial_le_exp hlogk_pos.le 11
          rwa [Real.exp_log hk_pos] at h1
        have h16 : 16 * Real.log (k : ℝ) ^ 10 ≤ (k : ℝ) := by
          have hfact_pos : (0 : ℝ) < (Nat.factorial 11 : ℝ) := by exact_mod_cast Nat.factorial_pos 11
          have h1 : 16 * Real.log (k : ℝ) ^ 10 ≤ Real.log (k : ℝ) ^ 11 / (Nat.factorial 11 : ℝ) := by
            rw [le_div_iff₀ hfact_pos]
            have hpow : Real.log (k : ℝ) ^ 11 = Real.log (k : ℝ) ^ 10 * Real.log (k : ℝ) := by ring
            rw [hpow]
            have hmul := mul_le_mul_of_nonneg_left hlogk_ge16f (pow_nonneg hlogk_pos.le 10)
            linarith
          exact le_trans h1 hfac11
        have hr_bound : (r : ℝ) * (8 * Real.log (k : ℝ) ^ 3) * Real.log (k : ℝ) ^ 6 ≤
            16 * Real.log (k : ℝ) ^ 10 := by
          have h1 : (r : ℝ) * (8 * Real.log (k : ℝ) ^ 3) * Real.log (k : ℝ) ^ 6 =
              (r : ℝ) * (8 * Real.log (k : ℝ) ^ 9) := by ring
          rw [h1]
          have h2 : (r : ℝ) * (8 * Real.log (k : ℝ) ^ 9) ≤ (2 * Real.log (k : ℝ)) * (8 * Real.log (k : ℝ) ^ 9) :=
            mul_le_mul_of_nonneg_right hr_le_2logk (by positivity)
          linarith
        linarith
      have hbase2 : (Real.exp 1 * Cpair * M) / z ≤ 1 / Real.log (k : ℝ) ^ 6 := by
        have hEq : (Real.exp 1 * Cpair * M) / z = (8 * Real.exp 1 * Cpair) / Real.log (k : ℝ) ^ 7 := by
          simp only [M, β, hz_eq]
          have hne1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
          have hne2 : Real.log (k : ℝ) ≠ 0 := hlogk_pos.ne'
          field_simp
        rw [hEq, div_le_div_iff₀ (by positivity) (by positivity)]
        have hpow : Real.log (k : ℝ) ^ 7 = Real.log (k : ℝ) ^ 6 * Real.log (k : ℝ) := by ring
        rw [hpow]
        have hmul := mul_le_mul_of_nonneg_right hlogk_ge8eC (pow_nonneg hlogk_pos.le 6)
        linarith
      have hdiv_le : ((r : ℝ) ^ (r - t) * Real.exp (t : ℝ) * (Cpair * M) ^ t) / z ^ r ≤
          (1 / Real.log (k : ℝ) ^ 6) ^ r := by
        have hsplit : ((r : ℝ) ^ (r - t) * Real.exp (t : ℝ) * (Cpair * M) ^ t) / z ^ r =
            ((r : ℝ) / z) ^ (r - t) * ((Real.exp 1 * Cpair * M) / z) ^ t := by
          have hexpt : Real.exp (t : ℝ) = (Real.exp 1) ^ t := by
            rw [← Real.exp_nat_mul, mul_one]
          have hz_split : z ^ r = z ^ (r - t) * z ^ t := by
            rw [← pow_add, Nat.sub_add_cancel htr]
          calc ((r : ℝ) ^ (r - t) * Real.exp (t : ℝ) * (Cpair * M) ^ t) / z ^ r
              = ((r : ℝ) ^ (r - t) * (Real.exp 1 * (Cpair * M)) ^ t) / (z ^ (r - t) * z ^ t) := by
                rw [hz_split, hexpt, mul_pow]
                ring
            _ = ((r : ℝ) ^ (r - t) / z ^ (r - t)) * ((Real.exp 1 * (Cpair * M)) ^ t / z ^ t) := by
                ring
            _ = ((r : ℝ) / z) ^ (r - t) * ((Real.exp 1 * Cpair * M) / z) ^ t := by
                rw [← div_pow, ← div_pow, mul_assoc]
        rw [hsplit]
        calc ((r : ℝ) / z) ^ (r - t) * ((Real.exp 1 * Cpair * M) / z) ^ t
            ≤ (1 / Real.log (k : ℝ) ^ 6) ^ (r - t) * (1 / Real.log (k : ℝ) ^ 6) ^ t :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hbase1 _)
                (pow_le_pow_left₀ (by positivity) hbase2 _) (by positivity) (by positivity)
          _ = (1 / Real.log (k : ℝ) ^ 6) ^ r := by
              rw [← pow_add, Nat.sub_add_cancel htr]
      calc ((r : ℝ) ^ (r - t) * Real.exp (t : ℝ)) *
              (∑ x ∈ injTuples W t, ∏ p ∈ S,
                (1 - (bernParam K p : ℝ) + (bernParam K p : ℝ) * Real.exp
                  (-(((Finset.univ : Finset (Fin t)).filter (fun a => p ∈ candPrimes k (x a))).card : ℝ))))
          ≤ ((r : ℝ) ^ (r - t) * Real.exp (t : ℝ)) * (Cpair * M) ^ t :=
            mul_le_mul_of_nonneg_left hinj_le (by positivity)
        _ = ((r : ℝ) ^ (r - t) * Real.exp (t : ℝ) * (Cpair * M) ^ t) / z ^ r * z ^ r := by
            have hzne : z ^ r ≠ 0 := (pow_pos hz_pos r).ne'
            field_simp
        _ ≤ (1 / Real.log (k : ℝ) ^ 6) ^ r * z ^ r :=
            mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg hz_pos.le r)
    have hpow6 : (1 / Real.log (k : ℝ) ^ 6) ^ r ≤ 1 / (k : ℝ) ^ 6 := by
      have h1 : (1 / Real.log (k : ℝ) ^ 6) ^ r = Real.exp (-((r : ℝ) * (6 * Real.log (Real.log (k : ℝ))))) := by
        calc (1 / Real.log (k : ℝ) ^ 6) ^ r
            = ((Real.exp (Real.log (Real.log (k : ℝ)))) ^ 6)⁻¹ ^ r := by
              rw [Real.exp_log hlogk_pos, one_div]
          _ = Real.exp (-((r : ℝ) * (6 * Real.log (Real.log (k : ℝ))))) := by
              rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_nat_mul]
              congr 1
              ring
      have h2 : 1 / (k : ℝ) ^ 6 = Real.exp (-(6 * Real.log (k : ℝ))) := by
        calc 1 / (k : ℝ) ^ 6
            = ((Real.exp (Real.log (k : ℝ))) ^ 6)⁻¹ := by
              rw [Real.exp_log hk_pos, one_div]
          _ = Real.exp (-(6 * Real.log (k : ℝ))) := by
              rw [← Real.exp_nat_mul, ← Real.exp_neg]
              norm_num
      rw [h1, h2]
      refine Real.exp_le_exp.mpr ?_
      have hmul : 6 * Real.log (k : ℝ) ≤ (r : ℝ) * (6 * Real.log (Real.log (k : ℝ))) := by
        have h3 := (div_le_iff₀ hloglog_pos).mp hr_lb
        linarith
      linarith
    have hr_le_k4 : (r : ℝ) ≤ (k : ℝ) ^ 4 := by
      have hlog_le : Real.log (k : ℝ) ≤ (k : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hk_pos]
      have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      have hk_pow : 2 * (k : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith [sq_nonneg ((k : ℝ) - 2)]
      linarith
    have hsum_le :
        (∑ v : Fin r → ↥W, ∏ p ∈ S,
          (1 - (bernParam K p : ℝ) + (bernParam K p : ℝ) * Real.exp
            (-(∑ j : Fin r, if p ∈ candPrimes k (v j) then (1 : ℝ) else 0)))) / z ^ r ≤
        1 / (k : ℝ) ^ 2 := by
      rw [div_le_iff₀ (pow_pos hz_pos r)]
      calc (∑ v : Fin r → ↥W, ∏ p ∈ S,
              (1 - (bernParam K p : ℝ) + (bernParam K p : ℝ) * Real.exp
                (-(∑ j : Fin r, if p ∈ candPrimes k (v j) then (1 : ℝ) else 0))))
          ≤ ∑ t ∈ Finset.Icc 1 r,
              ((r : ℝ) ^ (r - t) * Real.exp (t : ℝ)) *
                ∑ x ∈ injTuples W t, ∏ p ∈ S,
                  (1 - (bernParam K p : ℝ) + (bernParam K p : ℝ) * Real.exp
                    (-(((Finset.univ : Finset (Fin t)).filter (fun a => p ∈ candPrimes k (x a))).card : ℝ))) :=
            hdedup
        _ ≤ ∑ _t ∈ Finset.Icc 1 r, ((1 / Real.log (k : ℝ) ^ 6) ^ r * z ^ r) :=
            Finset.sum_le_sum hterm_le
        _ = (r : ℝ) * ((1 / Real.log (k : ℝ) ^ 6) ^ r * z ^ r) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ (k : ℝ) ^ 4 * ((1 / (k : ℝ) ^ 6) * z ^ r) := by
            refine mul_le_mul hr_le_k4 (mul_le_mul_of_nonneg_right hpow6 (pow_nonneg hz_pos.le r))
              (by positivity) (by positivity)
        _ = 1 / (k : ℝ) ^ 2 * z ^ r := by
            have hne : (k : ℝ) ≠ 0 := hk_pos.ne'
            field_simp
    exact hsum_le
  let badEv : ℕ → Set (ℕ → Bool) := fun k =>
    if Ktail ≤ k then
      {u : ℕ → Bool | (2 * (k : ℝ) + 1) / Real.log ((k ^ 2 : ℕ) : ℝ) ^ 3 <
        ∑ n ∈ dyadicGoodSet c0 k,
          Real.exp (-(((candPrimes k n).filter (fun p => u p = Bool.true)).card : ℝ))}
    else ∅
  have hbad_le : ∀ k : ℕ, P (badEv k) ≤ ENNReal.ofReal (1 / (k : ℝ) ^ 2) := by
    intro k
    by_cases hk : Ktail ≤ k
    · simp only [badEv, hk, ↓reduceIte]
      exact htail k hk
    · simp only [badEv, hk, ↓reduceIte, measure_empty]
      exact zero_le
  have hsummable : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  have hsum_ne_top : ∑' k, P (badEv k) ≠ ⊤ := by
    have h1 : ∑' k : ℕ, P (badEv k) ≤ ∑' k : ℕ, ENNReal.ofReal (1 / (k : ℝ) ^ 2) := tsum_le_tsum hbad_le
    have h2 : ∑' k : ℕ, ENNReal.ofReal (1 / (k : ℝ) ^ 2) < ∞ := Summable.tsum_ofReal_lt_top hsummable
    exact (lt_of_le_of_lt h1 h2).ne
  have hbc : P (Filter.limsup badEv Filter.atTop) = 0 :=
    MeasureTheory.measure_limsup_atTop_eq_zero hsum_ne_top
  refine ⟨K, hK_pos, ?_⟩
  rw [ae_iff]
  refine measure_mono_null ?_ hbc
  intro u hu
  by_contra hlim
  have hgood : ∃ N, ∀ k ≥ N, u ∉ badEv k := by
    rw [← Filter.eventually_atTop, ← Filter.not_frequently,
      ← Filter.mem_limsup_iff_frequently_mem]
    exact hlim
  obtain ⟨N, hN⟩ := hgood
  refine hu ⟨1 + C1, by positivity, max N (max Ktail (max K1 3)), fun k hk => ?_⟩
  have hkN : N ≤ k := le_trans (le_max_left _ _) hk
  have hkT : Ktail ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk1 : K1 ≤ k := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hk
  have hk3 : 3 ≤ k := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hk
  have hnotbad : ∑ n ∈ dyadicGoodSet c0 k,
      Real.exp (-(((candPrimes k n).filter (fun p => u p = Bool.true)).card : ℝ)) ≤
      (2 * (k : ℝ) + 1) / Real.log ((k ^ 2 : ℕ) : ℝ) ^ 3 := by
    have h := hN k hkN
    simp only [badEv, hkT, ↓reduceIte, Set.mem_ofPred_eq] at h
    exact le_of_not_gt h
  have hbad_card := hP1 k hk1
  have hlogk2_ge1 : 1 ≤ Real.log ((k ^ 2 : ℕ) : ℝ) := by
    have h3 : (1 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
    have h9 : (3 : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) := by
      have : 3 ≤ k ^ 2 := by nlinarith only [hk3]
      exact_mod_cast this
    linarith [Real.log_le_log (by norm_num) h9]
  have hbad_le3 : ((squareEvenWindow k \ dyadicGoodSet c0 k).card : ℝ) ≤
      C1 * (2 * (k : ℝ) + 1) / Real.log ((k ^ 2 : ℕ) : ℝ) ^ 3 := by
    have hpow : Real.log ((k ^ 2 : ℕ) : ℝ) ^ 3 ≤ Real.log ((k ^ 2 : ℕ) : ℝ) ^ 4 :=
      pow_le_pow_right₀ hlogk2_ge1 (by norm_num : 3 ≤ 4)
    calc ((squareEvenWindow k \ dyadicGoodSet c0 k).card : ℝ)
        ≤ C1 * ((2 * (k : ℝ) + 1) / Real.log ((k ^ 2 : ℕ) : ℝ) ^ 4) := hbad_card
      _ = C1 * (2 * (k : ℝ) + 1) / Real.log ((k ^ 2 : ℕ) : ℝ) ^ 4 := by ring
      _ ≤ C1 * (2 * (k : ℝ) + 1) / Real.log ((k ^ 2 : ℕ) : ℝ) ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  dsimp only
  let rfull : ℕ → ℕ := fun n =>
    {p ∈ Finset.Icc 1 n | (Nat.Prime p ∧ u p = Bool.true) ∧ Nat.Prime (n - p)}.card
  change ∑ n ∈ squareEvenWindow k, Real.exp (-(rfull n : ℝ)) ≤ _
  have hsub_G : dyadicGoodSet c0 k ⊆ squareEvenWindow k := Finset.filter_subset _ _
  rw [← Finset.sum_sdiff hsub_G]
  have hG_le : ∑ n ∈ dyadicGoodSet c0 k, Real.exp (-(rfull n : ℝ)) ≤
      ∑ n ∈ dyadicGoodSet c0 k,
        Real.exp (-(((candPrimes k n).filter (fun p => u p = Bool.true)).card : ℝ)) := by
    refine Finset.sum_le_sum (fun n hn => ?_)
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hnW : n ∈ squareEvenWindow k := hsub_G hn
    have hnk2 : k ^ 2 < n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hnW).1).1
    have hsub_p : (candPrimes k n).filter (fun p => u p = Bool.true) ⊆
        {p ∈ Finset.Icc 1 n | (Nat.Prime p ∧ u p = Bool.true) ∧ Nat.Prime (n - p)} := by
      intro p hp
      obtain ⟨hpc, hpu⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpI, hpp, hpnp⟩ := Finset.mem_filter.mp hpc
      obtain ⟨hpk, hpk2⟩ := Finset.mem_Icc.mp hpI
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ⟨hpp, hpu⟩, hpnp⟩
      have : k ^ 2 / 2 ≤ k ^ 2 := Nat.div_le_self _ _
      omega
    exact_mod_cast Finset.card_le_card hsub_p
  have hdiff_le : ∑ n ∈ squareEvenWindow k \ dyadicGoodSet c0 k, Real.exp (-(rfull n : ℝ)) ≤
      ((squareEvenWindow k \ dyadicGoodSet c0 k).card : ℝ) := by
    calc ∑ n ∈ squareEvenWindow k \ dyadicGoodSet c0 k, Real.exp (-(rfull n : ℝ))
        ≤ ∑ _n ∈ squareEvenWindow k \ dyadicGoodSet c0 k, (1 : ℝ) :=
          Finset.sum_le_sum (fun n _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _)))
      _ = ((squareEvenWindow k \ dyadicGoodSet c0 k).card : ℝ) := by simp
  have hcomb : ((2 * (k : ℝ) + 1) / Real.log ((k ^ 2 : ℕ) : ℝ) ^ 3) +
      (C1 * (2 * (k : ℝ) + 1) / Real.log ((k ^ 2 : ℕ) : ℝ) ^ 3) =
      (1 + C1) * (2 * (k : ℝ) + 1) / Real.log ((k ^ 2 : ℕ) : ℝ) ^ 3 := by ring
  linarith

/-! ### Section 6: Square-Block to Sliding-Window Transfer and Final Assembly -/

private lemma sum_Ioc_squares_eq (f : ℕ → ℝ) :
    ∀ (k1 k2 : ℕ), k1 ≤ k2 →
      ∑ k ∈ Finset.Icc k1 k2, ∑ n ∈ Finset.Ioc (k ^ 2) ((k + 1) ^ 2), f n =
        ∑ n ∈ Finset.Ioc (k1 ^ 2) ((k2 + 1) ^ 2), f n := by
  intro k1 k2 hk
  induction k2, hk using Nat.le_induction with
  | base =>
    simp
  | succ k2 hk ih =>
    have hIcc : Finset.Icc k1 (k2 + 1) = insert (k2 + 1) (Finset.Icc k1 k2) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k2 + 1 ∉ Finset.Icc k1 k2 := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    have hdisj : Disjoint (Finset.Ioc (k1 ^ 2) ((k2 + 1) ^ 2))
        (Finset.Ioc ((k2 + 1) ^ 2) ((k2 + 1 + 1) ^ 2)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_Ioc.mp hx1).2
      have h2 := (Finset.mem_Ioc.mp hx2).1
      omega
    have hunion : Finset.Ioc (k1 ^ 2) ((k2 + 1 + 1) ^ 2) =
        Finset.Ioc (k1 ^ 2) ((k2 + 1) ^ 2) ∪ Finset.Ioc ((k2 + 1) ^ 2) ((k2 + 1 + 1) ^ 2) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_union]
      have hle1 : k1 ^ 2 ≤ (k2 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hle2 : (k2 + 1) ^ 2 ≤ (k2 + 1 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    rw [hunion, Finset.sum_union hdisj, add_comm]

private lemma square_blocks_to_sliding_window
    (f : ℕ → ℝ) (B : ℝ) (K0 : ℕ)
    (hf_nonneg : ∀ n : ℕ, 0 ≤ f n) (hB : 0 < B)
    (hblocks : ∀ k : ℕ, K0 ≤ k →
      ∑ n ∈ Finset.Ioc (k ^ 2) ((k + 1) ^ 2), f n ≤
        B * (2 * (k : ℝ) + 1) / Real.log ((k ^ 2 : ℕ) : ℝ) ^ 3) :
    ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ H : ℕ, X ≤ H ^ 2 → H ≤ X →
      ∑ n ∈ Finset.Ioc X (X + H), f n ≤
        (80 * B) * (H : ℝ) / Real.log (X : ℝ) ^ 3 := by
  refine ⟨max (K0 ^ 2) 16, ?_⟩
  intro X hX H hXH hHX
  have hXK0 : K0 ^ 2 ≤ X := le_trans (le_max_left _ _) hX
  have hX16 : 16 ≤ X := le_trans (le_max_right _ _) hX
  let k1 : ℕ := Nat.sqrt X
  let k2 : ℕ := Nat.sqrt (X + H)
  have hk1_sq : k1 ^ 2 ≤ X := by simpa [sq] using Nat.sqrt_le X
  have hk1_lt : X < (k1 + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt X
  have hk2_sq : k2 ^ 2 ≤ X + H := by simpa [sq] using Nat.sqrt_le (X + H)
  have hk2_lt : X + H < (k2 + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (X + H)
  have hk12 : k1 ≤ k2 := Nat.sqrt_le_sqrt (Nat.le_add_right X H)
  have hk1_geK0 : K0 ≤ k1 := by
    have := Nat.sqrt_le_sqrt hXK0
    simpa [Nat.sqrt_eq] using this
  have hk1_ge4 : 4 ≤ k1 := Nat.le_sqrt.mpr (by omega)
  have hH_ge4 : 4 ≤ H := by
    by_contra hlt
    have : H ^ 2 ≤ 9 := by nlinarith only [hlt]
    omega
  have hk1_leH : k1 ≤ H := by
    have hsq : k1 ^ 2 ≤ H ^ 2 := le_trans hk1_sq hXH
    nlinarith only [hsq]
  have hk2_le2H : k2 ≤ 2 * H := by
    have hsq : k2 ^ 2 ≤ (2 * H) ^ 2 := by nlinarith only [hk2_sq, hHX, hXH]
    nlinarith only [hsq]
  have hsub : Finset.Ioc X (X + H) ⊆ Finset.Ioc (k1 ^ 2) ((k2 + 1) ^ 2) := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hk1_sq h1, lt_of_le_of_lt h2 hk2_lt |>.le⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlogk1_pos : 0 < Real.log ((k1 ^ 2 : ℕ) : ℝ) := by
    refine Real.log_pos ?_
    have : 1 < k1 ^ 2 := by nlinarith only [hk1_ge4]
    exact_mod_cast this
  have hlog_cmp : Real.log (X : ℝ) ≤ 2 * Real.log ((k1 ^ 2 : ℕ) : ℝ) := by
    have hX_le : X ≤ (k1 ^ 2) ^ 2 := by
      have h0 : k1 + 1 ≤ k1 ^ 2 := by nlinarith only [hk1_ge4]
      have h1 : (k1 + 1) ^ 2 ≤ (k1 ^ 2) ^ 2 := Nat.pow_le_pow_left h0 2
      exact le_trans hk1_lt.le h1
    have h1 : Real.log (X : ℝ) ≤ Real.log ((((k1 ^ 2) ^ 2 : ℕ) : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) (by exact_mod_cast hX_le)
    rw [Nat.cast_pow, Real.log_pow] at h1
    simpa using h1
  have hlen : ∑ k ∈ Finset.Icc k1 k2, (2 * (k : ℝ) + 1) ≤ 8 * (H : ℝ) := by
    have htele : ∀ a b : ℕ, a ≤ b →
        ∑ k ∈ Finset.Icc a b, (2 * (k : ℝ) + 1) =
          (((b + 1) ^ 2 : ℕ) : ℝ) - ((a ^ 2 : ℕ) : ℝ) := by
      intro a b hab
      have h1 : ∀ k : ℕ, (2 * (k : ℝ) + 1) =
          (((k + 1) ^ 2 : ℕ) : ℝ) - ((k ^ 2 : ℕ) : ℝ) := by
        intro k
        push_cast
        ring
      simp_rw [h1]
      clear h1
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ b hb ih =>
        have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotmem : b + 1 ∉ Finset.Icc a b := by
          simp only [Finset.mem_Icc]
          omega
        rw [hIcc, Finset.sum_insert hnotmem, ih]
        ring
    rw [htele k1 k2 hk12]
    have hnat : (k2 + 1) ^ 2 - k1 ^ 2 ≤ 8 * H := by
      have h1 : k2 ^ 2 + 2 * k2 + 1 = (k2 + 1) ^ 2 := by ring
      have h2 : k1 ^ 2 + 2 * k1 + 1 = (k1 + 1) ^ 2 := by ring
      omega
    have hle_sq : k1 ^ 2 ≤ (k2 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hcast : (((k2 + 1) ^ 2 : ℕ) : ℝ) - ((k1 ^ 2 : ℕ) : ℝ) =
        ((((k2 + 1) ^ 2 - k1 ^ 2 : ℕ) : ℝ)) := (Nat.cast_sub hle_sq).symm
    rw [hcast]
    have : ((((k2 + 1) ^ 2 - k1 ^ 2 : ℕ) : ℝ)) ≤ ((8 * H : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_mul] using this
  calc ∑ n ∈ Finset.Ioc X (X + H), f n
      ≤ ∑ n ∈ Finset.Ioc (k1 ^ 2) ((k2 + 1) ^ 2), f n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf_nonneg n)
    _ = ∑ k ∈ Finset.Icc k1 k2, ∑ n ∈ Finset.Ioc (k ^ 2) ((k + 1) ^ 2), f n :=
        (sum_Ioc_squares_eq f k1 k2 hk12).symm
    _ ≤ ∑ k ∈ Finset.Icc k1 k2,
          B * (2 * (k : ℝ) + 1) / Real.log ((k ^ 2 : ℕ) : ℝ) ^ 3 :=
        Finset.sum_le_sum (fun k hk => hblocks k (le_trans hk1_geK0 (Finset.mem_Icc.mp hk).1))
    _ ≤ ∑ k ∈ Finset.Icc k1 k2,
          B * (2 * (k : ℝ) + 1) / (Real.log (X : ℝ) / 2) ^ 3 := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        have hk1k : k1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hlog_le : Real.log (X : ℝ) / 2 ≤ Real.log ((k ^ 2 : ℕ) : ℝ) := by
          have hk_sq_le : ((k1 ^ 2 : ℕ) : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) := by
            exact_mod_cast Nat.pow_le_pow_left hk1k 2
          have h1 : Real.log ((k1 ^ 2 : ℕ) : ℝ) ≤ Real.log ((k ^ 2 : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by nlinarith : 0 < k1 ^ 2)) hk_sq_le
          linarith
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact pow_le_pow_left₀ (by positivity) hlog_le 3
    _ = (8 * B / Real.log (X : ℝ) ^ 3) * ∑ k ∈ Finset.Icc k1 k2, (2 * (k : ℝ) + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        ring
    _ ≤ (8 * B / Real.log (X : ℝ) ^ 3) * (8 * (H : ℝ)) :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
    _ ≤ (80 * B) * (H : ℝ) / Real.log (X : ℝ) ^ 3 := by
        have hpos : 0 ≤ B * (H : ℝ) / Real.log (X : ℝ) ^ 3 := by positivity
        have h1 : (8 * B / Real.log (X : ℝ) ^ 3) * (8 * (H : ℝ)) =
            64 * (B * (H : ℝ) / Real.log (X : ℝ) ^ 3) := by ring
        have h2 : (80 * B) * (H : ℝ) / Real.log (X : ℝ) ^ 3 =
            80 * (B * (H : ℝ) / Real.log (X : ℝ) ^ 3) := by ring
        rw [h1, h2]
        linarith

theorem final_of_parts
    (hPart1 :
      ∃ c0 : ℝ, 0 < c0 ∧ ∃ C : ℝ, 0 < C ∧ ∃ K0 : ℕ, ∀ k : ℕ, K0 ≤ k →
        ((squareEvenWindow k \ dyadicGoodSet c0 k).card : ℝ) ≤
          C * ((2 * (k : ℝ) + 1) / (Real.log ((k ^ 2 : ℕ) : ℝ)) ^ 4))
    (hOverlap :
      ∃ C : ℝ, 0 < C ∧ ∃ K0 : ℕ, ∀ k : ℕ, K0 ≤ k →
        ∀ n1 ∈ squareEvenWindow k, ∀ n2 ∈ squareEvenWindow k, n1 ≠ n2 →
          let d := if n1 ≤ n2 then n2 - n1 else n1 - n2
          (∑ p ∈ candPrimes k n1 ∩ candPrimes k n2, rawWeight p) ≤
            C * (singularFactor n1 * singularFactor n2 * singularFactor d) *
              (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)))
    (hExpCube :
      ∀ lam : ℝ, 0 < lam →
        ∃ C : ℝ, 0 < C ∧ ∃ K0 : ℕ, ∀ k : ℕ, K0 ≤ k →
          ∀ a b : ℕ, 2 * k ≤ b - a → b ≤ (k + 1) ^ 2 →
            ∑ n ∈ Finset.Ioc a b, Real.exp (lam * (singularFactor n) ^ 3) ≤
              C * ((b - a : ℕ) : ℝ)) :
    (have x1 : (ℕ → Bool) → ℕ → ℕ := fun (x1 : ℕ → Bool) (x2 : ℕ) => {x3 ∈ Finset.Icc (1 : ℕ) x2 | x1 x3 = Bool.true ∧ Nat.Prime (x2 - x3)}.card; have x2 : (ℕ → Bool) → ℕ → ℕ → ℝ → ℕ := fun (x2 : ℕ → Bool) (x3 x4 : ℕ) (x5 : ℝ) => {x6 ∈ Finset.Ioc x3 (x3 + x4) | Even x6 ∧ ↑(x1 x2 x6) < x5}.card; ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 : ℕ), ∃ (x7 : ℕ → Bool), (∀ (x8 : ℕ), x7 x8 = Bool.true → x8 ≤ (2 : ℕ) * x6 ∧ Nat.Prime x8) ∧ ∀ (x8 : ℕ), x5 ≤ x8 → x8 ≤ x6 → ↑{x11 ∈ Finset.Icc (1 : ℕ) x8 | x7 x11 = Bool.true}.card ≤ x3 * Real.log ↑x8 * Real.log (Real.log ↑x8) ∧ ∀ (x11 : ℕ), x8 ≤ x11 ^ (2 : ℕ) → x11 ≤ x8 → ↑(x2 x7 x8 x11 (x4 * Real.log (Real.log ↑x8))) ≤ x3 * ↑x11 / Real.log ↑x8 ^ (2 : ℕ)) := by
  classical
  obtain ⟨K, hK, hBlocksAE⟩ := ae_square_block_decay hPart1 hOverlap hExpCube
  have hWindowAE :
      ∀ᵐ (u : ℕ → Bool) ∂MeasureTheory.Measure.infinitePi (fun p =>
        ProbabilityTheory.bernoulliMeasure Bool.true Bool.false (bernParam K p)),
      ∃ (A : ℝ), (0 : ℝ) < A ∧ ∃ (U : ℕ),
        ∀ (X : ℕ), U ≤ X → ∀ (H : ℕ), X ≤ H ^ 2 → H ≤ X →
          let r := fun n : ℕ =>
            {p ∈ Finset.Icc 1 n | (Nat.Prime p ∧ u p = Bool.true) ∧ Nat.Prime (n - p)}.card
          ∑ n ∈ Finset.Ioc X (X + H) with Even n, Real.exp (-(r n : ℝ)) ≤
            A * (H : ℝ) / Real.log (X : ℝ) ^ 3 := by
    filter_upwards [hBlocksAE] with u hu
    obtain ⟨B, hB, K0, hK0⟩ := hu
    let r : ℕ → ℕ := fun n =>
      {p ∈ Finset.Icc 1 n | (Nat.Prime p ∧ u p = Bool.true) ∧ Nat.Prime (n - p)}.card
    let f : ℕ → ℝ := fun n => if Even n then Real.exp (-(r n : ℝ)) else 0
    have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n => by
      dsimp only [f]
      split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
    have hf_blocks : ∀ k : ℕ, K0 ≤ k →
        ∑ n ∈ Finset.Ioc (k ^ 2) ((k + 1) ^ 2), f n ≤
          B * (2 * (k : ℝ) + 1) / Real.log ((k ^ 2 : ℕ) : ℝ) ^ 3 := by
      intro k hk
      have hsum : ∑ n ∈ Finset.Ioc (k ^ 2) ((k + 1) ^ 2), f n =
          ∑ n ∈ Finset.Ioc (k ^ 2) ((k + 1) ^ 2) with Even n, Real.exp (-(r n : ℝ)) := by
        rw [Finset.sum_filter]
      rw [hsum]
      exact hK0 k hk
    obtain ⟨U, hU⟩ := square_blocks_to_sliding_window f B K0 hf_nn hB hf_blocks
    refine ⟨80 * B, by positivity, U, ?_⟩
    intro X hXU H hXH hHX
    have hwin : ∑ n ∈ Finset.Ioc X (X + H) with Even n, Real.exp (-(r n : ℝ)) =
        ∑ n ∈ Finset.Ioc X (X + H), f n := by
      rw [Finset.sum_filter]
    dsimp only
    change ∑ n ∈ Finset.Ioc X (X + H) with Even n, Real.exp (-(r n : ℝ)) ≤ _
    rw [hwin]
    exact hU X hXU H hXH hHX
  have hBudgetAE := Conjectures.Cuts.Task24217a10f3a81339c35d7d37 K hK
  obtain ⟨u, ⟨C, hC, T, hcost⟩, ⟨A, hA, U, hsum⟩⟩ := (hBudgetAE.and hWindowAE).exists
  dsimp only
  refine ⟨max C A, 1, lt_of_lt_of_le hC (le_max_left _ _), zero_lt_one, max 2 (max T U), ?_⟩
  intro x6
  let x7 : ℕ → Bool := fun p => if p ≤ 2 * x6 ∧ Nat.Prime p then u p else Bool.false
  refine ⟨x7, ?_, ?_⟩
  · intro p hp
    dsimp only [x7] at hp
    by_cases h : p ≤ 2 * x6 ∧ Nat.Prime p
    · exact h
    · simp only [h, ↓reduceIte] at hp
      exact absurd hp (by decide)
  · intro X hX hXx6
    have h2 : 2 ≤ X := le_trans (le_max_left _ _) hX
    have hTU : max T U ≤ X := le_trans (le_max_right _ _) hX
    have hL : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    constructor
    · have hc := hcost X (le_trans (le_max_left _ _) hTU)
      have hprod : 0 ≤ Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)) := by
        by_contra hneg
        push Not at hneg
        have h1 := mul_neg_of_pos_of_neg hC hneg
        rw [← mul_assoc] at h1
        exact (not_lt_of_ge (le_trans (by positivity) hc)) h1
      have hfilt : {p ∈ Finset.Icc 1 X | x7 p = Bool.true} =
          {p ∈ Finset.Icc 1 X | Nat.Prime p ∧ u p = Bool.true} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_Icc, x7]
        constructor
        · rintro ⟨⟨hp1, hpX⟩, htrue⟩
          have hp2x6 : p ≤ 2 * x6 := by omega
          by_cases hpr : Nat.Prime p
          · simp only [hp2x6, hpr, and_self, ↓reduceIte] at htrue
            exact ⟨⟨hp1, hpX⟩, hpr, htrue⟩
          · simp only [hpr, and_false, ↓reduceIte] at htrue
            exact absurd htrue (by decide)
        · rintro ⟨⟨hp1, hpX⟩, hpr, htrue⟩
          have hp2x6 : p ≤ 2 * x6 := by omega
          simp only [hp2x6, hpr, and_self, ↓reduceIte]
          exact ⟨⟨hp1, hpX⟩, htrue⟩
      rw [hfilt]
      calc ({p ∈ Finset.Icc 1 X | Nat.Prime p ∧ u p = Bool.true}.card : ℝ)
          ≤ C * Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)) := hc
        _ = C * (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by ring
        _ ≤ max C A * (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) :=
            mul_le_mul_of_nonneg_right (le_max_left C A) hprod
        _ = max C A * Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)) := by ring
    · intro H hlow hhigh
      let r : ℕ → ℕ := fun n =>
        {p ∈ Finset.Icc 1 n | (Nat.Prime p ∧ u p = Bool.true) ∧ Nat.Prime (n - p)}.card
      let evenWindow := (Finset.Ioc X (X + H)).filter Even
      let bad := (Finset.Ioc X (X + H)).filter
        (fun n => Even n ∧ (r n : ℝ) < Real.log (Real.log (X : ℝ)))
      have hbad_eq :
          {n ∈ Finset.Ioc X (X + H) | Even n ∧
            ({p ∈ Finset.Icc 1 n | x7 p = Bool.true ∧ Nat.Prime (n - p)}.card : ℝ) <
              1 * Real.log (Real.log (X : ℝ))} = bad := by
        ext n
        simp only [bad, Finset.mem_filter, Finset.mem_Ioc, one_mul]
        constructor
        · rintro ⟨⟨hn1, hn2⟩, hev, hlt⟩
          refine ⟨⟨hn1, hn2⟩, hev, ?_⟩
          have hr_eq : {p ∈ Finset.Icc 1 n | x7 p = Bool.true ∧ Nat.Prime (n - p)} =
              {p ∈ Finset.Icc 1 n | (Nat.Prime p ∧ u p = Bool.true) ∧ Nat.Prime (n - p)} := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_Icc, x7]
            constructor
            · rintro ⟨⟨hp1, hpn⟩, htrue, hpnp⟩
              have hp2x6 : p ≤ 2 * x6 := by omega
              by_cases hpr : Nat.Prime p
              · simp only [hp2x6, hpr, and_self, ↓reduceIte] at htrue
                exact ⟨⟨hp1, hpn⟩, ⟨hpr, htrue⟩, hpnp⟩
              · simp only [hpr, and_false, ↓reduceIte] at htrue
                exact absurd htrue (by decide)
            · rintro ⟨⟨hp1, hpn⟩, ⟨hpr, htrue⟩, hpnp⟩
              have hp2x6 : p ≤ 2 * x6 := by omega
              simp only [hp2x6, hpr, and_self, ↓reduceIte]
              exact ⟨⟨hp1, hpn⟩, htrue, hpnp⟩
          simpa only [r, hr_eq] using hlt
        · rintro ⟨⟨hn1, hn2⟩, hev, hlt⟩
          refine ⟨⟨hn1, hn2⟩, hev, ?_⟩
          have hr_eq : {p ∈ Finset.Icc 1 n | x7 p = Bool.true ∧ Nat.Prime (n - p)} =
              {p ∈ Finset.Icc 1 n | (Nat.Prime p ∧ u p = Bool.true) ∧ Nat.Prime (n - p)} := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_Icc, x7]
            constructor
            · rintro ⟨⟨hp1, hpn⟩, htrue, hpnp⟩
              have hp2x6 : p ≤ 2 * x6 := by omega
              by_cases hpr : Nat.Prime p
              · simp only [hp2x6, hpr, and_self, ↓reduceIte] at htrue
                exact ⟨⟨hp1, hpn⟩, ⟨hpr, htrue⟩, hpnp⟩
              · simp only [hpr, and_false, ↓reduceIte] at htrue
                exact absurd htrue (by decide)
            · rintro ⟨⟨hp1, hpn⟩, ⟨hpr, htrue⟩, hpnp⟩
              have hp2x6 : p ≤ 2 * x6 := by omega
              simp only [hp2x6, hpr, and_self, ↓reduceIte]
              exact ⟨⟨hp1, hpn⟩, htrue, hpnp⟩
          simpa only [r, hr_eq] using hlt
      rw [hbad_eq]
      have hsub : bad ⊆ evenWindow := by
        intro n hn
        obtain ⟨hw, he, _⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_filter.mpr ⟨hw, he⟩
      have hone : ∀ n ∈ bad, 1 ≤ Real.log (X : ℝ) * Real.exp (-(r n : ℝ)) := by
        intro n hn
        have ht := (Finset.mem_filter.mp hn).2.2
        have he := Real.exp_le_exp.mpr (le_of_lt ht)
        rw [Real.exp_log hL] at he
        rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul]
        exact he
      have hcount : (bad.card : ℝ) ≤ Real.log (X : ℝ) *
          ∑ n ∈ evenWindow, Real.exp (-(r n : ℝ)) := by
        calc (bad.card : ℝ)
            = ∑ _n ∈ bad, (1 : ℝ) := by simp
          _ ≤ ∑ n ∈ bad, Real.log (X : ℝ) * Real.exp (-(r n : ℝ)) := Finset.sum_le_sum hone
          _ = Real.log (X : ℝ) * ∑ n ∈ bad, Real.exp (-(r n : ℝ)) := (Finset.mul_sum ..).symm
          _ ≤ Real.log (X : ℝ) * ∑ n ∈ evenWindow, Real.exp (-(r n : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)) hL.le
      have hdec := hsum X (le_trans (le_max_right _ _) hTU) H hlow hhigh
      calc (bad.card : ℝ)
          ≤ Real.log (X : ℝ) * ∑ n ∈ evenWindow, Real.exp (-(r n : ℝ)) := hcount
        _ ≤ Real.log (X : ℝ) * (A * (H : ℝ) / Real.log (X : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hdec hL.le
        _ = A * (H : ℝ) / Real.log (X : ℝ) ^ 2 := by
            have hLne : Real.log (X : ℝ) ≠ 0 := hL.ne'
            field_simp
        _ ≤ max C A * (H : ℝ) / Real.log (X : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right C A) (Nat.cast_nonneg _)) (sq_nonneg _)


end Part3
end Part3Sec

end ThinReservoirProof

theorem Conjectures.Cuts.Task76ebeb6e6459341925b5253f : (have x1 : (ℕ → Bool) → ℕ → ℕ := fun (x1 : ℕ → Bool) (x2 : ℕ) => {x3 ∈ Finset.Icc (1 : ℕ) x2 | x1 x3 = Bool.true ∧ Nat.Prime (x2 - x3)}.card; have x2 : (ℕ → Bool) → ℕ → ℕ → ℝ → ℕ := fun (x2 : ℕ → Bool) (x3 x4 : ℕ) (x5 : ℝ) => {x6 ∈ Finset.Ioc x3 (x3 + x4) | Even x6 ∧ ↑(x1 x2 x6) < x5}.card; ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 : ℕ), ∃ (x7 : ℕ → Bool), (∀ (x8 : ℕ), x7 x8 = Bool.true → x8 ≤ (2 : ℕ) * x6 ∧ Nat.Prime x8) ∧ ∀ (x8 : ℕ), x5 ≤ x8 → x8 ≤ x6 → ↑{x11 ∈ Finset.Icc (1 : ℕ) x8 | x7 x11 = Bool.true}.card ≤ x3 * Real.log ↑x8 * Real.log (Real.log ↑x8) ∧ ∀ (x11 : ℕ), x8 ≤ x11 ^ (2 : ℕ) → x11 ≤ x8 → ↑(x2 x7 x8 x11 (x4 * Real.log (Real.log ↑x8))) ≤ x3 * ↑x11 / Real.log ↑x8 ^ (2 : ℕ)) :=
  ThinReservoirProof.Part3.final_of_parts
    ThinReservoirProof.Part1.exists_dyadic_good_window
    ThinReservoirProof.Part2.triple_prime_overlap_bound
    ThinReservoirProof.Part2.interval_exp_cube_singularFactor_sum
