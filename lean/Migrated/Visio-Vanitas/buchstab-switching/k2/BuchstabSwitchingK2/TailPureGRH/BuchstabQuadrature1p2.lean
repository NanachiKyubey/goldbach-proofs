import BuchstabSwitching.Sieve.BuchstabFunctions
import BuchstabSwitching.Sieve.OddSquarefreeBounds.OddHarmonic
import BuchstabSwitching.External.EulerProductV.ProductAsymptotic
import BuchstabSwitchingK2.External.KernelSieveAssemblyK2
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Certified Buchstab `f`/`F` Bounds and Panel Stieltjes Quadrature (`1 + 2`)

Provides certified rational bounds for the 1-step constant-weight (`u = 1/2`) Chen switching
main-term coefficient `f(s_A) - (1/2) ∑_{q ∈ midPrimes} (1 / (q - 1)) * (F(s_q) + err)`:

1. **Certified enclosure of `cBuchstab = 2 e^γ`**:
   `35620 / 10000 < cBuchstab ∧ cBuchstab < 35626 / 10000`, proved unconditionally from
   `harmonic_sub_log_sub_eulerMascheroni_bounds 64`, `Real.log_two_gt_d9`/`lt_d9`, and
   `Real.exp_bound`/`Real.sum_le_exp_of_nonneg`.
2. **Exact rational `log` and quadrature bounds**:
   - Cubic upper bound `Real.log (1 + x) ≤ x - x^2 / 2 + x^3 / 3` for `x ≥ 0`;
   - Two-sided `atanh` rational sandwiches for `Real.log (u - 1)` on `[2, 4]` and `[5, 6]`;
   - Integration-by-parts trapezoid remainder identity, error bound `M (b - a)^3 / 12`, and
     exact concave trapezoid-lower / midpoint-upper bounds for `innerQuadIntegrand` on `[2, 4]`;
   - Fixed-denominator outward rounding (`floorRat`, `ceilRat`) so all rational panel sums
     verify instantaneously in the Lean kernel (`decide +kernel`, zero `native_decide`).
3. **Certified lower bounds on `buchstabf cBuchstab s`** for `s ≥ 5.15, 5.19, 5.20, 5.28, 5.30`
   via `buchstabf_eq_on_4_6`, `abs_outerQuadIntegrand_secondDeriv_le`, and `buchstabf_monotoneOn`.
4. **General & certified 32-panel / 64-panel Stieltjes upper bounds** on
   `(1 / 2) * ∑ q ∈ midPrimes N z y, (1 / (q - 1)) * (buchstabF cBuchstab s_q + err)`
   parametrized by an explicit prime-reciprocal panel hypothesis `PrimeRecipPanelBound`
   (or `PrimeRecipPredPanelBound`), together with the combined `L - (1/2) U` main-term
   lower bound assembly.
-/

namespace BuchstabSwitchingK2.TailPureGRH

open BuchstabSwitching MeasureTheory intervalIntegral Set Filter

section OutwardRatRounding

/-- Outward-rounded floor to grid `1 / D` (`floorRat D q ≤ q`). -/
def floorRat (D : ℕ) (q : ℚ) : ℚ :=
  ((q * (D : ℚ)).floor : ℚ) / (D : ℚ)

/-- Outward-rounded ceiling to grid `1 / D` (`q ≤ ceilRat D q`). -/
def ceilRat (D : ℕ) (q : ℚ) : ℚ :=
  -floorRat D (-q)

theorem floorRat_le {D : ℕ} (hD : 0 < D) (q : ℚ) : floorRat D q ≤ q := by
  unfold floorRat
  have hD' : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
  rw [div_le_iff₀ hD']
  exact Int.floor_le (q * (D : ℚ))

theorem le_ceilRat {D : ℕ} (hD : 0 < D) (q : ℚ) : q ≤ ceilRat D q := by
  unfold ceilRat
  have h := floorRat_le hD (-q)
  linarith

end OutwardRatRounding

section CBuchstabEnclosure

private lemma harmonic_64_eq :
    harmonic 64 = (623171679694215690971693339 / 131362987122535807501262400 : ℚ) := by
  decide +kernel

/-- Certified rational enclosure of Euler's constant `γ = Real.eulerMascheroniConstant`
via `harmonic 64 - 6 * log 2`. -/
theorem eulerMascheroni_bounds :
    (57719 / 100000 : ℝ) < Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant < (57732 / 100000 : ℝ) := by
  have h64 := harmonic_sub_log_sub_eulerMascheroni_bounds 64 (by lia)
  have hh64 : (harmonic 64 : ℝ) =
      (623171679694215690971693339 / 131362987122535807501262400 : ℝ) := by
    have h := congrArg (Rat.cast (K := ℝ)) harmonic_64_eq
    push_cast at h
    exact h
  have hlog64 : Real.log ((64 : ℕ) : ℝ) = 6 * Real.log 2 := by
    have hpow : ((64 : ℕ) : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    rw [hpow, Real.log_pow]
    ring
  have hlog2_lo : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < (6931471808 / 10000000000 : ℝ) := by
    linarith [Real.log_two_lt_d9]
  rw [hh64, hlog64] at h64
  push_cast at h64
  constructor <;> linarith [h64.1, h64.2]

/-- Degree-7 Taylor lower bound for `Real.exp x` on `[0, ∞)`. -/
theorem taylor7_le_exp {x : ℝ} (hx0 : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040 ≤
      Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx0 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

/-- Degree-7 Taylor upper bound for `Real.exp x` on `[0, 1]`. -/
theorem exp_le_taylor7 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 4410 := by
  have habs : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have hb := Real.exp_bound habs (n := 7) (by lia)
  rw [abs_of_nonneg hx0] at hb
  have hle := (abs_sub_le_iff.mp hb).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one] at hle
  norm_num at hle
  linarith

/-- Certified rational enclosure of `cBuchstab = 2 * Real.exp Real.eulerMascheroniConstant`. -/
theorem cBuchstab_bounds :
    (35620 / 10000 : ℝ) < cBuchstab ∧ cBuchstab < (35626 / 10000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := eulerMascheroni_bounds
  unfold cBuchstab
  constructor
  · have h1 : Real.exp (57719 / 100000 : ℝ) < Real.exp Real.eulerMascheroniConstant :=
      Real.exp_lt_exp.mpr hlo
    have h2 := taylor7_le_exp (x := (57719 / 100000 : ℝ)) (by norm_num)
    norm_num at h2
    linarith
  · have h1 : Real.exp Real.eulerMascheroniConstant < Real.exp (57732 / 100000 : ℝ) :=
      Real.exp_lt_exp.mpr hhi
    have h2 := exp_le_taylor7 (x := (57732 / 100000 : ℝ)) (by norm_num) (by norm_num)
    norm_num at h2
    linarith

end CBuchstabEnclosure

section RationalLogBounds

/-- Cubic upper bound `Real.log (1 + x) ≤ x - x^2 / 2 + x^3 / 3` for all `0 ≤ x`. -/
theorem log_one_add_le_cubic {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let φ : ℝ → ℝ := fun t => t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt φ (t ^ 3 / (1 + t)) t := by
    intro t ht
    rw [uIcc_of_le hx] at ht
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt (fun u : ℝ => u - u ^ 2 / 2 + u ^ 3 / 3) (1 - t + t ^ 2) t := by
      have ha := hasDerivAt_id t
      have hb := ((hasDerivAt_id t).pow 2).div_const (2 : ℝ)
      have hc := ((hasDerivAt_id t).pow 3).div_const (3 : ℝ)
      convert (ha.sub hb).add hc using 1
      · funext u; simp
      · simp
    have h2 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
      have hadd : HasDerivAt (fun u : ℝ => 1 + u) 1 t := by
        simpa using (hasDerivAt_id t).const_add (1 : ℝ)
      simpa [one_div] using hadd.log ht1
    convert h1.sub h2 using 1
    field_simp [ht1]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => t ^ 3 / (1 + t)) volume 0 x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hx]
    exact (continuousOn_id.pow 3).div (continuousOn_const.add continuousOn_id)
      fun t ht => (by linarith [ht.1] : (0 : ℝ) < 1 + t).ne'
  have hftc := integral_eq_sub_of_hasDerivAt hderiv hint
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, t ^ 3 / (1 + t) :=
    integral_nonneg hx fun t ht => div_nonneg (pow_nonneg ht.1 3) (by linarith [ht.1])
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφx : 0 ≤ φ x := by linarith
  dsimp [φ] at hφx
  linarith

/-- Cubic rational upper bound on `Real.log (b / a)` for `0 < a ≤ b`. -/
theorem log_div_le_cubic {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log (b / a) ≤
      ((b - a) / a) - ((b - a) / a) ^ 2 / 2 + ((b - a) / a) ^ 3 / 3 := by
  have hx : 0 ≤ (b - a) / a := div_nonneg (by linarith) ha.le
  have hba : b / a = 1 + (b - a) / a := by field_simp [ha.ne']; ring
  rw [hba]
  exact log_one_add_le_cubic hx

private lemma hasDerivAt_log_one_add_div_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt (fun u : ℝ => Real.log ((1 + u) / (1 - u))) (2 / (1 - t ^ 2)) t := by
  have h1p : 1 + t ≠ 0 := by linarith
  have h1m : 1 - t ≠ 0 := by linarith
  have hdiv_ne : (1 + t) / (1 - t) ≠ 0 := div_ne_zero h1p h1m
  have ha : HasDerivAt (fun u : ℝ => 1 + u) 1 t := by
    simpa using (hasDerivAt_id t).const_add (1 : ℝ)
  have hb : HasDerivAt (fun u : ℝ => 1 - u) (-1) t :=
    (hasDerivAt_id t).const_sub (1 : ℝ)
  have hq := (ha.div hb h1m).log hdiv_ne
  convert hq using 1
  have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht0, ht1]
  dsimp only [Pi.div_apply]
  field_simp [h1p, h1m, hne]
  ring

/-- Degree-5 `atanh` lower bound for `Real.log ((1 + w) / (1 - w))` on `[0, 1)`. -/
theorem atanh_poly5_le_log {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    2 * (w + w ^ 3 / 3 + w ^ 5 / 5) ≤ Real.log ((1 + w) / (1 - w)) := by
  let φ : ℝ → ℝ := fun t =>
    Real.log ((1 + t) / (1 - t)) - 2 * (t + t ^ 3 / 3 + t ^ 5 / 5)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) w, HasDerivAt φ (2 * t ^ 6 / (1 - t ^ 2)) t := by
    intro t ht
    rw [uIcc_of_le hw0] at ht
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hw1
    have hlog := hasDerivAt_log_one_add_div_one_sub ht.1 ht1
    have hpoly : HasDerivAt (fun u : ℝ => 2 * (u + u ^ 3 / 3 + u ^ 5 / 5))
        (2 * (1 + t ^ 2 + t ^ 4)) t := by
      have h1 := hasDerivAt_id t
      have h3 := ((hasDerivAt_id t).pow 3).div_const (3 : ℝ)
      have h5 := ((hasDerivAt_id t).pow 5).div_const (5 : ℝ)
      convert ((h1.add h3).add h5).const_mul (2 : ℝ) using 1
      · funext u; simp
      · simp
    convert hlog.sub hpoly using 1
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht1]
    field_simp [hne]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => 2 * t ^ 6 / (1 - t ^ 2)) volume 0 w := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hw0]
    exact (continuousOn_const.mul (continuousOn_id.pow 6)).div
      (continuousOn_const.sub (continuousOn_id.pow 2)) fun t ht =>
        (by have ht1 : t < 1 := lt_of_le_of_lt ht.2 hw1; nlinarith [ht.1, ht1] :
          (0 : ℝ) < 1 - t ^ 2).ne'
  have hftc := integral_eq_sub_of_hasDerivAt hderiv hint
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..w, 2 * t ^ 6 / (1 - t ^ 2) :=
    integral_nonneg hw0 fun t ht => by
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hw1
      exact div_nonneg (by positivity) (by nlinarith [ht.1, ht1])
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφw : 0 ≤ φ w := by linarith
  dsimp [φ] at hφw
  linarith

/-- Degree-11 `atanh` lower bound for `Real.log ((1 + w) / (1 - w))` on `[0, 1)`. -/
theorem atanh_poly11_le_log {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    2 * (w + w ^ 3 / 3 + w ^ 5 / 5 + w ^ 7 / 7 + w ^ 9 / 9 + w ^ 11 / 11) ≤
      Real.log ((1 + w) / (1 - w)) := by
  let φ : ℝ → ℝ := fun t =>
    Real.log ((1 + t) / (1 - t)) -
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 + t ^ 11 / 11)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) w, HasDerivAt φ (2 * t ^ 12 / (1 - t ^ 2)) t := by
    intro t ht
    rw [uIcc_of_le hw0] at ht
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hw1
    have hlog := hasDerivAt_log_one_add_div_one_sub ht.1 ht1
    have hpoly : HasDerivAt
        (fun u : ℝ => 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9 + u ^ 11 / 11))
        (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8 + t ^ 10)) t := by
      have h1 := hasDerivAt_id t
      have h3 := ((hasDerivAt_id t).pow 3).div_const (3 : ℝ)
      have h5 := ((hasDerivAt_id t).pow 5).div_const (5 : ℝ)
      have h7 := ((hasDerivAt_id t).pow 7).div_const (7 : ℝ)
      have h9 := ((hasDerivAt_id t).pow 9).div_const (9 : ℝ)
      have h11 := ((hasDerivAt_id t).pow 11).div_const (11 : ℝ)
      convert (((((h1.add h3).add h5).add h7).add h9).add h11).const_mul (2 : ℝ) using 1
      · funext u; simp
      · simp
    convert hlog.sub hpoly using 1
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht1]
    field_simp [hne]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => 2 * t ^ 12 / (1 - t ^ 2)) volume 0 w := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hw0]
    exact (continuousOn_const.mul (continuousOn_id.pow 12)).div
      (continuousOn_const.sub (continuousOn_id.pow 2)) fun t ht =>
        (by have ht1 : t < 1 := lt_of_le_of_lt ht.2 hw1; nlinarith [ht.1, ht1] :
          (0 : ℝ) < 1 - t ^ 2).ne'
  have hftc := integral_eq_sub_of_hasDerivAt hderiv hint
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..w, 2 * t ^ 12 / (1 - t ^ 2) :=
    integral_nonneg hw0 fun t ht => by
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hw1
      exact div_nonneg (by positivity) (by nlinarith [ht.1, ht1])
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφw : 0 ≤ φ w := by linarith
  dsimp [φ] at hφw
  linarith

/-- Degree-13 `atanh` upper bound for `Real.log ((1 + w) / (1 - w))` on `[0, 1/2]`. -/
theorem log_le_atanh_poly13 {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) :
    Real.log ((1 + w) / (1 - w)) ≤
      2 * (w + w ^ 3 / 3 + w ^ 5 / 5 + w ^ 7 / 7 + w ^ 9 / 9 + w ^ 11 / 11 +
        (4 / 39 : ℝ) * w ^ 13) := by
  let φ : ℝ → ℝ := fun t =>
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 + t ^ 11 / 11 +
        (4 / 39 : ℝ) * t ^ 13) -
      Real.log ((1 + t) / (1 - t))
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) w,
      HasDerivAt φ (2 * t ^ 12 * (4 / 3 - 1 / (1 - t ^ 2))) t := by
    intro t ht
    rw [uIcc_of_le hw0] at ht
    have ht1 : t < 1 := by linarith [ht.2]
    have hlog := hasDerivAt_log_one_add_div_one_sub ht.1 ht1
    have hpoly : HasDerivAt
        (fun u : ℝ => 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9 + u ^ 11 / 11 +
          (4 / 39 : ℝ) * u ^ 13))
        (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8 + t ^ 10 + (4 / 3 : ℝ) * t ^ 12)) t := by
      have h1 := hasDerivAt_id t
      have h3 := ((hasDerivAt_id t).pow 3).div_const (3 : ℝ)
      have h5 := ((hasDerivAt_id t).pow 5).div_const (5 : ℝ)
      have h7 := ((hasDerivAt_id t).pow 7).div_const (7 : ℝ)
      have h9 := ((hasDerivAt_id t).pow 9).div_const (9 : ℝ)
      have h11 := ((hasDerivAt_id t).pow 11).div_const (11 : ℝ)
      have h13 := ((hasDerivAt_id t).pow 13).const_mul (4 / 39 : ℝ)
      convert ((((((h1.add h3).add h5).add h7).add h9).add h11).add h13).const_mul (2 : ℝ) using 1
      · funext u; simp
      · simp; ring
    convert hpoly.sub hlog using 1
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht1]
    field_simp [hne]
    ring
  have hint : IntervalIntegrable
      (fun t : ℝ => 2 * t ^ 12 * (4 / 3 - 1 / (1 - t ^ 2))) volume 0 w := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hw0]
    refine (continuousOn_const.mul (continuousOn_id.pow 12)).mul ?_
    exact continuousOn_const.sub (continuousOn_const.div
      (continuousOn_const.sub (continuousOn_id.pow 2)) fun t ht =>
        (by have ht1 : t < 1 := by linarith [ht.2, hw1]
            nlinarith [ht.1, ht1] :
          (0 : ℝ) < 1 - t ^ 2).ne')
  have hftc := integral_eq_sub_of_hasDerivAt hderiv hint
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..w, 2 * t ^ 12 * (4 / 3 - 1 / (1 - t ^ 2)) :=
    integral_nonneg hw0 fun t ht => by
      have ht_half : t ≤ 1 / 2 := le_trans ht.2 hw1
      have hden : (3 / 4 : ℝ) ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht_half]
      have hinv : 1 / (1 - t ^ 2) ≤ 4 / 3 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      exact mul_nonneg (by positivity) (by linarith)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφw : 0 ≤ φ w := by linarith
  dsimp [φ] at hφw
  linarith

/-- Computable rational lower bound on `Real.log (u - 1)` for `2 ≤ u` (outward-rounded to `10⁻⁶`). -/
def logSub1LbQ (u : ℚ) : ℚ :=
  let w := (u - 2) / u
  let w2 := w * w
  floorRat 1000000
    (2 * w * (1 + w2 / 3 + w2 ^ 2 / 5 + w2 ^ 3 / 7 + w2 ^ 4 / 9 + w2 ^ 5 / 11))

/-- Computable rational upper bound on `Real.log (u - 1)` for `2 ≤ u ≤ 4` (outward-rounded to `10⁻⁶`). -/
def logSub1UbQ (u : ℚ) : ℚ :=
  let w := (u - 2) / u
  let w2 := w * w
  ceilRat 1000000
    (2 * w * (1 + w2 / 3 + w2 ^ 2 / 5 + w2 ^ 3 / 7 + w2 ^ 4 / 9 + w2 ^ 5 / 11 +
      (4 / 39 : ℚ) * w2 ^ 6))

/-- High-accuracy computable rational lower bound on `Real.log (s - 1)` for `5 ≤ s ≤ 6`. -/
def logSub1Lb56Q (s : ℚ) : ℚ :=
  let w := (s - 5) / (s + 3)
  let w2 := w * w
  floorRat 1000000
    (2 * (6931471803 / 10000000000 : ℚ) + 2 * w * (1 + w2 / 3 + w2 ^ 2 / 5))

/-- Computable cubic rational upper bound on `Real.log (b / a)` for `0 < a ≤ b`
(outward-rounded to `10⁻⁶`). -/
def logRatioUbQ (a b : ℚ) : ℚ :=
  let x := (b - a) / a
  ceilRat 1000000 (x - x ^ 2 / 2 + x ^ 3 / 3)

theorem logSub1LbQ_le_log {u : ℚ} (hu2 : 2 ≤ u) :
    (logSub1LbQ u : ℝ) ≤ Real.log ((u : ℝ) - 1) := by
  have hu2' : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu2
  set w : ℝ := ((u : ℝ) - 2) / (u : ℝ)
  have hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
  have hw1 : w < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hfrac : (1 + w) / (1 - w) = (u : ℝ) - 1 := by
    dsimp [w]
    have hu0 : (u : ℝ) ≠ 0 := by linarith
    field_simp [hu0]
    ring
  have hb := atanh_poly11_le_log hw0 hw1
  rw [hfrac] at hb
  have hfl : logSub1LbQ u ≤
      (let wq := (u - 2) / u; let w2 := wq * wq
       2 * wq * (1 + w2 / 3 + w2 ^ 2 / 5 + w2 ^ 3 / 7 + w2 ^ 4 / 9 + w2 ^ 5 / 11)) :=
    floorRat_le (by lia) _
  have hflR : (logSub1LbQ u : ℝ) ≤
      2 * (w + w ^ 3 / 3 + w ^ 5 / 5 + w ^ 7 / 7 + w ^ 9 / 9 + w ^ 11 / 11) := by
    have h := Rat.cast_le (K := ℝ).mpr hfl
    dsimp only at h
    push_cast at h
    dsimp [w]
    linarith
  exact hflR.trans hb

theorem log_le_logSub1UbQ {u : ℚ} (hu2 : 2 ≤ u) (hu4 : u ≤ 4) :
    Real.log ((u : ℝ) - 1) ≤ (logSub1UbQ u : ℝ) := by
  have hu2' : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu2
  have hu4' : (u : ℝ) ≤ 4 := by exact_mod_cast hu4
  set w : ℝ := ((u : ℝ) - 2) / (u : ℝ)
  have hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
  have hw1 : w ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hfrac : (1 + w) / (1 - w) = (u : ℝ) - 1 := by
    dsimp [w]
    have hu0 : (u : ℝ) ≠ 0 := by linarith
    field_simp [hu0]
    ring
  have hb := log_le_atanh_poly13 hw0 hw1
  rw [hfrac] at hb
  have hcl :
      (let wq := (u - 2) / u; let w2 := wq * wq
       2 * wq * (1 + w2 / 3 + w2 ^ 2 / 5 + w2 ^ 3 / 7 + w2 ^ 4 / 9 + w2 ^ 5 / 11 +
         (4 / 39 : ℚ) * w2 ^ 6)) ≤ logSub1UbQ u :=
    le_ceilRat (by lia) _
  have hclR :
      2 * (w + w ^ 3 / 3 + w ^ 5 / 5 + w ^ 7 / 7 + w ^ 9 / 9 + w ^ 11 / 11 +
        (4 / 39 : ℝ) * w ^ 13) ≤ (logSub1UbQ u : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hcl
    dsimp only at h
    push_cast at h
    dsimp [w]
    linarith
  exact hb.trans hclR

theorem logSub1Lb56Q_le_log {s : ℚ} (hs5 : 5 ≤ s) :
    (logSub1Lb56Q s : ℝ) ≤ Real.log ((s : ℝ) - 1) := by
  have hs5' : (5 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs5
  set w : ℝ := ((s : ℝ) - 5) / ((s : ℝ) + 3)
  have hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
  have hw1 : w < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hfrac : (1 + w) / (1 - w) = ((s : ℝ) - 1) / 4 := by
    dsimp [w]
    have hne : (s : ℝ) + 3 ≠ 0 := by linarith
    field_simp [hne]
    ring
  have hsplit : Real.log ((s : ℝ) - 1) = 2 * Real.log 2 + Real.log (((s : ℝ) - 1) / 4) := by
    have h4 : (s : ℝ) - 1 = 2 ^ (2 : ℕ) * (((s : ℝ) - 1) / 4) := by ring
    conv_lhs => rw [h4]
    rw [Real.log_mul (by norm_num) (by linarith), Real.log_pow]
    ring
  have hlog2 : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hb := atanh_poly5_le_log hw0 hw1
  rw [hfrac] at hb
  have hfl : logSub1Lb56Q s ≤
      (let wq := (s - 5) / (s + 3); let w2 := wq * wq
       2 * (6931471803 / 10000000000 : ℚ) + 2 * wq * (1 + w2 / 3 + w2 ^ 2 / 5)) :=
    floorRat_le (by lia) _
  have hflR : (logSub1Lb56Q s : ℝ) ≤
      2 * (6931471803 / 10000000000 : ℝ) + 2 * (w + w ^ 3 / 3 + w ^ 5 / 5) := by
    have h := Rat.cast_le (K := ℝ).mpr hfl
    dsimp only at h
    push_cast at h
    dsimp [w]
    linarith
  rw [hsplit]
  linarith

theorem log_div_le_logRatioUbQ {a b : ℚ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log ((b : ℝ) / (a : ℝ)) ≤ (logRatioUbQ a b : ℝ) := by
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have h := log_div_le_cubic ha' hab'
  have hcl :
      (let x := (b - a) / a; x - x ^ 2 / 2 + x ^ 3 / 3) ≤ logRatioUbQ a b :=
    le_ceilRat (by lia) _
  have hclR :
      (((b : ℝ) - (a : ℝ)) / (a : ℝ)) - (((b : ℝ) - (a : ℝ)) / (a : ℝ)) ^ 2 / 2 +
        (((b : ℝ) - (a : ℝ)) / (a : ℝ)) ^ 3 / 3 ≤ (logRatioUbQ a b : ℝ) := by
    have h' := Rat.cast_le (K := ℝ).mpr hcl
    dsimp only at h'
    push_cast at h'
    exact h'
  exact h.trans hclR

end RationalLogBounds

section QuadratureRules

private lemma intervalIntegral_nonpos {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, f t ≤ 0) :
    ∫ t in a..b, f t ≤ 0 := by
  have hnn : 0 ≤ ∫ t in a..b, -f t :=
    intervalIntegral.integral_nonneg hab fun t ht => neg_nonneg.mpr (hf t ht)
  rw [intervalIntegral.integral_neg] at hnn
  linarith

/-- Exact Peano integration-by-parts remainder identity for the trapezoid rule. -/
theorem trapezoid_remainder_identity {a b : ℝ} (hab : a ≤ b) {g g' g'' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc a b, HasDerivAt g' (g'' t) t)
    (hg'' : ContinuousOn g'' (Set.Icc a b)) :
    (∫ t in a..b, g t) - ((b - a) / 2) * (g a + g b) =
      -(1 / 2 : ℝ) * ∫ t in a..b, (t - a) * (b - t) * g'' t := by
  let H : ℝ → ℝ := fun t =>
    ((1 / 2 : ℝ) * (t - a) * (b - t)) * g' t - ((a + b) / 2 - t) * g t
  have hH_deriv : ∀ t ∈ uIcc a b,
      HasDerivAt H ((1 / 2 : ℝ) * (t - a) * (b - t) * g'' t + g t) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have hw : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * (u - a) * (b - u)) ((a + b) / 2 - t) t := by
      have h1 : HasDerivAt (fun u : ℝ => u - a) 1 t := by
        simpa using (hasDerivAt_id t).sub_const a
      have h2 : HasDerivAt (fun u : ℝ => b - u) (-1) t :=
        (hasDerivAt_id t).const_sub b
      convert ((h1.const_mul (1 / 2 : ℝ)).mul h2) using 1
      ring
    have hwp : HasDerivAt (fun u : ℝ => (a + b) / 2 - u) (-1) t :=
      (hasDerivAt_id t).const_sub ((a + b) / 2)
    have hterm1 := hw.mul (hg' t ht)
    have hterm2 := hwp.mul (hg t ht)
    convert hterm1.sub hterm2 using 1
    ring
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hint_g : IntervalIntegrable g volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]; exact hg_cont
  have hint_w : IntervalIntegrable
      (fun t : ℝ => (1 / 2 : ℝ) * (t - a) * (b - t) * g'' t) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact (((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).mul
      (continuousOn_const.sub continuousOn_id)).mul hg'')
  have hftc := integral_eq_sub_of_hasDerivAt hH_deriv (hint_w.add hint_g)
  rw [integral_add hint_w hint_g] at hftc
  have hHb : H b = ((b - a) / 2) * g b := by dsimp [H]; ring
  have hHa : H a = -((b - a) / 2) * g a := by dsimp [H]; ring
  have hpull : (∫ t in a..b, (1 / 2 : ℝ) * (t - a) * (b - t) * g'' t) =
      (1 / 2 : ℝ) * ∫ t in a..b, (t - a) * (b - t) * g'' t := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun t _ => by ring
  linarith

/-- Classical trapezoid error bound `|∫_a^b g - ((b - a) / 2) * (g a + g b)| ≤ M * (b - a)^3 / 12`. -/
theorem trapezoid_error_bound {a b M : ℝ} (hab : a ≤ b) {g g' g'' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc a b, HasDerivAt g' (g'' t) t)
    (hg'' : ContinuousOn g'' (Set.Icc a b))
    (hM : ∀ t ∈ Set.Icc a b, |g'' t| ≤ M) :
    |(∫ t in a..b, g t) - ((b - a) / 2) * (g a + g b)| ≤ M * (b - a) ^ 3 / 12 := by
  rw [trapezoid_remainder_identity hab hg hg' hg'']
  rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hint_prod : IntervalIntegrable (fun t : ℝ => (t - a) * (b - t) * g'' t) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact ((continuousOn_id.sub continuousOn_const).mul (continuousOn_const.sub continuousOn_id)).mul hg''
  have hint_dom : IntervalIntegrable (fun t : ℝ => M * ((t - a) * (b - t))) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact continuousOn_const.mul
      ((continuousOn_id.sub continuousOn_const).mul (continuousOn_const.sub continuousOn_id))
  have habs_le : |∫ t in a..b, (t - a) * (b - t) * g'' t| ≤
      ∫ t in a..b, M * ((t - a) * (b - t)) := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hab
      (f := fun t : ℝ => (t - a) * (b - t) * g'' t)
    refine h1.trans ?_
    refine intervalIntegral.integral_mono_on hab hint_prod.abs hint_dom fun t ht => ?_
    have hquad_nn : 0 ≤ (t - a) * (b - t) := mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])
    rw [abs_mul, abs_of_nonneg hquad_nn, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM t ht) hquad_nn
  have hpoly : ∫ t in a..b, (t - a) * (b - t) = (b - a) ^ 3 / 6 := by
    let P : ℝ → ℝ := fun t => (b - a) * (t - a) ^ 2 / 2 - (t - a) ^ 3 / 3
    have hP : ∀ t ∈ uIcc a b, HasDerivAt P ((t - a) * (b - t)) t := by
      intro t _
      have hsub : HasDerivAt (fun u : ℝ => u - a) 1 t := by
        simpa using (hasDerivAt_id t).sub_const a
      have h1 := ((hsub.pow 2).const_mul (b - a)).div_const (2 : ℝ)
      have h2 := (hsub.pow 3).div_const (3 : ℝ)
      convert h1.sub h2 using 1
      ring
    have hint_q : IntervalIntegrable (fun t : ℝ => (t - a) * (b - t)) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      exact (continuousOn_id.sub continuousOn_const).mul (continuousOn_const.sub continuousOn_id)
    rw [integral_eq_sub_of_hasDerivAt hP hint_q]
    dsimp [P]
    ring
  rw [intervalIntegral.integral_const_mul, hpoly] at habs_le
  linarith

/-- For a concave `C²` function (`g'' ≤ 0` on `[a, b]`), the trapezoid rule is an exact lower bound. -/
theorem trapezoid_le_integral_of_secondDeriv_nonpos {a b : ℝ} (hab : a ≤ b) {g g' g'' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc a b, HasDerivAt g' (g'' t) t)
    (hg'' : ContinuousOn g'' (Set.Icc a b))
    (hconc : ∀ t ∈ Set.Icc a b, g'' t ≤ 0) :
    ((b - a) / 2) * (g a + g b) ≤ ∫ t in a..b, g t := by
  have hid := trapezoid_remainder_identity hab hg hg' hg''
  have hnp : ∫ t in a..b, (t - a) * (b - t) * g'' t ≤ 0 := by
    refine intervalIntegral_nonpos hab fun t ht => ?_
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])) (hconc t ht)
  linarith

/-- For a concave `C²` function (`g'' ≤ 0` on `[a, b]`), the midpoint rule is an exact upper bound. -/
theorem integral_le_midpoint_of_secondDeriv_nonpos {a b : ℝ} (hab : a ≤ b) {g g' g'' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc a b, HasDerivAt g' (g'' t) t)
    (hg'' : ContinuousOn g'' (Set.Icc a b))
    (hconc : ∀ t ∈ Set.Icc a b, g'' t ≤ 0) :
    ∫ t in a..b, g t ≤ (b - a) * g ((a + b) / 2) := by
  set m : ℝ := (a + b) / 2
  have hm_mem : m ∈ Set.Icc a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hg'_anti : AntitoneOn g' (Set.Icc a b) := by
    intro x hx y hy hxy
    have hftc := integral_eq_sub_of_hasDerivAt
      (fun t ht => hg' t (by rw [uIcc_of_le hxy] at ht; exact ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩))
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hxy]
        exact hg''.mono fun t ht => ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩))
    have hnp : ∫ t in x..y, g'' t ≤ 0 :=
      intervalIntegral_nonpos hxy fun t ht => hconc t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
    linarith
  have htan : ∀ t ∈ Set.Icc a b, g t ≤ g m + g' m * (t - m) := by
    intro t ht
    have hg'_cont : ContinuousOn g' (Set.Icc a b) := fun u hu =>
      (hg' u hu).continuousAt.continuousWithinAt
    rcases le_or_gt m t with hmt | htm
    · have hftc := integral_eq_sub_of_hasDerivAt
        (fun u hu => hg u (by rw [uIcc_of_le hmt] at hu; exact ⟨hm_mem.1.trans hu.1, hu.2.trans ht.2⟩))
        (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hmt]
          exact hg'_cont.mono fun u hu => ⟨hm_mem.1.trans hu.1, hu.2.trans ht.2⟩))
      have hint_g' : IntervalIntegrable g' volume m t := ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hmt]
        exact hg'_cont.mono fun u hu => ⟨hm_mem.1.trans hu.1, hu.2.trans ht.2⟩)
      have hle : ∫ u in m..t, g' u ≤ ∫ _ in m..t, g' m :=
        integral_mono_on hmt hint_g' intervalIntegrable_const fun u hu =>
          hg'_anti hm_mem ⟨hm_mem.1.trans hu.1, hu.2.trans ht.2⟩ hu.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
    · have htm' : t ≤ m := htm.le
      have hftc := integral_eq_sub_of_hasDerivAt
        (fun u hu => hg u (by rw [uIcc_of_le htm'] at hu; exact ⟨ht.1.trans hu.1, hu.2.trans hm_mem.2⟩))
        (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le htm']
          exact hg'_cont.mono fun u hu => ⟨ht.1.trans hu.1, hu.2.trans hm_mem.2⟩))
      have hint_g' : IntervalIntegrable g' volume t m := ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le htm']
        exact hg'_cont.mono fun u hu => ⟨ht.1.trans hu.1, hu.2.trans hm_mem.2⟩)
      have hge : ∫ _ in t..m, g' m ≤ ∫ u in t..m, g' u :=
        integral_mono_on htm' intervalIntegrable_const hint_g' fun u hu =>
          hg'_anti ⟨ht.1.trans hu.1, hu.2.trans hm_mem.2⟩ hm_mem hu.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at hge
      linarith
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hint_g : IntervalIntegrable g volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]; exact hg_cont
  have hint_lin : IntervalIntegrable (fun t : ℝ => g m + g' m * (t - m)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hmono := integral_mono_on hab hint_g hint_lin htan
  have hlin_eq : ∫ t in a..b, (g m + g' m * (t - m)) = (b - a) * g m := by
    let Q : ℝ → ℝ := fun t => g m * t + g' m * (t - m) ^ 2 / 2
    have hQ : ∀ t ∈ uIcc a b, HasDerivAt Q (g m + g' m * (t - m)) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ => g m * u) (g m * 1) t :=
        (hasDerivAt_id t).const_mul (g m)
      have hsub : HasDerivAt (fun u : ℝ => u - m) 1 t := by
        simpa using (hasDerivAt_id t).sub_const m
      have h2 : HasDerivAt (fun u : ℝ => g' m * (u - m) ^ 2 / 2)
          (g' m * (2 * (t - m) ^ 1 * 1) / 2) t := by
        simpa using ((hsub.pow 2).const_mul (g' m)).div_const (2 : ℝ)
      have hadd := h1.add h2
      convert hadd using 1
      ring
    rw [integral_eq_sub_of_hasDerivAt hQ hint_lin]
    dsimp [Q, m]
    ring
  linarith

/-- `innerQuadIntegrand` is strictly concave on `[2, 4]`: its second derivative is `≤ 0`. -/
theorem innerQuadIntegrand_secondDeriv_nonpos {t : ℝ} (h2 : 2 ≤ t) (h4 : t ≤ 4) :
    innerQuadIntegrand_secondDeriv t ≤ 0 := by
  unfold innerQuadIntegrand_secondDeriv
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  have hlog : Real.log (t - 1) ≤ t - 2 := by
    have := Real.log_le_sub_one_of_pos ht1
    linarith
  have h1 : 2 * Real.log (t - 1) / t ^ 3 ≤ 2 * (t - 2) / t ^ 3 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h2_le : 2 * (t - 2) / t ^ 3 ≤ (3 * t - 2) / (t ^ 2 * (t - 1) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    set u : ℝ := t - 2
    have hu0 : 0 ≤ u := by linarith
    have hu2 : 0 ≤ 2 - u := by linarith
    have hid : (3 * t - 2) * t ^ 3 - 2 * (t - 2) * (t ^ 2 * (t - 1) ^ 2) =
        t ^ 2 * (4 + (2 - u) * (2 + 5 * u + 2 * u ^ 2)) := by
      dsimp [u]; ring
    have hpos : 0 ≤ t ^ 2 * (4 + (2 - u) * (2 + 5 * u + 2 * u ^ 2)) := by
      refine mul_nonneg (sq_nonneg t) ?_
      have hfac : 0 ≤ 2 + 5 * u + 2 * u ^ 2 := by nlinarith
      nlinarith
    linarith
  linarith

private lemma innerQuadIntegrand_secondDeriv_continuousOn {a b : ℝ} (ha : 1 < a) (_hab : a ≤ b) :
    ContinuousOn innerQuadIntegrand_secondDeriv (Set.Icc a b) := by
  unfold innerQuadIntegrand_secondDeriv
  refine ContinuousOn.sub ?_ ?_
  · exact (continuousOn_const.mul (ContinuousOn.log (continuousOn_id.sub continuousOn_const)
      fun t ht => by show t - 1 ≠ 0; linarith [ht.1])).div (continuousOn_id.pow 3)
        fun t ht => pow_ne_zero 3 (by linarith [ht.1])
  · exact ((continuousOn_const.mul continuousOn_id).sub continuousOn_const).div
      ((continuousOn_id.pow 2).mul ((continuousOn_id.sub continuousOn_const).pow 2))
      fun t ht => mul_ne_zero (pow_ne_zero 2 (by linarith [ht.1]))
        (pow_ne_zero 2 (by show t - 1 ≠ 0; linarith [ht.1]))

/-- Computable `m`-panel trapezoid lower bound on `∫_2^x innerQuadIntegrand` for `2 ≤ x ≤ 4`
(outward-rounded to `10⁻⁶`). -/
def innerTrapLbQ (x : ℚ) (m : ℕ) : ℚ :=
  let h := (x - 2) / (m : ℚ)
  floorRat 1000000
    ((h / 2) * ∑ j ∈ Finset.range m,
      floorRat 1000000
        (logSub1LbQ (2 + (j : ℚ) * h) / (2 + (j : ℚ) * h) +
          logSub1LbQ (2 + ((j + 1 : ℕ) : ℚ) * h) / (2 + ((j + 1 : ℕ) : ℚ) * h)))

/-- Computable `m`-panel midpoint upper bound on `∫_2^x innerQuadIntegrand` for `2 ≤ x ≤ 4`
(outward-rounded to `10⁻⁶`). -/
def innerMidUbQ (x : ℚ) (m : ℕ) : ℚ :=
  let h := (x - 2) / (m : ℚ)
  ceilRat 1000000
    (h * ∑ j ∈ Finset.range m,
      let mid := 2 + ((2 * j + 1 : ℕ) : ℚ) * h / 2
      ceilRat 1000000 (logSub1UbQ mid / mid))

private lemma integral_split_uniform {f : ℝ → ℝ} {a b : ℝ} (m : ℕ) (hm : 1 ≤ m)
    (hf : ContinuousOn f (Set.Icc a b)) (hab : a ≤ b) :
    let h := (b - a) / (m : ℝ)
    ∫ t in a..b, f t =
      ∑ j ∈ Finset.range m, ∫ t in (a + (j : ℝ) * h)..(a + ((j + 1 : ℕ) : ℝ) * h), f t := by
  intro h
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hh0 : 0 ≤ h := div_nonneg (by linarith) (by positivity)
  have haux : ∀ k : ℕ, k ≤ m →
      ∫ t in a..(a + (k : ℝ) * h), f t =
        ∑ j ∈ Finset.range k, ∫ t in (a + (j : ℝ) * h)..(a + ((j + 1 : ℕ) : ℝ) * h), f t := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ← ih (by lia)]
      have h1 : IntervalIntegrable f volume a (a + (k : ℝ) * h) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le (by nlinarith)]
        refine hf.mono fun t ht => ⟨ht.1, ht.2.trans ?_⟩
        have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by lia : k ≤ m)
        have : (k : ℝ) * h ≤ (m : ℝ) * h := mul_le_mul_of_nonneg_right hkm hh0
        have hmh : (m : ℝ) * h = b - a := by dsimp [h]; field_simp [hm0]
        linarith
      have h2 : IntervalIntegrable f volume (a + (k : ℝ) * h) (a + ((k + 1 : ℕ) : ℝ) * h) := by
        refine ContinuousOn.intervalIntegrable ?_
        have hle : a + (k : ℝ) * h ≤ a + ((k + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
        rw [uIcc_of_le hle]
        refine hf.mono fun t ht => ⟨by nlinarith [ht.1], ht.2.trans ?_⟩
        have hkm : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
        have : ((k + 1 : ℕ) : ℝ) * h ≤ (m : ℝ) * h := mul_le_mul_of_nonneg_right hkm hh0
        have hmh : (m : ℝ) * h = b - a := by dsimp [h]; field_simp [hm0]
        linarith
      exact (integral_add_adjacent_intervals h1 h2).symm
  have hend : a + (m : ℝ) * h = b := by dsimp [h]; field_simp [hm0]; ring
  rw [← hend]
  exact haux m le_rfl

/-- Soundness of the `m`-panel trapezoid lower bound `innerTrapLbQ`. -/
theorem innerTrapLbQ_le_integral {x : ℚ} (hx2 : 2 ≤ x) (hx4 : x ≤ 4) {m : ℕ} (hm : 1 ≤ m) :
    (innerTrapLbQ x m : ℝ) ≤ ∫ u in (2 : ℝ)..(x : ℝ), innerQuadIntegrand u := by
  have hx2' : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
  have hx4' : (x : ℝ) ≤ 4 := by exact_mod_cast hx4
  have hcont : ContinuousOn innerQuadIntegrand (Set.Icc (2 : ℝ) (x : ℝ)) := by
    unfold innerQuadIntegrand
    refine ContinuousOn.div ?_ continuousOn_id fun u hu => by linarith [hu.1]
    exact ContinuousOn.log (continuousOn_id.sub continuousOn_const) fun u hu => by
      show u - 1 ≠ 0; linarith [hu.1]
  rw [integral_split_uniform m hm hcont hx2']
  set hq : ℚ := (x - 2) / (m : ℚ)
  set hr : ℝ := ((x : ℝ) - 2) / (m : ℝ)
  have hq_nn : 0 ≤ hq := div_nonneg (by linarith) (by positivity)
  have hqr : (hq : ℝ) = hr := by dsimp [hq, hr]; push_cast; rfl
  have houter_fl : innerTrapLbQ x m ≤
      (hq / 2) * ∑ j ∈ Finset.range m,
        (logSub1LbQ (2 + (j : ℚ) * hq) / (2 + (j : ℚ) * hq) +
          logSub1LbQ (2 + ((j + 1 : ℕ) : ℚ) * hq) / (2 + ((j + 1 : ℕ) : ℚ) * hq)) := by
    refine (floorRat_le (by lia) _).trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => floorRat_le (by lia) _)
      (by linarith)
  have hcast : (innerTrapLbQ x m : ℝ) ≤
      ∑ j ∈ Finset.range m,
        (hr / 2) *
          ((logSub1LbQ (2 + (j : ℚ) * hq) : ℝ) / (2 + (j : ℝ) * hr) +
            (logSub1LbQ (2 + ((j + 1 : ℕ) : ℚ) * hq) : ℝ) / (2 + ((j + 1 : ℕ) : ℝ) * hr)) := by
    have h := Rat.cast_le (K := ℝ).mpr houter_fl
    rw [Finset.mul_sum] at h
    push_cast at h
    refine h.trans_eq ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hqr]
    push_cast
    rfl
  refine hcast.trans ?_
  refine Finset.sum_le_sum fun j hj => ?_
  have hj_lt : j < m := Finset.mem_range.mp hj
  have hjm : ((j + 1 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast (by lia : j + 1 ≤ m)
  set a_q : ℚ := 2 + (j : ℚ) * hq
  set b_q : ℚ := 2 + ((j + 1 : ℕ) : ℚ) * hq
  have ha2 : 2 ≤ a_q := by dsimp [a_q]; nlinarith
  have hb2 : 2 ≤ b_q := by dsimp [b_q]; nlinarith
  have hab_q : a_q ≤ b_q := by dsimp [a_q, b_q]; push_cast; nlinarith
  have hb_le_x : b_q ≤ x := by
    dsimp [b_q, hq]
    have hm0 : (m : ℚ) ≠ 0 := by positivity
    have h1 : ((j + 1 : ℕ) : ℚ) * ((x - 2) / (m : ℚ)) ≤ (m : ℚ) * ((x - 2) / (m : ℚ)) :=
      mul_le_mul_of_nonneg_right hjm (div_nonneg (by linarith) (by positivity))
    have h2 : (m : ℚ) * ((x - 2) / (m : ℚ)) = x - 2 := by field_simp [hm0]
    linarith
  have hb4 : (b_q : ℝ) ≤ 4 := by exact_mod_cast hb_le_x.trans hx4
  have hab' : (a_q : ℝ) ≤ (b_q : ℝ) := by exact_mod_cast hab_q
  have ha2' : (2 : ℝ) ≤ (a_q : ℝ) := by exact_mod_cast ha2
  have ha_eq : (a_q : ℝ) = 2 + (j : ℝ) * hr := by dsimp [a_q]; rw [← hqr]; push_cast; rfl
  have hb_eq : (b_q : ℝ) = 2 + ((j + 1 : ℕ) : ℝ) * hr := by
    dsimp [b_q]; rw [← hqr]; push_cast; rfl
  have hdiff : (b_q : ℝ) - (a_q : ℝ) = hr := by rw [ha_eq, hb_eq]; push_cast; ring
  have htrap := trapezoid_le_integral_of_secondDeriv_nonpos hab'
    (fun t ht => hasDerivAt_innerQuadIntegrand (by linarith [ht.1]))
    (fun t ht => hasDerivAt_innerQuadIntegrand_deriv (by linarith [ht.1]))
    (innerQuadIntegrand_secondDeriv_continuousOn (by linarith) hab')
    (fun t ht => innerQuadIntegrand_secondDeriv_nonpos (by linarith [ht.1]) (by linarith [ht.2]))
  rw [hdiff, ha_eq, hb_eq] at htrap
  refine le_trans ?_ htrap
  refine mul_le_mul_of_nonneg_left ?_ (by dsimp [hr]; positivity)
  refine add_le_add ?_ ?_
  · rw [← ha_eq]
    exact div_le_div_of_nonneg_right (logSub1LbQ_le_log ha2) (by linarith)
  · rw [← hb_eq]
    exact div_le_div_of_nonneg_right (logSub1LbQ_le_log hb2) (by linarith)

/-- Soundness of the `m`-panel midpoint upper bound `innerMidUbQ`. -/
theorem integral_le_innerMidUbQ {x : ℚ} (hx2 : 2 ≤ x) (hx4 : x ≤ 4) {m : ℕ} (hm : 1 ≤ m) :
    ∫ u in (2 : ℝ)..(x : ℝ), innerQuadIntegrand u ≤ (innerMidUbQ x m : ℝ) := by
  have hx2' : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
  have hx4' : (x : ℝ) ≤ 4 := by exact_mod_cast hx4
  have hcont : ContinuousOn innerQuadIntegrand (Set.Icc (2 : ℝ) (x : ℝ)) := by
    unfold innerQuadIntegrand
    refine ContinuousOn.div ?_ continuousOn_id fun u hu => by linarith [hu.1]
    exact ContinuousOn.log (continuousOn_id.sub continuousOn_const) fun u hu => by
      show u - 1 ≠ 0; linarith [hu.1]
  rw [integral_split_uniform m hm hcont hx2']
  set hq : ℚ := (x - 2) / (m : ℚ)
  set hr : ℝ := ((x : ℝ) - 2) / (m : ℝ)
  have hq_nn : 0 ≤ hq := div_nonneg (by linarith) (by positivity)
  have hqr : (hq : ℝ) = hr := by dsimp [hq, hr]; push_cast; rfl
  have houter_cl :
      hq * ∑ j ∈ Finset.range m,
        (logSub1UbQ (2 + ((2 * j + 1 : ℕ) : ℚ) * hq / 2) /
          (2 + ((2 * j + 1 : ℕ) : ℚ) * hq / 2)) ≤ innerMidUbQ x m := by
    refine le_trans ?_ (le_ceilRat (by lia) _)
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => le_ceilRat (by lia) _) hq_nn
  have hcast :
      (∑ j ∈ Finset.range m,
        hr * ((logSub1UbQ (2 + ((2 * j + 1 : ℕ) : ℚ) * hq / 2) : ℝ) /
          (2 + ((2 * j + 1 : ℕ) : ℝ) * hr / 2))) ≤ (innerMidUbQ x m : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr houter_cl
    rw [Finset.mul_sum] at h
    push_cast at h
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hqr]
    push_cast
    rfl
  refine le_trans ?_ hcast
  refine Finset.sum_le_sum fun j hj => ?_
  have hj_lt : j < m := Finset.mem_range.mp hj
  have hjm : ((j + 1 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast (by lia : j + 1 ≤ m)
  set a_q : ℚ := 2 + (j : ℚ) * hq
  set b_q : ℚ := 2 + ((j + 1 : ℕ) : ℚ) * hq
  set mid_q : ℚ := 2 + ((2 * j + 1 : ℕ) : ℚ) * hq / 2
  have hab_q : a_q ≤ b_q := by dsimp [a_q, b_q]; push_cast; nlinarith
  have hb_le_x : b_q ≤ x := by
    dsimp [b_q, hq]
    have hm0 : (m : ℚ) ≠ 0 := by positivity
    have h1 : ((j + 1 : ℕ) : ℚ) * ((x - 2) / (m : ℚ)) ≤ (m : ℚ) * ((x - 2) / (m : ℚ)) :=
      mul_le_mul_of_nonneg_right hjm (div_nonneg (by linarith) (by positivity))
    have h2 : (m : ℚ) * ((x - 2) / (m : ℚ)) = x - 2 := by field_simp [hm0]
    linarith
  have hmid2 : 2 ≤ mid_q := by
    dsimp [mid_q]
    have hterm : (0 : ℚ) ≤ ((2 * j + 1 : ℕ) : ℚ) * hq / 2 := by positivity
    linarith
  have hmid_le_b : mid_q ≤ b_q := by dsimp [mid_q, b_q]; push_cast; nlinarith
  have hmid4 : mid_q ≤ 4 := (hmid_le_b.trans hb_le_x).trans hx4
  have hab' : (a_q : ℝ) ≤ (b_q : ℝ) := by exact_mod_cast hab_q
  have ha2' : (2 : ℝ) ≤ (a_q : ℝ) := by exact_mod_cast (by dsimp [a_q]; nlinarith : (2 : ℚ) ≤ a_q)
  have hb4' : (b_q : ℝ) ≤ 4 := by exact_mod_cast hb_le_x.trans hx4
  have ha_eq : (a_q : ℝ) = 2 + (j : ℝ) * hr := by dsimp [a_q]; rw [← hqr]; push_cast; rfl
  have hb_eq : (b_q : ℝ) = 2 + ((j + 1 : ℕ) : ℝ) * hr := by
    dsimp [b_q]; rw [← hqr]; push_cast; rfl
  have hmid_eq : ((a_q : ℝ) + (b_q : ℝ)) / 2 = (mid_q : ℝ) := by
    dsimp [a_q, b_q, mid_q]; push_cast; ring
  have hmid_eq' : (mid_q : ℝ) = 2 + ((2 * j + 1 : ℕ) : ℝ) * hr / 2 := by
    dsimp [mid_q]; rw [← hqr]; push_cast; rfl
  have hdiff : (b_q : ℝ) - (a_q : ℝ) = hr := by rw [ha_eq, hb_eq]; push_cast; ring
  have hmid_bd := integral_le_midpoint_of_secondDeriv_nonpos hab'
    (fun t ht => hasDerivAt_innerQuadIntegrand (by linarith [ht.1]))
    (fun t ht => hasDerivAt_innerQuadIntegrand_deriv (by linarith [ht.1]))
    (innerQuadIntegrand_secondDeriv_continuousOn (by linarith) hab')
    (fun t ht => innerQuadIntegrand_secondDeriv_nonpos (by linarith [ht.1]) (by linarith [ht.2]))
  rw [hdiff, hmid_eq, ha_eq, hb_eq] at hmid_bd
  refine hmid_bd.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by dsimp [hr]; positivity)
  rw [← hmid_eq']
  unfold innerQuadIntegrand
  have hmid_pos : (0 : ℝ) ≤ (mid_q : ℝ) := by
    have : (2 : ℝ) ≤ (mid_q : ℝ) := by exact_mod_cast hmid2
    linarith
  exact div_le_div_of_nonneg_right (log_le_logSub1UbQ hmid2 hmid4) hmid_pos

end QuadratureRules

section CertifiedBuchstabBounds

/-- Computable rational upper bound on `buchstabF cBuchstab s` for `0 < s ≤ 5`
(outward-rounded to `10⁻⁶`). -/
def buchstabFUbQ (s : ℚ) (m : ℕ) : ℚ :=
  if s ≤ 3 then ceilRat 1000000 ((35626 / 10000 : ℚ) / s)
  else ceilRat 1000000 (((35626 / 10000 : ℚ) / s) * (1 + innerMidUbQ (s - 1) m))

/-- Computable rational lower bound on `buchstabf cBuchstab s` for `5 ≤ s ≤ 6`
(outward-rounded to `10⁻⁶`). -/
def buchstabfLbQ (s : ℚ) (M_out m_in : ℕ) : ℚ :=
  let h := (s - 4) / (M_out : ℚ)
  let outerLb : ℚ → ℚ := fun t => floorRat 1000000 (innerTrapLbQ (t - 1) m_in / t)
  let trap := (h / 2) * ∑ j ∈ Finset.range M_out,
    (outerLb (3 + (j : ℚ) * h) + outerLb (3 + ((j + 1 : ℕ) : ℚ) * h))
  let err := (M_out : ℚ) * (3 / 10 : ℚ) * h ^ 3 / 12
  floorRat 1000000 (((35620 / 10000 : ℚ) / s) * (logSub1Lb56Q s + trap - err))

/-- Soundness of `buchstabFUbQ`: for `0 < s ≤ 5` and `1 ≤ m`,
`buchstabF cBuchstab s ≤ buchstabFUbQ s m`. -/
theorem buchstabF_le_buchstabFUbQ {s : ℚ} (hs0 : 0 < s) (hs5 : s ≤ 5) {m : ℕ} (hm : 1 ≤ m) :
    buchstabF cBuchstab (s : ℝ) ≤ (buchstabFUbQ s m : ℝ) := by
  have hs0' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs0
  have hc_hi : cBuchstab < (35626 / 10000 : ℝ) := cBuchstab_bounds.2
  unfold buchstabFUbQ
  split_ifs with hs3
  · have hs3' : (s : ℝ) ≤ 3 := by exact_mod_cast hs3
    rw [buchstabF_on_zero_three cBuchstab hs0' hs3']
    have hcl := Rat.cast_le (K := ℝ).mpr (le_ceilRat (D := 1000000) (by lia) ((35626 / 10000 : ℚ) / s))
    push_cast at hcl
    exact (div_le_div_of_nonneg_right hc_hi.le hs0'.le).trans hcl
  · have hs3_gt : 3 < s := lt_of_not_ge hs3
    have hs3' : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs3_gt.le
    have hs5' : (s : ℝ) ≤ 5 := by exact_mod_cast hs5
    rw [buchstabF_eq_on_3_5 cBuchstab hs3' hs5']
    have hint_bd := integral_le_innerMidUbQ (x := s - 1) (by linarith) (by linarith) hm
    have hint_nn : 0 ≤ ∫ t in (2 : ℝ)..((s : ℝ) - 1), Real.log (t - 1) / t :=
      integral_nonneg (by linarith) fun t ht => innerQuadIntegrand_nonneg ht.1
    have h1 : cBuchstab / (s : ℝ) ≤ (35626 / 10000 : ℝ) / (s : ℝ) :=
      div_le_div_of_nonneg_right hc_hi.le hs0'.le
    have h2 : 1 + ∫ t in (2 : ℝ)..((s : ℝ) - 1), Real.log (t - 1) / t ≤
        1 + (innerMidUbQ (s - 1) m : ℝ) := by
      have : (∫ t in (2 : ℝ)..((s : ℝ) - 1), Real.log (t - 1) / t) =
          ∫ u in (2 : ℝ)..(((s - 1 : ℚ) : ℝ)), innerQuadIntegrand u := by
        push_cast; rfl
      rw [this]; linarith
    have hcl := Rat.cast_le (K := ℝ).mpr
      (le_ceilRat (D := 1000000) (by lia) (((35626 / 10000 : ℚ) / s) * (1 + innerMidUbQ (s - 1) m)))
    push_cast at hcl
    exact (mul_le_mul h1 h2 (by linarith) (div_nonneg (by norm_num) hs0'.le)).trans hcl

private lemma outerQuadIntegrand_secondDeriv_continuousOn {a b : ℝ} (ha : 2 < a) (_hab : a ≤ b) :
    ContinuousOn outerQuadIntegrand_secondDeriv (Set.Icc a b) := by
  unfold outerQuadIntegrand_secondDeriv
  have hshift_gt1 : ∀ t ∈ Set.Icc a b, 1 < t - 1 := fun t ht => by linarith [ht.1]
  have h1 : ContinuousOn (fun t : ℝ => innerQuadIntegrand_deriv (t - 1) / t) (Set.Icc a b) := by
    refine ContinuousOn.div ?_ continuousOn_id fun t ht => by linarith [ht.1]
    have hd : ContinuousOn innerQuadIntegrand_deriv (Set.Ioi 1) := by
      unfold innerQuadIntegrand_deriv
      refine ContinuousOn.sub ?_ ?_
      · exact continuousOn_const.div (continuousOn_id.mul (continuousOn_id.sub continuousOn_const))
          fun u hu => mul_ne_zero (by linarith [Set.mem_Ioi.mp hu])
            (by show u - 1 ≠ 0; linarith [Set.mem_Ioi.mp hu])
      · exact (ContinuousOn.log (continuousOn_id.sub continuousOn_const)
          fun u hu => by show u - 1 ≠ 0; linarith [Set.mem_Ioi.mp hu]).div
            (continuousOn_id.pow 2) fun u hu => pow_ne_zero 2 (by linarith [Set.mem_Ioi.mp hu])
    exact hd.comp (continuousOn_id.sub continuousOn_const) fun t ht => hshift_gt1 t ht
  have h2 : ContinuousOn (fun t : ℝ => 2 * innerQuadIntegrand (t - 1) / t ^ 2) (Set.Icc a b) := by
    refine ContinuousOn.div ?_ (continuousOn_id.pow 2) fun t ht => pow_ne_zero 2 (by linarith [ht.1])
    refine continuousOn_const.mul ?_
    have hi : ContinuousOn innerQuadIntegrand (Set.Ioi 1) := by
      unfold innerQuadIntegrand
      exact (ContinuousOn.log (continuousOn_id.sub continuousOn_const)
        fun u hu => by show u - 1 ≠ 0; linarith [Set.mem_Ioi.mp hu]).div
          continuousOn_id fun u hu => by linarith [Set.mem_Ioi.mp hu]
    exact hi.comp (continuousOn_id.sub continuousOn_const) fun t ht => hshift_gt1 t ht
  have h3 : ContinuousOn
      (fun t : ℝ => 2 * (∫ u in (2 : ℝ)..(t - 1), innerQuadIntegrand u) / t ^ 3) (Set.Icc a b) := by
    refine ContinuousOn.div ?_ (continuousOn_id.pow 3) fun t ht => pow_ne_zero 3 (by linarith [ht.1])
    refine continuousOn_const.mul ?_
    have hprim : ContinuousOn (fun w : ℝ => ∫ u in (2 : ℝ)..w, innerQuadIntegrand u)
        (Set.Icc (a - 1) (b - 1)) := by
      have hhi : ContinuousOn innerQuadIntegrand (Set.Ioi 1) := by
        unfold innerQuadIntegrand
        exact (ContinuousOn.log (continuousOn_id.sub continuousOn_const)
          fun u hu => by show u - 1 ≠ 0; linarith [Set.mem_Ioi.mp hu]).div
            continuousOn_id fun u hu => by linarith [Set.mem_Ioi.mp hu]
      have hle_mm : min (2 : ℝ) (a - 1) ≤ max (2 : ℝ) (b - 1) :=
        le_trans (min_le_left _ _) (le_max_left _ _)
      have hint_all : IntervalIntegrable innerQuadIntegrand volume
          (min (2 : ℝ) (a - 1)) (max (2 : ℝ) (b - 1)) := by
        refine ContinuousOn.intervalIntegrable ?_
        refine hhi.mono fun u hu => ?_
        rw [uIcc_of_le hle_mm] at hu
        simp only [Set.mem_Ioi]
        have : 1 < min (2 : ℝ) (a - 1) := lt_min (by norm_num) (by linarith)
        linarith [hu.1]
      have h2mem : (2 : ℝ) ∈ uIcc (min (2 : ℝ) (a - 1)) (max (2 : ℝ) (b - 1)) := by
        rw [uIcc_of_le hle_mm]
        exact ⟨min_le_left _ _, le_max_left _ _⟩
      exact (intervalIntegral.continuousOn_primitive_interval' hint_all h2mem).mono fun w hw => by
        rw [uIcc_of_le hle_mm]
        exact ⟨le_trans (min_le_right _ _) hw.1, le_trans hw.2 (le_max_right _ _)⟩
    exact hprim.comp (continuousOn_id.sub continuousOn_const)
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact (h1.sub h2).add h3

/-- Soundness of `buchstabfLbQ`: for `5 ≤ s ≤ 6`, `1 ≤ M_out`, `1 ≤ m_in`,
`buchstabfLbQ s M_out m_in ≤ buchstabf cBuchstab s`. -/
theorem buchstabfLbQ_le_buchstabf {s : ℚ} (hs5 : 5 ≤ s) (hs6 : s ≤ 6)
    {M_out m_in : ℕ} (hM : 1 ≤ M_out) (hm : 1 ≤ m_in) :
    (buchstabfLbQ s M_out m_in : ℝ) ≤ buchstabf cBuchstab (s : ℝ) := by
  have hs5' : (5 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs5
  have hs6' : (s : ℝ) ≤ 6 := by exact_mod_cast hs6
  have hs4' : (4 : ℝ) ≤ (s : ℝ) := by linarith
  have hs0' : (0 : ℝ) < (s : ℝ) := by linarith
  rw [buchstabf_eq_on_4_6 cBuchstab hs4' hs6']
  have houter_cont : ContinuousOn outerQuadIntegrand (Set.Icc (3 : ℝ) ((s : ℝ) - 1)) := fun t ht =>
    (hasDerivAt_outerQuadIntegrand (by linarith [ht.1])).continuousAt.continuousWithinAt
  have houter_eq :
      (∫ t in (3 : ℝ)..((s : ℝ) - 1),
        (1 / t) * ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u) =
      ∫ t in (3 : ℝ)..((s : ℝ) - 1), outerQuadIntegrand t := rfl
  rw [houter_eq, integral_split_uniform M_out hM houter_cont (by linarith)]
  set hq : ℚ := (s - 4) / (M_out : ℚ)
  set hr : ℝ := ((s : ℝ) - 1 - 3) / (M_out : ℝ)
  have hqr : (hq : ℝ) = hr := by dsimp [hq, hr]; push_cast; ring
  have hq_nn : 0 ≤ hq := div_nonneg (by linarith) (by positivity)
  have hr_nn : 0 ≤ hr := by rw [← hqr]; exact_mod_cast hq_nn
  have htrap_sum :
      (hr / 2) * ∑ j ∈ Finset.range M_out,
          ((innerTrapLbQ (3 + (j : ℚ) * hq - 1) m_in : ℝ) / (3 + (j : ℝ) * hr) +
            (innerTrapLbQ (3 + ((j + 1 : ℕ) : ℚ) * hq - 1) m_in : ℝ) /
              (3 + ((j + 1 : ℕ) : ℝ) * hr)) -
        (M_out : ℝ) * (3 / 10 : ℝ) * hr ^ 3 / 12 ≤
      ∑ j ∈ Finset.range M_out,
        ∫ t in (3 + (j : ℝ) * hr)..(3 + ((j + 1 : ℕ) : ℝ) * hr), outerQuadIntegrand t := by
    have herr_sum : (M_out : ℝ) * (3 / 10 : ℝ) * hr ^ 3 / 12 =
        ∑ _j ∈ Finset.range M_out, (3 / 10 : ℝ) * hr ^ 3 / 12 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    rw [Finset.mul_sum, herr_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_lt : j < M_out := Finset.mem_range.mp hj
    have hjm : ((j + 1 : ℕ) : ℚ) ≤ (M_out : ℚ) := by exact_mod_cast (by lia : j + 1 ≤ M_out)
    set a_q : ℚ := 3 + (j : ℚ) * hq
    set b_q : ℚ := 3 + ((j + 1 : ℕ) : ℚ) * hq
    have ha3 : 3 ≤ a_q := by dsimp [a_q]; nlinarith
    have hb3 : 3 ≤ b_q := by dsimp [b_q]; nlinarith
    have hab_q : a_q ≤ b_q := by dsimp [a_q, b_q]; push_cast; nlinarith
    have hb_le_s1 : b_q ≤ s - 1 := by
      dsimp [b_q, hq]
      have hM0 : (M_out : ℚ) ≠ 0 := by positivity
      have h1 : ((j + 1 : ℕ) : ℚ) * ((s - 4) / (M_out : ℚ)) ≤
          (M_out : ℚ) * ((s - 4) / (M_out : ℚ)) :=
        mul_le_mul_of_nonneg_right hjm (div_nonneg (by linarith) (by positivity))
      have h2 : (M_out : ℚ) * ((s - 4) / (M_out : ℚ)) = s - 4 := by field_simp [hM0]
      linarith
    have hb5 : b_q ≤ 5 := hb_le_s1.trans (by linarith)
    have ha5 : a_q ≤ 5 := hab_q.trans hb5
    have hab' : (a_q : ℝ) ≤ (b_q : ℝ) := by exact_mod_cast hab_q
    have ha3' : (3 : ℝ) ≤ (a_q : ℝ) := by exact_mod_cast ha3
    have hb5' : (b_q : ℝ) ≤ 5 := by exact_mod_cast hb5
    have ha_eq : (a_q : ℝ) = 3 + (j : ℝ) * hr := by dsimp [a_q]; rw [← hqr]; push_cast; rfl
    have hb_eq : (b_q : ℝ) = 3 + ((j + 1 : ℕ) : ℝ) * hr := by
      dsimp [b_q]; rw [← hqr]; push_cast; rfl
    have hdiff : (b_q : ℝ) - (a_q : ℝ) = hr := by rw [ha_eq, hb_eq]; push_cast; ring
    have hbd := trapezoid_error_bound (M := (3 / 10 : ℝ)) hab'
      (fun t ht => hasDerivAt_outerQuadIntegrand (by linarith [ht.1]))
      (fun t ht => hasDerivAt_outerQuadIntegrand_deriv (by linarith [ht.1]))
      (outerQuadIntegrand_secondDeriv_continuousOn (by linarith) hab')
      (fun t ht => abs_outerQuadIntegrand_secondDeriv_le (by linarith [ht.1]) (by linarith [ht.2]))
    have hlow := (abs_sub_le_iff.mp hbd).2
    rw [hdiff, ha_eq, hb_eq] at hlow
    have houter_a : (innerTrapLbQ (a_q - 1) m_in : ℝ) / (a_q : ℝ) ≤
        outerQuadIntegrand (a_q : ℝ) := by
      unfold outerQuadIntegrand
      rw [one_div_mul_eq_div]
      have hinner := innerTrapLbQ_le_integral (x := a_q - 1) (by linarith) (by linarith) hm
      push_cast at hinner
      exact div_le_div_of_nonneg_right hinner (by linarith)
    have houter_b : (innerTrapLbQ (b_q - 1) m_in : ℝ) / (b_q : ℝ) ≤
        outerQuadIntegrand (b_q : ℝ) := by
      unfold outerQuadIntegrand
      rw [one_div_mul_eq_div]
      have hinner := innerTrapLbQ_le_integral (x := b_q - 1) (by linarith) (by linarith) hm
      push_cast at hinner
      exact div_le_div_of_nonneg_right hinner (by linarith)
    have hsum_le :
        (hr / 2) *
            ((innerTrapLbQ (a_q - 1) m_in : ℝ) / (3 + (j : ℝ) * hr) +
              (innerTrapLbQ (b_q - 1) m_in : ℝ) / (3 + ((j + 1 : ℕ) : ℝ) * hr)) ≤
          (hr / 2) * (outerQuadIntegrand (3 + (j : ℝ) * hr) +
            outerQuadIntegrand (3 + ((j + 1 : ℕ) : ℝ) * hr)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [← ha_eq, ← hb_eq]
      exact add_le_add houter_a houter_b
    linarith
  have hlog_bd := logSub1Lb56Q_le_log hs5
  have hc_lo : (35620 / 10000 : ℝ) < cBuchstab := cBuchstab_bounds.1
  have hbr_nn : 0 ≤ Real.log ((s : ℝ) - 1) +
      ∑ j ∈ Finset.range M_out,
        ∫ t in (3 + (j : ℝ) * hr)..(3 + ((j + 1 : ℕ) : ℝ) * hr), outerQuadIntegrand t := by
    have h1 : 0 ≤ Real.log ((s : ℝ) - 1) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ ∑ j ∈ Finset.range M_out,
        ∫ t in (3 + (j : ℝ) * hr)..(3 + ((j + 1 : ℕ) : ℝ) * hr), outerQuadIntegrand t := by
      rw [← integral_split_uniform M_out hM houter_cont (by linarith)]
      refine integral_nonneg (by linarith) fun t ht => ?_
      unfold outerQuadIntegrand
      exact mul_nonneg (one_div_nonneg.mpr (by linarith [ht.1]))
        (integral_nonneg (by linarith [ht.1]) fun u hu => innerQuadIntegrand_nonneg hu.1)
    linarith
  have hfl_q : buchstabfLbQ s M_out m_in ≤
      ((35620 / 10000 : ℚ) / s) *
        (logSub1Lb56Q s +
          (hq / 2) * ∑ j ∈ Finset.range M_out,
            (innerTrapLbQ (3 + (j : ℚ) * hq - 1) m_in / (3 + (j : ℚ) * hq) +
              innerTrapLbQ (3 + ((j + 1 : ℕ) : ℚ) * hq - 1) m_in /
                (3 + ((j + 1 : ℕ) : ℚ) * hq)) -
          (M_out : ℚ) * (3 / 10 : ℚ) * hq ^ 3 / 12) := by
    unfold buchstabfLbQ
    refine (floorRat_le (by lia) _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num) (by linarith))
    have hsum_fl :
        (hq / 2) * ∑ j ∈ Finset.range M_out,
            (floorRat 1000000 (innerTrapLbQ (3 + (j : ℚ) * hq - 1) m_in / (3 + (j : ℚ) * hq)) +
              floorRat 1000000
                (innerTrapLbQ (3 + ((j + 1 : ℕ) : ℚ) * hq - 1) m_in /
                  (3 + ((j + 1 : ℕ) : ℚ) * hq))) ≤
          (hq / 2) * ∑ j ∈ Finset.range M_out,
            (innerTrapLbQ (3 + (j : ℚ) * hq - 1) m_in / (3 + (j : ℚ) * hq) +
              innerTrapLbQ (3 + ((j + 1 : ℕ) : ℚ) * hq - 1) m_in /
                (3 + ((j + 1 : ℕ) : ℚ) * hq)) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by linarith)
      exact add_le_add (floorRat_le (by lia) _) (floorRat_le (by lia) _)
    linarith
  have hcast : (buchstabfLbQ s M_out m_in : ℝ) ≤
      ((35620 / 10000 : ℝ) / (s : ℝ)) *
        ((logSub1Lb56Q s : ℝ) +
          ((hr / 2) * ∑ j ∈ Finset.range M_out,
            ((innerTrapLbQ (3 + (j : ℚ) * hq - 1) m_in : ℝ) / (3 + (j : ℝ) * hr) +
              (innerTrapLbQ (3 + ((j + 1 : ℕ) : ℚ) * hq - 1) m_in : ℝ) /
                (3 + ((j + 1 : ℕ) : ℝ) * hr))) -
          (M_out : ℝ) * (3 / 10 : ℝ) * hr ^ 3 / 12) := by
    have h := Rat.cast_le (K := ℝ).mpr hfl_q
    push_cast at h
    refine h.trans_eq ?_
    rw [hqr]
    push_cast
    rfl
  have hmul1 :
      ((35620 / 10000 : ℝ) / (s : ℝ)) *
          ((logSub1Lb56Q s : ℝ) +
            (hr / 2) * ∑ j ∈ Finset.range M_out,
              ((innerTrapLbQ (3 + (j : ℚ) * hq - 1) m_in : ℝ) / (3 + (j : ℝ) * hr) +
                (innerTrapLbQ (3 + ((j + 1 : ℕ) : ℚ) * hq - 1) m_in : ℝ) /
                  (3 + ((j + 1 : ℕ) : ℝ) * hr)) -
            (M_out : ℝ) * (3 / 10 : ℝ) * hr ^ 3 / 12) ≤
        ((35620 / 10000 : ℝ) / (s : ℝ)) *
          (Real.log ((s : ℝ) - 1) +
            ∑ j ∈ Finset.range M_out,
              ∫ t in (3 + (j : ℝ) * hr)..(3 + ((j + 1 : ℕ) : ℝ) * hr), outerQuadIntegrand t) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by norm_num) hs0'.le)
  have hmul2 :
      ((35620 / 10000 : ℝ) / (s : ℝ)) *
          (Real.log ((s : ℝ) - 1) +
            ∑ j ∈ Finset.range M_out,
              ∫ t in (3 + (j : ℝ) * hr)..(3 + ((j + 1 : ℕ) : ℝ) * hr), outerQuadIntegrand t) ≤
        (cBuchstab / (s : ℝ)) *
          (Real.log ((s : ℝ) - 1) +
            ∑ j ∈ Finset.range M_out,
              ∫ t in (3 + (j : ℝ) * hr)..(3 + ((j + 1 : ℕ) : ℝ) * hr), outerQuadIntegrand t) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc_lo.le hs0'.le) hbr_nn
  exact (hcast.trans hmul1).trans hmul2

private lemma buchstabf_ge_of_rat_cert {s_0 c_lb : ℚ} (h5 : 5 ≤ s_0) (h6 : s_0 ≤ 6)
    (hrat : c_lb ≤ buchstabfLbQ s_0 8 8) {s : ℝ} (hs : (s_0 : ℝ) ≤ s) :
    (c_lb : ℝ) ≤ buchstabf cBuchstab s := by
  have h1 : (c_lb : ℝ) ≤ (buchstabfLbQ s_0 8 8 : ℝ) := Rat.cast_le (K := ℝ).mpr hrat
  have h2 := buchstabfLbQ_le_buchstabf h5 h6 (M_out := 8) (m_in := 8) (by lia) (by lia)
  have hs0_pos : (0 : ℝ) < (s_0 : ℝ) := by
    have : (5 : ℝ) ≤ (s_0 : ℝ) := by exact_mod_cast h5
    linarith
  exact le_trans (h1.trans h2)
    (buchstabf_monotoneOn cBuchstab_pos hs0_pos (lt_of_lt_of_le hs0_pos hs) hs)

/-- Certified rational lower bound: `∀ s ≥ 5.15, 9983 / 10000 ≤ buchstabf cBuchstab s`. -/
theorem buchstabf_cBuchstab_ge_of_ge_515 {s : ℝ} (hs : (515 / 100 : ℝ) ≤ s) :
    (9983 / 10000 : ℝ) ≤ buchstabf cBuchstab s := by
  have h := buchstabf_ge_of_rat_cert (s_0 := (515 / 100 : ℚ)) (c_lb := (9983 / 10000 : ℚ))
    (by norm_num) (by norm_num) (by decide +kernel) (by push_cast; exact hs)
  push_cast at h
  exact h

/-- Certified rational lower bound: `∀ s ≥ 5.19, 9984 / 10000 ≤ buchstabf cBuchstab s`. -/
theorem buchstabf_cBuchstab_ge_of_ge_519 {s : ℝ} (hs : (519 / 100 : ℝ) ≤ s) :
    (9984 / 10000 : ℝ) ≤ buchstabf cBuchstab s := by
  have h := buchstabf_ge_of_rat_cert (s_0 := (519 / 100 : ℚ)) (c_lb := (9984 / 10000 : ℚ))
    (by norm_num) (by norm_num) (by decide +kernel) (by push_cast; exact hs)
  push_cast at h
  exact h

/-- Certified rational lower bound: `∀ s ≥ 5.20, 9984 / 10000 ≤ buchstabf cBuchstab s`. -/
theorem buchstabf_cBuchstab_ge_of_ge_520 {s : ℝ} (hs : (520 / 100 : ℝ) ≤ s) :
    (9984 / 10000 : ℝ) ≤ buchstabf cBuchstab s :=
  buchstabf_cBuchstab_ge_of_ge_519 (by linarith)

/-- Certified rational lower bound: `∀ s ≥ 5.28, 9985 / 10000 ≤ buchstabf cBuchstab s`. -/
theorem buchstabf_cBuchstab_ge_of_ge_528 {s : ℝ} (hs : (528 / 100 : ℝ) ≤ s) :
    (9985 / 10000 : ℝ) ≤ buchstabf cBuchstab s := by
  have h := buchstabf_ge_of_rat_cert (s_0 := (528 / 100 : ℚ)) (c_lb := (9985 / 10000 : ℚ))
    (by norm_num) (by norm_num) (by decide +kernel) (by push_cast; exact hs)
  push_cast at h
  exact h

/-- Certified rational lower bound: `∀ s ≥ 5.30, 9986 / 10000 ≤ buchstabf cBuchstab s`. -/
theorem buchstabf_cBuchstab_ge_of_ge_530 {s : ℝ} (hs : (530 / 100 : ℝ) ≤ s) :
    (9986 / 10000 : ℝ) ≤ buchstabf cBuchstab s := by
  have h := buchstabf_ge_of_rat_cert (s_0 := (530 / 100 : ℚ)) (c_lb := (9986 / 10000 : ℚ))
    (by norm_num) (by norm_num) (by decide +kernel) (by push_cast; exact hs)
  push_cast at h
  exact h

end CertifiedBuchstabBounds

section StieltjesPanelBounds

/-- Prime-reciprocal panel bound in `1 / q` form on a partition `x : Fin (K + 1) → ℝ`:
for every panel `k`, `∑_{q ∈ [⌈x_k⌉, ⌈x_{k+1}⌉), q prime, q ∤ N} 1/q ≤ log(log x_{k+1} / log x_k) + δ_rec`.
Matches the summation-by-parts prime-reciprocal bound proved from `CesaroExplicitFormula`. -/
def PrimeRecipPanelBound (N : ℕ) {K : ℕ} (x : Fin (K + 1) → ℝ) (δ_rec : ℝ) : Prop :=
  ∀ k : Fin K,
    ∑ q ∈ (Finset.Ico (Nat.ceil (x k.castSucc)) (Nat.ceil (x k.succ))).filter
        (fun q => q.Prime ∧ ¬ q ∣ N),
      (1 : ℝ) / (q : ℝ) ≤
    Real.log (Real.log (x k.succ) / Real.log (x k.castSucc)) + δ_rec

/-- Prime-reciprocal panel bound in shifted-totient `1 / (q - 1)` form. -/
def PrimeRecipPredPanelBound (N : ℕ) {K : ℕ} (x : Fin (K + 1) → ℝ) (δ_rec : ℝ) : Prop :=
  ∀ k : Fin K,
    ∑ q ∈ (Finset.Ico (Nat.ceil (x k.castSucc)) (Nat.ceil (x k.succ))).filter
        (fun q => q.Prime ∧ ¬ q ∣ N),
      (1 : ℝ) / ((q : ℝ) - 1) ≤
    Real.log (Real.log (x k.succ) / Real.log (x k.castSucc)) + δ_rec

private lemma sum_Ico_inv_mul_pred_le {a b : ℕ} (ha : 2 ≤ a) :
    ∑ q ∈ Finset.Ico a b, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤ 1 / ((a : ℝ) - 1) := by
  rcases le_or_gt b a with hba | hab
  · rw [Finset.Ico_eq_empty_of_le hba, Finset.sum_empty]
    have ha' : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    exact one_div_nonneg.mpr (by linarith)
  · have htele : ∀ n : ℕ, a ≤ n →
        ∑ q ∈ Finset.Ico a n, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) =
          1 / ((a : ℝ) - 1) - 1 / ((n : ℝ) - 1) := by
      intro n
      induction n with
      | zero => intro h; lia
      | succ n ih =>
        intro h
        rcases eq_or_lt_of_le h with rfl | hlt
        · simp
        · have han : a ≤ n := by lia
          rw [Finset.sum_Ico_succ_top han, ih han]
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by lia : 2 ≤ n)
          have hstep : (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) =
              1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
            field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith]
            ring
          have hcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
          rw [hstep, hcast]
          ring
    rw [htele b hab.le]
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by lia : 2 ≤ b)
    have hnn : 0 ≤ 1 / ((b : ℝ) - 1) := one_div_nonneg.mpr (by linarith)
    linarith

/-- Converts a `1 / q` prime-reciprocal panel bound into a `1 / (q - 1)` panel bound
with additive shift `1 / (x 0 - 1)`. -/
theorem primeRecipPredPanelBound_of_primeRecip {N K : ℕ} {x : Fin (K + 1) → ℝ} {δ_rec : ℝ}
    (hx2 : 2 ≤ x 0) (hx_mono : Monotone x)
    (hrec : PrimeRecipPanelBound N x δ_rec) :
    PrimeRecipPredPanelBound N x (δ_rec + 1 / (x 0 - 1)) := by
  intro k
  set S := (Finset.Ico (Nat.ceil (x k.castSucc)) (Nat.ceil (x k.succ))).filter
    (fun q => q.Prime ∧ ¬ q ∣ N)
  have hsplit :
      (∑ q ∈ S, (1 : ℝ) / ((q : ℝ) - 1)) =
        (∑ q ∈ S, (1 : ℝ) / (q : ℝ)) +
          ∑ q ∈ S, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.1.two_le
    field_simp [show (q : ℝ) ≠ 0 by linarith, show (q : ℝ) - 1 ≠ 0 by linarith]
    ring
  rw [hsplit]
  have h1 := hrec k
  have hx0_le : x 0 ≤ x k.castSucc := hx_mono (Fin.zero_le k.castSucc)
  have hceil_ge2 : 2 ≤ Nat.ceil (x k.castSucc) := by
    have hcl := Nat.le_ceil (x k.castSucc)
    have h2 : (2 : ℝ) ≤ (Nat.ceil (x k.castSucc) : ℝ) := by linarith
    exact_mod_cast h2
  have h2 : ∑ q ∈ S, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤ 1 / (x 0 - 1) := by
    have hsub : S ⊆ Finset.Ico (Nat.ceil (x k.castSucc)) (Nat.ceil (x k.succ)) :=
      Finset.filter_subset _ _
    have hle1 : ∑ q ∈ S, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤
        ∑ q ∈ Finset.Ico (Nat.ceil (x k.castSucc)) (Nat.ceil (x k.succ)),
          (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => ?_
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast le_trans hceil_ge2 (Finset.mem_Ico.mp hq).1
      exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
    have hle2 := sum_Ico_inv_mul_pred_le (b := Nat.ceil (x k.succ)) hceil_ge2
    have hle3 : (1 : ℝ) / ((Nat.ceil (x k.castSucc) : ℝ) - 1) ≤ 1 / (x 0 - 1) := by
      refine one_div_le_one_div_of_le (by linarith) ?_
      have hcl := Nat.le_ceil (x k.castSucc)
      linarith
    exact (hle1.trans hle2).trans hle3
  linarith

private lemma finset_Ico_subset_biUnion_panels {K : ℕ} (c : Fin (K + 1) → ℕ)
    {z y : ℕ} (hz : c 0 ≤ z) (hy : y ≤ c (Fin.last K)) :
    Finset.Ico z y ⊆
      (Finset.univ : Finset (Fin K)).biUnion (fun k => Finset.Ico (c k.castSucc) (c k.succ)) := by
  intro q hq
  obtain ⟨hzq, hqy⟩ := Finset.mem_Ico.mp hq
  have h0 : c 0 ≤ q := le_trans hz hzq
  have hlast : q < c (Fin.last K) := lt_of_lt_of_le hqy hy
  have hnat : ∃ n : ℕ, ∃ h : n < K + 1, q < c ⟨n, h⟩ :=
    ⟨K, Nat.lt_succ_self K, hlast⟩
  let n := Nat.find hnat
  have hn_spec := Nat.find_spec hnat
  obtain ⟨hn_lt, hq_lt⟩ := hn_spec
  have hn_pos : 0 < n := by
    by_contra h0'
    have hn0 : n = 0 := by lia
    have : q < c 0 := by
      have heq : (⟨n, hn_lt⟩ : Fin (K + 1)) = 0 := Fin.ext hn0
      rw [← heq]; exact hq_lt
    lia
  let k : Fin K := ⟨n - 1, by lia⟩
  have hk_succ : k.succ = ⟨n, hn_lt⟩ := Fin.ext (by simp [k]; lia)
  have hprev : c k.castSucc ≤ q := by
    by_contra hlt
    push Not at hlt
    have hmin := Nat.find_min hnat (m := n - 1) (by lia)
    exact hmin ⟨by lia, hlt⟩
  rw [Finset.mem_biUnion]
  exact ⟨k, Finset.mem_univ k, Finset.mem_Ico.mpr ⟨hprev, hk_succ ▸ hq_lt⟩⟩

private lemma panels_pairwiseDisjoint {K : ℕ} {c : Fin (K + 1) → ℕ} (hc_mono : Monotone c)
    (P : Fin K → Finset ℕ) (hP : ∀ k, P k ⊆ Finset.Ico (c k.castSucc) (c k.succ)) :
    ((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint P := by
  intro k₁ _ k₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro q hq1 hq2
  have h1 := Finset.mem_Ico.mp (hP k₁ hq1)
  have h2 := Finset.mem_Ico.mp (hP k₂ hq2)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : k₁.succ ≤ k₂.castSucc := by
      change k₁.val + 1 ≤ k₂.val
      have : k₁.val < k₂.val := hlt
      lia
    have hc : c k₁.succ ≤ c k₂.castSucc := hc_mono hle
    lia
  · have hle : k₂.succ ≤ k₁.castSucc := by
      change k₂.val + 1 ≤ k₁.val
      have : k₂.val < k₁.val := hgt
      lia
    have hc : c k₂.succ ≤ c k₁.castSucc := hc_mono hle
    lia

/-- **General `K`-Panel Stieltjes Upper Bound**:
For any monotone partition `x : Fin (K + 1) → ℝ` covering `[z, y)` (`⌈x 0⌉ ≤ z`, `y ≤ ⌈x K⌉`),
any pointwise lower bounds `0 < s_lo k ≤ (log D_U - log (x_{k+1})) / log z`, and any
upper bounds `buchstabF cBuchstab (s_lo k) ≤ F_ub k`, bounds
`(1/2) ∑_{q ∈ midPrimes N z y} (1/(q - 1)) * (buchstabF cBuchstab s_q + err)`
from above using `PrimeRecipPredPanelBound`. -/
theorem stieltjes_midPrimes_buchstabF_panel_ub {N z y K : ℕ}
    {x : Fin (K + 1) → ℝ} {s_lo F_ub : Fin K → ℝ} {D_U err δ_rec : ℝ}
    (hx_mono : Monotone x)
    (hx0_le_z : Nat.ceil (x 0) ≤ z) (hy_le_xK : y ≤ Nat.ceil (x (Fin.last K)))
    (hz2 : 2 ≤ z) (herr_nn : 0 ≤ err)
    (hs_pos : ∀ k : Fin K, 0 < s_lo k)
    (hs_le : ∀ k : Fin K,
      s_lo k ≤ (Real.log D_U - Real.log (x k.succ)) / Real.log (z : ℝ))
    (hF_ub : ∀ k : Fin K, buchstabF cBuchstab (s_lo k) ≤ F_ub k)
    (hrec : PrimeRecipPredPanelBound N x δ_rec) :
    (1 / 2 : ℝ) *
        ∑ q ∈ BuchstabSwitchingK2.midPrimes N z y,
          (1 / ((q : ℝ) - 1)) *
            (buchstabF cBuchstab ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) + err) ≤
      (1 / 2 : ℝ) *
        ∑ k : Fin K,
          (F_ub k + err) *
            (Real.log (Real.log (x k.succ) / Real.log (x k.castSucc)) + δ_rec) := by
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  let c : Fin (K + 1) → ℕ := fun i => Nat.ceil (x i)
  have hc_mono : Monotone c := fun i j hij => Nat.ceil_mono (hx_mono hij)
  let P : Fin K → Finset ℕ := fun k =>
    (Finset.Ico (c k.castSucc) (c k.succ)).filter (fun q => q.Prime ∧ ¬ q ∣ N)
  have hsub : BuchstabSwitchingK2.midPrimes N z y ⊆ (Finset.univ : Finset (Fin K)).biUnion P := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hmem := finset_Ico_subset_biUnion_panels c hx0_le_z hy_le_xK hq'.1
    rcases Finset.mem_biUnion.mp hmem with ⟨k, hk, hqk⟩
    exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨hqk, hq'.2⟩⟩
  have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by lia : 1 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos hz1
  have hterm_nn : ∀ q ∈ (Finset.univ : Finset (Fin K)).biUnion P,
      0 ≤ (1 / ((q : ℝ) - 1)) *
        (buchstabF cBuchstab ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) + err) := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨k, _, hqk⟩
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hqk).2.1.two_le
    have hF_nn : 0 ≤ buchstabF cBuchstab ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) := by
      by_cases hle0 : (Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ) ≤ 0
      · rw [buchstabF_le_zero cBuchstab hle0]
      · exact (buchstabF_pos cBuchstab_pos (lt_of_not_ge hle0)).le
    exact mul_nonneg (one_div_nonneg.mpr (by linarith)) (add_nonneg hF_nn herr_nn)
  have h1 :
      (∑ q ∈ BuchstabSwitchingK2.midPrimes N z y,
        (1 / ((q : ℝ) - 1)) *
          (buchstabF cBuchstab ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) + err)) ≤
      ∑ q ∈ (Finset.univ : Finset (Fin K)).biUnion P,
        (1 / ((q : ℝ) - 1)) *
          (buchstabF cBuchstab ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) + err) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => hterm_nn q hq
  have hdisj : ((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint P :=
    panels_pairwiseDisjoint hc_mono P (fun k => Finset.filter_subset _ _)
  rw [Finset.sum_biUnion hdisj] at h1
  refine h1.trans ?_
  refine Finset.sum_le_sum fun k _ => ?_
  have hF_nn : 0 ≤ F_ub k + err := by
    have hFp : 0 < buchstabF cBuchstab (s_lo k) := buchstabF_pos cBuchstab_pos (hs_pos k)
    linarith [hF_ub k]
  have hpanel_pt :
      (∑ q ∈ P k,
        (1 / ((q : ℝ) - 1)) *
          (buchstabF cBuchstab ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) + err)) ≤
      (F_ub k + err) * ∑ q ∈ P k, (1 : ℝ) / ((q : ℝ) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq' := Finset.mem_filter.mp hq
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq'.2.1.two_le
    have hq_lt_ceil : q < Nat.ceil (x k.succ) := (Finset.mem_Ico.mp hq'.1).2
    have hq_lt_x : (q : ℝ) < x k.succ := by
      by_contra hge
      push Not at hge
      have hceil_le : Nat.ceil (x k.succ) ≤ q := Nat.ceil_le.mpr hge
      lia
    have hlog_le : Real.log (q : ℝ) ≤ Real.log (x k.succ) :=
      Real.log_le_log (by linarith) hq_lt_x.le
    have hs_q_ge : s_lo k ≤ (Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ) := by
      refine (hs_le k).trans ?_
      exact div_le_div_of_nonneg_right (by linarith) hlogz_pos.le
    have hFq : buchstabF cBuchstab ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) ≤
        F_ub k :=
      le_trans (buchstabF_antitoneOn cBuchstab_pos (hs_pos k)
        (lt_of_lt_of_le (hs_pos k) hs_q_ge) hs_q_ge) (hF_ub k)
    rw [mul_comm (F_ub k + err)]
    exact mul_le_mul_of_nonneg_left (by linarith) (one_div_nonneg.mpr (by linarith))
  exact hpanel_pt.trans (mul_le_mul_of_nonneg_left (hrec k) hF_nn)

/-- Computable rational panel main-term sum
`(1/2) ∑_k ceilRat 1000000 (buchstabFUbQ ((θ - t_{k+1})/β) m * logRatioUbQ t_k t_{k+1})`. -/
def panelMainSumQ {K : ℕ} (t : Fin (K + 1) → ℚ) (θ β : ℚ) (m : ℕ) : ℚ :=
  (1 / 2 : ℚ) * ∑ k : Fin K,
    ceilRat 1000000 (buchstabFUbQ ((θ - t k.succ) / β) m * logRatioUbQ (t k.castSucc) (t k.succ))

/-- Computable rational sum `(1/2) ∑_k logRatioUbQ t_k t_{k+1}` (coefficient of uniform `err`). -/
def panelLogSumQ {K : ℕ} (t : Fin (K + 1) → ℚ) : ℚ :=
  (1 / 2 : ℚ) * ∑ k : Fin K, logRatioUbQ (t k.castSucc) (t k.succ)

/-- Computable rational sum `(1/2) ∑_k buchstabFUbQ ((θ - t_{k+1})/β) m` (coefficient of `δ_rec`). -/
def panelFSumQ {K : ℕ} (t : Fin (K + 1) → ℚ) (θ β : ℚ) (m : ℕ) : ℚ :=
  (1 / 2 : ℚ) * ∑ k : Fin K, buchstabFUbQ ((θ - t k.succ) / β) m

/-- **Power-Grid Computable Panel Stieltjes Upper Bound**:
Instantiates `stieltjes_midPrimes_buchstabF_panel_ub` on `x k = (N : ℝ) ^ (t k : ℝ)` with
rational exponents `t : Fin (K + 1) → ℚ`, separating the `N`-independent certified rational
main-term `panelMainSumQ` from the explicit `err` and `δ_rec` error contributions. -/
theorem stieltjes_midPrimes_power_grid_ub {N z y K : ℕ}
    (t : Fin (K + 1) → ℚ) (θ β : ℚ) (m : ℕ) (hm : 1 ≤ m)
    {D_U err δ_rec : ℝ}
    (hN1 : 1 < (N : ℝ)) (hz2 : 2 ≤ z)
    (herr_nn : 0 ≤ err)
    (ht_pos : 0 < t 0) (ht_mono : Monotone t)
    (hβ_pos : 0 < β)
    (hs_bounds : ∀ k : Fin K, 0 < (θ - t k.succ) / β ∧ (θ - t k.succ) / β ≤ 5)
    (hz_lo : Nat.ceil ((N : ℝ) ^ (t 0 : ℝ)) ≤ z)
    (hz_hi : Real.log (z : ℝ) ≤ (β : ℝ) * Real.log (N : ℝ))
    (hy_hi : y ≤ Nat.ceil ((N : ℝ) ^ (t (Fin.last K) : ℝ)))
    (hDU_lo : (θ : ℝ) * Real.log (N : ℝ) ≤ Real.log D_U)
    (hrec : PrimeRecipPredPanelBound N (fun i => (N : ℝ) ^ (t i : ℝ)) δ_rec) :
    (1 / 2 : ℝ) *
        ∑ q ∈ BuchstabSwitchingK2.midPrimes N z y,
          (1 / ((q : ℝ) - 1)) *
            (buchstabF cBuchstab ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) + err) ≤
      (panelMainSumQ t θ β m : ℝ) +
        err * (panelLogSumQ t : ℝ) +
        δ_rec * (panelFSumQ t θ β m : ℝ) +
        (K : ℝ) / 2 * (err * δ_rec) := by
  let x : Fin (K + 1) → ℝ := fun i => (N : ℝ) ^ (t i : ℝ)
  let s_lo : Fin K → ℝ := fun k => (((θ - t k.succ) / β : ℚ) : ℝ)
  let F_ub : Fin K → ℝ := fun k => (buchstabFUbQ ((θ - t k.succ) / β) m : ℝ)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < z))
  have hx_mono : Monotone x := fun i j hij =>
    Real.rpow_le_rpow_of_exponent_le hN1.le (by exact_mod_cast ht_mono hij)
  have hs_pos : ∀ k : Fin K, 0 < s_lo k := fun k => by
    dsimp [s_lo]
    have h := Rat.cast_lt (K := ℝ).mpr (hs_bounds k).1
    simpa using h
  have hs_le : ∀ k : Fin K, s_lo k ≤ (Real.log D_U - Real.log (x k.succ)) / Real.log (z : ℝ) := by
    intro k
    have hlogx : Real.log (x k.succ) = (t k.succ : ℝ) * Real.log (N : ℝ) := by
      dsimp [x]
      rw [Real.log_rpow (by linarith)]
    rw [hlogx]
    have hnum_nn : 0 ≤ ((θ : ℝ) - (t k.succ : ℝ)) * Real.log (N : ℝ) := by
      have hsub_pos : 0 < (θ : ℝ) - (t k.succ : ℝ) := by
        have h1 : (0 : ℝ) < ((θ : ℝ) - (t k.succ : ℝ)) / (β : ℝ) := by
          have := hs_pos k; dsimp [s_lo] at this; push_cast at this; exact this
        have hβ' : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ_pos
        exact (div_pos_iff_of_pos_right hβ').mp h1
      exact mul_nonneg hsub_pos.le hlogN_pos.le
    have h1 : s_lo k = (((θ : ℝ) - (t k.succ : ℝ)) * Real.log (N : ℝ)) /
        ((β : ℝ) * Real.log (N : ℝ)) := by
      dsimp [s_lo]; push_cast
      have hne : Real.log (N : ℝ) ≠ 0 := hlogN_pos.ne'
      field_simp [hne]
    rw [h1]
    calc (((θ : ℝ) - (t k.succ : ℝ)) * Real.log (N : ℝ)) / ((β : ℝ) * Real.log (N : ℝ))
        ≤ (((θ : ℝ) - (t k.succ : ℝ)) * Real.log (N : ℝ)) / Real.log (z : ℝ) :=
          div_le_div_of_nonneg_left hnum_nn hlogz_pos hz_hi
      _ ≤ (Real.log D_U - (t k.succ : ℝ) * Real.log (N : ℝ)) / Real.log (z : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hlogz_pos.le
  have hF_ub : ∀ k : Fin K, buchstabF cBuchstab (s_lo k) ≤ F_ub k := fun k =>
    buchstabF_le_buchstabFUbQ (hs_bounds k).1 (hs_bounds k).2 hm
  have hbase := stieltjes_midPrimes_buchstabF_panel_ub hx_mono hz_lo hy_hi hz2
    herr_nn hs_pos hs_le hF_ub hrec
  refine hbase.trans ?_
  have hlog_panel : ∀ k : Fin K,
      Real.log (Real.log (x k.succ) / Real.log (x k.castSucc)) ≤
        (logRatioUbQ (t k.castSucc) (t k.succ) : ℝ) := by
    intro k
    have hx1 : Real.log (x k.castSucc) = (t k.castSucc : ℝ) * Real.log (N : ℝ) := by
      dsimp [x]; rw [Real.log_rpow (by linarith)]
    have hx2 : Real.log (x k.succ) = (t k.succ : ℝ) * Real.log (N : ℝ) := by
      dsimp [x]; rw [Real.log_rpow (by linarith)]
    rw [hx1, hx2, mul_div_mul_right _ _ hlogN_pos.ne']
    have ht_k_pos : 0 < t k.castSucc := lt_of_lt_of_le ht_pos (ht_mono (Fin.zero_le _))
    have ht_le : t k.castSucc ≤ t k.succ := ht_mono (Fin.castSucc_le_succ k)
    exact log_div_le_logRatioUbQ ht_k_pos ht_le
  have hsum_le :
      (1 / 2 : ℝ) * ∑ k : Fin K,
          (F_ub k + err) *
            (Real.log (Real.log (x k.succ) / Real.log (x k.castSucc)) + δ_rec) ≤
        (1 / 2 : ℝ) * ∑ k : Fin K,
          (F_ub k + err) * ((logRatioUbQ (t k.castSucc) (t k.succ) : ℝ) + δ_rec) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
    have hF_nn : 0 ≤ F_ub k + err := by
      have hFp : 0 < buchstabF cBuchstab (s_lo k) := buchstabF_pos cBuchstab_pos (hs_pos k)
      linarith [hF_ub k]
    exact mul_le_mul_of_nonneg_left (by linarith [hlog_panel k]) hF_nn
  refine hsum_le.trans ?_
  have hexpand :
      (∑ k : Fin K, (F_ub k + err) * ((logRatioUbQ (t k.castSucc) (t k.succ) : ℝ) + δ_rec)) =
        (∑ k : Fin K, F_ub k * (logRatioUbQ (t k.castSucc) (t k.succ) : ℝ)) +
          err * (∑ k : Fin K, (logRatioUbQ (t k.castSucc) (t k.succ) : ℝ)) +
          δ_rec * (∑ k : Fin K, F_ub k) +
          (K : ℝ) * (err * δ_rec) := by
    have hconst : (K : ℝ) * (err * δ_rec) = ∑ _k : Fin K, err * δ_rec := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hconst, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hexpand]
  have hmain_le :
      (1 / 2 : ℝ) * ∑ k : Fin K, F_ub k * (logRatioUbQ (t k.castSucc) (t k.succ) : ℝ) ≤
        (panelMainSumQ t θ β m : ℝ) := by
    unfold panelMainSumQ
    push_cast
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
    have hcl := Rat.cast_le (K := ℝ).mpr
      (le_ceilRat (D := 1000000) (by lia)
        (buchstabFUbQ ((θ - t k.succ) / β) m * logRatioUbQ (t k.castSucc) (t k.succ)))
    push_cast at hcl
    exact hcl
  unfold panelLogSumQ panelFSumQ
  dsimp [F_ub]
  push_cast
  linarith

/-- **Combined `L - (1/2) U` Main-Term Assembly**:
Combines a lower bound on `∑ L.lam / φ` and pointwise upper bounds on `∑ U.lam q / φ(q * ·)`
with any Stieltjes panel upper bound `U_ub` on the `midPrimes` sum, producing a direct lower
bound on the combined totient main term inside `PureGRHSqfreeConstRayMainTermLemma`. -/
theorem combined_L_sub_half_U_lower {N z y : ℕ}
    (L : BuchstabSwitchingK2.External.LowerSieveSpec N z)
    (U : BuchstabSwitchingK2.External.UpperSubSieveFamily N z y)
    {D_U f_lb err_L err_U U_ub : ℝ}
    (hVN_nn : 0 ≤ BuchstabSwitching.External.VN N z)
    (hL : BuchstabSwitching.External.VN N z * (f_lb - err_L) ≤
      ∑ d ∈ L.Dset, L.lam d / (Nat.totient d : ℝ))
    (hU : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y,
      (∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ)) ≤
        (BuchstabSwitching.External.VN N z / ((q : ℝ) - 1)) *
          (buchstabF cBuchstab ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) + err_U))
    (hStieltjes :
      (1 / 2 : ℝ) *
          ∑ q ∈ BuchstabSwitchingK2.midPrimes N z y,
            (1 / ((q : ℝ) - 1)) *
              (buchstabF cBuchstab ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) + err_U) ≤
        U_ub) :
    BuchstabSwitching.External.VN N z * (f_lb - err_L - U_ub) ≤
      (∑ d ∈ L.Dset, L.lam d / (Nat.totient d : ℝ)) -
        ∑ q ∈ BuchstabSwitchingK2.midPrimes N z y,
          ((1 / 2 : ℚ) : ℝ) * ∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ) := by
  have hU_sum :
      (∑ q ∈ BuchstabSwitchingK2.midPrimes N z y,
        ((1 / 2 : ℚ) : ℝ) * ∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ)) ≤
      BuchstabSwitching.External.VN N z * U_ub := by
    calc (∑ q ∈ BuchstabSwitchingK2.midPrimes N z y,
            ((1 / 2 : ℚ) : ℝ) * ∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ))
        ≤ ∑ q ∈ BuchstabSwitchingK2.midPrimes N z y,
            (1 / 2 : ℝ) *
              ((BuchstabSwitching.External.VN N z / ((q : ℝ) - 1)) *
                (buchstabF cBuchstab
                  ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) + err_U)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hhalf : ((1 / 2 : ℚ) : ℝ) = (1 / 2 : ℝ) := by norm_num
          rw [hhalf]
          exact mul_le_mul_of_nonneg_left (hU q hq) (by norm_num)
      _ = BuchstabSwitching.External.VN N z *
            ((1 / 2 : ℝ) *
              ∑ q ∈ BuchstabSwitchingK2.midPrimes N z y,
                (1 / ((q : ℝ) - 1)) *
                  (buchstabF cBuchstab
                    ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) + err_U)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
      _ ≤ BuchstabSwitching.External.VN N z * U_ub :=
          mul_le_mul_of_nonneg_left hStieltjes hVN_nn
  linarith

end StieltjesPanelBounds

section CertifiedPanelGrids

/-- 3-tier 32-panel rational partition of `[1/11, 1/3]`:
4 panels on `[3/33, 7/33]`, 10 panels on `[7/33, 9/33]`, 18 panels on `[9/33, 11/33]`. -/
def panels32Beta11 (i : Fin 33) : ℚ :=
  if i.val < 4 then (3 : ℚ) / 33 + (i.val : ℚ) / 33
  else if i.val < 14 then (7 : ℚ) / 33 + ((i.val - 4 : ℕ) : ℚ) / 165
  else (9 : ℚ) / 33 + ((i.val - 14 : ℕ) : ℚ) / 297

/-- 3-tier 64-panel rational partition of `[1/11, 1/3]`:
8 panels on `[3/33, 7/33]`, 20 panels on `[7/33, 9/33]`, 36 panels on `[9/33, 11/33]`. -/
def panels64Beta11 (i : Fin 65) : ℚ :=
  if i.val < 8 then (3 : ℚ) / 33 + (i.val : ℚ) / 66
  else if i.val < 28 then (7 : ℚ) / 33 + ((i.val - 8 : ℕ) : ℚ) / 330
  else (9 : ℚ) / 33 + ((i.val - 28 : ℕ) : ℚ) / 594

/-- 3-tier 32-panel rational partition of `[9/100, 1/3]`:
4 panels on `[27/300, 63/300]`, 10 panels on `[63/300, 81/300]`, 18 panels on `[81/300, 100/300]`. -/
def panels32Beta9 (i : Fin 33) : ℚ :=
  if i.val < 4 then (27 : ℚ) / 300 + (3 * (i.val : ℚ)) / 100
  else if i.val < 14 then (63 : ℚ) / 300 + (3 * ((i.val - 4 : ℕ) : ℚ)) / 500
  else (81 : ℚ) / 300 + (19 * ((i.val - 14 : ℕ) : ℚ)) / 5400

theorem panels32Beta11_zero : panels32Beta11 0 = 1 / 11 := by decide +kernel
theorem panels32Beta11_last : panels32Beta11 (Fin.last 32) = 1 / 3 := by decide +kernel
theorem panels32Beta11_mono : Monotone panels32Beta11 := by decide +kernel

theorem panels64Beta11_zero : panels64Beta11 0 = 1 / 11 := by decide +kernel
theorem panels64Beta11_last : panels64Beta11 (Fin.last 64) = 1 / 3 := by decide +kernel
theorem panels64Beta11_mono : Monotone panels64Beta11 := by decide +kernel

theorem panels32Beta9_zero : panels32Beta9 0 = 9 / 100 := by decide +kernel
theorem panels32Beta9_last : panels32Beta9 (Fin.last 32) = 1 / 3 := by decide +kernel
theorem panels32Beta9_mono : Monotone panels32Beta9 := by decide +kernel

/-- Certified 32-panel upper bound on `(1/2) U` at `β = 1/11`, `θ_U = 4825/10000`. -/
theorem cert_32panel_1_11_4825 :
    panelMainSumQ panels32Beta11 (4825 / 10000) (1 / 11) 4 ≤ 8141 / 10000 ∧
      panelLogSumQ panels32Beta11 ≤ 6517 / 10000 ∧
      panelFSumQ panels32Beta11 (4825 / 10000) (1 / 11) 4 ≤ 2562 / 100 := by
  decide +kernel

/-- Certified 64-panel upper bound on `(1/2) U` at `β = 1/11`, `θ_U = 4825/10000`. -/
theorem cert_64panel_1_11_4825 :
    panelMainSumQ panels64Beta11 (4825 / 10000) (1 / 11) 4 ≤ 8052 / 10000 ∧
      panelLogSumQ panels64Beta11 ≤ 6500 / 10000 ∧
      panelFSumQ panels64Beta11 (4825 / 10000) (1 / 11) 4 ≤ 5093 / 100 := by
  decide +kernel

/-- Certified 64-panel upper bound on `(1/2) U` at `β = 1/11`, `θ_U = 4800/10000`. -/
theorem cert_64panel_1_11_4800 :
    panelMainSumQ panels64Beta11 (4800 / 10000) (1 / 11) 4 ≤ 8113 / 10000 ∧
      panelLogSumQ panels64Beta11 ≤ 6500 / 10000 ∧
      panelFSumQ panels64Beta11 (4800 / 10000) (1 / 11) 4 ≤ 5158 / 100 := by
  decide +kernel

/-- Certified 32-panel upper bound on `(1/2) U` at `β = 1/11`, `θ_U = 4726/10000`. -/
theorem cert_32panel_1_11_4726 :
    panelMainSumQ panels32Beta11 (4726 / 10000) (1 / 11) 4 ≤ 8407 / 10000 ∧
      panelLogSumQ panels32Beta11 ≤ 6517 / 10000 ∧
      panelFSumQ panels32Beta11 (4726 / 10000) (1 / 11) 4 ≤ 2697 / 100 := by
  decide +kernel

/-- Certified 64-panel upper bound on `(1/2) U` at `β = 1/11`, `θ_U = 4726/10000`. -/
theorem cert_64panel_1_11_4726 :
    panelMainSumQ panels64Beta11 (4726 / 10000) (1 / 11) 4 ≤ 8306 / 10000 ∧
      panelLogSumQ panels64Beta11 ≤ 6500 / 10000 ∧
      panelFSumQ panels64Beta11 (4726 / 10000) (1 / 11) 4 ≤ 5358 / 100 := by
  decide +kernel

/-- Certified 32-panel upper bound on `(1/2) U` at `β = 9/100`, `θ_U = 4825/10000`. -/
theorem cert_32panel_9_100_4825 :
    panelMainSumQ panels32Beta9 (4825 / 10000) (9 / 100) 4 ≤ 8130 / 10000 ∧
      panelLogSumQ panels32Beta9 ≤ 6567 / 10000 ∧
      panelFSumQ panels32Beta9 (4825 / 10000) (9 / 100) 4 ≤ 2519 / 100 := by
  decide +kernel

private lemma cast_rat_le_real {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) :=
  Rat.cast_le (K := ℝ).mpr h

/-- **Certified 64-Panel Stieltjes Upper Bound (`β = 1/11`, `θ_U = 4825/10000`)**:
Gives an explicit numerical upper bound on `(1/2) ∑_{q ∈ midPrimes} (1/(q-1)) (F(s_q) + err)`. -/
theorem stieltjes_64panel_1_11_4825_ub {N z y : ℕ} {D_U err δ_rec : ℝ}
    (hN1 : 1 < (N : ℝ)) (hz2 : 2 ≤ z)
    (herr_nn : 0 ≤ err) (hδ_nn : 0 ≤ δ_rec)
    (hz_lo : Nat.ceil ((N : ℝ) ^ ((1 / 11 : ℚ) : ℝ)) ≤ z)
    (hz_hi : Real.log (z : ℝ) ≤ ((1 / 11 : ℚ) : ℝ) * Real.log (N : ℝ))
    (hy_hi : y ≤ Nat.ceil ((N : ℝ) ^ ((1 / 3 : ℚ) : ℝ)))
    (hDU_lo : ((4825 / 10000 : ℚ) : ℝ) * Real.log (N : ℝ) ≤ Real.log D_U)
    (hrec : PrimeRecipPredPanelBound N (fun i => (N : ℝ) ^ (panels64Beta11 i : ℝ)) δ_rec) :
    (1 / 2 : ℝ) *
        ∑ q ∈ BuchstabSwitchingK2.midPrimes N z y,
          (1 / ((q : ℝ) - 1)) *
            (buchstabF cBuchstab ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) + err) ≤
      (8052 / 10000 : ℝ) + (6500 / 10000 : ℝ) * err + (5093 / 100 : ℝ) * δ_rec +
        32 * (err * δ_rec) := by
  have hs_bd : ∀ k : Fin 64,
      0 < ((4825 / 10000 : ℚ) - panels64Beta11 k.succ) / (1 / 11) ∧
        ((4825 / 10000 : ℚ) - panels64Beta11 k.succ) / (1 / 11) ≤ 5 := by decide +kernel
  have hbase := stieltjes_midPrimes_power_grid_ub (y := y) panels64Beta11 (4825 / 10000) (1 / 11) 4
    (by lia) hN1 hz2 herr_nn (by rw [panels64Beta11_zero]; norm_num) panels64Beta11_mono
    (by norm_num) hs_bd (by rw [panels64Beta11_zero]; exact hz_lo) hz_hi
    (by rw [panels64Beta11_last]; exact hy_hi) hDU_lo hrec
  obtain ⟨hc1, hc2, hc3⟩ := cert_64panel_1_11_4825
  have hc1' : (panelMainSumQ panels64Beta11 (4825 / 10000) (1 / 11) 4 : ℝ) ≤ 8052 / 10000 := by
    have h := cast_rat_le_real hc1; push_cast at h; exact h
  have hc2' : (panelLogSumQ panels64Beta11 : ℝ) ≤ 6500 / 10000 := by
    have h := cast_rat_le_real hc2; push_cast at h; exact h
  have hc3' : (panelFSumQ panels64Beta11 (4825 / 10000) (1 / 11) 4 : ℝ) ≤ 5093 / 100 := by
    have h := cast_rat_le_real hc3; push_cast at h; exact h
  have h1 : err * (panelLogSumQ panels64Beta11 : ℝ) ≤ (6500 / 10000 : ℝ) * err := by nlinarith
  have h2 : δ_rec * (panelFSumQ panels64Beta11 (4825 / 10000) (1 / 11) 4 : ℝ) ≤
      (5093 / 100 : ℝ) * δ_rec := by nlinarith
  have h64 : ((64 : ℕ) : ℝ) / 2 = 32 := by norm_num
  rw [h64] at hbase
  linarith

/-- **Certified 32-Panel Stieltjes Upper Bound (`β = 1/11`, `θ_U = 4726/10000`)**:
Matches the `β = 1/11`, `s_A ≥ 5.19` parameter choice in `TAIL_HLEMMAS_PLAN.md`. -/
theorem stieltjes_32panel_1_11_4726_ub {N z y : ℕ} {D_U err δ_rec : ℝ}
    (hN1 : 1 < (N : ℝ)) (hz2 : 2 ≤ z)
    (herr_nn : 0 ≤ err) (hδ_nn : 0 ≤ δ_rec)
    (hz_lo : Nat.ceil ((N : ℝ) ^ ((1 / 11 : ℚ) : ℝ)) ≤ z)
    (hz_hi : Real.log (z : ℝ) ≤ ((1 / 11 : ℚ) : ℝ) * Real.log (N : ℝ))
    (hy_hi : y ≤ Nat.ceil ((N : ℝ) ^ ((1 / 3 : ℚ) : ℝ)))
    (hDU_lo : ((4726 / 10000 : ℚ) : ℝ) * Real.log (N : ℝ) ≤ Real.log D_U)
    (hrec : PrimeRecipPredPanelBound N (fun i => (N : ℝ) ^ (panels32Beta11 i : ℝ)) δ_rec) :
    (1 / 2 : ℝ) *
        ∑ q ∈ BuchstabSwitchingK2.midPrimes N z y,
          (1 / ((q : ℝ) - 1)) *
            (buchstabF cBuchstab ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) + err) ≤
      (8407 / 10000 : ℝ) + (6517 / 10000 : ℝ) * err + (2697 / 100 : ℝ) * δ_rec +
        16 * (err * δ_rec) := by
  have hs_bd : ∀ k : Fin 32,
      0 < ((4726 / 10000 : ℚ) - panels32Beta11 k.succ) / (1 / 11) ∧
        ((4726 / 10000 : ℚ) - panels32Beta11 k.succ) / (1 / 11) ≤ 5 := by decide +kernel
  have hbase := stieltjes_midPrimes_power_grid_ub (y := y) panels32Beta11 (4726 / 10000) (1 / 11) 4
    (by lia) hN1 hz2 herr_nn (by rw [panels32Beta11_zero]; norm_num) panels32Beta11_mono
    (by norm_num) hs_bd (by rw [panels32Beta11_zero]; exact hz_lo) hz_hi
    (by rw [panels32Beta11_last]; exact hy_hi) hDU_lo hrec
  obtain ⟨hc1, hc2, hc3⟩ := cert_32panel_1_11_4726
  have hc1' : (panelMainSumQ panels32Beta11 (4726 / 10000) (1 / 11) 4 : ℝ) ≤ 8407 / 10000 := by
    have h := cast_rat_le_real hc1; push_cast at h; exact h
  have hc2' : (panelLogSumQ panels32Beta11 : ℝ) ≤ 6517 / 10000 := by
    have h := cast_rat_le_real hc2; push_cast at h; exact h
  have hc3' : (panelFSumQ panels32Beta11 (4726 / 10000) (1 / 11) 4 : ℝ) ≤ 2697 / 100 := by
    have h := cast_rat_le_real hc3; push_cast at h; exact h
  have h1 : err * (panelLogSumQ panels32Beta11 : ℝ) ≤ (6517 / 10000 : ℝ) * err := by nlinarith
  have h2 : δ_rec * (panelFSumQ panels32Beta11 (4726 / 10000) (1 / 11) 4 : ℝ) ≤
      (2697 / 100 : ℝ) * δ_rec := by nlinarith
  have h32 : ((32 : ℕ) : ℝ) / 2 = 16 := by norm_num
  rw [h32] at hbase
  linarith

/-- **Certified Combined `L - (1/2) U` Numerical Lower Bound (`β = 1/11`, `θ = 4825/10000`, 64 panels)**:
Yields main-term coefficient
`≥ (1934 / 10000 - err_L - (6500/10000)*err_U - (5093/100)*δ_rec - 32*err_U*δ_rec)`
multiplying `V_N(z)` (i.e. `≥ 2.1274 * β` before small errors). -/
theorem combined_main_64panel_1_11_4825_lower {N z y : ℕ}
    (L : BuchstabSwitchingK2.External.LowerSieveSpec N z)
    (U : BuchstabSwitchingK2.External.UpperSubSieveFamily N z y)
    {D_U s_A err_L err_U δ_rec : ℝ}
    (hN1 : 1 < (N : ℝ)) (hz2 : 2 ≤ z)
    (herr_U_nn : 0 ≤ err_U) (hδ_nn : 0 ≤ δ_rec)
    (hsA : (530 / 100 : ℝ) ≤ s_A)
    (hz_lo : Nat.ceil ((N : ℝ) ^ ((1 / 11 : ℚ) : ℝ)) ≤ z)
    (hz_hi : Real.log (z : ℝ) ≤ ((1 / 11 : ℚ) : ℝ) * Real.log (N : ℝ))
    (hy_hi : y ≤ Nat.ceil ((N : ℝ) ^ ((1 / 3 : ℚ) : ℝ)))
    (hDU_lo : ((4825 / 10000 : ℚ) : ℝ) * Real.log (N : ℝ) ≤ Real.log D_U)
    (hVN_nn : 0 ≤ BuchstabSwitching.External.VN N z)
    (hL : BuchstabSwitching.External.VN N z * (buchstabf cBuchstab s_A - err_L) ≤
      ∑ d ∈ L.Dset, L.lam d / (Nat.totient d : ℝ))
    (hU : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y,
      (∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ)) ≤
        (BuchstabSwitching.External.VN N z / ((q : ℝ) - 1)) *
          (buchstabF cBuchstab ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) + err_U))
    (hrec : PrimeRecipPredPanelBound N (fun i => (N : ℝ) ^ (panels64Beta11 i : ℝ)) δ_rec) :
    BuchstabSwitching.External.VN N z *
        ((1934 / 10000 : ℝ) - err_L - (6500 / 10000 : ℝ) * err_U -
          (5093 / 100 : ℝ) * δ_rec - 32 * (err_U * δ_rec)) ≤
      (∑ d ∈ L.Dset, L.lam d / (Nat.totient d : ℝ)) -
        ∑ q ∈ BuchstabSwitchingK2.midPrimes N z y,
          ((1 / 2 : ℚ) : ℝ) * ∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ) := by
  have hf_lb : (9986 / 10000 : ℝ) ≤ buchstabf cBuchstab s_A :=
    buchstabf_cBuchstab_ge_of_ge_530 hsA
  have hL' : BuchstabSwitching.External.VN N z * ((9986 / 10000 : ℝ) - err_L) ≤
      ∑ d ∈ L.Dset, L.lam d / (Nat.totient d : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hVN_nn) hL
  have hSt := stieltjes_64panel_1_11_4825_ub hN1 hz2 herr_U_nn hδ_nn
    hz_lo hz_hi hy_hi hDU_lo hrec
  have hcomb := combined_L_sub_half_U_lower L U hVN_nn hL' hU hSt
  refine le_trans ?_ hcomb
  refine mul_le_mul_of_nonneg_left ?_ hVN_nn
  linarith

/-- **Certified Combined `L - (1/2) U` Numerical Lower Bound (`β = 1/11`, `θ = 4726/10000`, 32 panels)**:
Yields main-term coefficient
`≥ (1577 / 10000 - err_L - (6517/10000)*err_U - (2697/100)*δ_rec - 16*err_U*δ_rec)`
multiplying `V_N(z)` against `s_A ≥ 5.19`. -/
theorem combined_main_32panel_1_11_4726_lower {N z y : ℕ}
    (L : BuchstabSwitchingK2.External.LowerSieveSpec N z)
    (U : BuchstabSwitchingK2.External.UpperSubSieveFamily N z y)
    {D_U s_A err_L err_U δ_rec : ℝ}
    (hN1 : 1 < (N : ℝ)) (hz2 : 2 ≤ z)
    (herr_U_nn : 0 ≤ err_U) (hδ_nn : 0 ≤ δ_rec)
    (hsA : (519 / 100 : ℝ) ≤ s_A)
    (hz_lo : Nat.ceil ((N : ℝ) ^ ((1 / 11 : ℚ) : ℝ)) ≤ z)
    (hz_hi : Real.log (z : ℝ) ≤ ((1 / 11 : ℚ) : ℝ) * Real.log (N : ℝ))
    (hy_hi : y ≤ Nat.ceil ((N : ℝ) ^ ((1 / 3 : ℚ) : ℝ)))
    (hDU_lo : ((4726 / 10000 : ℚ) : ℝ) * Real.log (N : ℝ) ≤ Real.log D_U)
    (hVN_nn : 0 ≤ BuchstabSwitching.External.VN N z)
    (hL : BuchstabSwitching.External.VN N z * (buchstabf cBuchstab s_A - err_L) ≤
      ∑ d ∈ L.Dset, L.lam d / (Nat.totient d : ℝ))
    (hU : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y,
      (∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ)) ≤
        (BuchstabSwitching.External.VN N z / ((q : ℝ) - 1)) *
          (buchstabF cBuchstab ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) + err_U))
    (hrec : PrimeRecipPredPanelBound N (fun i => (N : ℝ) ^ (panels32Beta11 i : ℝ)) δ_rec) :
    BuchstabSwitching.External.VN N z *
        ((1577 / 10000 : ℝ) - err_L - (6517 / 10000 : ℝ) * err_U -
          (2697 / 100 : ℝ) * δ_rec - 16 * (err_U * δ_rec)) ≤
      (∑ d ∈ L.Dset, L.lam d / (Nat.totient d : ℝ)) -
        ∑ q ∈ BuchstabSwitchingK2.midPrimes N z y,
          ((1 / 2 : ℚ) : ℝ) * ∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ) := by
  have hf_lb : (9984 / 10000 : ℝ) ≤ buchstabf cBuchstab s_A :=
    buchstabf_cBuchstab_ge_of_ge_519 hsA
  have hL' : BuchstabSwitching.External.VN N z * ((9984 / 10000 : ℝ) - err_L) ≤
      ∑ d ∈ L.Dset, L.lam d / (Nat.totient d : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hVN_nn) hL
  have hSt := stieltjes_32panel_1_11_4726_ub hN1 hz2 herr_U_nn hδ_nn
    hz_lo hz_hi hy_hi hDU_lo hrec
  have hcomb := combined_L_sub_half_U_lower L U hVN_nn hL' hU hSt
  refine le_trans ?_ hcomb
  refine mul_le_mul_of_nonneg_left ?_ hVN_nn
  linarith

end CertifiedPanelGrids

end BuchstabSwitchingK2.TailPureGRH
