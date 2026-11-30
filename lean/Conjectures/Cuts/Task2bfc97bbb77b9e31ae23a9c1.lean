import Mathlib
import Conjectures.Goldbach.BinaryShiftThirteen

/- The doubling and finite packet identities adapt Li2O0577's quarter-tail proof
in the verified Taskc47543a5f4a9f338db5e8f4e module, Apache-2.0.
Source: https://github.com/Li2O0577/goldbach-proofs/blob/8285b92599f89df7c3cbc8aba5ec45b5e0f7f3ae/research/checkpoint/packet-deep-late-levels/ChildPreview.lean
The proof is based on the published sibling Task9974518ebdca14f0f1ac313b.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e7edc638783613411eb99e35a1eb7215d27b25e7/lean/Conjectures/Cuts/Task9974518ebdca14f0f1ac313b.lean
A sharper rational two-harmonic supersolution gives the extended height threshold here. -/

namespace PacketMediumLiteraturePressure
noncomputable section
open Real Finset
private theorem pairHalves (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0:ℝ)..1, f t) = ∫ t in (0:ℝ)..(1/2), f t + f (t+1/2) := by
  have hs : Continuous (fun t : ℝ => f (t+1/2)) := hf.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_add (hf.intervalIntegrable ..) (hs.intervalIntegrable ..),
    intervalIntegral.integral_comp_add_right]
  norm_num only [zero_add, show (1/2:ℝ)+1/2 = 1 by norm_num]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)).symm

private theorem scaleHalf (g : ℝ → ℝ) :
    (∫ t in (0:ℝ)..(1/2), g (2*t)) = (1/2) * ∫ t in (0:ℝ)..1, g t := by
  rw [intervalIntegral.integral_comp_mul_left g (by norm_num : (2:ℝ) ≠ 0)]
  norm_num

private theorem doublePeriod (g : ℝ → ℝ) (hc : Continuous g) (hp : Function.Periodic g 1) :
    (∫ t in (0:ℝ)..1, g (2*t)) = ∫ t in (0:ℝ)..1, g t := by
  have hd : Continuous (fun t : ℝ => g (2*t)) := hc.comp (continuous_const.mul continuous_id)
  rw [pairHalves _ hd]
  simp only [show ∀ t : ℝ, 2*(t+1/2) = 2*t+1 by intro t; ring, show ∀ y : ℝ, g (y+1) = g y from hp]
  rw [intervalIntegral.integral_add (hd.intervalIntegrable ..) (hd.intervalIntegrable ..), scaleHalf]
  ring

private def series (m : ℕ) (t : ℝ) := ∑ j ∈ Finset.range m, Real.cos (2*Real.pi*(2:ℝ)^j*t)
private def packet (m : ℕ) (t : ℝ) := ∑ j ∈ Finset.range m, Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t)

private theorem periodSeries (m : ℕ) : Function.Periodic (series m) 1 := by
  intro t
  unfold series
  apply Finset.sum_congr rfl
  intro j _
  have heq : 2*Real.pi*(2:ℝ)^j*(t+1) = 2*Real.pi*(2:ℝ)^j*t + ((2^j:ℕ):ℝ)*(2*Real.pi) := by
    push_cast
    ring
  rw [heq, Real.cos_add_nat_mul_two_pi]

private theorem seriesSucc (m : ℕ) (t : ℝ) :
    series (m+1) t = Real.cos (2*Real.pi*t) + series m (2*t) := by
  unfold series
  rw [Finset.sum_range_succ']
  simp only [pow_zero, mul_one]
  rw [add_comm (∑ j ∈ Finset.range m, _) _]
  apply congrArg (fun u : ℝ => Real.cos (2*Real.pi*t) + u)
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [pow_succ]
  ring

private def wave (t : ℝ) := cos (2*Real.pi*t)
private def parameter : ℝ := 13 / 20
private def d : ℝ := 137696 / 1000000
private def c : ℝ := 16009 / 10000000
private def rate : ℝ := 11557015 / 10000000
private def ratio : ℝ := 1 / 90
private def coefficient (k : ℕ) : ℝ := parameter ^ k / (k.factorial : ℝ)

private theorem coefficient_nonneg (k : ℕ) : 0 ≤ coefficient k := by
  unfold coefficient parameter
  positivity

private theorem coefficient_step (k : ℕ) (hk : 5 ≤ k) :
    coefficient (k + 2) ≤ coefficient k * ratio := by
  let f : ℝ := ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)
  have hf : 0 < f := by dsimp [f]; positivity
  have hfac : (k + 2).factorial = (k + 2) * ((k + 1) * k.factorial) := by
    show (k + 1 + 1).factorial = (k + 2) * ((k + 1) * k.factorial)
    rw [Nat.factorial_succ (k+1), Nat.factorial_succ k]
  have heq : coefficient (k + 2) = coefficient k * (parameter ^ 2 / f) := by
    unfold coefficient
    rw [hfac, Nat.cast_mul, Nat.cast_mul, pow_add]
    have hkpos : 0 < (k.factorial : ℝ) := by positivity
    have h1 : 0 < ((k+1 : ℕ):ℝ) := by positivity
    have h2 : 0 < ((k+2 : ℕ):ℝ) := by positivity
    dsimp only [f]
    field_simp [hkpos.ne', h1.ne', h2.ne']
  have h1 : (6 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 6 ≤ k + 1 by omega)
  have h2 : (7 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 7 ≤ k + 2 by omega)
  have hf42 : (42 : ℝ) ≤ f := by
    change (42 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)
    calc
      (42 : ℝ) = 7 * 6 := by norm_num
      _ ≤ _ := mul_le_mul h2 h1 (by norm_num) (by positivity)
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (coefficient_nonneg k)
  apply (div_le_iff₀ hf).2
  calc
    parameter ^ 2 ≤ ratio * 42 := by norm_num [parameter, ratio]
    _ ≤ ratio * f := mul_le_mul_of_nonneg_left hf42 (by norm_num [ratio])

private theorem coefficient_geometric (k : ℕ) (hk : 5 ≤ k) (n : ℕ) :
    coefficient (k + 2*n) ≤ coefficient k * ratio^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show k+2*(n+1) = (k+2*n)+2 by omega, pow_succ, ← mul_assoc]
    exact (coefficient_step (k+2*n) (by omega)).trans
      (mul_le_mul_of_nonneg_right ih (by norm_num [ratio]))

private theorem tail_geometric (k j : ℕ) (hk : 5 ≤ k) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hs : Summable (fun n : ℕ => coefficient (k+2*n) * u^(j+n))) :
    (∑' n : ℕ, coefficient (k+2*n) * u^(j+n)) ≤
      u^j * (coefficient k * (1-ratio)⁻¹) := by
  have hsum : HasSum (fun n : ℕ => (u^j * coefficient k) * ratio^n)
      ((u^j * coefficient k) * (1-ratio)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num [ratio]) (by norm_num [ratio])).mul_left _
  have hbound (n : ℕ) : coefficient (k+2*n) * u^(j+n) ≤ (u^j*coefficient k)*ratio^n := by
    have hup : u^(j+n) ≤ u^j := by
      rw [pow_add]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (pow_le_one₀ hu0 hu1) (pow_nonneg hu0 j)
    calc
      _ ≤ (coefficient k*ratio^n)*u^j :=
        mul_le_mul (coefficient_geometric k hk n) hup (pow_nonneg hu0 _) (by
          exact mul_nonneg (coefficient_nonneg k) (pow_nonneg (by norm_num [ratio]) _))
      _ = _ := by ring
  rw [← mul_assoc]
  exact (hs.tsum_le_tsum hbound hsum.summable).trans_eq hsum.tsum_eq

private theorem squared_nonneg_le_one {z : ℝ} (hz : |z| ≤ 1) : z^2 ≤ 1 := by
  rw [← sq_abs]
  simpa only [one_pow] using (pow_le_pow_left₀ (abs_nonneg z) hz 2)

private theorem cosh_poly {z : ℝ} (hz : |z| ≤ 1) :
    Real.cosh (parameter*z) ≤
      1 + parameter^2/2*z^2 + parameter^4/24*(z^2)^2 + parameter^6/720*(z^2)^3 + (z^2)^4/1200000 := by
  let u := z^2
  let f (n : ℕ) := coefficient (2*n) * u^n
  have hf (n : ℕ) : (parameter*z)^(2*n) / ((2*n).factorial:ℝ) = f n := by
    dsimp only [f, coefficient, u]
    rw [mul_pow, pow_mul]
    ring
  have hsum : HasSum f (Real.cosh (parameter*z)) := by
    simpa only [hf] using Real.hasSum_cosh (parameter*z)
  have heq (n : ℕ) : f (n+4) = coefficient (8+2*n)*u^(4+n) := by
    dsimp only [f]
    rw [show 2*(n+4)=8+2*n by omega, add_comm n 4]
  have ha : Summable (fun n : ℕ => coefficient (8+2*n)*u^(4+n)) := by
    simpa only [heq] using (summable_nat_add_iff 4).mpr hsum.summable
  have htail := tail_geometric 8 4 (by decide) (sq_nonneg z) (squared_nonneg_le_one hz) ha
  have hcoef : coefficient 8 * (1-ratio)⁻¹ ≤ 1/1200000 := by
    norm_num [coefficient, parameter, ratio, Nat.factorial]
  have hsum' := (hsum.summable.sum_add_tsum_nat_add 4).trans hsum.tsum_eq
  have hinit : (∑ n ∈ Finset.range 4, f n) =
      1 + parameter^2/2*u + parameter^4/24*u^2 + parameter^6/720*u^3 := by
    norm_num [f, coefficient, Finset.sum_range_succ, Nat.factorial]
  rw [hinit] at hsum'
  simp only [heq] at hsum'
  rw [← hsum']
  change _ ≤ 1 + parameter^2/2*u + parameter^4/24*u^2 + parameter^6/720*u^3 + u^4/1200000
  have hfin := htail.trans (mul_le_mul_of_nonneg_left hcoef (by positivity))
  linarith only [hfin]

private theorem z_sinh_poly {z : ℝ} (hz : |z| ≤ 1) :
    z*Real.sinh (parameter*z) ≤ parameter*z^2 +
      parameter^3/6*(z^2)^2 + parameter^5/120*(z^2)^3 + (z^2)^4/100000 := by
  let u := z^2
  let f (n : ℕ) := coefficient (2*n+1)*u^(n+1)
  have hf (n : ℕ) : z*((parameter*z)^(2*n+1) / ((2*n+1).factorial:ℝ)) = f n := by
    have hzpower : z^(2*n+1)*z = (z^2)^(n+1) := by
      rw [← pow_succ, ← pow_mul]
      congr 1
    dsimp only [f, coefficient, u]
    rw [mul_pow, ← hzpower]
    ring
  have hsum : HasSum f (z*Real.sinh (parameter*z)) := by
    have h := (Real.hasSum_sinh (parameter*z)).mul_left z
    change HasSum (fun n : ℕ => z*((parameter*z)^(2*n+1) / ((2*n+1).factorial:ℝ))) _ at h
    simpa only [hf] using h
  have heq (n : ℕ) : f (n+3) = coefficient (7+2*n)*u^(4+n) := by
    dsimp only [f]
    rw [show 2*(n+3)+1=7+2*n by omega, show n+3+1=4+n by omega]
  have ha : Summable (fun n : ℕ => coefficient (7+2*n)*u^(4+n)) := by
    simpa only [heq] using (summable_nat_add_iff 3).mpr hsum.summable
  have htail := tail_geometric 7 4 (by decide) (sq_nonneg z) (squared_nonneg_le_one hz) ha
  have hcoef : coefficient 7 * (1-ratio)⁻¹ ≤ 1/100000 := by
    norm_num [coefficient, parameter, ratio, Nat.factorial]
  have hsum' := (hsum.summable.sum_add_tsum_nat_add 3).trans hsum.tsum_eq
  have hinit : (∑ n ∈ Finset.range 3, f n) = parameter*u + parameter^3/6*u^2 + parameter^5/120*u^3 := by
    norm_num [f, coefficient, Finset.sum_range_succ, Nat.factorial]
  rw [hinit] at hsum'
  simp only [heq] at hsum'
  rw [← hsum']
  change _ ≤ parameter*u + parameter^3/6*u^2 + parameter^5/120*u^3 + u^4/100000
  have hfin := htail.trans (mul_le_mul_of_nonneg_left hcoef (by positivity))
  linarith only [hfin]

private theorem polynomial_comparison {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1+c*(2*u-1))*(1+parameter^2/2*u+parameter^4/24*u^2+parameter^6/720*u^3+u^4/1200000)
      +d*(parameter*u+parameter^3/6*u^2+parameter^5/120*u^3+u^4/100000)
      ≤ rate*(1-d+c+(2*d-8*c)*u+8*c*u^2) := by
  apply sub_nonneg.mp
  have quarter0 (lower_endpoint : (0:ℝ)/4 ≤ u)
      (upper_endpoint : u ≤ (1:ℝ)/4) : 0 ≤ rate*(1-d+c+(2*d-8*c)*u+8*c*u^2) - ((1+c*(2*u-1))*(1+parameter^2/2*u+parameter^4/24*u^2+parameter^6/720*u^3+u^4/1200000)
      +d*(parameter*u+parameter^3/6*u^2+parameter^5/120*u^3+u^4/100000)) := by
    let z : ℝ := 4*u-0
    have hz0 : 0 ≤ z := by dsimp [z]; linarith only [lower_endpoint]
    have hz1 : 0 ≤ 1-z := by dsimp [z]; linarith only [upper_endpoint]
    let bernstein : ℝ := (341775747/20000000000000:ℝ) * z^0 * (1-z)^5 + (488532773/10000000000000:ℝ) * z^1 * (1-z)^4 + (151489881469/3072000000000000:ℝ) * z^2 * (1-z)^3 + (212543776102507/9830400000000000000:ℝ) * z^3 * (1-z)^2 + (310367641134083/58982400000000000000:ℝ) * z^4 * (1-z)^1 + (70164703010561/58982400000000000000:ℝ) * z^5 * (1-z)^0
    have hpos : 0 ≤ bernstein := by dsimp [bernstein]; positivity
    have hid : rate*(1-d+c+(2*d-8*c)*u+8*c*u^2) - ((1+c*(2*u-1))*(1+parameter^2/2*u+parameter^4/24*u^2+parameter^6/720*u^3+u^4/1200000)
      +d*(parameter*u+parameter^3/6*u^2+parameter^5/120*u^3+u^4/100000)) = bernstein := by
      unfold bernstein z rate d c parameter
      ring
    rw [hid]
    exact hpos
  have quarter1 (lower_endpoint : (1:ℝ)/4 ≤ u)
      (upper_endpoint : u ≤ (2:ℝ)/4) : 0 ≤ rate*(1-d+c+(2*d-8*c)*u+8*c*u^2) - ((1+c*(2*u-1))*(1+parameter^2/2*u+parameter^4/24*u^2+parameter^6/720*u^3+u^4/1200000)
      +d*(parameter*u+parameter^3/6*u^2+parameter^5/120*u^3+u^4/100000)) := by
    let z : ℝ := 4*u-1
    have hz0 : 0 ≤ z := by dsimp [z]; linarith only [lower_endpoint]
    have hz1 : 0 ≤ 1-z := by dsimp [z]; linarith only [upper_endpoint]
    let bernstein : ℝ := (70164703010561/58982400000000000000:ℝ) * z^0 * (1-z)^5 + (43475487663503/6553600000000000000:ℝ) * z^1 * (1-z)^4 + (799454823982409/29491200000000000000:ℝ) * z^2 * (1-z)^3 + (145366153455617/2949120000000000000:ℝ) * z^3 * (1-z)^2 + (92984343755627/2457600000000000000:ℝ) * z^4 * (1-z)^1 + (58798436459/5760000000000000:ℝ) * z^5 * (1-z)^0
    have hpos : 0 ≤ bernstein := by dsimp [bernstein]; positivity
    have hid : rate*(1-d+c+(2*d-8*c)*u+8*c*u^2) - ((1+c*(2*u-1))*(1+parameter^2/2*u+parameter^4/24*u^2+parameter^6/720*u^3+u^4/1200000)
      +d*(parameter*u+parameter^3/6*u^2+parameter^5/120*u^3+u^4/100000)) = bernstein := by
      unfold bernstein z rate d c parameter
      ring
    rw [hid]
    exact hpos
  have quarter2 (lower_endpoint : (2:ℝ)/4 ≤ u)
      (upper_endpoint : u ≤ (3:ℝ)/4) : 0 ≤ rate*(1-d+c+(2*d-8*c)*u+8*c*u^2) - ((1+c*(2*u-1))*(1+parameter^2/2*u+parameter^4/24*u^2+parameter^6/720*u^3+u^4/1200000)
      +d*(parameter*u+parameter^3/6*u^2+parameter^5/120*u^3+u^4/100000)) := by
    let z : ℝ := 4*u-2
    have hz0 : 0 ≤ z := by dsimp [z]; linarith only [lower_endpoint]
    have hz1 : 0 ≤ 1-z := by dsimp [z]; linarith only [upper_endpoint]
    let bernstein : ℝ := (58798436459/5760000000000000:ℝ) * z^0 * (1-z)^5 + (473666955408319/7372800000000000000:ℝ) * z^1 * (1-z)^4 + (761514053469863/4915200000000000000:ℝ) * z^2 * (1-z)^3 + (348457530356029/1966080000000000000:ℝ) * z^3 * (1-z)^2 + (626580085483511/6553600000000000000:ℝ) * z^4 * (1-z)^1 + (126269299188477/6553600000000000000:ℝ) * z^5 * (1-z)^0
    have hpos : 0 ≤ bernstein := by dsimp [bernstein]; positivity
    have hid : rate*(1-d+c+(2*d-8*c)*u+8*c*u^2) - ((1+c*(2*u-1))*(1+parameter^2/2*u+parameter^4/24*u^2+parameter^6/720*u^3+u^4/1200000)
      +d*(parameter*u+parameter^3/6*u^2+parameter^5/120*u^3+u^4/100000)) = bernstein := by
      unfold bernstein z rate d c parameter
      ring
    rw [hid]
    exact hpos
  have quarter3 (lower_endpoint : (3:ℝ)/4 ≤ u)
      (upper_endpoint : u ≤ (4:ℝ)/4) : 0 ≤ rate*(1-d+c+(2*d-8*c)*u+8*c*u^2) - ((1+c*(2*u-1))*(1+parameter^2/2*u+parameter^4/24*u^2+parameter^6/720*u^3+u^4/1200000)
      +d*(parameter*u+parameter^3/6*u^2+parameter^5/120*u^3+u^4/100000)) := by
    let z : ℝ := 4*u-3
    have hz0 : 0 ≤ z := by dsimp [z]; linarith only [lower_endpoint]
    have hz1 : 0 ≤ 1-z := by dsimp [z]; linarith only [upper_endpoint]
    let bernstein : ℝ := (126269299188477/6553600000000000000:ℝ) * z^0 * (1-z)^5 + (636112906401259/6553600000000000000:ℝ) * z^1 * (1-z)^4 + (1799484577286633/9830400000000000000:ℝ) * z^2 * (1-z)^3 + (381532657237997/2457600000000000000:ℝ) * z^3 * (1-z)^2 + (19626267508349/368640000000000000:ℝ) * z^4 * (1-z)^1 + (1497920880799/460800000000000000:ℝ) * z^5 * (1-z)^0
    have hpos : 0 ≤ bernstein := by dsimp [bernstein]; positivity
    have hid : rate*(1-d+c+(2*d-8*c)*u+8*c*u^2) - ((1+c*(2*u-1))*(1+parameter^2/2*u+parameter^4/24*u^2+parameter^6/720*u^3+u^4/1200000)
      +d*(parameter*u+parameter^3/6*u^2+parameter^5/120*u^3+u^4/100000)) = bernstein := by
      unfold bernstein z rate d c parameter
      ring
    rw [hid]
    exact hpos
  by_cases h₀ : u ≤ 1/4
  · exact quarter0 (by linarith only [hu0]) h₀
  by_cases h₁ : u ≤ 2/4
  · exact quarter1 (le_of_lt (lt_of_not_ge h₀)) h₁
  by_cases h₂ : u ≤ 3/4
  · exact quarter2 (le_of_lt (lt_of_not_ge h₁)) h₂
  exact quarter3 (le_of_lt (lt_of_not_ge h₂)) (by linarith only [hu1])

private theorem hyperbolic_comparison {z : ℝ} (hz : |z|≤1) :
    (1+c*(2*z^2-1))*Real.cosh (parameter*z)+d*(z*Real.sinh (parameter*z))
      ≤ rate*(1-d+c+(2*d-8*c)*z^2+8*c*(z^2)^2) := by
  have hpos : 0 ≤ 1+c*(2*z^2-1) := by
    nlinarith only [sq_nonneg z, show c=(16009/10000000:ℝ) by rfl]
  exact (add_le_add (mul_le_mul_of_nonneg_left (cosh_poly hz) hpos)
    (mul_le_mul_of_nonneg_left (z_sinh_poly hz) (by norm_num [d]))).trans
      (polynomial_comparison (sq_nonneg z) (squared_nonneg_le_one hz))

private def balance (t : ℝ) : ℝ := 1+d*wave t+c*wave (2*t)

private theorem wave_double (t : ℝ) : wave (2*t) = 2*(wave t)^2-1 := by
  unfold wave
  rw [show 2*Real.pi*(2*t)=2*(2*Real.pi*t) by ring, Real.cos_two_mul]

private theorem wave_half_shift (t : ℝ) : wave (t+1/2) = -wave t := by
  unfold wave
  rw [show 2*Real.pi*(t+1/2)=2*Real.pi*t+Real.pi by ring,Real.cos_add_pi]

private theorem balance_bound (t : ℝ) : 3/4 ≤ balance t ∧ balance t ≤ 3/2 := by
  have h1 : -1 ≤ wave t := Real.neg_one_le_cos _
  have h2 : wave t ≤ 1 := Real.cos_le_one _
  have h3 : -1 ≤ wave (2*t) := Real.neg_one_le_cos _
  have h4 : wave (2*t) ≤ 1 := Real.cos_le_one _
  dsimp [balance, d, c]
  constructor <;> linarith only [h1, h2, h3, h4]

private theorem transfer (g : ℝ → ℝ) (hg : Continuous g) (hp : Function.Periodic g 1)
    (hn : ∀ t, 0 ≤ g t) :
    (∫ t in (0:ℝ)..1, exp (parameter*wave t)*balance t*g (2*t)) ≤
      rate*(∫ t in (0:ℝ)..1, balance t*g t) := by
  let f := fun t : ℝ => exp (parameter*wave t)*balance t*g (2*t)
  have hf : Continuous f := by dsimp [f, balance, wave]; fun_prop
  have hs : Continuous (fun t : ℝ => f (t+1/2)) := hf.comp (continuous_id.add continuous_const)
  have hb : Continuous balance := by unfold balance wave; fun_prop
  have hr : Continuous (fun t : ℝ => 2*rate*(balance (2*t)*g (2*t))) := by fun_prop
  change (∫ t in (0:ℝ)..1, f t) ≤ _
  rw [pairHalves f hf]
  calc
    _ ≤ ∫ t in (0:ℝ)..(1/2), 2*rate*(balance (2*t)*g (2*t)) := by
      apply intervalIntegral.integral_mono_on (by norm_num) ((hf.add hs).intervalIntegrable ..)
        (hr.intervalIntegrable ..)
      intro t _
      have hkernel : exp (parameter*wave t)*balance t +
          exp (parameter*wave (t+1/2))*balance (t+1/2)
          ≤ 2*(rate*balance (2*t)) := by
        have hw : |wave t| ≤ 1 := Real.abs_cos_le_one _
        have hbal : balance (2*t) = 1-d+c+(2*d-8*c)*(wave t)^2+8*c*((wave t)^2)^2 := by
          unfold balance
          rw [wave_double (2*t), wave_double t]
          ring
        have hleft : exp (parameter*wave t)*balance t +
            exp (parameter*wave (t+1/2))*balance (t+1/2) =
              2*((1+c*(2*(wave t)^2-1))*Real.cosh (parameter*wave t)
                +d*(wave t*Real.sinh (parameter*wave t))) := by
          unfold balance
          rw [wave_double t, wave_half_shift t, wave_double (t+1/2), wave_half_shift t]
          rw [Real.cosh_eq, Real.sinh_eq, mul_neg]
          ring
        rw [hleft, hbal]
        exact mul_le_mul_of_nonneg_left (hyperbolic_comparison hw) (by norm_num)
      change exp (parameter*wave t)*balance t*g (2*t) +
          exp (parameter*wave (t+1/2))*balance (t+1/2)*g (2*(t+1/2)) ≤ _
      rw [show 2*(t+1/2)=2*t+1 by ring, hp (2*t), ←add_mul]
      exact (mul_le_mul_of_nonneg_right hkernel (hn _)).trans_eq (by ring)
    _ = _ := by rw [intervalIntegral.integral_const_mul, scaleHalf (fun t => balance t*g t)]; ring

private theorem moment (m : ℕ) :
    (∫ t in (0:ℝ)..1, exp (parameter*packet m t)) ≤ 2*rate^m := by
  have hc (k : ℕ) : Continuous (fun t => exp (parameter*series k t)) := by unfold series; fun_prop
  have hb : Continuous balance := by unfold balance wave; fun_prop
  have hp (k : ℕ) : Function.Periodic (fun t => exp (parameter*series k t)) 1 :=
    fun t => congrArg (fun u : ℝ => exp (parameter*u)) (periodSeries k t)
  have h (k : ℕ) :
      (∫ t in (0:ℝ)..1, balance t * exp (parameter*series k t)) ≤ rate^k*(3/2:ℝ) := by
    induction k with
    | zero =>
      simp only [series,Finset.range_zero,Finset.sum_empty,mul_zero,Real.exp_zero,mul_one,pow_zero,one_mul]
      calc
        _ ≤ ∫ _t in (0:ℝ)..1, (3/2:ℝ) := intervalIntegral.integral_mono_on (by norm_num)
          (hb.intervalIntegrable ..) intervalIntegrable_const (fun t _ => (balance_bound t).2)
        _ = _ := by simp
    | succ k ih =>
      simp only [seriesSucc,mul_add,Real.exp_add]
      have z := transfer _ (hc k) (hp k) (fun t => (Real.exp_pos _).le)
      change (∫ t in (0:ℝ)..1, exp (parameter*Real.cos (2*Real.pi*t))*balance t*
        exp (parameter*series k (2*t))) ≤ _ at z
      simp_rw [show ∀ x y z : ℝ, x*(y*z)=y*x*z by intros; ring]
      exact z.trans ((mul_le_mul_of_nonneg_left ih (by norm_num [rate])).trans_eq (by rw [pow_succ]; ring))
  have sh (t : ℝ) : packet m t = series m (2*t) := by
    unfold packet series
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [pow_succ]
    ring
  simp only [sh]
  rw [doublePeriod _ (hc m) (hp m)]
  have hl (t : ℝ) : 1 ≤ (4/3:ℝ)*balance t := by
    linarith only [(balance_bound t).1]
  calc
    _ ≤ ∫ t in (0:ℝ)..1, (4/3:ℝ)*(balance t*exp (parameter*series m t)) := by
      apply intervalIntegral.integral_mono_on (by norm_num) ((hc m).intervalIntegrable ..)
        ((continuous_const.mul (hb.mul (hc m))).intervalIntegrable ..)
      intro t _
      change exp (parameter*series m t) ≤ (4/3:ℝ)*(balance t*exp (parameter*series m t))
      simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right (hl t) (Real.exp_pos _).le
    _ ≤ (4/3:ℝ)*(rate^m*(3/2:ℝ)) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h m) (by norm_num)
    _ = _ := by ring

private theorem rate_with_tilt : exp (-parameter/2)*rate ≤ (835027/1000000:ℝ) := by
  have hex : (rate / (835027/1000000:ℝ)) ≤ exp (parameter/2) := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num [parameter] : 0 ≤ parameter/2) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial, parameter, rate]
  rw [show -parameter/2 = -(parameter/2) by ring, Real.exp_neg, ← div_eq_inv_mul]
  exact (div_le_iff₀ (Real.exp_pos _)).2
    (by simpa only [mul_comm] using (div_le_iff₀ (by norm_num : (0:ℝ)<835027/1000000)).mp hex)

private theorem tail (m : ℕ) :
    (∫ t in (0:ℝ)..1, if (m:ℝ)/2 < packet m t then (1:ℝ) else 0) ≤ 2*(835027/1000000:ℝ)^m := by
  let A := {t : ℝ | (m:ℝ)/2 < packet m t}
  have hc : Continuous (packet m) := by unfold packet; fun_prop
  have hA : MeasurableSet A := (isOpen_lt (continuous_const : Continuous (fun _ : ℝ => (m:ℝ)/2)) hc).measurableSet
  have hi : IntervalIntegrable (A.indicator (fun _ => (1:ℝ))) MeasureTheory.volume (0:ℝ) 1 :=
    ⟨intervalIntegrable_const.1.indicator hA,intervalIntegrable_const.2.indicator hA⟩
  have hp : 0 < parameter := by norm_num [parameter]
  have he : Continuous (fun t => exp (-parameter*(m:ℝ)/2) * exp (parameter*packet m t)) := by fun_prop
  change (∫ t in (0:ℝ)..1, A.indicator (fun _ => (1:ℝ)) t) ≤ _
  calc
    _ ≤ ∫ t in (0:ℝ)..1, exp (-parameter*(m:ℝ)/2) * exp (parameter*packet m t) := by
      apply intervalIntegral.integral_mono_on (by norm_num) hi (he.intervalIntegrable ..)
      intro t _
      by_cases h : t ∈ A
      · rw [Set.indicator_of_mem h,←Real.exp_add]
        apply Real.one_le_exp_iff.mpr
        change (m:ℝ)/2 < packet m t at h
        nlinarith only [mul_pos hp (sub_pos.mpr h)]
      · rw [Set.indicator_of_notMem h]
        positivity
    _ ≤ exp (-parameter*(m:ℝ)/2) * (2*rate^m) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (moment m) (Real.exp_pos _).le
    _ = 2*(exp (-parameter/2)*rate)^m := by
      rw [mul_pow, ← Real.exp_nat_mul, show (m:ℝ)*(-parameter/2) = -parameter*(m:ℝ)/2 by ring]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold rate; positivity) rate_with_tilt m) (by norm_num)

theorem half_tail (m : ℕ) :
    (∫ t in (0:ℝ)..1,
      if (m:ℝ)/2 < ∑ j ∈ Finset.range m, Real.cos (2*Real.pi*(2:ℝ)^(j+1)*t)
      then (1:ℝ) else 0) ≤ 2*(835027/1000000:ℝ)^m :=
  tail m


private def length (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)
private def decay : ℝ := 999999/1000000

private theorem scaled_decay (m j : ℕ) (hj : 10000*j ≤ 2601*m) :
    (2:ℝ)^j * (835027/1000000:ℝ)^m ≤ decay^m := by
  apply le_of_pow_le_pow_left₀ (n := 396) (by decide) (by unfold decay; positivity)
  have hcert : (2:ℝ)^103 * (835027/1000000:ℝ)^396 ≤ decay^396 := by
    have hNat : (2:ℕ)^103 * 835027^396 ≤ 999999^396 := by decide +kernel
    have hReal : (2:ℝ)^103 * 835027^396 ≤ 999999^396 := by exact_mod_cast hNat
    unfold decay
    rw [div_pow, div_pow, ←mul_div_assoc]
    exact div_le_div_of_nonneg_right hReal (by positivity)
  have hj' : j*396 ≤ 103*m := by omega
  calc
    _ = (2:ℝ)^(j*396) * (835027/1000000:ℝ)^(m*396) := by rw [mul_pow, ←pow_mul, ←pow_mul]
    _ ≤ (2:ℝ)^(103*m) * (835027/1000000:ℝ)^(m*396) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hj'
    _ = ((2:ℝ)^103 * (835027/1000000:ℝ)^396)^m := by
      rw [mul_pow, ←pow_mul, ←pow_mul, Nat.mul_comm 396 m]
    _ ≤ (decay^396)^m := pow_le_pow_left₀ (by positivity) hcert _
    _ = _ := by rw [←pow_mul, ←pow_mul, Nat.mul_comm]

private theorem window_integ {D : Set ℝ} (hD : MeasurableSet D) :
    IntervalIntegrable (D.indicator (fun _ => (1:ℝ))) MeasureTheory.volume (0:ℝ) 1 :=
  ⟨intervalIntegrable_const.1.indicator hD, intervalIntegrable_const.2.indicator hD⟩

theorem strip_for_subset :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j : ℕ, 10000*j ≤ 2601*length n →
      ∀ D : Set ℝ, MeasurableSet D →
      (∀ t ∈ D, (length n:ℝ)/2 < packet (length n) t) →
      ((2:ℝ)^j*((n:ℝ)*(1+Real.log (n:ℝ))^4)) *
        (∫ t in (0:ℝ)..1, D.indicator (fun _ => (1:ℝ)) t) ≤
          (n:ℝ)/(200000*(1+Real.log (n:ℝ))^2) := by
  let a := -Real.log decay
  have hd0 : 0 < decay := by norm_num [decay]
  have hd1 : decay < 1 := by norm_num [decay]
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hd0 hd1)
  have ht : Filter.Tendsto (fun x : ℝ => x^(6:ℕ)*Real.exp (-a*x))
      Filter.atTop (nhds 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((6:ℕ):ℝ) a ha
  have he : (0:ℝ) < 1/(2*200000*5^6) := by norm_num
  obtain ⟨R,hR⟩ := Filter.eventually_atTop.mp (ht.eventually_lt_const he)
  obtain ⟨M,hM⟩ := exists_nat_ge R
  refine ⟨max 1 (2^(2*M)), ?_⟩
  intro n hn j hj D hD hsub
  have hn1 : 1 ≤ n := by omega
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^(2*M) ≤ n by omega)
  have hl1 : 1 ≤ length n := le_max_left _ _
  have hlM : M ≤ length n := by unfold length; omega
  have htM := hR (length n:ℝ) (hM.trans (by exact_mod_cast hlM))
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx : (n:ℝ) < (2:ℝ)^((Nat.log 2 n)+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<2) n
  have hln := Real.log_le_log hn0 hx.le
  rw [Real.log_pow] at hln
  have hceil : Nat.log 2 n + 1 ≤ 2*length n+2 := by unfold length; omega
  have hrceil : ((Nat.log 2 n + 1:ℕ):ℝ) ≤ 2*(length n:ℝ)+2 := by exact_mod_cast hceil
  have ht2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  let logFactor : ℝ := 1+Real.log (n:ℝ)
  have hpoly : logFactor ≤ 5*(length n:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left ht2 (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n + 1))
    have hl : (1:ℝ) ≤ length n := by exact_mod_cast hl1
    dsimp [logFactor]
    linarith
  have hfactorPos : 0 < logFactor := by
    have hz := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn1)
    dsimp [logFactor]
    linarith
  have hdecayEq : decay^(length n) = Real.exp (-a*(length n:ℝ)) := by
    rw [show -a*(length n:ℝ) = (length n:ℝ)*Real.log decay by dsimp [a]; ring,
      Real.exp_nat_mul, Real.exp_log hd0]
  have hlittle : 2*logFactor^6*decay^(length n) ≤ 1/200000 := by
    calc
      _ ≤ 2*(5*(length n:ℝ))^6*decay^(length n) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hfactorPos.le hpoly 6) (by norm_num))
          (pow_nonneg hd0.le _)
      _ ≤ _ := by
        rw [mul_pow, hdecayEq]
        norm_num at htM ⊢
        linarith only [htM]
  let A := {t : ℝ | (length n:ℝ)/2 < packet (length n) t}
  have hc : Continuous (packet (length n)) := by unfold packet; fun_prop
  have hA : MeasurableSet A :=
    (isOpen_lt (continuous_const : Continuous (fun _ : ℝ => (length n:ℝ)/2)) hc).measurableSet
  have harea : (∫ t in (0:ℝ)..1, D.indicator (fun _ => (1:ℝ)) t) ≤
      2*(835027/1000000:ℝ)^(length n) := by
    apply le_trans _ (tail (length n))
    change _ ≤ ∫ t in (0:ℝ)..1, A.indicator (fun _ => (1:ℝ)) t
    apply intervalIntegral.integral_mono_on (by norm_num) (window_integ hD) (window_integ hA)
    intro t _
    by_cases h : t ∈ D
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show t ∈ A from hsub t h)]
    · rw [Set.indicator_of_notMem h]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  let I : ℝ := ∫ t in (0:ℝ)..1, D.indicator (fun _ => (1:ℝ)) t
  change ((2:ℝ)^j*((n:ℝ)*logFactor^4))*I ≤
    (n:ℝ)/(200000*logFactor^2)
  have hscaled : (2:ℝ)^j*I ≤ 2*decay^(length n) := by
    calc
      _ ≤ (2:ℝ)^j*(2*(835027/1000000:ℝ)^(length n)) :=
        mul_le_mul_of_nonneg_left harea (by positivity)
      _ = 2*((2:ℝ)^j*(835027/1000000:ℝ)^(length n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (scaled_decay (length n) j hj) (by norm_num)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (n:ℝ)*(200000*logFactor^6*((2:ℝ)^j*I)) := by ring
    _ ≤ (n:ℝ)*(200000*logFactor^6*(2*decay^(length n))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hscaled (by positivity)) (by positivity)
    _ = (n:ℝ)*(200000*(2*logFactor^6*decay^(length n))) := by ring
    _ ≤ _ := by
      have hfin := mul_le_mul_of_nonneg_left hlittle (by norm_num : 0 ≤ (200000:ℝ))
      norm_num at hfin
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hfin (by positivity : 0 ≤ (n:ℝ))

end
end PacketMediumLiteraturePressure

open Filter Finset
open scoped Topology

namespace PacketMediumExterior

noncomputable section

def cap (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (2 / 7 : ℝ)⌋₊

def highSeries (n : ℕ) (t : ℝ) : ℂ :=
  Binary13.q5.series n
    (fun k => Binary13.q5.primeLog k -
      if k ^ 3 ≤ n then Binary13.q5.primeLog k else 0) t

end
end PacketMediumExterior

namespace PacketMediumAssembly

open Finset MeasureTheory
open scoped Topology

noncomputable section

def packetLength (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 2)

def gridCutoff (n : ℕ) : ℕ := (Nat.log 2 (n + 2)) ^ 2

def spectralHeight (n j : ℕ) : ℝ :=
  (2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4)

def cosineAverage (n : ℕ) (t : ℝ) : ℝ :=
  (∑ r ∈ range (packetLength n),
    Real.cos (2 * Real.pi * (2 : ℝ) ^ (r + 1) * t)) / (packetLength n : ℝ)

def deepBin (n j : ℕ) : Set ℝ :=
  {t : ℝ | t ∉ Binary13.q5.arcs n (gridCutoff n) ∧
    (1 / 2 : ℝ) < cosineAverage n t ∧ t ∉ Binary13.q5.arcs n (gridCutoff n ^ 2) ∧
    spectralHeight n j < ‖PacketMediumExterior.highSeries n t‖ ^ 2 ∧
    ‖PacketMediumExterior.highSeries n t‖ ^ 2 ≤ 2 * spectralHeight n j}

theorem measurable_deepBin (n j : ℕ) : MeasurableSet (deepBin n j) := by
  have hcos : Continuous (cosineAverage n) := by
    unfold cosineAverage
    fun_prop
  have henergy : Continuous (fun t => ‖PacketMediumExterior.highSeries n t‖ ^ 2) := by
    unfold PacketMediumExterior.highSeries Binary13.q5.series Binary13.q5.wave
    fun_prop
  change MeasurableSet ((Binary13.q5.arcs n (gridCutoff n))ᶜ ∩
    ({t : ℝ | (1 / 2 : ℝ) < cosineAverage n t} ∩
      ((Binary13.q5.arcs n (gridCutoff n ^ 2))ᶜ ∩
        ({t : ℝ | spectralHeight n j < ‖PacketMediumExterior.highSeries n t‖ ^ 2} ∩
          {t : ℝ | ‖PacketMediumExterior.highSeries n t‖ ^ 2 ≤ 2 * spectralHeight n j}))))
  exact (Binary13.q5.Gw n _).compl.inter
    ((isOpen_lt continuous_const hcos).measurableSet.inter
      ((Binary13.q5.Gw n _).compl.inter
        ((isOpen_lt continuous_const henergy).measurableSet.inter
          (isClosed_le henergy continuous_const).measurableSet)))

private theorem indicator_intervalIntegrable {D : Set ℝ} (hD : MeasurableSet D) :
    IntervalIntegrable (D.indicator (fun _ => (1 : ℝ))) volume (0 : ℝ) 1 :=
  ⟨intervalIntegrable_const.1.indicator hD, intervalIntegrable_const.2.indicator hD⟩

theorem integral_partition (D A : Set ℝ) (hD : MeasurableSet D) (hA : MeasurableSet A) :
    (∫ t in (0 : ℝ)..1, D.indicator (fun _ => (1 : ℝ)) t) =
      (∫ t in (0 : ℝ)..1, (D ∩ A).indicator (fun _ => (1 : ℝ)) t) +
      (∫ t in (0 : ℝ)..1, (D \ A).indicator (fun _ => (1 : ℝ)) t) := by
  have hsum : D.indicator (fun _ => (1 : ℝ)) =
      fun t => (D ∩ A).indicator (fun _ => (1 : ℝ)) t +
        (D \ A).indicator (fun _ => (1 : ℝ)) t := by
    funext t
    by_cases hd : t ∈ D
    · by_cases ha : t ∈ A <;> simp [Set.indicator_apply, hd, ha]
    · simp [Set.indicator_apply, hd]
  rw [hsum, intervalIntegral.integral_add
    (indicator_intervalIntegrable (hD.inter hA))
    (indicator_intervalIntegrable (hD.diff hA))]

theorem exterior_integral_zero {n j : ℕ}
    (hpower : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ∉ Binary13.q5.arcs n (PacketMediumExterior.cap n) →
        ‖PacketMediumExterior.highSeries n t‖ ^ 2 ≤ (n : ℝ) ^ (97 / 56 : ℝ))
    (hheight : (n : ℝ) ^ (97 / 56 : ℝ) ≤ spectralHeight n j) :
    (∫ t in (0 : ℝ)..1, (deepBin n j \ Binary13.q5.arcs n (PacketMediumExterior.cap n)).indicator
      (fun _ => (1 : ℝ)) t) = 0 := by
  calc
    _ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
      intro t ht
      apply Set.indicator_of_notMem
      intro h
      exact (not_lt_of_ge ((hpower t ht h.2).trans hheight)) h.1.2.2.2.1
    _ = 0 := by simp

end

end PacketMediumAssembly

open Finset MeasureTheory
open scoped BigOperators Topology

theorem Conjectures.Cuts.Task2bfc97bbb77b9e31ae23a9c1 : (∃ (x1 : ℕ),   ∀ x2 ≥ x1,     Even x2 →       have x5 : ℕ := Max.max (1 : ℕ) (Nat.log (2 : ℕ) x2 / (2 : ℕ));       have x6 : ℕ := Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ);       have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑x7 : ℝ) / ((↑x9 : ℝ) * (↑x2 : ℝ))};       have x8 : ℕ → ℝ := fun (x8 : ℕ) => if Nat.Prime x8 then Real.log (↑x8 : ℝ) else (0 : ℝ);       have x9 : ℝ → ℝ := fun (x9 : ℝ) => ‖∑ x10 ∈ Finset.range (x2 + (1 : ℕ)), (↑(x8 x10 - if x10 ^ (3 : ℕ) ≤ x2 then x8 x10 else (0 : ℝ)) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x10 : ℝ) * x9)) : ℂ) * Complex.I)‖ ^ (2 : ℕ);       have x10 : ℝ := (1 : ℝ) + Real.log (↑x2 : ℝ);       ∀ (x11 : ℕ),         x5 / (4 : ℕ) < x11 →           x11 < Nat.log (2 : ℕ) x2 + (3 : ℕ) →             (259 : ℕ) * x5 < (1000 : ℕ) * x11 →               have x15 : ℝ := (2 : ℝ) ^ x11 * ((↑x2 : ℝ) * x10 ^ (4 : ℕ));               x15 < (4 : ℝ) * (↑x2 : ℝ) ^ (2 : ℕ) → x15 < (↑x2 : ℝ) ^ (7 / 4 : ℝ) → (260 : ℕ) * x5 < (1000 : ℕ) * x11 → x15 < (↑x2 : ℝ) ^ (97 / 56 : ℝ) → (10000 : ℕ) * x11 ≤ (2601 : ℕ) * x5 → x15 * ∫ (x21 : ℝ) in (0 : ℝ)..(1 : ℝ), ({x22 : ℝ | x22 ∉ x7 x6 ∧ (1 / 2 : ℝ) < (∑ x23 ∈ Finset.range x5, Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x23 + (1 : ℕ)) * x22)) / (↑x5 : ℝ) ∧ x22 ∉ x7 (x6 ^ (2 : ℕ)) ∧ x15 < x9 x22 ∧ x9 x22 ≤ (2 : ℝ) * x15} \ x7 ⌊(↑x2 : ℝ) ^ (2 / 7 : ℝ)⌋₊).indicator (fun (x22 : ℝ) => (1 : ℝ)) x21 ≤ (↑x2 : ℝ) / ((200000 : ℝ) * x10 ^ (2 : ℕ))) := by
  obtain ⟨N, h⟩ := PacketMediumLiteraturePressure.strip_for_subset
  refine ⟨N, ?_⟩
  intro n hn heven
  dsimp only
  intro j hquarter htop hstart hupper hmiddle hleft hhigh hstrip
  let L := PacketMediumAssembly.packetLength n
  let D := PacketMediumAssembly.deepBin n j
  let A := Binary13.q5.arcs n (PacketMediumExterior.cap n)
  have hL : 0 < (L : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (Nat.log 2 n / 2)))
  have hmask : ∀ t ∈ D \ A, (L : ℝ) / 2 <
      ∑ r ∈ Finset.range L, Real.cos (2 * Real.pi * (2 : ℝ) ^ (r + 1) * t) := by
    intro t ht
    have hratio : (1 / 2 : ℝ) <
        (∑ r ∈ Finset.range L, Real.cos (2 * Real.pi * (2 : ℝ) ^ (r + 1) * t)) / (L : ℝ) :=
      ht.1.2.1
    have hcos := (lt_div_iff₀ hL).mp hratio
    linarith only [hcos]
  have hmeas : MeasurableSet (D \ A) :=
    (PacketMediumAssembly.measurable_deepBin n j).diff (Binary13.q5.Gw n _)
  exact h n hn j hstrip (D \ A) hmeas hmask
