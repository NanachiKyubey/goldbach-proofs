import Mathlib
import Conjectures.Goldbach.EstermannAlmostAllPolylog
import Conjectures.Cuts.Task9d7ebeec1c1fcebc900d68f7

open Finset Filter MeasureTheory
open scoped Interval Topology

namespace PacketExteriorLambdaStratification

open GoldbachVaughan PacketExteriorGrid PacketExteriorLowerExact
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.Problem337

noncomputable section

def powerCap (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (2 / 5 : ℝ)⌋₊

private theorem cap_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 < powerCap n ∧ powerCap n ≤ n ∧
      (n : ℝ) ^ (2 / 5 : ℝ) / 2 ≤ (powerCap n : ℝ) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) := Real.one_le_rpow hnR (by norm_num)
  have hp : 1 ≤ powerCap n := Nat.le_floor (by simpa only [Nat.cast_one] using hx)
  have hpR : (1 : ℝ) ≤ powerCap n := by exact_mod_cast hp
  have hpUpper : powerCap n ≤ n := by
    apply Nat.floor_le_of_le
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hnR (by norm_num : (2 / 5 : ℝ) ≤ 1)
  have hfloor : (n : ℝ) ^ (2 / 5 : ℝ) < (powerCap n : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  exact ⟨hp, hpUpper, by linarith only [hfloor, hpR]⟩

-- Dirichlet reduction as in the registered uniform minor-arc estimate.
private theorem minor_approximant {P n : ℕ} (hP : 0 < P) (hPn : P ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hout : t ∉ arcsAt n P) :
    ∃ q a : ℕ, P < q ∧ q ≤ n / P ∧ a ≤ q ∧ a.Coprime q ∧
      |t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * ((n / P : ℕ) + 1 : ℝ)) := by
  let B := n / P
  have hB : 0 < B := Nat.div_pos hPn hP
  obtain ⟨s, hs, hd⟩ := Real.exists_rat_abs_sub_le_and_den_le t hB
  have hdpos : (0 : ℝ) < s.den := Nat.cast_pos.mpr s.pos
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hPr : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (hP.trans_le hPn)
  rw [Rat.cast_def, mul_comm ((B : ℝ) + 1) (s.den : ℝ)] at hs
  have hclose : |t * s.den - s.num| < 1 := by
    have h := mul_le_mul_of_nonneg_right hs hdpos.le
    rw [← abs_of_pos hdpos, ← abs_mul, abs_of_pos hdpos] at h
    rw [sub_mul, div_mul_cancel₀ _ hdpos.ne'] at h
    refine h.trans_lt ?_
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    nlinarith
  obtain ⟨hl, hu⟩ := abs_lt.mp hclose
  have ht₀ : 0 ≤ t * s.den := mul_nonneg ht.1 hdpos.le
  have ht₁ : t * s.den ≤ s.den := by simpa using mul_le_mul_of_nonneg_right ht.2 hdpos.le
  have hnumLo : (-1 : ℤ) < s.num := by
    exact_mod_cast (show (-1 : ℝ) < s.num by linarith)
  have hnumHi : s.num < (s.den : ℤ) + 1 := by
    exact_mod_cast (show (s.num : ℝ) < s.den + 1 by linarith)
  have hcast : (s.num.natAbs : ℤ) = s.num := by
    rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
  have hcastR : (s.num.natAbs : ℝ) = s.num := by
    calc
      _ = ((s.num.natAbs : ℤ) : ℝ) := by simp
      _ = _ := congrArg (fun z : ℤ => (z : ℝ)) hcast
  have hle : s.num.natAbs ≤ s.den := by
    exact_mod_cast (show (s.num.natAbs : ℤ) ≤ s.den by omega)
  rw [← hcastR] at hs
  refine ⟨s.den, s.num.natAbs, ?_, hd, hle, s.reduced, hs⟩
  by_contra! hsmall
  apply hout
  refine ⟨s.den, s.num.natAbs, s.pos, hsmall, hle, s.reduced, hs.trans ?_⟩
  have hbound : (n : ℝ) < P * ((B : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ n hP
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hbound.le hdpos.le]

private theorem denominator_terms {x q P T : ℝ} (hx : 0 < x) (hT : 0 < T)
    (hP : 0 < P) (hTsize : T ≤ Real.sqrt P) (hlow : P ≤ q) (hhigh : q ≤ x / P) :
    x / Real.sqrt q ≤ x / T ∧ Real.sqrt (x * q) ≤ x / T := by
  have hq := hP.trans_le hlow
  have hT2 : T^2 ≤ P := (Real.le_sqrt hT.le hP.le).mp hTsize
  constructor
  · exact div_le_div_of_nonneg_left hx.le hT (hTsize.trans (Real.sqrt_le_sqrt hlow))
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [div_pow, le_div_iff₀ (by positivity)]
    have hprod := (le_div_iff₀ hP).mp hhigh
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT2 hq.le) hx.le,
      mul_le_mul_of_nonneg_left hprod hx.le]

private theorem envelope_le {n q : ℕ} (hn : 1 ≤ n) (hqLow : powerCap n < q)
    (hqHigh : q ≤ n / powerCap n) :
    Vaughan.approximationEnvelope n q ≤ 5 * (n : ℝ) ^ (4 / 5 : ℝ) := by
  obtain ⟨hP, _, hPlo⟩ := cap_bounds hn
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hPr : (0 : ℝ) < powerCap n := Nat.cast_pos.mpr hP
  have hqR : (powerCap n : ℝ) ≤ q := by exact_mod_cast hqLow.le
  have hqHi : (q : ℝ) ≤ (n : ℝ) / powerCap n :=
    (le_div_iff₀ hPr).mpr (by exact_mod_cast (Nat.le_div_iff_mul_le hP).mp hqHigh)
  let s := (n : ℝ) ^ (1 / 5 : ℝ)
  let b := (n : ℝ) ^ (4 / 5 : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos hn₀ _
  have hs2 : s^2 = (n : ℝ) ^ (2 / 5 : ℝ) := by
    dsimp only [s]
    rw [← Real.rpow_mul_natCast hn₀.le]
    norm_num
  have hsb : s * b = (n : ℝ) := by
    dsimp only [s, b]
    rw [← Real.rpow_add hn₀]
    norm_num
  have hT : s / 2 ≤ Real.sqrt (powerCap n) := by
    apply (Real.le_sqrt (by positivity) hPr.le).2
    rw [← hs2] at hPlo
    nlinarith only [hPlo, sq_nonneg s]
  have hnb : (n : ℝ) / (s / 2) = 2*b := by
    apply (div_eq_iff (by positivity : s / 2 ≠ 0)).2
    calc
      _ = s * b := hsb.symm
      _ = _ := by ring
  obtain ⟨h₁, h₂⟩ := denominator_terms hn₀ (by positivity : 0 < s / 2) hPr hT hqR hqHi
  rw [hnb] at h₁ h₂
  unfold Vaughan.approximationEnvelope
  change (n : ℝ) / Real.sqrt q + b + Real.sqrt ((n : ℝ) * q) ≤ 5 * b
  linarith only [h₁, h₂]

theorem eventually_mangoldt_bound :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ arcsAt n (powerCap n) →
      ‖exponentialSum n ArithmeticFunction.vonMangoldt t‖ ≤
        81000 * (Real.log n)^4 * (n : ℝ)^(4 / 5 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    Vaughan.eventually_vonMangoldt_sum_log_bound] with n hn hv
  intro t ht hOut
  obtain ⟨hP, hPn, _⟩ := cap_bounds hn
  obtain ⟨q,a,hPq,hqB,_,hcop,happrox⟩ := minor_approximant hP hPn ht hOut
  have hq : 0 < q := hP.trans hPq
  have hqN : q ≤ n := hqB.trans (Nat.div_le_self _ _)
  have hqsec : |t - (a : ℝ) / q| ≤ 1 / (q : ℝ)^2 := by
    refine happrox.trans (one_div_le_one_div_of_le (by positivity) ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ_of_le hqB)
      (Nat.cast_nonneg q)
  have hvq := hv t (a : ℤ) q hq hcop.isCoprime (by simpa using hqsec) hqN
  have hsum : exponentialSum n ArithmeticFunction.vonMangoldt t =
      Vaughan.weightedSum (Finset.Ioc 0 n) (fun k => VaughanBilinear.phase (t*k))
        ArithmeticFunction.vonMangoldt := by
    dsimp [exponentialSum, Vaughan.weightedSum, VaughanBilinear.phase]
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
    simp only [ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul, zero_add,
      Real.fourierChar_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm t (k : ℝ)]
  rw [hsum]
  calc
    _ ≤ 16200 * (Real.log n)^4 * Vaughan.approximationEnvelope n q := hvq
    _ ≤ 16200 * (Real.log n)^4 * (5 * (n : ℝ)^(4 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left (envelope_le hn hPq hqB) (by positivity)
    _ = _ := by ring

theorem eventually_mangoldt_high :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ arcsAt n (powerCap n) →
      ‖exponentialSum n ArithmeticFunction.vonMangoldt t‖ ≤
        (n : ℝ)^(3201 / 4000 : ℝ) / 8 := by
  have hAbs := ((isLittleO_log_rpow_rpow_atTop (4 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 4000)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))).bound
        (by norm_num : (0 : ℝ) < 1 / (8 * 81000))
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_mangoldt_bound, hAbs]
    with n hn hBound hSmall
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hlog := Real.log_nonneg hnR
  have hL : (Real.log n)^4 ≤ (1 / (8 * 81000) : ℝ) * (n : ℝ)^(1 / 4000 : ℝ) := by
    change ‖(Real.log (n : ℝ))^(4 : ℝ)‖ ≤
      (1 / (8 * 81000) : ℝ) * ‖(n : ℝ)^(1 / 4000 : ℝ)‖ at hSmall
    rwa [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg hlog 4),
      Real.norm_of_nonneg (Real.rpow_nonneg hn₀.le _)] at hSmall
  intro t ht hout
  calc
    _ ≤ 81000 * (Real.log n)^4 * (n : ℝ)^(4 / 5 : ℝ) := hBound t ht hout
    _ ≤ 81000 * ((1 / (8 * 81000) : ℝ) * (n : ℝ)^(1 / 4000 : ℝ)) *
        (n : ℝ)^(4 / 5 : ℝ) := by gcongr
    _ = ((n : ℝ)^(1 / 4000 : ℝ) * (n : ℝ)^(4 / 5 : ℝ)) / 8 := by ring
    _ = _ := by rw [← Real.rpow_add hn₀]; norm_num

/-- High positive bands use half of the remaining frozen mass allowance. -/
theorem eventually_high_band :
    ∀ᶠ n : ℕ in atTop, ∀ (R : Set ℝ) (y : ℝ), MeasurableSet R →
      R ⊆ (arcsAt n (powerCap n))ᶜ →
      (∀ t ∈ R, (packetLength n : ℝ) / 2 < dyadicCosineSum (packetLength n) t) →
      (n : ℝ)^(3201 / 2000 : ℝ) ≤ y →
      (∀ t ∈ R, y / 2 < ‖PacketExteriorLongPrime.longPrimeSum n t‖^2) →
      y * (∫ t in (0 : ℝ)..1, R.indicator (fun _ => (1 : ℝ)) t) ≤
        (n : ℝ) / (6400000 * (1 + Real.log n)^2) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_mangoldt_high,
    long_prime_approximation (1 / 25600000) (by norm_num)] with n hn hHigh hApprox
  intro R y hR hOut hRes hY hBand
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hCap : PacketMediumTypeIExterior.cap n ≤ powerCap n :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num))
  have hSub : R ⊆ (PacketMediumTypeIExterior.arcs n)ᶜ := by
    intro t ht hArc
    obtain ⟨q, a, hq, hqCap, ha, hcop, hdist⟩ := hArc
    exact hOut ht ⟨q, a, hq, hqCap.trans hCap, ha, hcop,
      hdist.trans (div_le_div_of_nonneg_right (by exact_mod_cast hCap) (by positivity))⟩
  have hErr := hApprox R hR hSub hRes
  let S := exponentialSum n ArithmeticFunction.vonMangoldt
  let T := PacketExteriorLongPrime.longPrimeSum n
  let E (t : ℝ) := ‖S t - T t‖^2
  have hY₀ : 0 ≤ y := (Real.rpow_pos_of_pos hn₀ _).le.trans hY
  have hroot : (n : ℝ)^(3201 / 4000 : ℝ) ≤ Real.sqrt y := by
    apply (Real.le_sqrt (by positivity) hY₀).2
    rw [← Real.rpow_mul_natCast hn₀.le]
    convert hY using 1 <;> norm_num
  have hpt (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hm : t ∈ R) : y ≤ 4 * E t := by
    have hS : ‖S t‖ ≤ Real.sqrt y / 8 :=
      (hHigh t ht (hOut hm)).trans (div_le_div_of_nonneg_right hroot (by norm_num))
    have hSize : y / 2 < ‖T t‖^2 := hBand t hm
    have hT : (5 : ℝ) / 8 * Real.sqrt y ≤ ‖T t‖ := by
      by_contra! h
      have hs := pow_le_pow_left₀ (norm_nonneg (T t)) h.le 2
      nlinarith only [hs, Real.sq_sqrt hY₀, hSize, hY₀]
    have hTriangle := norm_add_le (T t - S t) (S t)
    rw [sub_add_cancel, norm_sub_rev] at hTriangle
    have he : Real.sqrt y / 2 ≤ ‖S t - T t‖ := by linarith only [hTriangle, hS, hT]
    have heSq := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt y / 2) he 2
    dsimp only [E]
    nlinarith only [heSq, Real.sq_sqrt hY₀]
  have hSContinuous : Continuous S := exponentialSum_continuous ..
  have hTContinuous : Continuous T := exponentialSum_continuous ..
  have hE : Continuous E := (hSContinuous.sub hTContinuous).norm.pow 2
  have hInt := hE.intervalIntegrable (μ := volume) (0 : ℝ) 1
  have hRInt : IntervalIntegrable (R.indicator (fun _ => (1 : ℝ))) volume (0 : ℝ) 1 :=
    ⟨intervalIntegrable_const.1.indicator hR, intervalIntegrable_const.2.indicator hR⟩
  have hEInt : IntervalIntegrable (R.indicator E) volume (0 : ℝ) 1 :=
    ⟨hInt.1.indicator hR, hInt.2.indicator hR⟩
  calc
    _ = ∫ t in (0 : ℝ)..1, y * R.indicator (fun _ => (1 : ℝ)) t := by
      rw [intervalIntegral.integral_const_mul]
    _ ≤ ∫ t in (0 : ℝ)..1, (4 : ℝ) * R.indicator E t := by
      apply intervalIntegral.integral_mono_on zero_le_one (hRInt.const_mul y) (hEInt.const_mul 4)
      intro t ht
      by_cases hm : t ∈ R
      · simp only [Set.indicator_of_mem hm, mul_one]
        exact hpt t ht hm
      · simp only [Set.indicator_of_notMem hm, mul_zero, le_refl]
    _ = 4 * (∫ t in (0 : ℝ)..1, R.indicator E t) := by
      rw [intervalIntegral.integral_const_mul]
    _ ≤ 4 * ((1 / 25600000 : ℝ) * (n : ℝ) / (1 + Real.log n)^2) :=
      mul_le_mul_of_nonneg_left hErr (by norm_num)
    _ = _ := by rw [div_mul_eq_div_div]; ring

end

end PacketExteriorLambdaStratification

namespace PacketExteriorLambdaStratification

open GoldbachVaughan PacketExteriorGrid PacketExteriorLowerExact

set_option maxHeartbeats 500000 in
theorem exact_frozen_top_wide : (
have x1 : ℕ → ℕ := fun (x1 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x1 / (2 : ℕ)); have x2 : ℕ → (ℕ → ℝ) → Set ℝ := fun (x2 : ℕ) (x3 : ℕ → ℝ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 : ℝ) / (↑x5 : ℝ)| ≤ x3 x5}; have x3 : ℕ → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℝ) =>   have x5 : ℕ := ⌊(↑x3 : ℝ) ^ (1 / 16 : ℝ)⌋₊;   ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(∑ x7 ∈ x6.divisors with x5 < x7 ∧ x5 < x6 / x7, (∑ x8 ∈ x7.divisors with x5 < x8, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x8) : ℝ)) * if Nat.Prime (x6 / x7) ∧ x3.sqrt < x6 / x7 then Real.log (↑(x6 / x7) : ℝ) else (0 : ℝ)) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x6 : ℝ) * x4)) : ℂ) * Complex.I); ∃ (x4 : ℕ),   ∀ x5 ≥ x4,     Even x5 →       ∀ (x8 : ℕ),         (2601 : ℕ) * x1 x5 < (10000 : ℕ) * x8 →           have x10 : ℝ := (2 : ℝ) ^ x8 * ((↑x5 : ℝ) * ((1 : ℝ) + Real.log (↑x5 : ℝ)) ^ (4 : ℕ));           x10 < (↑x5 : ℝ) ^ (1601 / 1000 : ℝ) → (↑x5 : ℝ) ^ (3201 / 2000 : ℝ) ≤ x10 →             have x12 : ℕ := Max.max (Nat.log (2 : ℕ) (x5 + (2 : ℕ)) ^ (4 : ℕ)) ⌊(↑x5 : ℝ) ^ (2 / 5 : ℝ)⌋₊;             x10 * ∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), ((({x14 : ℝ | (1 / 2 : ℝ) < (∑ x15 ∈ Finset.range (x1 x5), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x15 + (1 : ℕ)) * x14)) / (↑(x1 x5) : ℝ) ∧ x10 / (2 : ℝ) < ‖x3 x5 x14‖ ^ (2 : ℕ) ∧ ‖x3 x5 x14‖ ^ (2 : ℕ) ≤ (4 : ℝ) * x10} \ x2 x12 fun (x14 : ℕ) => (↑x12 : ℝ) / ((↑x14 : ℝ) * (↑x5 : ℝ))) \ x2 ⌊(↑x5 : ℝ) ^ (829 / 2000 : ℝ)⌋₊ fun (x14 : ℕ) => (↑⌊Min.min ((↑x5 : ℝ) ^ (499 / 1000 : ℝ)) ((↑x5 : ℝ) ^ (829 / 1000 : ℝ) / (↑x14 : ℝ))⌋₊ : ℝ) / ((↑x14 : ℝ) * (↑x5 : ℝ))) \ x2 ⌊(↑x5 : ℝ) ^ (3 / 10 : ℝ)⌋₊ fun (x14 : ℕ) => (1 : ℝ) / ((30 : ℝ) * Max.max ((↑x5 : ℝ) ^ (7 / 20 : ℝ)) ((↑x5 : ℝ) ^ (1 / 5 : ℝ) * (↑x14 : ℝ) ^ (2 : ℕ)))).indicator (fun (x14 : ℝ) => (1 : ℝ)) x13 ≤ (↑x5 : ℝ) / ((3200000 : ℝ) * ((1 : ℝ) + Real.log (↑x5 : ℝ)) ^ (2 : ℕ))
) := by
  intro packetSize arcSet longSeries
  have arcs_measurable (P : ℕ) (radius : ℕ → ℝ) : MeasurableSet (arcSet P radius) := by
    let I := {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ P ∧ p.2 ≤ p.1 ∧ p.2.Coprime p.1}
    have hEq : arcSet P radius =
        ⋃ p : I, {t : ℝ | |t - (p.val.2 : ℝ) / (p.val.1 : ℝ)| ≤ radius p.val.1} := by
      ext t
      constructor
      · rintro ⟨q,a,hq,hqp,ha,hcop,hd⟩
        exact Set.mem_iUnion.mpr ⟨⟨(q,a),hq,hqp,ha,hcop⟩,hd⟩
      · intro ht
        obtain ⟨p,hp⟩ := Set.mem_iUnion.mp ht
        exact ⟨p.val.1,p.val.2,p.property.1,p.property.2.1,p.property.2.2.1,
          p.property.2.2.2,hp⟩
    rw [hEq]
    exact MeasurableSet.iUnion fun _ =>
      (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
  obtain ⟨N,hN⟩ := eventually_atTop.1 eventually_high_band
  refine ⟨N,?_⟩
  intro n hn _ j _
  dsimp only
  intro _ hy
  let y := (2 : ℝ)^j * ((n : ℝ) * (1 + Real.log (n : ℝ))^4)
  let P := max (Nat.log 2 (n+2)^4) (powerCap n)
  let cosMean (t : ℝ) := dyadicCosineSum (packetLength n) t / (packetLength n : ℝ)
  let B : Set ℝ := {t : ℝ | (1 / 2 : ℝ) < cosMean t ∧
    y / 2 < ‖longSeries n t‖^2 ∧ ‖longSeries n t‖^2 ≤ 4*y}
  let A := arcSet P fun q => (P : ℝ) / ((q : ℝ)*n)
  let C := arcSet ⌊(n : ℝ)^(829 / 2000 : ℝ)⌋₊ fun q =>
    (↑⌊min ((n : ℝ)^(499 / 1000 : ℝ)) ((n : ℝ)^(829 / 1000 : ℝ)/(q : ℝ))⌋₊ : ℝ) /
      ((q : ℝ)*n)
  let D := arcSet ⌊(n : ℝ)^(3 / 10 : ℝ)⌋₊ fun q =>
    1 / (30 * max ((n : ℝ)^(7 / 20 : ℝ)) ((n : ℝ)^(1 / 5 : ℝ)*(q : ℝ)^2))
  let R := ((B \ A) \ C) \ D
  change y * (∫ t in (0 : ℝ)..1, R.indicator (fun _ => (1 : ℝ)) t) ≤ _
  have hCMean : Continuous cosMean := by
    unfold cosMean dyadicCosineSum
    fun_prop
  have hLong : Continuous (longSeries n) := by
    change Continuous (PacketExteriorLongPrime.longPrimeSum n)
    exact exponentialSum_continuous ..
  have hPower : Continuous (fun t : ℝ => ‖longSeries n t‖^2) := hLong.norm.pow 2
  have hB : MeasurableSet B :=
    (isOpen_lt (continuous_const : Continuous (fun _ : ℝ => (1 / 2 : ℝ)))
      hCMean).measurableSet.inter
      ((isOpen_lt (continuous_const : Continuous (fun _ : ℝ => y / 2)) hPower).measurableSet.inter
        (isClosed_le hPower (continuous_const : Continuous (fun _ : ℝ => 4 * y))).measurableSet)
  have hR : MeasurableSet R :=
    ((hB.diff (arcs_measurable _ _)).diff (arcs_measurable _ _)).diff (arcs_measurable _ _)
  have hP : powerCap n ≤ P := le_max_right _ _
  have hOut : R ⊆ (arcsAt n (powerCap n))ᶜ := by
    intro t ht hArc
    obtain ⟨q,a,hq,hqp,ha,hcop,hd⟩ := hArc
    have hNot : t ∉ A := ht.1.1.2
    exact hNot ⟨q,a,hq,hqp.trans hP,ha,hcop,
      hd.trans (div_le_div_of_nonneg_right (by exact_mod_cast hP) (by positivity))⟩
  have hL : 0 < (packetLength n : ℝ) := by
    exact_mod_cast (show 0 < packetLength n from
      Nat.zero_lt_one.trans_le (le_max_left 1 (Nat.log 2 n / 2)))
  have hRes : ∀ t ∈ R, (packetLength n : ℝ)/2 < dyadicCosineSum (packetLength n) t := by
    intro t ht
    have h := (lt_div_iff₀ hL).mp ht.1.1.1.1
    linarith only [h]
  have hBand : ∀ t ∈ R, y / 2 < ‖PacketExteriorLongPrime.longPrimeSum n t‖^2 := by
    intro t ht
    exact ht.1.1.1.2.1
  have hScale : 0 < 1 + Real.log (n : ℝ) := by
    linarith only [Real.log_natCast_nonneg n]
  exact (hN n hn R y hR hOut hRes hy hBand).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)))

end PacketExteriorLambdaStratification

open scoped BigOperators Interval Topology

theorem Conjectures.Cuts.Task76d54719ceba1bdc6822c93d : (have x1 : ℕ → ℕ := fun (x1 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x1 / (2 : ℕ)); have x2 : ℕ → (ℕ → ℝ) → Set ℝ := fun (x2 : ℕ) (x3 : ℕ → ℝ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 : ℝ) / (↑x5 : ℝ)| ≤ x3 x5}; have x3 : ℕ → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℝ) =>   have x5 : ℕ := ⌊(↑x3 : ℝ) ^ (1 / 16 : ℝ)⌋₊;   ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(∑ x7 ∈ x6.divisors with x5 < x7 ∧ x5 < x6 / x7, (∑ x8 ∈ x7.divisors with x5 < x8, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x8) : ℝ)) * if Nat.Prime (x6 / x7) ∧ x3.sqrt < x6 / x7 then Real.log (↑(x6 / x7) : ℝ) else (0 : ℝ)) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x6 : ℝ) * x4)) : ℂ) * Complex.I); ∃ (x4 : ℕ),   ∀ x5 ≥ x4,     Even x5 →       ∀ (x8 : ℕ),         (2601 : ℕ) * x1 x5 < (10000 : ℕ) * x8 →           have x10 : ℝ := (2 : ℝ) ^ x8 * ((↑x5 : ℝ) * ((1 : ℝ) + Real.log (↑x5 : ℝ)) ^ (4 : ℕ));           x10 < (↑x5 : ℝ) ^ (1601 / 1000 : ℝ) →             (↑x5 : ℝ) ^ (3201 / 2000 : ℝ) ≤ x10 →               have x13 : ℕ := Max.max (Nat.log (2 : ℕ) (x5 + (2 : ℕ)) ^ (4 : ℕ)) ⌊(↑x5 : ℝ) ^ (2 / 5 : ℝ)⌋₊;               x10 * ∫ (x14 : ℝ) in (0 : ℝ)..(1 : ℝ), ((({x15 : ℝ | (1 / 2 : ℝ) < (∑ x16 ∈ Finset.range (x1 x5), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x16 + (1 : ℕ)) * x15)) / (↑(x1 x5) : ℝ) ∧ x10 / (2 : ℝ) < ‖x3 x5 x15‖ ^ (2 : ℕ) ∧ ‖x3 x5 x15‖ ^ (2 : ℕ) ≤ (4 : ℝ) * x10} \ x2 x13 fun (x15 : ℕ) => (↑x13 : ℝ) / ((↑x15 : ℝ) * (↑x5 : ℝ))) \ x2 ⌊(↑x5 : ℝ) ^ (829 / 2000 : ℝ)⌋₊ fun (x15 : ℕ) => (↑⌊Min.min ((↑x5 : ℝ) ^ (499 / 1000 : ℝ)) ((↑x5 : ℝ) ^ (829 / 1000 : ℝ) / (↑x15 : ℝ))⌋₊ : ℝ) / ((↑x15 : ℝ) * (↑x5 : ℝ))) \ x2 ⌊(↑x5 : ℝ) ^ (3 / 10 : ℝ)⌋₊ fun (x15 : ℕ) => (1 : ℝ) / ((30 : ℝ) * Max.max ((↑x5 : ℝ) ^ (7 / 20 : ℝ)) ((↑x5 : ℝ) ^ (1 / 5 : ℝ) * (↑x15 : ℝ) ^ (2 : ℕ)))).indicator (fun (x15 : ℝ) => (1 : ℝ)) x14 ≤ (↑x5 : ℝ) / ((3200000 : ℝ) * ((1 : ℝ) + Real.log (↑x5 : ℝ)) ^ (2 : ℕ))) :=
  PacketExteriorLambdaStratification.exact_frozen_top_wide
