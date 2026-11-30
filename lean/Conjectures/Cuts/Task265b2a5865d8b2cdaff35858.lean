import Mathlib
import Conjectures.Goldbach.RoughFifthMass
import Conjectures.QuadraticPrimes.SieveDivisorRemainders

/-!
# Initial rough lower sieve for `4 * k ^ 2 + 1`

The one-dimensional lower sieve (`RoughFifthSieve.fixedLowerDensity` of the accepted module
`Conjectures.Goldbach.RoughFifthMass`), the divisor remainders of the accepted module
`Conjectures.QuadraticPrimes.SieveDivisorRemainders`, and the unconditional prime mass in
progressions mod `4` obtained from the unconditional Siegel--Walfisz theorem
`OAI.LargePrimeGaps.siegelWalfisz` of the accepted module `Conjectures.Goldbach.RoughFifthMass`,
which gives the quantitative Mertens law
`2 * sum_{z1 <= p < z2, p = 1 mod 4} 1/p <= log (log z2 / log z1) + O(1 / log z1)` and hence the
local product bound for `nu (p) = 2 / p`.

The root counts (`roots_prime_card_eq_two`, `roots_mul_card`) and the inert-prime lemma are
adapted from the accepted module `Conjectures.QuadraticPrimes.SieveInitialLowerBound`; the
Abel-summation bridge is adapted from `Conjectures.Goldbach.MertensAbelBridge`.  The
prime-power extraction and the progression error are adapted from
`Conjectures.Goldbach.CosetLograngeAp`, rederived here from `RoughFifthMass`.
-/

namespace Conjectures.Cuts.Task265b2a5865d8b2cdaff35858_aux

namespace CProduct
open Finset MeasureTheory Filter
open scoped Interval Topology
open OAI.LargePrimeGaps

noncomputable section


def coeff (p : ℕ) : ℝ := if Nat.Prime p ∧ p % 4 = 1 then Real.log (p:ℝ) else 0

def th1 (t : ℝ) : ℝ := ∑ p ∈ Icc 1 ⌊t⌋₊, coeff p

def w (t : ℝ) : ℝ := 1/(t*Real.log t)

def g (t : ℝ) : ℝ := (Real.log t+1)/(t^2*(Real.log t)^2)

theorem th1_eq_prefix (t : ℝ) : th1 t = ∑ p ∈ Icc 0 ⌊t⌋₊, coeff p := by
  have h : Icc 0 ⌊t⌋₊ = insert 0 (Icc 1 ⌊t⌋₊) := by
    ext p
    simp only [mem_Icc, mem_insert]
    omega
  unfold th1
  rw [h, sum_insert (by simp)]
  simp [coeff, Nat.not_prime_zero]

theorem w_hasDerivAt {t : ℝ} (ht : 2 ≤ t) : HasDerivAt w (-g t) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog : Real.log t ≠ 0 := (Real.log_pos (by linarith : 1 < t)).ne'
  have hden : HasDerivAt (fun y : ℝ => y * Real.log y) (Real.log t+1) t := by
    simpa only [id_eq, one_mul, mul_inv_cancel₀ ht0] using
      (hasDerivAt_id t).fun_mul (Real.hasDerivAt_log ht0)
  change HasDerivAt (fun y : ℝ => 1/(y * Real.log y)) (-g t) t
  simpa only [g, mul_pow, zero_mul, zero_sub, one_mul, neg_div] using
    (hasDerivAt_const t (1:ℝ)).fun_div hden (mul_ne_zero ht0 hlog)

theorem g_continuousOn {a b : ℝ} (ha : 2 ≤ a) : ContinuousOn g (Set.Icc a b) := by
  intro t ht
  have ht1 : 1 < t := by linarith [ht.1]
  have ht0 : t ≠ 0 := by linarith
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  have hden : t ^ 2 * Real.log t ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ hlog)
  unfold g
  exact ContinuousAt.continuousWithinAt (by fun_prop)

theorem th1_mul_g_integrable {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => th1 t*g t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hg : IntegrableOn g (Set.Icc a b) := (g_continuousOn ha).integrableOn_Icc
  have h := integrableOn_mul_sum_Icc (m := 0) coeff (show 0 ≤ a by linarith) hg
  simpa only [← th1_eq_prefix, mul_comm] using h

/-- Abel summation for the split-prime reciprocal sum with real endpoints. -/
theorem abel_split {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => Nat.Prime p ∧ p % 4 = 1), 1/(p:ℝ)) =
      th1 b*w b-th1 a*w a + ∫ t in a..b, th1 t*g t := by
  have hsum :
      (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => Nat.Prime p ∧ p % 4 = 1), 1/(p:ℝ)) =
        ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, w p*coeff p := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases hp : Nat.Prime p ∧ p % 4 = 1
    · have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
      have hlog : Real.log (p:ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hp.1.one_lt)).ne'
      have hc : coeff p = Real.log (p:ℝ) := by unfold coeff; exact if_pos hp
      rw [if_pos hp, hc]
      unfold w
      field_simp [hp0, hlog]
    · have hc : coeff p = 0 := by unfold coeff; exact if_neg hp
      rw [if_neg hp, hc]
      ring
  have hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ w t :=
    fun t ht => (w_hasDerivAt (ha.trans ht.1)).differentiableAt
  have hderiv : IntegrableOn (deriv w) (Set.Icc a b) := by
    apply ((g_continuousOn ha).neg.congr ?_).integrableOn_Icc
    intro t ht
    exact (w_hasDerivAt (ha.trans ht.1)).deriv
  have hform := sum_mul_eq_sub_sub_integral_mul coeff (show 0 ≤ a by linarith)
    hab hdiff hderiv
  rw [← intervalIntegral.integral_of_le hab] at hform
  simp_rw [← th1_eq_prefix] at hform
  have hint : (∫ t in a..b, deriv w t * th1 t) = -(∫ t in a..b, th1 t*g t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    have hta : a ≤ t := by
      rw [Set.uIcc_of_le hab] at ht
      exact ht.1
    change deriv w t * th1 t = -(th1 t * g t)
    rw [(w_hasDerivAt (ha.trans hta)).deriv]
    ring
  rw [hsum, hform, hint]
  ring

theorem baseline {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * w b - a * w a + (∫ t in a..b, t * g t) =
      Real.log (Real.log b) - Real.log (Real.log a) := by
  have hPrim (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      HasDerivAt (fun x : ℝ => Real.log (Real.log x) - 1 / Real.log x) (t * g t) t := by
    rw [Set.uIcc_of_le hab] at ht
    have ht2 : 2 ≤ t := ha.trans ht.1
    have htn : t ≠ 0 := by linarith
    have hln : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hLogLog := Real.hasDerivAt_log_log htn (by linarith : t ≠ 1) (by linarith : t ≠ -1)
    have hInv := (hasDerivAt_const t (1 : ℝ)).div (Real.hasDerivAt_log htn) hln
    convert hLogLog.sub hInv using 1
    unfold g
    field_simp [htn, hln]
    ring
  have hInt : IntervalIntegrable (fun t : ℝ => t * g t) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro t ht
    have ht2 : 2 ≤ t := ha.trans ht.1
    have htn : t ≠ 0 := by linarith
    have hln : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlog : ContinuousAt Real.log t := Real.continuousAt_log htn
    have hid : ContinuousAt (fun s : ℝ => s) t := continuousAt_id
    have hden : t ^ 2 * Real.log t ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ htn) (pow_ne_zero _ hln)
    exact (hid.mul ((hlog.add continuousAt_const).div
      ((hid.pow 2).mul (hlog.pow 2)) hden)).continuousWithinAt
  have hEndpoint (t : ℝ) (ht : 2 ≤ t) : t * w t = 1 / Real.log t := by
    have htn : t ≠ 0 := by linarith
    have hln : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    unfold w
    field_simp [htn, hln]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hPrim hInt,
    hEndpoint b (ha.trans hab), hEndpoint a ha]
  ring

theorem baseline_half {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b/2) * w b - (a/2) * w a + (∫ t in a..b, (t/2) * g t) =
      (1/2) * (Real.log (Real.log b) - Real.log (Real.log a)) := by
  have hint : (∫ t in a..b, (t/2) * g t) = (1/2) * ∫ t in a..b, t * g t := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext t
    ring
  rw [hint]
  have hring : (b/2) * w b - (a/2) * w a + (1/2) * ∫ t in a..b, t * g t =
      (1/2) * (b * w b - a * w a + ∫ t in a..b, t * g t) := by ring
  rw [hring, baseline ha hab]



lemma four_le_log {n : ℕ} (hn : 55 ≤ n) : (4:ℝ) ≤ Real.log (n:ℝ) := by
  have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Real.le_log_iff_exp_le hnpos]
  have h1 : Real.exp (4:ℝ) = (Real.exp 1)^4 := by
    simpa using (Real.exp_nat_mul (1:ℝ) 4)
  have h2 : (Real.exp 1)^4 ≤ (2.7182818286:ℝ)^4 :=
    pow_le_pow_left₀ (by positivity) (le_of_lt Real.exp_one_lt_d9) 4
  have h3 : (2.7182818286:ℝ)^4 ≤ 55 := by norm_num
  have h4 : (55:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  linarith

lemma four_le_log_real {t : ℝ} (ht : 64 ≤ t) : (4:ℝ) ≤ Real.log t := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h1 : Real.exp (4:ℝ) = (Real.exp 1)^4 := by
    simpa using (Real.exp_nat_mul (1:ℝ) 4)
  have h2 : (Real.exp 1)^4 ≤ (2.7182818286:ℝ)^4 :=
    pow_le_pow_left₀ (by positivity) (le_of_lt Real.exp_one_lt_d9) 4
  have h3 : (2.7182818286:ℝ)^4 ≤ 64 := by norm_num
  linarith

private theorem logarithmicGrowth (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, (Real.log n)^k ≤ (n : ℝ)^s := by
  have h : Tendsto (fun n : ℕ => (Real.log n)^k / (n : ℝ)^s) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      ((isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [(tendsto_order.mp h).2 1 zero_lt_one, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hp : (0 : ℝ) < n := by exact_mod_cast hn1
  simpa using (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mp hn.le

lemma endpointError_four :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (endpointError (n:ℝ) 4 : ℝ) ≤ C * (n:ℝ) / (Real.log (n:ℝ))^2 := by
  classical
  obtain ⟨M, hM, x₀, hx₀, hSW⟩ := siegelWalfisz 4 1 (by norm_num) (by norm_num)
  have hev : ∀ᶠ n : ℕ in atTop, (x₀ ≤ (n:ℝ)) ∧ (4:ℝ) ≤ Real.log (n:ℝ) ∧
      (Real.log (n:ℝ))^4 ≤ (n:ℝ) := by
    have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop x₀,
      hl.eventually_ge_atTop 4, logarithmicGrowth 4 (s := 1) (by norm_num)] with n h1 h2 h3
    exact ⟨h1, h2, by simpa using h3⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨8 * M + 4, by linarith, max N₀ 1, fun n hn => ?_⟩
  have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hx₀n, hlog4, hlogpow⟩ := hN₀ n hnN
  have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogpos : 0 < Real.log (n:ℝ) := by linarith
  have hsub : (4:ℕ).divisors ⊆ Finset.Icc 1 4 := by
    intro d hd
    have h := Nat.mem_divisors.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h.1 (by norm_num),
      Nat.le_of_dvd (by norm_num) h.1⟩
  have hcard : (4:ℕ).divisors.card ≤ 4 := (Finset.card_le_card hsub).trans (by simp)
  have hcard' : ((4:ℕ).divisors.card : ℝ) ≤ 4 := Nat.cast_le.mpr hcard
  have hprim : ∀ d ∈ (4:ℕ).divisors,
      primitiveErrorMass (n:ℝ) d ≤ 4 * (M * (n:ℝ) * (Real.log (n:ℝ))^(-(4:ℝ))) := by
    intro d hd
    have h := Nat.mem_divisors.mp hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos h.1 (by norm_num)
    letI : NeZero d := ⟨hdpos.ne'⟩
    have hd4 : d ≤ 4 := Nat.le_of_dvd (by norm_num) h.1
    have hdle : (d:ℝ) ≤ Real.log (n:ℝ) ^ (1:ℝ) := by
      simpa only [Real.rpow_one] using (by exact_mod_cast hd4 : (d:ℝ) ≤ 4) |>.trans hlog4
    have hterm : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
        DirichletCharacter.IsPrimitive,
        ‖primeCharacterError (n:ℝ) χ‖ ≤ M * (n:ℝ) * (Real.log (n:ℝ))^(-(4:ℝ)) := by
      intro χ hχ
      exact hSW (n:ℝ) hx₀n d hdpos hdle χ (Finset.mem_filter.mp hχ).2
    unfold primitiveErrorMass
    calc
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
          ‖primeCharacterError (n:ℝ) χ‖)
        ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
            M * (n:ℝ) * (Real.log (n:ℝ))^(-(4:ℝ)) := Finset.sum_le_sum hterm
      _ = (((Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive).card : ℝ) *
            (M * (n:ℝ) * (Real.log (n:ℝ))^(-(4:ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((Finset.univ : Finset (DirichletCharacter ℂ d)).card : ℝ) *
            (M * (n:ℝ) * (Real.log (n:ℝ))^(-(4:ℝ)))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ = ((d.totient : ℕ) : ℝ) * (M * (n:ℝ) * (Real.log (n:ℝ))^(-(4:ℝ))) := by
          rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
            DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d]
      _ ≤ 4 * (M * (n:ℝ) * (Real.log (n:ℝ))^(-(4:ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Nat.totient_le d).trans hd4
  have hsum : (∑ d ∈ (4:ℕ).divisors, primitiveErrorMass (n:ℝ) d) ≤
      16 * (M * (n:ℝ) * (Real.log (n:ℝ))^(-(4:ℝ))) := by
    calc
      (∑ d ∈ (4:ℕ).divisors, primitiveErrorMass (n:ℝ) d)
        ≤ ∑ d ∈ (4:ℕ).divisors, 4 * (M * (n:ℝ) * (Real.log (n:ℝ))^(-(4:ℝ))) :=
          Finset.sum_le_sum (fun d hd => hprim d hd)
      _ = ((4:ℕ).divisors.card : ℝ) * (4 * (M * (n:ℝ) * (Real.log (n:ℝ))^(-(4:ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 16 * (M * (n:ℝ) * (Real.log (n:ℝ))^(-(4:ℝ))) := by
          have hc : (0:ℝ) ≤ 4 * (M * (n:ℝ) * (Real.log (n:ℝ))^(-(4:ℝ))) := by positivity
          calc
            ((4:ℕ).divisors.card : ℝ) * (4 * (M * (n:ℝ) * (Real.log (n:ℝ))^(-(4:ℝ))))
              ≤ 4 * (4 * (M * (n:ℝ) * (Real.log (n:ℝ))^(-(4:ℝ)))) :=
                mul_le_mul_of_nonneg_right hcard' hc
            _ = 16 * (M * (n:ℝ) * (Real.log (n:ℝ))^(-(4:ℝ))) := by ring
  have hE := endpointError_le_primitive_conductors (n:ℝ) (by norm_num : (0:ℕ) < 4)
  have ht4 : (4:ℕ).totient = 2 := by decide
  rw [ht4] at hE
  have hfloor : ⌊(n:ℝ)⌋₊ = n := Nat.floor_natCast n
  rw [hfloor] at hE
  have hnat := Real.natLog_le_logb n 2
  simp only [Nat.cast_ofNat, Real.logb] at hnat
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hnatlog : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n:ℝ) := hnat.trans ((div_le_iff₀ hlog2).mpr
    (by nlinarith only [mul_nonneg hlogpos.le (show 0 ≤ 2 * Real.log 2 - 1 by linarith [Real.log_two_gt_d9])]))
  have hlog4' : Real.log 4 ≤ 2 := by
    have h : Real.log (4:ℝ) = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hterm : (Nat.log 2 n : ℝ) * Real.log 4 ≤ 4 * Real.log (n:ℝ) := by
    have h0 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    nlinarith [mul_nonneg h0 (by linarith : (0:ℝ) ≤ 2 * Real.log (n:ℝ) - (Nat.log 2 n : ℝ))]
  have hrpow : (Real.log (n:ℝ))^(-(4:ℝ)) ≤ 1 / (Real.log (n:ℝ))^2 := by
    have h1 : (Real.log (n:ℝ))^(-(4:ℝ)) ≤ (Real.log (n:ℝ))^(-(2:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    refine h1.trans ?_
    have h2 : (Real.log (n:ℝ)) ^ (-(2:ℝ)) = 1 / (Real.log (n:ℝ))^2 := by
      rw [Real.rpow_neg hlogpos.le, Real.rpow_two]
      ring
    exact h2.le
  have hL3 : (Real.log (n:ℝ))^3 ≤ (n:ℝ) := by
    have h1 : (Real.log (n:ℝ))^3 ≤ (Real.log (n:ℝ))^4 := by
      calc (Real.log (n:ℝ))^3 = (Real.log (n:ℝ))^3 * 1 := by ring
        _ ≤ (Real.log (n:ℝ))^3 * Real.log (n:ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (Real.log (n:ℝ))^4 := by ring
    exact h1.trans hlogpow
  have hsmall : 4 * Real.log (n:ℝ) ≤ 4 * (n:ℝ) / (Real.log (n:ℝ))^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hL3]
  have hmain : 8 * M * (n:ℝ) * (Real.log (n:ℝ))^(-(4:ℝ)) ≤ 8 * M * (n:ℝ) / (Real.log (n:ℝ))^2 := by
    calc
      8 * M * (n:ℝ) * (Real.log (n:ℝ))^(-(4:ℝ)) ≤
          8 * M * (n:ℝ) * (1 / (Real.log (n:ℝ))^2) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = 8 * M * (n:ℝ) / (Real.log (n:ℝ))^2 := by ring
  have hdiv : (∑ d ∈ (4:ℕ).divisors, primitiveErrorMass (n:ℝ) d) / 2 ≤
      8 * M * (n:ℝ) / (Real.log (n:ℝ))^2 := by
    have h1 : (∑ d ∈ (4:ℕ).divisors, primitiveErrorMass (n:ℝ) d) / 2 ≤
        16 * (M * (n:ℝ) * (Real.log (n:ℝ))^(-(4:ℝ))) / 2 :=
      div_le_div_of_nonneg_right hsum (by norm_num)
    linarith [h1, hmain]
  have hC : (8 * M + 4) * (n:ℝ) / (Real.log (n:ℝ))^2 =
      8 * M * (n:ℝ) / (Real.log (n:ℝ))^2 + 4 * (n:ℝ) / (Real.log (n:ℝ))^2 := by ring
  have hcomb : (Nat.log 2 n : ℝ) * Real.log 4 ≤ 4 * (n:ℝ) / (Real.log (n:ℝ))^2 :=
    hterm.trans hsmall
  linarith [hE, hdiv, hcomb, hC]

lemma th1_sub_residuePrefix (n : ℕ) :
    |th1 (n:ℝ) - residuePrefix ArithmeticFunction.vonMangoldt n 4 1| ≤
      Chebyshev.psi (n:ℝ) - Chebyshev.theta (n:ℝ) := by
  have hS : (Ioc 0 n).filter (fun m => m % 4 = 1) = (Icc 1 n).filter (fun m => m % 4 = 1) := by
    ext m
    simp only [mem_filter, mem_Ioc, mem_Icc]
    omega
  have hth1 : th1 (n:ℝ) = ∑ m ∈ (Icc 1 n).filter (fun m => m % 4 = 1),
      (if m.Prime then Real.log (m:ℝ) else 0) := by
    unfold th1
    rw [Nat.floor_natCast, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    unfold coeff
    by_cases h1 : p % 4 = 1 <;> by_cases h2 : p.Prime <;> simp [h1, h2]
  rw [residuePrefix, residueSlice, hS, hth1, ← Finset.sum_sub_distrib]
  have hnonpos : (∑ m ∈ (Icc 1 n).filter (fun m => m % 4 = 1),
      ((if m.Prime then Real.log (m:ℝ) else 0) - ArithmeticFunction.vonMangoldt m)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro m _
    by_cases hm : m.Prime
    · simp [hm, ArithmeticFunction.vonMangoldt_apply_prime hm]
    · simp [hm]
  rw [abs_of_nonpos hnonpos]
  have hstep : -(∑ m ∈ (Icc 1 n).filter (fun m => m % 4 = 1),
      ((if m.Prime then Real.log (m:ℝ) else 0) - ArithmeticFunction.vonMangoldt m)) =
      ∑ m ∈ (Icc 1 n).filter (fun m => m % 4 = 1),
        (ArithmeticFunction.vonMangoldt m - (if m.Prime then Real.log (m:ℝ) else 0)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [hstep]
  calc
    (∑ m ∈ (Icc 1 n).filter (fun m => m % 4 = 1),
        (ArithmeticFunction.vonMangoldt m - (if m.Prime then Real.log (m:ℝ) else 0)))
      ≤ ∑ m ∈ ((Icc 1 n).filter (fun m => m % 4 = 1)).filter (fun m => ¬ m.Prime),
          ArithmeticFunction.vonMangoldt m := by
        conv_rhs => rw [Finset.sum_filter]
        apply Finset.sum_le_sum
        intro m _
        by_cases hm : m.Prime
        · simp [hm, ArithmeticFunction.vonMangoldt_apply_prime hm]
        · simp [hm]
    _ ≤ ∑ m ∈ (Ioc 0 n).filter (fun m => ¬ m.Prime), ArithmeticFunction.vonMangoldt m := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm
          have h1 := Finset.mem_filter.mp hm
          have h2 := Finset.mem_filter.mp h1.1
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Ioc.mpr ⟨by omega, (Finset.mem_Icc.mp h2.1).2⟩, h1.2⟩
        · intro m _ _
          exact ArithmeticFunction.vonMangoldt_nonneg
    _ = Chebyshev.psi (n:ℝ) - Chebyshev.theta (n:ℝ) := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]

/-- Unconditional Siegel--Walfisz for the split primes, specialized to `q = 4`, `r = 1`. -/
lemma split_theta_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |th1 (n:ℝ) - (n:ℝ)/2| ≤ C₀ * (n:ℝ) / (Real.log (n:ℝ))^2 := by
  obtain ⟨C, hC, N₁, hN₁⟩ := endpointError_four
  have hev : ∀ᶠ n : ℕ in atTop, (Real.log (n:ℝ))^6 ≤ (n:ℝ)^(1/2:ℝ) :=
    logarithmicGrowth 6 (s := 1/2) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hev
  refine ⟨C + 1, by linarith, max (max N₁ N₂) 16, fun n hn => ?_⟩
  have hnN : max N₁ N₂ ≤ n := le_trans (le_max_left _ _) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) hnN
  have hnN₂ : N₂ ≤ n := le_trans (le_max_right _ _) hnN
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogpos : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hE := endpointClassError_le n (by decide : 1 < 4) (by decide : Nat.Coprime 1 4)
  have ht4 : (4:ℕ).totient = 2 := by decide
  rw [ht4] at hE
  have hE2 := hN₁ n hnN₁
  have hpp := th1_sub_residuePrefix n
  have hpsi := Chebyshev.psi_sub_theta_le (by exact_mod_cast (by omega : 1 ≤ n) : (1:ℝ) ≤ n)
  have hL6 : (Real.log (n:ℝ))^6 ≤ Real.sqrt (n:ℝ) := by
    have h := hN₂ n hnN₂
    rwa [← Real.sqrt_eq_rpow] at h
  have hsqrt4 : (4:ℝ) ≤ Real.sqrt (n:ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn16)
  have h4L6 : 4 * (Real.log (n:ℝ))^6 ≤ (n:ℝ) := by
    calc
      4 * (Real.log (n:ℝ))^6 ≤ 4 * Real.sqrt (n:ℝ) :=
        mul_le_mul_of_nonneg_left hL6 (by norm_num)
      _ ≤ Real.sqrt (n:ℝ) * Real.sqrt (n:ℝ) :=
        mul_le_mul_of_nonneg_right hsqrt4 (Real.sqrt_nonneg _)
      _ = (n:ℝ) := Real.mul_self_sqrt hnpos.le
  have hpsi' : 2 * Real.sqrt (n:ℝ) * Real.log (n:ℝ) ≤ (n:ℝ) / (Real.log (n:ℝ))^2 := by
    rw [le_div_iff₀ (by positivity)]
    have hkey : (2 * Real.sqrt (n:ℝ) * (Real.log (n:ℝ))^3)^2 ≤ (n:ℝ) * (n:ℝ) := by
      calc
        (2 * Real.sqrt (n:ℝ) * (Real.log (n:ℝ))^3)^2 =
            4 * (Real.log (n:ℝ))^6 * (Real.sqrt (n:ℝ) * Real.sqrt (n:ℝ)) := by ring
        _ = 4 * (Real.log (n:ℝ))^6 * (n:ℝ) := by rw [Real.mul_self_sqrt hnpos.le]
        _ ≤ (n:ℝ) * (n:ℝ) := mul_le_mul_of_nonneg_right h4L6 hnpos.le
    have ha : 0 ≤ 2 * Real.sqrt (n:ℝ) * (Real.log (n:ℝ))^3 := by positivity
    have hb : 0 ≤ (n:ℝ) := hnpos.le
    nlinarith
  have htri : |th1 (n:ℝ) - (n:ℝ)/2| ≤
      |th1 (n:ℝ) - residuePrefix ArithmeticFunction.vonMangoldt n 4 1| +
        |residuePrefix ArithmeticFunction.vonMangoldt n 4 1 - (n:ℝ)/2| := by
    have hid : th1 (n:ℝ) - (n:ℝ)/2 =
        (th1 (n:ℝ) - residuePrefix ArithmeticFunction.vonMangoldt n 4 1) +
          (residuePrefix ArithmeticFunction.vonMangoldt n 4 1 - (n:ℝ)/2) := by ring
    rw [hid]
    exact abs_add_le _ _
  have hcast : ((2:ℕ):ℝ) = 2 := by norm_num
  rw [hcast] at hE
  have hA : |th1 (n:ℝ) - residuePrefix ArithmeticFunction.vonMangoldt n 4 1| ≤
      (n:ℝ) / (Real.log (n:ℝ))^2 := hpp.trans (hpsi.trans hpsi')
  have hB : |residuePrefix ArithmeticFunction.vonMangoldt n 4 1 - (n:ℝ)/2| ≤
      C * (n:ℝ) / (Real.log (n:ℝ))^2 := hE.trans hE2
  have hfin : |th1 (n:ℝ) - (n:ℝ)/2| ≤
      C * (n:ℝ) / (Real.log (n:ℝ))^2 + (n:ℝ) / (Real.log (n:ℝ))^2 := by
    refine htri.trans ?_
    calc
      |th1 (n:ℝ) - residuePrefix ArithmeticFunction.vonMangoldt n 4 1| +
          |residuePrefix ArithmeticFunction.vonMangoldt n 4 1 - (n:ℝ)/2|
        ≤ (n:ℝ) / (Real.log (n:ℝ))^2 + C * (n:ℝ) / (Real.log (n:ℝ))^2 := add_le_add hA hB
      _ = C * (n:ℝ) / (Real.log (n:ℝ))^2 + (n:ℝ) / (Real.log (n:ℝ))^2 := by ring
  have hsum : C * (n:ℝ) / (Real.log (n:ℝ))^2 + (n:ℝ) / (Real.log (n:ℝ))^2 =
      (C + 1) * (n:ℝ) / (Real.log (n:ℝ))^2 := by ring
  exact hfin.trans_eq hsum

lemma th1_real_bound {C₀ : ℝ} (hC : 0 < C₀) {N : ℕ} (hN : 64 ≤ N)
    (hθ : ∀ n : ℕ, N ≤ n → |th1 (n:ℝ) - (n:ℝ)/2| ≤ C₀ * (n:ℝ) / (Real.log (n:ℝ))^2)
    {t : ℝ} (ht : (N:ℝ) ≤ t) :
    |th1 t - t/2| ≤ C₀ * t / (Real.log (t-1))^2 + 1/2 := by
  have hNN : (64:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have ht64 : (64:ℝ) ≤ t := hNN.trans ht
  set n := ⌊t⌋₊ with hn_def
  have hnN : N ≤ n := Nat.le_floor ht
  have hnth : th1 t = th1 (n:ℝ) := by
    unfold th1
    rw [Nat.floor_natCast]
  have ht0 : (0:ℝ) ≤ t := le_trans (by positivity) ht
  have hnle : (n:ℝ) ≤ t := Nat.floor_le ht0
  have hlt : t < (n:ℝ) + 1 := Nat.lt_floor_add_one t
  have hnge : t - 1 ≤ (n:ℝ) := by linarith
  have hlogpos : 0 < Real.log (t - 1) := Real.log_pos (by linarith)
  have hlogmono : Real.log (t-1) ≤ Real.log (n:ℝ) := Real.log_le_log (by linarith) hnge
  have hmain : |th1 t - t/2| ≤ |th1 (n:ℝ) - (n:ℝ)/2| + |(n:ℝ)/2 - t/2| := by
    rw [hnth]
    have hring : th1 (n:ℝ) - t/2 = (th1 (n:ℝ) - (n:ℝ)/2) + ((n:ℝ)/2 - t/2) := by ring
    rw [hring]
    exact abs_add_le _ _
  have hhalf : |(n:ℝ)/2 - t/2| ≤ 1/2 := by
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h1 : |(n:ℝ) - t| ≤ 1 := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    linarith
  have hθn := hθ n hnN
  have hdiv : C₀ * (n:ℝ) / (Real.log (n:ℝ))^2 ≤ C₀ * t / (Real.log (t-1))^2 := by
    have hnum : C₀ * (n:ℝ) ≤ C₀ * t := mul_le_mul_of_nonneg_left hnle hC.le
    have hden : (Real.log (t-1))^2 ≤ (Real.log (n:ℝ))^2 :=
      pow_le_pow_left₀ hlogpos.le hlogmono 2
    calc
      C₀ * (n:ℝ) / (Real.log (n:ℝ))^2 ≤ C₀ * t / (Real.log (n:ℝ))^2 :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ C₀ * t / (Real.log (t-1))^2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  linarith

noncomputable def E (C₀ t : ℝ) : ℝ := C₀ * t / (Real.log (t-1))^2 + 1/2

lemma E_continuousOn {C₀ : ℝ} {a b : ℝ} (ha : 64 ≤ a) : ContinuousOn (E C₀) (Set.Icc a b) := by
  unfold E
  have hsub : ContinuousOn (fun s : ℝ => s - 1) (Set.Icc a b) :=
    continuousOn_id.sub continuousOn_const
  have hlog : ContinuousOn (fun s : ℝ => Real.log (s - 1)) (Set.Icc a b) :=
    hsub.log (fun t ht => by linarith [ha.trans ht.1])
  have hnum : ContinuousOn (fun s : ℝ => C₀ * s) (Set.Icc a b) :=
    continuousOn_const.mul continuousOn_id
  have hden : ContinuousOn (fun s : ℝ => (Real.log (s-1))^2) (Set.Icc a b) := hlog.pow 2
  have hne : ∀ t ∈ Set.Icc a b, (Real.log (t-1))^2 ≠ 0 := by
    intro t ht
    exact pow_ne_zero 2 ((Real.log_pos (by linarith [ha.trans ht.1])).ne')
  exact (hnum.div hden hne).add continuousOn_const

lemma log_sub_one_ge_half {t : ℝ} (ht : 64 ≤ t) :
    (1/2) * Real.log t ≤ Real.log (t-1) := by
  have h1 : (1/2) * Real.log t ≤ Real.log (t/2) := by
    have : Real.log (t/2) = Real.log t - Real.log 2 := by
      rw [Real.log_div (by linarith) (by norm_num)]
    have h4 : (4:ℝ) ≤ Real.log t := four_le_log_real ht
    have hl2 : Real.log 2 ≤ (1/2) * Real.log t := by
      have := Real.log_two_lt_d9
      linarith
    linarith
  have h2 : Real.log (t/2) ≤ Real.log (t-1) := Real.log_le_log (by linarith) (by linarith)
  linarith

lemma E_mul_w_le {C₀ : ℝ} (hC : 0 ≤ C₀) {t : ℝ} (ht : 64 ≤ t) :
    E C₀ t * w t ≤ (C₀ + 1) / (Real.log t)^2 := by
  have htpos : (0:ℝ) < t := by linarith
  have hlog4 : (4:ℝ) ≤ Real.log t := four_le_log_real ht
  have hlogpos : 0 < Real.log t := by linarith
  have hhalf : (1/2) * Real.log t ≤ Real.log (t-1) := log_sub_one_ge_half ht
  have hsubpos : 0 < Real.log (t-1) := Real.log_pos (by linarith)
  have hsq : (Real.log t)^2 ≤ 4 * (Real.log (t-1))^2 := by nlinarith
  have hE : E C₀ t ≤ 4 * C₀ * t / (Real.log t)^2 + 1/2 := by
    unfold E
    have hdiv : C₀ * t / (Real.log (t-1))^2 ≤ 4 * C₀ * t / (Real.log t)^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnn : 0 ≤ C₀ * t := by positivity
      nlinarith
    linarith
  have hwpos : 0 ≤ w t := by
    unfold w
    exact div_nonneg zero_le_one (mul_nonneg htpos.le hlogpos.le)
  have hRhs : 0 ≤ 4 * C₀ * t / (Real.log t)^2 + 1/2 := by
    have : 0 ≤ 4 * C₀ * t / (Real.log t)^2 :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) hC) htpos.le) (sq_nonneg _)
    linarith
  have hmain : E C₀ t * w t ≤ (4 * C₀ * t / (Real.log t)^2 + 1/2) * w t :=
    mul_le_mul_of_nonneg_right hE hwpos
  have hsplit : (4 * C₀ * t / (Real.log t)^2 + 1/2) * w t =
      4 * C₀ / (Real.log t)^3 + 1 / (2 * t * Real.log t) := by
    unfold w
    field_simp [htpos.ne', hlogpos.ne']
  rw [hsplit] at hmain
  have h1 : 4 * C₀ / (Real.log t)^3 ≤ C₀ / (Real.log t)^2 := by
    rw [div_le_div_iff₀ (pow_pos hlogpos 3) (sq_pos_of_pos hlogpos)]
    have h4 : 4 * C₀ ≤ C₀ * Real.log t := by nlinarith
    have h5 : 4 * C₀ * (Real.log t)^2 ≤ C₀ * Real.log t * (Real.log t)^2 :=
      mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    nlinarith [h5]
  have h2 : 1 / (2 * t * Real.log t) ≤ 1 / (Real.log t)^2 := by
    rw [div_le_div_iff₀ (mul_pos (by linarith : (0:ℝ) < 2 * t) hlogpos) (sq_pos_of_pos hlogpos)]
    have hle : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos htpos
    nlinarith
  have hsum : (C₀ + 1) / (Real.log t)^2 = C₀ / (Real.log t)^2 + 1 / (Real.log t)^2 := by ring
  linarith

lemma hasDerivAt_inv_log_sq {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (fun s : ℝ => -1 / (2 * (Real.log s)^2)) (1 / (t * (Real.log t)^3)) t := by
  have htn : t ≠ 0 := by linarith
  have hln : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hd := (Real.hasDerivAt_log htn).pow 2
  have h2 : HasDerivAt (fun s : ℝ => 2 * (Real.log s)^2) _ t := (hasDerivAt_const t (2:ℝ)).mul hd
  have hinv := (hasDerivAt_const t (-1:ℝ)).div h2 (mul_ne_zero (by norm_num) (pow_ne_zero 2 hln))
  convert hinv using 1
  field_simp [htn, hln]
  ring

lemma hasDerivAt_neg_inv {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (fun s : ℝ => -1 / s) (1 / t^2) t := by
  have htn : t ≠ 0 := by linarith
  have h := (hasDerivAt_const t (-1:ℝ)).div (hasDerivAt_id t) htn
  convert h using 1
  · ext s; simp
  · field_simp [htn]; simp only [id_eq]; ring

lemma integral_inv_t_log_cube {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, 1/(t*(Real.log t)^3)) =
      1/(2*(Real.log a)^2) - 1/(2*(Real.log b)^2) := by
  have hPrim : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ => -1/(2*(Real.log s)^2)) (1/(t*(Real.log t)^3)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hasDerivAt_inv_log_sq (ha.trans ht.1)
  have hInt : IntervalIntegrable (fun t : ℝ => 1/(t*(Real.log t)^3)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro t ht
    have ht2 : 2 ≤ t := ha.trans ht.1
    have htn : t ≠ 0 := by linarith
    have hln : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlog : ContinuousAt Real.log t := Real.continuousAt_log htn
    have hid : ContinuousAt (fun s : ℝ => s) t := continuousAt_id
    have hne : t * (Real.log t)^3 ≠ 0 := mul_ne_zero htn (pow_ne_zero 3 hln)
    exact (continuousAt_const.div (hid.mul (hlog.pow 3)) hne).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hPrim hInt]
  ring

lemma integral_inv_sq {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, 1/t^2) = 1/a - 1/b := by
  have hPrim : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ => -1/s) (1/t^2) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hasDerivAt_neg_inv (ha.trans ht.1)
  have hInt : IntervalIntegrable (fun t : ℝ => 1/t^2) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro t ht
    have ht2 : 2 ≤ t := ha.trans ht.1
    have htn : t ≠ 0 := by linarith
    have hid : ContinuousAt (fun s : ℝ => s) t := continuousAt_id
    have h2 : ContinuousAt (fun s : ℝ => s^2) t := hid.pow 2
    exact (continuousAt_const.div h2 (pow_ne_zero 2 htn)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hPrim hInt]
  ring

lemma E_mul_g_integral_le {C₀ : ℝ} (hC : 0 ≤ C₀) {a b : ℝ} (ha : 64 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, E C₀ t * g t) ≤ 4 * C₀ / (Real.log a)^2 + 1 / a := by
  have hEcont : ContinuousOn (E C₀) (Set.Icc a b) := E_continuousOn ha
  have hgcont : ContinuousOn g (Set.Icc a b) := g_continuousOn (by linarith)
  have hEInt : IntervalIntegrable (fun t => E C₀ t * g t) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (hEcont.mul hgcont)
  have hF1cont : ContinuousOn (fun t : ℝ => 8*C₀/(t*(Real.log t)^3)) (Set.Icc a b) := by
    intro t ht
    have ht64 : 64 ≤ t := ha.trans ht.1
    have htn : t ≠ 0 := by linarith
    have hln : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlog : ContinuousAt Real.log t := Real.continuousAt_log htn
    have hid : ContinuousAt (fun s : ℝ => s) t := continuousAt_id
    exact (continuousAt_const.div (hid.mul (hlog.pow 3))
      (mul_ne_zero htn (pow_ne_zero 3 hln))).continuousWithinAt
  have hF2cont : ContinuousOn (fun t : ℝ => 1/t^2) (Set.Icc a b) := by
    intro t ht
    have ht64 : 64 ≤ t := ha.trans ht.1
    have htn : t ≠ 0 := by linarith
    have hid : ContinuousAt (fun s : ℝ => s) t := continuousAt_id
    have h2 : ContinuousAt (fun s : ℝ => s^2) t := hid.pow 2
    exact (continuousAt_const.div h2 (pow_ne_zero 2 htn)).continuousWithinAt
  have hF3cont : ContinuousOn (fun t : ℝ => 1/(t*(Real.log t)^3)) (Set.Icc a b) := by
    intro t ht
    have ht64 : 64 ≤ t := ha.trans ht.1
    have htn : t ≠ 0 := by linarith
    have hln : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlog : ContinuousAt Real.log t := Real.continuousAt_log htn
    have hid : ContinuousAt (fun s : ℝ => s) t := continuousAt_id
    exact (continuousAt_const.div (hid.mul (hlog.pow 3))
      (mul_ne_zero htn (pow_ne_zero 3 hln))).continuousWithinAt
  have hI1 : IntervalIntegrable (fun t : ℝ => 8*C₀/(t*(Real.log t)^3)) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab hF1cont
  have hI2 : IntervalIntegrable (fun t : ℝ => 1/t^2) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab hF2cont
  have hI3 : IntervalIntegrable (fun t : ℝ => 1/(t*(Real.log t)^3)) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab hF3cont
  have hFInt : IntervalIntegrable (fun t : ℝ => 8*C₀/(t*(Real.log t)^3) + 1/t^2) volume a b := by
    have := hI1.add hI2
    exact this
  have hpt : ∀ t ∈ Set.Icc a b, E C₀ t * g t ≤ 8*C₀/(t*(Real.log t)^3) + 1/t^2 := by
    intro t ht
    have ht64 : 64 ≤ t := ha.trans ht.1
    have htpos : (0:ℝ) < t := by linarith
    have hlog4 : (4:ℝ) ≤ Real.log t := four_le_log_real ht64
    have hlogpos : 0 < Real.log t := by linarith
    have hhalf : (1/2) * Real.log t ≤ Real.log (t-1) := log_sub_one_ge_half ht64
    have hsubpos : 0 < Real.log (t-1) := Real.log_pos (by linarith)
    have hsq : (Real.log t)^2 ≤ 4 * (Real.log (t-1))^2 := by nlinarith
    have hE : E C₀ t ≤ 4 * C₀ * t / (Real.log t)^2 + 1/2 := by
      unfold E
      have hdiv : C₀ * t / (Real.log (t-1))^2 ≤ 4 * C₀ * t / (Real.log t)^2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul : C₀ * t * (Real.log t)^2 ≤ C₀ * t * (4 * (Real.log (t-1))^2) := by
          have hnn : 0 ≤ C₀ * t := by positivity
          nlinarith
        linarith
      linarith
    have hg : g t ≤ 2 / (t^2 * Real.log t) := by
      unfold g
      have hlt : Real.log t + 1 ≤ 2 * Real.log t := by linarith
      have hdenpos : 0 < t^2 * (Real.log t)^2 := by positivity
      have hdenpos' : 0 < t^2 * Real.log t := mul_pos (sq_pos_of_pos htpos) hlogpos
      rw [div_le_div_iff₀ hdenpos hdenpos']
      have hsq2 : t^2 * (Real.log t)^2 = t^2 * Real.log t * Real.log t := by ring
      nlinarith
    have hEpos : 0 ≤ E C₀ t := by
      unfold E
      have hnum : 0 ≤ C₀ * t := mul_nonneg hC htpos.le
      have hden : 0 < (Real.log (t-1))^2 := by positivity
      have : 0 ≤ C₀ * t / (Real.log (t-1))^2 := div_nonneg hnum hden.le
      linarith
    have hgpos : 0 ≤ g t := by
      unfold g
      exact div_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hRhs : 0 ≤ 4 * C₀ * t / (Real.log t)^2 + 1/2 := by
      have : 0 ≤ 4 * C₀ * t / (Real.log t)^2 :=
        div_nonneg (mul_nonneg (mul_nonneg (by linarith) hC) htpos.le) (sq_nonneg _)
      linarith
    have h1 : E C₀ t * g t ≤ (4 * C₀ * t / (Real.log t)^2 + 1/2) * (2 / (t^2 * Real.log t)) :=
      mul_le_mul hE hg hgpos hRhs
    have h2 : (4 * C₀ * t / (Real.log t)^2 + 1/2) * (2 / (t^2 * Real.log t)) =
        8 * C₀ / (t * (Real.log t)^3) + 1 / (t^2 * Real.log t) := by
      field_simp [htpos.ne', hlogpos.ne']
      ring
    have h3 : 1 / (t^2 * Real.log t) ≤ 1 / t^2 := by
      have h1' : 1 ≤ Real.log t := by linarith
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    linarith
  have hmono : (∫ t in a..b, E C₀ t * g t) ≤ ∫ t in a..b, (8*C₀/(t*(Real.log t)^3) + 1/t^2) :=
    intervalIntegral.integral_mono_on hab hEInt hFInt hpt
  have hsplit : (∫ t in a..b, (8*C₀/(t*(Real.log t)^3) + 1/t^2)) =
      8*C₀ * (∫ t in a..b, 1/(t*(Real.log t)^3)) + (∫ t in a..b, 1/t^2) := by
    calc
      (∫ t in a..b, (8*C₀/(t*(Real.log t)^3) + 1/t^2)) =
          (∫ t in a..b, 8*C₀/(t*(Real.log t)^3)) + (∫ t in a..b, 1/t^2) :=
        intervalIntegral.integral_add hI1 hI2
      _ = 8*C₀ * (∫ t in a..b, 1/(t*(Real.log t)^3)) + (∫ t in a..b, 1/t^2) := by
        have hkey : (∫ t in a..b, 8*C₀/(t*(Real.log t)^3)) =
            8*C₀ * (∫ t in a..b, 1/(t*(Real.log t)^3)) := by
          have heq : (fun t : ℝ => 8*C₀/(t*(Real.log t)^3)) =
              fun t => 8*C₀ * (1/(t*(Real.log t)^3)) := by
            ext t; ring
          rw [heq, intervalIntegral.integral_const_mul]
        linarith
  rw [hsplit, integral_inv_t_log_cube (by linarith) hab, integral_inv_sq (by linarith) hab] at hmono
  have hlog4 : (4:ℝ) ≤ Real.log a := four_le_log_real ha
  have hlog4b : (4:ℝ) ≤ Real.log b := four_le_log_real (le_trans ha hab)
  have hlogapos : 0 < Real.log a := by linarith
  have hlogbpos : 0 < Real.log b := by linarith
  have h16 : 16 ≤ (Real.log a)^2 := by nlinarith
  have hposb : 0 ≤ 1/(2*(Real.log b)^2) := by positivity
  have hA1 : 8*C₀ * (1/(2*(Real.log a)^2) - 1/(2*(Real.log b)^2)) ≤ 4*C₀/(Real.log a)^2 := by
    have hsub : 1/(2*(Real.log a)^2) - 1/(2*(Real.log b)^2) ≤ 1/(2*(Real.log a)^2) := by linarith
    have hmul : 8*C₀ * (1/(2*(Real.log a)^2) - 1/(2*(Real.log b)^2)) ≤
        8*C₀ * (1/(2*(Real.log a)^2)) := by
      have : 0 ≤ 8*C₀ := by positivity
      nlinarith
    have heq : 8*C₀ * (1/(2*(Real.log a)^2)) = 4*C₀/(Real.log a)^2 := by
      field_simp [hlogapos.ne']
      ring
    linarith
  have hA2 : 1/a - 1/b ≤ 1/a := by
    have hposb' : 0 ≤ 1/b := div_nonneg zero_le_one (le_of_lt (by linarith))
    linarith
  linarith

theorem bridge {x₀ x : ℝ} (Ev : ℝ → ℝ) (hx₀ : 2 ≤ x₀) (hxx : x₀ ≤ x)
    (hE : ContinuousOn Ev (Set.Icc x₀ x))
    (hBound : ∀ t ∈ Set.Icc x₀ x, |th1 t - t/2| ≤ Ev t) :
    |(∑ p ∈ (Ioc ⌊x₀⌋₊ ⌊x⌋₊).filter (fun p => Nat.Prime p ∧ p % 4 = 1), (1:ℝ)/(p:ℝ)) -
      (1/2) * (Real.log (Real.log x) - Real.log (Real.log x₀))| ≤
      Ev x * w x + Ev x₀ * w x₀ + ∫ t in x₀..x, Ev t * g t := by
  have hPos (t : ℝ) (ht : t ∈ Set.Icc x₀ x) : 0 < t ∧ 0 < Real.log t := by
    have ht2 : 2 ≤ t := hx₀.trans ht.1
    exact ⟨by linarith, Real.log_pos (by linarith)⟩
  have hg (t : ℝ) (ht : t ∈ Set.Icc x₀ x) : 0 ≤ g t := by
    obtain ⟨htPos, hLog⟩ := hPos t ht
    unfold g
    positivity
  have hContG : ContinuousOn g (Set.Icc x₀ x) := g_continuousOn hx₀
  have hEInt : IntervalIntegrable (fun t => Ev t * g t) volume x₀ x :=
    ContinuousOn.intervalIntegrable_of_Icc hxx (hE.mul hContG)
  have hInt : |∫ t in x₀..x, (th1 t - t/2) * g t| ≤ ∫ t in x₀..x, Ev t * g t := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hxx ?_ hEInt
    refine Filter.Eventually.of_forall ?_
    intro t ht
    have ht' : t ∈ Set.Icc x₀ x := ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg t ht')]
    exact mul_le_mul_of_nonneg_right (hBound t ht') (hg t ht')
  have hEnd (t : ℝ) (ht : t ∈ Set.Icc x₀ x) : |(th1 t - t/2) * w t| ≤ Ev t * w t := by
    obtain ⟨htPos, hLog⟩ := hPos t ht
    have hw : 0 ≤ w t := div_nonneg zero_le_one (mul_nonneg htPos.le hLog.le)
    rw [abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right (hBound t ht) hw
  have hThInt : IntervalIntegrable (fun t => th1 t * g t) volume x₀ x :=
    th1_mul_g_integrable hx₀ hxx
  have hIdInt : IntervalIntegrable (fun t => (t/2) * g t) volume x₀ x :=
    ContinuousOn.intervalIntegrable_of_Icc hxx ((continuousOn_id.div_const 2).mul hContG)
  have hAbel := abel_split hx₀ hxx
  have hSmooth := baseline_half hx₀ hxx
  have hSubInt : (∫ t in x₀..x, (th1 t - t/2) * g t) =
      (∫ t in x₀..x, th1 t * g t) - (∫ t in x₀..x, (t/2) * g t) := by
    simp only [sub_mul]
    exact intervalIntegral.integral_sub hThInt hIdInt
  have hmain :
      (∑ p ∈ (Ioc ⌊x₀⌋₊ ⌊x⌋₊).filter (fun p => Nat.Prime p ∧ p % 4 = 1), (1:ℝ)/(p:ℝ)) -
        (1/2) * (Real.log (Real.log x) - Real.log (Real.log x₀)) =
      ((th1 x - x/2) * w x) - ((th1 x₀ - x₀/2) * w x₀) + ∫ t in x₀..x, (th1 t - t/2) * g t := by
    rw [hAbel, ← hSmooth, hSubInt]
    ring
  rw [hmain]
  calc
    _ ≤ |(th1 x - x/2) * w x - (th1 x₀ - x₀/2) * w x₀| + |∫ t in x₀..x, (th1 t - t/2) * g t| :=
      abs_add_le _ _
    _ ≤ (Ev x * w x + Ev x₀ * w x₀) + ∫ t in x₀..x, Ev t * g t := by
      have h1 : |(th1 x - x/2) * w x - (th1 x₀ - x₀/2) * w x₀| ≤
          |(th1 x - x/2) * w x| + |(th1 x₀ - x₀/2) * w x₀| := by
        have := abs_sub_le ((th1 x - x/2) * w x) 0 ((th1 x₀ - x₀/2) * w x₀)
        simpa using this
      linarith [h1, hEnd x ⟨hxx, le_rfl⟩, hEnd x₀ ⟨le_rfl, hxx⟩, hInt]
    _ = _ := by ring


lemma exp_le_one_add_mul_exp {u : ℝ} (hu : 0 ≤ u) : Real.exp u ≤ 1 + u * Real.exp u := by
  have h1 : Real.exp u - 1 = ∫ t in (0:ℝ)..u, Real.exp t := by
    rw [integral_exp]
    simp
  have h2 : (∫ t in (0:ℝ)..u, Real.exp t) ≤ ∫ _t in (0:ℝ)..u, Real.exp u := by
    apply intervalIntegral.integral_mono_on hu
    · exact Real.continuous_exp.intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _
    · intro t ht
      exact Real.exp_le_exp.mpr ht.2
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
  linarith

lemma neg_log_factor_le {p : ℕ} (hp : 5 ≤ p) :
    -(Real.log (1 - 2 / (p : ℝ))) ≤ 2 / (p : ℝ) + 8 / (p : ℝ)^2 := by
  have hpR : (5:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  have hp0 : (0:ℝ) < (p:ℝ) := by linarith
  have h1 : (0:ℝ) < (p:ℝ) - 2 := by linarith
  have hrw : 1 - 2 / (p : ℝ) = ((p:ℝ) - 2) / (p:ℝ) := by
    field_simp [hp0.ne'] <;> ring
  rw [hrw, Real.log_div h1.ne' hp0.ne']
  have hlog : Real.log ((p:ℝ) / ((p:ℝ) - 2)) ≤ (p:ℝ) / ((p:ℝ) - 2) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hp0 h1)
  have hkey : (p:ℝ) / ((p:ℝ) - 2) - 1 = 2 / ((p:ℝ) - 2) := by
    field_simp [h1.ne'] <;> ring
  rw [hkey] at hlog
  have hdiv : Real.log ((p:ℝ) / ((p:ℝ) - 2)) =
      -(Real.log ((p:ℝ) - 2) - Real.log (p:ℝ)) := by
    rw [Real.log_div hp0.ne' h1.ne']
    ring
  have hdiff : 2 / ((p:ℝ) - 2) - 2 / (p:ℝ) = 4 / ((p:ℝ) * ((p:ℝ) - 2)) := by
    field_simp [h1.ne', hp0.ne'] <;> ring
  have hsq : 4 / ((p:ℝ) * ((p:ℝ) - 2)) ≤ 8 / (p:ℝ)^2 := by
    rw [div_le_div_iff₀ (mul_pos hp0 h1) (sq_pos_of_pos hp0)]
    nlinarith
  linarith

lemma sum_Ioc_inv_sub {m M : ℕ} (hmM : m ≤ M) :
    (∑ n ∈ Ioc m M, ((1:ℝ) / ((n:ℝ) - 1) - 1 / (n:ℝ))) = 1 / (m:ℝ) - 1 / (M:ℝ) := by
  have hIoc : Ioc m M = Ico (m + 1) (M + 1) := by
    ext n
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [hIoc, sum_Ico_eq_sum_range]
  have hlen : M + 1 - (m + 1) = M - m := by omega
  rw [hlen]
  let F : ℕ → ℝ := fun i => (1:ℝ) / (((m + 1 + i : ℕ) : ℝ) - 1)
  have htel : ∀ i : ℕ, ((1:ℝ) / (((m + 1 + i : ℕ) : ℝ) - 1) - 1 / ((m + 1 + i : ℕ) : ℝ)) =
      F i - F (i + 1) := by
    intro i
    dsimp only [F]
    push_cast; ring
  simp_rw [htel]
  have hneg : (∑ i ∈ range (M - m), (F i - F (i + 1))) =
      -(∑ i ∈ range (M - m), (F (i + 1) - F i)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hneg, sum_range_sub]
  have hb : (m + 1 + (M - m) : ℕ) = M + 1 := by omega
  dsimp only [F]
  rw [hb]
  push_cast
  ring

lemma sum_inv_sq_Ioc {m M : ℕ} (hm2 : 2 ≤ m) (hmM : m ≤ M) :
    (∑ n ∈ Ioc m M, (1:ℝ) / (n:ℝ)^2) ≤ 1 / (m:ℝ) := by
  have h1 : (∑ n ∈ Ioc m M, (1:ℝ) / (n:ℝ)^2) ≤
      ∑ n ∈ Ioc m M, ((1:ℝ) / ((n:ℝ) - 1) - 1 / (n:ℝ)) := by
    apply Finset.sum_le_sum
    intro n hn
    have hn' := mem_Ioc.mp hn
    have hn3 : 3 ≤ n := by omega
    have hnR : (3:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn3
    have hpos1 : (0:ℝ) < (n:ℝ) - 1 := by linarith
    have hposn : (0:ℝ) < (n:ℝ) := by linarith
    have hkey : (1:ℝ) / ((n:ℝ) - 1) - 1 / (n:ℝ) = 1 / ((n:ℝ) * ((n:ℝ) - 1)) := by
      field_simp [hpos1.ne', hposn.ne'] <;> ring
    rw [hkey, div_le_div_iff₀ (sq_pos_of_pos hposn) (mul_pos hposn hpos1)]
    nlinarith
  have h2 := sum_Ioc_inv_sub hmM
  have h3 : 0 ≤ 1 / (M:ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg M)
  linarith

lemma interval_sum_of {C₀ : ℝ} (hC : 0 < C₀) {N : ℕ} (hN : 64 ≤ N)
    (hθ : ∀ n : ℕ, N ≤ n → |th1 (n:ℝ) - (n:ℝ)/2| ≤ C₀ * (n:ℝ) / (Real.log (n:ℝ))^2) :
    ∀ z₁ z₂ : ℝ, (N:ℝ) ≤ z₁ → z₁ ≤ z₂ →
      2 * (∑ p ∈ (Ioc ⌊z₁⌋₊ ⌊z₂⌋₊).filter (fun p => Nat.Prime p ∧ p % 4 = 1), (1:ℝ)/(p:ℝ)) ≤
        Real.log (Real.log z₂ / Real.log z₁) + (6 * C₀ + 6) / Real.log z₁ := by
  intro z₁ z₂ hz₁ hz₁₂
  have hNN : (64:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hz₁64 : (64:ℝ) ≤ z₁ := hNN.trans hz₁
  have hz₂64 : (64:ℝ) ≤ z₂ := hz₁64.trans hz₁₂
  have hlog1 : 0 < Real.log z₁ := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log z₂ := Real.log_pos (by linarith)
  have hlog4 : (4:ℝ) ≤ Real.log z₁ := four_le_log_real hz₁64
  have hlogle : Real.log z₁ ≤ Real.log z₂ := Real.log_le_log (by linarith) hz₁₂
  have hbr := bridge (E C₀) (x₀ := z₁) (x := z₂) (by linarith) hz₁₂
      (E_continuousOn hz₁64)
      (fun t ht => by
        have h := th1_real_bound hC hN hθ (hz₁.trans ht.1)
        simpa only [E] using h)
  have hE1 : E C₀ z₂ * w z₂ ≤ (C₀ + 1) / (Real.log z₂)^2 := E_mul_w_le hC.le hz₂64
  have hE1' : (C₀ + 1) / (Real.log z₂)^2 ≤ (C₀ + 1) / (Real.log z₁)^2 :=
    div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hlog1)
      (pow_le_pow_left₀ hlog1.le hlogle 2)
  have hE2 : E C₀ z₁ * w z₁ ≤ (C₀ + 1) / (Real.log z₁)^2 := E_mul_w_le hC.le hz₁64
  have hE3 : (∫ t in z₁..z₂, E C₀ t * g t) ≤ 4 * C₀ / (Real.log z₁)^2 + 1 / z₁ :=
    E_mul_g_integral_le hC.le hz₁64 hz₁₂
  have hmain : (∑ p ∈ (Ioc ⌊z₁⌋₊ ⌊z₂⌋₊).filter (fun p => Nat.Prime p ∧ p % 4 = 1), (1:ℝ)/(p:ℝ)) ≤
      (1/2) * (Real.log (Real.log z₂) - Real.log (Real.log z₁)) +
        ((C₀ + 1) / (Real.log z₁)^2 + (C₀ + 1) / (Real.log z₁)^2 +
          (4 * C₀ / (Real.log z₁)^2 + 1 / z₁)) := by
    have h2 := (abs_le.mp hbr).2
    linarith
  have hlogdiv : Real.log (Real.log z₂ / Real.log z₁) =
      Real.log (Real.log z₂) - Real.log (Real.log z₁) := Real.log_div hlog2.ne' hlog1.ne'
  have hA1 : (12 * C₀ + 4) / (Real.log z₁)^2 ≤ (3 * C₀ + 1) / Real.log z₁ := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hlog1) hlog1]
    have hC1 : 0 ≤ 3 * C₀ + 1 := by linarith
    have h5 : (3 * C₀ + 1) * 4 ≤ (3 * C₀ + 1) * Real.log z₁ :=
      mul_le_mul_of_nonneg_left hlog4 hC1
    nlinarith [h5]
  have hB1 : 1 / z₁ ≤ 1 / Real.log z₁ := by
    rw [div_le_div_iff₀ (by linarith : (0:ℝ) < z₁) hlog1]
    have hle : Real.log z₁ ≤ z₁ - 1 := Real.log_le_sub_one_of_pos (by linarith)
    linarith
  have herr : 2 * ((C₀ + 1) / (Real.log z₁)^2 + (C₀ + 1) / (Real.log z₁)^2 +
      (4 * C₀ / (Real.log z₁)^2 + 1 / z₁)) ≤ (6 * C₀ + 6) / Real.log z₁ := by
    have heq : 2 * ((C₀ + 1) / (Real.log z₁)^2 + (C₀ + 1) / (Real.log z₁)^2 +
        (4 * C₀ / (Real.log z₁)^2 + 1 / z₁)) = (12 * C₀ + 4) / (Real.log z₁)^2 + 2 / z₁ := by ring
    have hB2 : 2 / z₁ ≤ 2 / Real.log z₁ := by
      rw [div_le_div_iff₀ (by linarith : (0:ℝ) < z₁) hlog1]
      have hle : Real.log z₁ ≤ z₁ - 1 := Real.log_le_sub_one_of_pos (by linarith)
      linarith
    have hC2 : (3 * C₀ + 1) / Real.log z₁ + 2 / Real.log z₁ =
        (3 * C₀ + 3) / Real.log z₁ := by ring
    have hC3 : (3 * C₀ + 3) / Real.log z₁ ≤ (6 * C₀ + 6) / Real.log z₁ := by
      rw [div_le_div_iff₀ hlog1 hlog1]
      nlinarith
    rw [heq]
    linarith
  rw [hlogdiv]
  linarith

theorem interval_sum_bound :
    ∃ N₁ : ℕ, 64 ≤ N₁ ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ z₁ z₂ : ℝ, (N₁:ℝ) ≤ z₁ → z₁ ≤ z₂ →
      2 * (∑ p ∈ (Ioc ⌊z₁⌋₊ ⌊z₂⌋₊).filter (fun p => Nat.Prime p ∧ p % 4 = 1), (1:ℝ)/(p:ℝ)) ≤
        Real.log (Real.log z₂ / Real.log z₁) + A / Real.log z₁ := by
  obtain ⟨C₀, hC₀, N₀, hθ⟩ := split_theta_bound
  refine ⟨max N₀ 64, le_max_right _ _, 6 * C₀ + 6, by linarith, ?_⟩
  intro z₁ z₂ hz₁ hz₁₂
  exact interval_sum_of hC₀ (le_max_right _ _)
    (fun n hn => hθ n (le_trans (le_max_left _ _) hn)) z₁ z₂ hz₁ hz₁₂

lemma factor_pos {p : ℕ} (hp : 5 ≤ p) : (0:ℝ) < 1 - 2 / (p:ℝ) := by
  have hpR : (5:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  have hlt : (2:ℝ) < (p:ℝ) := by linarith
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

lemma prime_mod4_ge_five {p : ℕ} (hp : p.Prime ∧ p % 4 = 1) : 5 ≤ p := by
  have h1 := hp.1.two_le
  have h2 := hp.2
  omega

lemma prod_bound_of_interval {N₁ : ℕ} {A : ℝ} (hN : 64 ≤ N₁) (hA : 0 ≤ A)
    (hsum : ∀ z₁ z₂ : ℝ, (N₁:ℝ) ≤ z₁ → z₁ ≤ z₂ →
      2 * (∑ p ∈ (Ioc ⌊z₁⌋₊ ⌊z₂⌋₊).filter (fun p => Nat.Prime p ∧ p % 4 = 1), (1:ℝ)/(p:ℝ)) ≤
        Real.log (Real.log z₂ / Real.log z₁) + A / Real.log z₁) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime ∧ p % 4 = 1) →
      ∀ z₁ z₂ : ℝ, (N₁:ℝ) ≤ z₁ → z₁ ≤ z₂ →
        (∀ p ∈ s, z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂) →
        (∏ p ∈ s, (1 - 2 / (p : ℝ))⁻¹) ≤
          Real.log z₂ / Real.log z₁ * (1 + K / Real.log z₁) := by
  have hNN : (64:ℝ) ≤ (N₁:ℝ) := by exact_mod_cast hN
  have hLpos : 0 < Real.log (N₁:ℝ) := by
    have hL : (4:ℝ) ≤ Real.log (N₁:ℝ) := four_le_log_real hNN
    linarith
  have hA₂ : 0 ≤ A + 36 := by linarith
  refine ⟨(A + 36) * Real.exp ((A + 36) / Real.log (N₁:ℝ)), by positivity, ?_⟩
  intro s hs z₁ z₂ hz₁ hz₁₂ hmem
  have hz₁64 : (64:ℝ) ≤ z₁ := hNN.trans hz₁
  have hlog1 : 0 < Real.log z₁ := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log z₂ := Real.log_pos (by linarith)
  have hlogN : Real.log (N₁:ℝ) ≤ Real.log z₁ := Real.log_le_log (by linarith) hz₁
  set m : ℕ := ⌊z₁⌋₊
  set M : ℕ := ⌊z₂⌋₊
  set I : ℝ := ∑ p ∈ (Ioc m M).filter (fun p => Nat.Prime p ∧ p % 4 = 1), (1:ℝ)/(p:ℝ)
  have hmle : (m:ℝ) ≤ z₁ := Nat.floor_le (by linarith)
  have hmlt : z₁ < (m:ℝ) + 1 := Nat.lt_floor_add_one z₁
  have hmR : (63:ℝ) ≤ (m:ℝ) := by linarith
  have hm2 : 2 ≤ m := by exact_mod_cast (by linarith : (2:ℝ) ≤ (m:ℝ))
  have hmpos : (0:ℝ) < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmM : m ≤ M := Nat.le_floor (hmle.trans hz₁₂)
  have hsub : s ⊆ insert m ((Ioc m M).filter (fun p => Nat.Prime p ∧ p % 4 = 1)) := by
    intro p hp
    have hpm := hmem p hp
    by_cases h : m < p
    · rw [mem_insert]
      exact Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h, Nat.le_floor (le_of_lt hpm.2)⟩, hs p hp⟩)
    · rw [mem_insert]
      have hle : p ≤ m := by omega
      have hge : (m:ℝ) ≤ (p:ℝ) := le_trans hmle hpm.1
      exact Or.inl (le_antisymm hle (by exact_mod_cast hge))
  have hsub2 : s ⊆ insert m (Ioc m M) := by
    intro p hp
    have hpm := hmem p hp
    by_cases h : m < p
    · rw [mem_insert]
      exact Or.inr (mem_Ioc.mpr ⟨h, Nat.le_floor (le_of_lt hpm.2)⟩)
    · rw [mem_insert]
      have hle : p ≤ m := by omega
      have hge : (m:ℝ) ≤ (p:ℝ) := le_trans hmle hpm.1
      exact Or.inl (le_antisymm hle (by exact_mod_cast hge))
  have hsumle : (∑ p ∈ s, (1:ℝ)/(p:ℝ)) ≤ 1/(m:ℝ) + I := by
    have h1 : (∑ p ∈ s, (1:ℝ)/(p:ℝ)) ≤
        ∑ p ∈ insert m ((Ioc m M).filter (fun p => Nat.Prime p ∧ p % 4 = 1)), (1:ℝ)/(p:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p _ _ => div_nonneg zero_le_one (Nat.cast_nonneg p))
    rw [sum_insert (by simp [mem_Ioc])] at h1
    exact h1
  have hsqle : (∑ p ∈ s, (1:ℝ)/(p:ℝ)^2) ≤ 1/(m:ℝ)^2 + 1/(m:ℝ) := by
    have h1 : (∑ p ∈ s, (1:ℝ)/(p:ℝ)^2) ≤ ∑ p ∈ insert m (Ioc m M), (1:ℝ)/(p:ℝ)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub2
        (fun p _ _ => div_nonneg zero_le_one (sq_nonneg (p:ℝ)))
    rw [sum_insert (by simp [mem_Ioc])] at h1
    have h2 := sum_inv_sq_Ioc hm2 hmM
    linarith
  have hsum1 : 2 * I ≤ Real.log (Real.log z₂ / Real.log z₁) + A / Real.log z₁ :=
    hsum z₁ z₂ hz₁ hz₁₂
  have hmsq : 1/(m:ℝ)^2 ≤ 1/(m:ℝ) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hmpos) hmpos]
    nlinarith
  have hm2a : 1/(m:ℝ) ≤ 2 / Real.log z₁ := by
    rw [div_le_div_iff₀ hmpos hlog1]
    have hle : Real.log z₁ ≤ z₁ - 1 := Real.log_le_sub_one_of_pos (by linarith)
    nlinarith
  have hm2' : 1/(m:ℝ) ≤ 2 * (1 / Real.log z₁) := by
    have : 2 / Real.log z₁ = 2 * (1 / Real.log z₁) := by ring
    linarith
  have hbound18 : 8 * (1/(m:ℝ)^2) + 10 * (1/(m:ℝ)) ≤ 36 * (1 / Real.log z₁) := by
    have h1 : 8 * (1/(m:ℝ)^2) ≤ 8 * (1/(m:ℝ)) :=
      mul_le_mul_of_nonneg_left hmsq (by norm_num)
    nlinarith [hm2']
  have hpos : ∀ p ∈ s, (0:ℝ) < (1 - 2 / (p : ℝ))⁻¹ := by
    intro p hp
    exact inv_pos.mpr (factor_pos (prime_mod4_ge_five (hs p hp)))
  have hterm : ∀ p ∈ s, Real.log ((1 - 2 / (p : ℝ))⁻¹) ≤ 2 / (p : ℝ) + 8 / (p : ℝ)^2 := by
    intro p hp
    rw [Real.log_inv]
    exact neg_log_factor_le (prime_mod4_ge_five (hs p hp))
  have hsumlog : (∑ p ∈ s, Real.log ((1 - 2 / (p : ℝ))⁻¹)) ≤
      ∑ p ∈ s, (2 / (p : ℝ) + 8 / (p : ℝ)^2) := Finset.sum_le_sum hterm
  have hsplit : (∑ p ∈ s, (2 / (p : ℝ) + 8 / (p : ℝ)^2)) =
      2 * (∑ p ∈ s, (1:ℝ)/(p:ℝ)) + 8 * (∑ p ∈ s, (1:ℝ)/(p:ℝ)^2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hlogprod : Real.log (∏ p ∈ s, (1 - 2 / (p : ℝ))⁻¹) =
      ∑ p ∈ s, Real.log ((1 - 2 / (p : ℝ))⁻¹) :=
    Real.log_prod (fun p hp => (hpos p hp).ne')
  have hfin : 2 * (1/(m:ℝ) + I) + 8 * (1/(m:ℝ)^2 + 1/(m:ℝ)) ≤
      Real.log (Real.log z₂ / Real.log z₁) + (A + 36) / Real.log z₁ := by
    have hexp : 2 * (1/(m:ℝ) + I) + 8 * (1/(m:ℝ)^2 + 1/(m:ℝ)) =
        2 * I + (8 * (1/(m:ℝ)^2) + 10 * (1/(m:ℝ))) := by ring
    have hA36 : (A + 36) / Real.log z₁ = A / Real.log z₁ + 36 * (1 / Real.log z₁) := by ring
    rw [hexp, hA36]
    linarith
  have hlogbound : Real.log (∏ p ∈ s, (1 - 2 / (p : ℝ))⁻¹) ≤
      Real.log (Real.log z₂ / Real.log z₁) + (A + 36) / Real.log z₁ := by
    rw [hlogprod]
    calc (∑ p ∈ s, Real.log ((1 - 2 / (p : ℝ))⁻¹))
        ≤ ∑ p ∈ s, (2 / (p : ℝ) + 8 / (p : ℝ)^2) := hsumlog
      _ = 2 * (∑ p ∈ s, (1:ℝ)/(p:ℝ)) + 8 * (∑ p ∈ s, (1:ℝ)/(p:ℝ)^2) := hsplit
      _ ≤ 2 * (1/(m:ℝ) + I) + 8 * (1/(m:ℝ)^2 + 1/(m:ℝ)) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left hsumle (by norm_num)
          · exact mul_le_mul_of_nonneg_left hsqle (by norm_num)
      _ ≤ Real.log (Real.log z₂ / Real.log z₁) + (A + 36) / Real.log z₁ := hfin
  have hprodpos : (0:ℝ) < ∏ p ∈ s, (1 - 2 / (p : ℝ))⁻¹ := Finset.prod_pos hpos
  calc (∏ p ∈ s, (1 - 2 / (p : ℝ))⁻¹)
      = Real.exp (Real.log (∏ p ∈ s, (1 - 2 / (p : ℝ))⁻¹)) := (Real.exp_log hprodpos).symm
    _ ≤ Real.exp (Real.log (Real.log z₂ / Real.log z₁) + (A + 36) / Real.log z₁) :=
        Real.exp_le_exp.mpr hlogbound
    _ = Real.log z₂ / Real.log z₁ * Real.exp ((A + 36) / Real.log z₁) := by
        rw [Real.exp_add, Real.exp_log (div_pos hlog2 hlog1)]
    _ ≤ Real.log z₂ / Real.log z₁ *
        (1 + ((A + 36) * Real.exp ((A + 36) / Real.log (N₁:ℝ))) / Real.log z₁) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hlog2.le hlog1.le)
        have hu : 0 ≤ (A + 36) / Real.log z₁ := div_nonneg hA₂ hlog1.le
        have hexp : Real.exp ((A + 36) / Real.log z₁) ≤
            1 + ((A + 36) / Real.log z₁) * Real.exp ((A + 36) / Real.log z₁) :=
          exp_le_one_add_mul_exp hu
        have hu' : (A + 36) / Real.log z₁ ≤ (A + 36) / Real.log (N₁:ℝ) :=
          div_le_div_of_nonneg_left hA₂ hLpos hlogN
        have hexp' : Real.exp ((A + 36) / Real.log z₁) ≤
            Real.exp ((A + 36) / Real.log (N₁:ℝ)) := Real.exp_le_exp.mpr hu'
        have hmul : ((A + 36) / Real.log z₁) * Real.exp ((A + 36) / Real.log z₁) ≤
            ((A + 36) / Real.log z₁) * Real.exp ((A + 36) / Real.log (N₁:ℝ)) :=
          mul_le_mul_of_nonneg_left hexp' (div_nonneg hA₂ hlog1.le)
        have heq : ((A + 36) / Real.log z₁) * Real.exp ((A + 36) / Real.log (N₁:ℝ)) =
            ((A + 36) * Real.exp ((A + 36) / Real.log (N₁:ℝ))) / Real.log z₁ := by ring
        linarith

lemma prod_bound_small {N₁ : ℕ} {K K_B : ℝ} (hN : 64 ≤ N₁) (hKB : 0 ≤ K_B)
    (hKL : (2:ℝ)^(N₁:ℕ) * (1 + K_B / Real.log (N₁:ℝ)) * Real.log (N₁:ℝ) ≤ K)
    (hB : ∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime ∧ p % 4 = 1) →
      ∀ z₁ z₂ : ℝ, (N₁:ℝ) ≤ z₁ → z₁ ≤ z₂ →
        (∀ p ∈ s, z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂) →
        (∏ p ∈ s, (1 - 2 / (p : ℝ))⁻¹) ≤
          Real.log z₂ / Real.log z₁ * (1 + K_B / Real.log z₁)) :
    ∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime ∧ p % 4 = 1) →
      ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ < N₁ → z₁ ≤ z₂ →
        (∀ p ∈ s, z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂) →
        (∏ p ∈ s, (1 - 2 / (p : ℝ))⁻¹) ≤
          Real.log z₂ / Real.log z₁ * (1 + K / Real.log z₁) := by
  intro s hs z₁ z₂ hz₁ hz₁N hz₁₂ hmem
  have hNN : (64:ℝ) ≤ (N₁:ℝ) := by exact_mod_cast hN
  have hL : (4:ℝ) ≤ Real.log (N₁:ℝ) := four_le_log_real hNN
  have hLpos : 0 < Real.log (N₁:ℝ) := by linarith
  have hlog1 : 0 < Real.log z₁ := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log z₂ := Real.log_pos (by linarith)
  have hlogN : Real.log z₁ ≤ Real.log (N₁:ℝ) := Real.log_le_log (by linarith) (le_of_lt hz₁N)
  have hlog12 : Real.log z₁ ≤ Real.log z₂ := Real.log_le_log (by linarith) hz₁₂
  have hXnn : 0 ≤ (2:ℝ)^(N₁:ℕ) * (1 + K_B / Real.log (N₁:ℝ)) := by
    refine mul_nonneg (by positivity) ?_
    have : 0 ≤ K_B / Real.log (N₁:ℝ) := div_nonneg hKB hLpos.le
    linarith
  have hKnn : 0 ≤ K := le_trans (mul_nonneg hXnn hLpos.le) hKL
  have hsplit : s = s.filter (fun p => p < N₁) ∪ s.filter (fun p => ¬ p < N₁) := by
    ext p
    simp only [mem_union, mem_filter]
    by_cases h : p < N₁ <;> simp [h]
  have hdisj : Disjoint (s.filter (fun p => p < N₁)) (s.filter (fun p => ¬ p < N₁)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [mem_filter] at h1 h2
    exact h2.2 h1.2
  have hsmall : (∏ p ∈ s.filter (fun p => p < N₁), (1 - 2 / (p : ℝ))⁻¹) ≤ (2:ℝ)^(N₁:ℕ) := by
    have hle : (∏ p ∈ s.filter (fun p => p < N₁), (1 - 2 / (p : ℝ))⁻¹) ≤
        ∏ _p ∈ s.filter (fun p => p < N₁), (2:ℝ) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        exact inv_nonneg.mpr (factor_pos (prime_mod4_ge_five (hs p (mem_filter.mp hp).1))).le
      · intro p hp
        have hp5 : 5 ≤ p := prime_mod4_ge_five (hs p (mem_filter.mp hp).1)
        have hpR : (5:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp5
        have hpos : (0:ℝ) < 1 - 2 / (p:ℝ) := factor_pos hp5
        refine (inv_le_comm₀ hpos (by norm_num : (0:ℝ) < 2)).mpr ?_
        have h3 : 2 / (p:ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith : (0:ℝ) < (p:ℝ)) (by norm_num)]
          linarith
        linarith
    rw [Finset.prod_const] at hle
    have hcard : (s.filter (fun p => p < N₁)).card ≤ N₁ := by
      have hsub : s.filter (fun p => p < N₁) ⊆ Finset.range N₁ := by
        intro p hp
        rw [mem_filter] at hp
        exact mem_range.mpr hp.2
      calc (s.filter (fun p => p < N₁)).card ≤ (Finset.range N₁).card := Finset.card_le_card hsub
        _ = N₁ := Finset.card_range N₁
    exact le_trans hle (pow_le_pow_right₀ (by norm_num) hcard)
  have hbig : (∏ p ∈ s.filter (fun p => ¬ p < N₁), (1 - 2 / (p : ℝ))⁻¹) ≤
      Real.log (max z₂ (N₁:ℝ)) / Real.log (N₁:ℝ) * (1 + K_B / Real.log (N₁:ℝ)) := by
    refine hB (s.filter (fun p => ¬ p < N₁)) ?_ (N₁:ℝ) (max z₂ (N₁:ℝ)) le_rfl (le_max_right _ _) ?_
    · intro p hp
      exact hs p (mem_filter.mp hp).1
    · intro p hp
      have h := mem_filter.mp hp
      refine ⟨?_, ?_⟩
      · have : N₁ ≤ p := by omega
        exact_mod_cast this
      · exact lt_of_lt_of_le (hmem p h.1).2 (le_max_left _ _)
  have hprod : (∏ p ∈ s, (1 - 2 / (p : ℝ))⁻¹) ≤
      (2:ℝ)^(N₁:ℕ) * (Real.log (max z₂ (N₁:ℝ)) / Real.log (N₁:ℝ) *
        (1 + K_B / Real.log (N₁:ℝ))) := by
    rw [hsplit, Finset.prod_union hdisj]
    refine mul_le_mul hsmall hbig ?_ (by positivity)
    exact Finset.prod_nonneg (fun p hp =>
      inv_nonneg.mpr (factor_pos (prime_mod4_ge_five (hs p (mem_filter.mp hp).1))).le)
  by_cases hz : (N₁:ℝ) ≤ z₂
  · have hmax : max z₂ (N₁:ℝ) = z₂ := max_eq_left hz
    have hprod' : (∏ p ∈ s, (1 - 2 / (p : ℝ))⁻¹) ≤
        ((2:ℝ)^(N₁:ℕ) * (1 + K_B / Real.log (N₁:ℝ))) * Real.log z₂ / Real.log (N₁:ℝ) := by
      have heq : (2:ℝ)^(N₁:ℕ) * (Real.log z₂ / Real.log (N₁:ℝ) *
          (1 + K_B / Real.log (N₁:ℝ))) =
          ((2:ℝ)^(N₁:ℕ) * (1 + K_B / Real.log (N₁:ℝ))) * Real.log z₂ / Real.log (N₁:ℝ) := by ring
      rw [hmax] at hprod
      linarith [hprod]
    have hsq : (Real.log z₁)^2 ≤ (Real.log (N₁:ℝ))^2 := pow_le_pow_left₀ hlog1.le hlogN 2
    have hA : (2:ℝ)^(N₁:ℕ) * (1 + K_B / Real.log (N₁:ℝ)) / Real.log (N₁:ℝ) ≤
        ((2:ℝ)^(N₁:ℕ) * (1 + K_B / Real.log (N₁:ℝ))) * Real.log (N₁:ℝ) / (Real.log z₁)^2 := by
      rw [div_le_div_iff₀ hLpos (sq_pos_of_pos hlog1)]
      have := mul_le_mul_of_nonneg_left hsq hXnn
      linarith
    have hB' : ((2:ℝ)^(N₁:ℕ) * (1 + K_B / Real.log (N₁:ℝ))) * Real.log (N₁:ℝ) / (Real.log z₁)^2 ≤
        K / (Real.log z₁)^2 := div_le_div_of_nonneg_right hKL (sq_nonneg _)
    have hE' : (2:ℝ)^(N₁:ℕ) * (1 + K_B / Real.log (N₁:ℝ)) / Real.log (N₁:ℝ) ≤
        (1 + K / Real.log z₁) / Real.log z₁ := by
      have hD' : (1 + K / Real.log z₁) / Real.log z₁ =
          1 / Real.log z₁ + K / (Real.log z₁)^2 := by ring
      rw [hD']
      have : 0 ≤ 1 / Real.log z₁ := div_nonneg zero_le_one hlog1.le
      linarith
    have hF' : ((2:ℝ)^(N₁:ℕ) * (1 + K_B / Real.log (N₁:ℝ))) * Real.log z₂ / Real.log (N₁:ℝ) ≤
        Real.log z₂ / Real.log z₁ * (1 + K / Real.log z₁) := by
      have hG : ((2:ℝ)^(N₁:ℕ) * (1 + K_B / Real.log (N₁:ℝ))) * Real.log z₂ / Real.log (N₁:ℝ) =
          ((2:ℝ)^(N₁:ℕ) * (1 + K_B / Real.log (N₁:ℝ)) / Real.log (N₁:ℝ)) * Real.log z₂ := by ring
      have hH : Real.log z₂ / Real.log z₁ * (1 + K / Real.log z₁) =
          ((1 + K / Real.log z₁) / Real.log z₁) * Real.log z₂ := by ring
      rw [hG, hH]
      exact mul_le_mul_of_nonneg_right hE' hlog2.le
    exact le_trans hprod' hF'
  · have hzN₂ : z₂ < (N₁:ℝ) := lt_of_not_ge hz
    have hmax : max z₂ (N₁:ℝ) = (N₁:ℝ) := max_eq_right (le_of_lt hzN₂)
    have hprod' : (∏ p ∈ s, (1 - 2 / (p : ℝ))⁻¹) ≤
        (2:ℝ)^(N₁:ℕ) * (1 + K_B / Real.log (N₁:ℝ)) := by
      rw [hmax] at hprod
      have heq : Real.log (N₁:ℝ) / Real.log (N₁:ℝ) = 1 := div_self hLpos.ne'
      rw [heq, one_mul] at hprod
      exact hprod
    have hK' : (2:ℝ)^(N₁:ℕ) * (1 + K_B / Real.log (N₁:ℝ)) ≤ K / Real.log z₁ := by
      rw [le_div_iff₀ hlog1]
      have h1 : (2:ℝ)^(N₁:ℕ) * (1 + K_B / Real.log (N₁:ℝ)) * Real.log z₁ ≤
          (2:ℝ)^(N₁:ℕ) * (1 + K_B / Real.log (N₁:ℝ)) * Real.log (N₁:ℝ) :=
        mul_le_mul_of_nonneg_left hlogN hXnn
      linarith
    have hL1 : 1 ≤ Real.log z₂ / Real.log z₁ := by
      rw [le_div_iff₀ hlog1]
      linarith
    have hpos' : 0 ≤ 1 + K / Real.log z₁ := by
      have : 0 ≤ K / Real.log z₁ := div_nonneg hKnn hlog1.le
      linarith
    calc (∏ p ∈ s, (1 - 2 / (p : ℝ))⁻¹)
        ≤ (2:ℝ)^(N₁:ℕ) * (1 + K_B / Real.log (N₁:ℝ)) := hprod'
      _ ≤ K / Real.log z₁ := hK'
      _ ≤ 1 + K / Real.log z₁ := by linarith
      _ ≤ Real.log z₂ / Real.log z₁ * (1 + K / Real.log z₁) := by
          have := mul_le_mul_of_nonneg_right hL1 hpos'
          linarith

theorem split_interval_product :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime ∧ p % 4 = 1) →
      ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
        (∀ p ∈ s, z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂) →
        (∏ p ∈ s, (1 - 2 / (p : ℝ))⁻¹) ≤
          Real.log z₂ / Real.log z₁ * (1 + K / Real.log z₁) := by
  obtain ⟨N₁, hN, A, hA, hsum⟩ := interval_sum_bound
  obtain ⟨K_B, hKBnn, hB⟩ := prod_bound_of_interval hN hA hsum
  have hNN : (64:ℝ) ≤ (N₁:ℝ) := by exact_mod_cast hN
  have hL : (4:ℝ) ≤ Real.log (N₁:ℝ) := four_le_log_real hNN
  have hLpos : 0 < Real.log (N₁:ℝ) := by linarith
  have hKB_le : K_B ≤ max 2 ((2:ℝ)^(N₁:ℕ) * (1 + K_B / Real.log (N₁:ℝ)) * Real.log (N₁:ℝ)) := by
    have hpow : (1:ℝ) ≤ (2:ℝ)^(N₁:ℕ) := one_le_pow₀ (by norm_num)
    have hX1 : (1 + K_B / Real.log (N₁:ℝ)) ≤ (2:ℝ)^(N₁:ℕ) * (1 + K_B / Real.log (N₁:ℝ)) := by
      have hnn : 0 ≤ 1 + K_B / Real.log (N₁:ℝ) := by
        have : 0 ≤ K_B / Real.log (N₁:ℝ) := div_nonneg hKBnn hLpos.le
        linarith
      have := mul_le_mul_of_nonneg_right hpow hnn
      linarith
    have hmul : (1 + K_B / Real.log (N₁:ℝ)) * Real.log (N₁:ℝ) =
        Real.log (N₁:ℝ) + K_B := by
      field_simp [hLpos.ne']
    have h4 : (1 + K_B / Real.log (N₁:ℝ)) * Real.log (N₁:ℝ) ≤
        (2:ℝ)^(N₁:ℕ) * (1 + K_B / Real.log (N₁:ℝ)) * Real.log (N₁:ℝ) :=
      mul_le_mul_of_nonneg_right hX1 hLpos.le
    linarith [le_max_right 2 ((2:ℝ)^(N₁:ℕ) * (1 + K_B / Real.log (N₁:ℝ)) * Real.log (N₁:ℝ))]
  refine ⟨max 2 ((2:ℝ)^(N₁:ℕ) * (1 + K_B / Real.log (N₁:ℝ)) * Real.log (N₁:ℝ)), le_max_left _ _, ?_⟩
  intro s hs z₁ z₂ hz₁ hz₁₂ hmem
  by_cases h : (N₁:ℝ) ≤ z₁
  · have hmain := hB s hs z₁ z₂ h hz₁₂ hmem
    have hlog1 : 0 < Real.log z₁ := Real.log_pos (by linarith)
    have hstep : 1 + K_B / Real.log z₁ ≤ 1 + max 2 ((2:ℝ)^(N₁:ℕ) * (1 + K_B / Real.log (N₁:ℝ)) * Real.log (N₁:ℝ)) / Real.log z₁ := by
      have := div_le_div_of_nonneg_right hKB_le hlog1.le
      linarith
    have hlog2nn : 0 ≤ Real.log z₂ / Real.log z₁ :=
      div_nonneg (Real.log_nonneg (by linarith)) hlog1.le
    exact le_trans hmain (mul_le_mul_of_nonneg_left hstep hlog2nn)
  · exact prod_bound_small hN hKBnn (le_max_right _ _) hB s hs z₁ z₂ hz₁
      (lt_of_not_ge h) hz₁₂ hmem

end
end CProduct


open scoped BigOperators Classical
open Finset
open Conjectures.QuadraticPrimes.SieveDivisorRemainders_aux

namespace DMain

open Filter
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple

/-! ## Sieving primes -/

/-- The primes `p ≡ 1 (4)` below `z`. -/
def splitBelow (z : ℕ) : Finset ℕ := (Finset.Iio z).filter (fun p => p.Prime ∧ p % 4 = 1)

lemma mem_splitBelow {z p : ℕ} (h : p ∈ splitBelow z) :
    p.Prime ∧ p % 4 = 1 ∧ p < z ∧ 5 ≤ p := by
  obtain ⟨hI, hp, h4⟩ := Finset.mem_filter.mp h
  have hlt := Finset.mem_Iio.mp hI
  refine ⟨hp, h4, hlt, ?_⟩
  have := hp.two_le
  omega

lemma prime_of_mem_splitBelow {z p : ℕ} (h : p ∈ splitBelow z) : p.Prime :=
  (mem_splitBelow h).1

def Pz (z : ℕ) : ℕ := ∏ p ∈ splitBelow z, p

lemma Pz_squarefree (z : ℕ) : Squarefree (Pz z) := by
  unfold Pz
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (prime_of_mem_splitBelow hp) (prime_of_mem_splitBelow hq)).mpr hpq)
  · intro p hp
    exact (prime_of_mem_splitBelow hp).squarefree

lemma Pz_primeFactors (z : ℕ) : (Pz z).primeFactors = splitBelow z := by
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq, hd, _⟩
    obtain ⟨p, hmem, hdiv⟩ := (hq.prime.dvd_finsetProd_iff id).mp hd
    have heq := (Nat.prime_dvd_prime_iff_eq hq (prime_of_mem_splitBelow hmem)).mp hdiv
    simpa [heq] using hmem
  · intro hq
    exact ⟨prime_of_mem_splitBelow hq, Finset.dvd_prod_of_mem _ hq,
      (Pz_squarefree z).ne_zero⟩

lemma odd_prod_split {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime ∧ p % 4 = 1) :
    Odd (∏ p ∈ A, p) := by
  classical
  induction A using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    have ha := hA a (Finset.mem_insert_self a s)
    have hs : ∀ p ∈ s, p.Prime ∧ p % 4 = 1 := fun p hp => hA p (Finset.mem_insert_of_mem hp)
    have ha4 : a % 4 = 1 := ha.2
    have ha_odd : Odd a := ⟨2 * (a / 4), by omega⟩
    rw [Finset.prod_insert has]
    exact ha_odd.mul (ih hs)

lemma Pz_odd (z : ℕ) : Odd (Pz z) := by
  unfold Pz
  exact odd_prod_split (fun p hp => ⟨(mem_splitBelow hp).1, (mem_splitBelow hp).2.1⟩)

/-! ## Root counts (adapted from `Conjectures.QuadraticPrimes.SieveInitialLowerBound`) -/

lemma not_dvd_f_of_mod_four_eq_three {p k : ℕ} (hp : p.Prime) (hmod : p % 4 = 3) :
    ¬ p ∣ f k := by
  intro hdvd
  let : Fact p.Prime := ⟨hp⟩
  have h1 : ((4 * k ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hsq : (((2 * k : ℕ) : ZMod p)) ^ 2 = -1 := by
    push_cast at h1 ⊢
    linear_combination h1
  have hex : IsSquare (-1 : ZMod p) := ⟨((2 * k : ℕ) : ZMod p), by rw [← sq]; exact hsq.symm⟩
  exact ((ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hex) hmod

lemma roots_prime_card_eq_two {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) :
    (roots p).card = 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  have hne2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hd
    omega
  have hsq : IsSquare (-1 : ZMod p) :=
    (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  obtain ⟨x0, hx0'⟩ := hsq
  have hx0 : x0 ^ 2 = -1 := by rw [sq, ← hx0']
  have hx0_ne : x0 ≠ -x0 := by
    intro heq
    have h2x : (2 : ZMod p) * x0 = 0 := by linear_combination heq
    rcases mul_eq_zero.mp h2x with h20 | hx0z
    · exact hne2 h20
    · rw [hx0z, zero_pow (by omega)] at hx0
      exact zero_ne_one (by linear_combination -hx0 : (0 : ZMod p) = 1)
  have hfilt : (Finset.univ.filter (fun r : ZMod p => (4 : ZMod p) * r ^ 2 + 1 = 0)).card = 2 := by
    have heqset : Finset.univ.filter (fun r : ZMod p => (4 : ZMod p) * r ^ 2 + 1 = 0)
        = {x0 * (2 : ZMod p)⁻¹, (-x0) * (2 : ZMod p)⁻¹} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hr
        have hfac : ((2 : ZMod p) * r - x0) * ((2 : ZMod p) * r + x0) = 0 := by
          linear_combination hr - hx0
        rcases mul_eq_zero.mp hfac with hL | hR
        · left
          have h2r : (2 : ZMod p) * r = x0 := by linear_combination hL
          calc r = ((2 : ZMod p) * r) * (2 : ZMod p)⁻¹ := by
                rw [mul_assoc, mul_comm r _, ← mul_assoc, mul_inv_cancel₀ hne2, one_mul]
            _ = x0 * (2 : ZMod p)⁻¹ := by rw [h2r]
        · right
          have h2r : (2 : ZMod p) * r = -x0 := by linear_combination hR
          calc r = ((2 : ZMod p) * r) * (2 : ZMod p)⁻¹ := by
                rw [mul_assoc, mul_comm r _, ← mul_assoc, mul_inv_cancel₀ hne2, one_mul]
            _ = (-x0) * (2 : ZMod p)⁻¹ := by rw [h2r]
      · rintro (rfl | rfl)
        · have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hne2
          calc (4 : ZMod p) * (x0 * (2 : ZMod p)⁻¹) ^ 2 + 1
              = x0 ^ 2 * ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 + 1 := by ring
            _ = (-1) * 1 ^ 2 + 1 := by rw [hx0, h2inv]
            _ = 0 := by ring
        · have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hne2
          calc (4 : ZMod p) * ((-x0) * (2 : ZMod p)⁻¹) ^ 2 + 1
              = x0 ^ 2 * ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 + 1 := by ring
            _ = (-1) * 1 ^ 2 + 1 := by rw [hx0, h2inv]
            _ = 0 := by ring
    rw [heqset, Finset.card_pair]
    intro heq
    apply hx0_ne
    calc x0 = (x0 * (2 : ZMod p)⁻¹) * 2 := by rw [mul_assoc, inv_mul_cancel₀ hne2, mul_one]
      _ = ((-x0) * (2 : ZMod p)⁻¹) * 2 := by rw [heq]
      _ = -x0 := by rw [mul_assoc, inv_mul_cancel₀ hne2, mul_one]
  rw [← hfilt]
  unfold roots f
  refine Finset.card_bij (fun r _ => (r : ZMod p)) ?_ ?_ ?_
  · intro r hr
    have hr' := (Finset.mem_filter.mp hr).2
    have h0 : ((4 * r ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hr'
    simpa [Finset.mem_filter] using h0
  · intro a ha b hb hab
    have halt := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hblt := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hmodEq := (ZMod.natCast_eq_natCast_iff a b p).mp hab
    calc a = a % p := (Nat.mod_eq_of_lt halt).symm
      _ = b % p := hmodEq
      _ = b := Nat.mod_eq_of_lt hblt
  · intro r hr
    have hr' : (4 : ZMod p) * r ^ 2 + 1 = 0 := (Finset.mem_filter.mp hr).2
    refine ⟨r.val, ?_, ZMod.natCast_zmod_val r⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt r), ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    simpa [ZMod.natCast_zmod_val] using hr'

lemma roots_mul_card {a b : ℕ} (hab : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b) :
    (roots (a * b)).card = (roots a).card * (roots b).card := by
  letI : NeZero a := ⟨ha.ne'⟩
  letI : NeZero b := ⟨hb.ne'⟩
  letI : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  have h1 : (roots (a * b)).card =
      (Finset.univ.filter (fun r : ZMod (a * b) => (4 : ZMod (a * b)) * r ^ 2 + 1 = 0)).card := by
    unfold roots f
    refine Finset.card_bij (fun r _ => (r : ZMod (a * b))) ?_ ?_ ?_
    · intro r hr
      have h0 : ((4 * r ^ 2 + 1 : ℕ) : ZMod (a * b)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Finset.mem_filter.mp hr).2
      simpa [Finset.mem_filter] using h0
    · intro x hx y hy hxy
      have hxlt := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have hylt := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      have hm := (ZMod.natCast_eq_natCast_iff x y (a * b)).mp hxy
      calc x = x % (a * b) := (Nat.mod_eq_of_lt hxlt).symm
        _ = y % (a * b) := hm
        _ = y := Nat.mod_eq_of_lt hylt
    · intro r hr
      refine ⟨r.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt r), ?_⟩,
        ZMod.natCast_zmod_val r⟩
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      simpa [ZMod.natCast_zmod_val] using (Finset.mem_filter.mp hr).2
  have h2a : (roots a).card =
      (Finset.univ.filter (fun r : ZMod a => (4 : ZMod a) * r ^ 2 + 1 = 0)).card := by
    unfold roots f
    refine Finset.card_bij (fun r _ => (r : ZMod a)) ?_ ?_ ?_
    · intro r hr
      have h0 : ((4 * r ^ 2 + 1 : ℕ) : ZMod a) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Finset.mem_filter.mp hr).2
      simpa [Finset.mem_filter] using h0
    · intro x hx y hy hxy
      have hxlt := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have hylt := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      have hm := (ZMod.natCast_eq_natCast_iff x y a).mp hxy
      calc x = x % a := (Nat.mod_eq_of_lt hxlt).symm
        _ = y % a := hm
        _ = y := Nat.mod_eq_of_lt hylt
    · intro r hr
      refine ⟨r.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt r), ?_⟩,
        ZMod.natCast_zmod_val r⟩
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      simpa [ZMod.natCast_zmod_val] using (Finset.mem_filter.mp hr).2
  have h2b : (roots b).card =
      (Finset.univ.filter (fun r : ZMod b => (4 : ZMod b) * r ^ 2 + 1 = 0)).card := by
    unfold roots f
    refine Finset.card_bij (fun r _ => (r : ZMod b)) ?_ ?_ ?_
    · intro r hr
      have h0 : ((4 * r ^ 2 + 1 : ℕ) : ZMod b) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Finset.mem_filter.mp hr).2
      simpa [Finset.mem_filter] using h0
    · intro x hx y hy hxy
      have hxlt := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      have hylt := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      have hm := (ZMod.natCast_eq_natCast_iff x y b).mp hxy
      calc x = x % b := (Nat.mod_eq_of_lt hxlt).symm
        _ = y % b := hm
        _ = y := Nat.mod_eq_of_lt hylt
    · intro r hr
      refine ⟨r.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt r), ?_⟩,
        ZMod.natCast_zmod_val r⟩
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      simpa [ZMod.natCast_zmod_val] using (Finset.mem_filter.mp hr).2
  rw [h1, h2a, h2b, ← Finset.card_product]
  let e := ZMod.chineseRemainder hab
  refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
  · intro r hr
    have hr' : ((4 : ℕ) : ZMod (a * b)) * r ^ 2 + 1 = 0 := by
      simpa using (Finset.mem_filter.mp hr).2
    have hpair : e (((4 : ℕ) : ZMod (a * b)) * r ^ 2 + 1) = (0, 0) := by
      rw [hr', map_zero]; rfl
    have he1 : (4 : ZMod a) * (e r).1 ^ 2 + 1 = 0 := by
      have := congrArg Prod.fst hpair
      simpa [map_add, map_mul, map_pow, map_one, map_ofNat] using this
    have he2 : (4 : ZMod b) * (e r).2 ^ 2 + 1 = 0 := by
      have := congrArg Prod.snd hpair
      simpa [map_add, map_mul, map_pow, map_one, map_ofNat] using this
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2⟩⟩
  · intro r₁ _ r₂ _ h
    exact e.injective h
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have h1' : ((4 : ℕ) : ZMod a) * p.1 ^ 2 + 1 = 0 := by simpa using (Finset.mem_filter.mp hp1).2
    have h2' : ((4 : ℕ) : ZMod b) * p.2 ^ 2 + 1 = 0 := by simpa using (Finset.mem_filter.mp hp2).2
    refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
    apply e.injective
    rw [map_zero]
    ext
    · simpa [map_add, map_mul, map_pow, map_one, map_ofNat, e.apply_symm_apply p] using h1'
    · simpa [map_add, map_mul, map_pow, map_one, map_ofNat, e.apply_symm_apply p] using h2'

lemma roots_prod_card {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime ∧ p % 4 = 1) :
    (roots (∏ p ∈ A, p)).card = 2 ^ A.card := by
  classical
  induction A using Finset.induction with
  | empty =>
    have : (∏ p ∈ (∅ : Finset ℕ), p) = 1 := by simp
    rw [this]
    have hroot1 : roots 1 = {0} := by
      ext r
      simp [roots]
    rw [hroot1, Finset.card_singleton]
    rfl
  | @insert a s has ih =>
    have ha := hA a (Finset.mem_insert_self a s)
    have hs : ∀ p ∈ s, p.Prime ∧ p % 4 = 1 := fun p hp => hA p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      rw [Nat.coprime_prod_right_iff]
      intro p hp
      exact (Nat.coprime_primes ha.1 (hs p hp).1).mpr (fun heq => has (heq ▸ hp))
    have hpos : 0 < ∏ p ∈ s, p := Finset.prod_pos (fun p hp => (hs p hp).1.pos)
    rw [Finset.prod_insert has, roots_mul_card hcop ha.1.pos hpos,
      roots_prime_card_eq_two ha.1 ha.2, ih hs, Finset.card_insert_of_notMem has]
    ring

lemma roots_card_of_dvd (z d : ℕ) (hd : d ∣ Pz z) :
    (roots d).card = 2 ^ (d.primeFactors).card := by
  have hsq : Squarefree d := Squarefree.squarefree_of_dvd hd (Pz_squarefree z)
  have hd0 : d ≠ 0 := hsq.ne_zero
  have hsub : ∀ p ∈ d.primeFactors, p.Prime ∧ p % 4 = 1 := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hpP : p ∣ Pz z := hdvd.trans hd
    have hmem : p ∈ (Pz z).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp', hpP, (Pz_squarefree z).ne_zero⟩
    rw [Pz_primeFactors] at hmem
    exact ⟨hp', (mem_splitBelow hmem).2.1⟩
  have hprod : d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
  have h := roots_prod_card hsub
  have heq : (∏ p ∈ d.primeFactors, p) = d := hprod.symm
  rw [heq] at h
  exact h

/-! ## The local density `ν(p) = 2/p` on primes `p ≡ 1 (4)` -/

noncomputable def nuFn (n : ℕ) : ℝ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, (if p % 4 = 1 then 2 / (p : ℝ) else 0)

noncomputable def qnu : ArithmeticFunction ℝ := ⟨nuFn, by simp [nuFn]⟩

lemma qnu_apply {n : ℕ} (hn : n ≠ 0) :
    qnu n = ∏ p ∈ n.primeFactors, (if p % 4 = 1 then 2 / (p : ℝ) else 0) := by
  simp [qnu, nuFn, hn]

lemma qnu_mult : qnu.IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · simp [qnu, nuFn]
  · intro m n hcop
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hn : n = 1 := by simpa using hcop
      subst hn
      simp [qnu, nuFn]
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hm1 : m = 1 := by simpa using hcop
        subst hm1
        simp [qnu, nuFn]
      · have hdisj : Disjoint (m.primeFactors) (n.primeFactors) := by
          rw [Finset.disjoint_left]
          intro p hpm hpn
          have h1 : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
          have h2 : p ∣ n := Nat.dvd_of_mem_primeFactors hpn
          have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
          have hg : p ∣ Nat.gcd m n := Nat.dvd_gcd h1 h2
          rw [hcop.gcd_eq_one] at hg
          exact hp.not_dvd_one hg
        rw [qnu_apply (Nat.mul_ne_zero hm.ne' hn.ne'), qnu_apply hm.ne', qnu_apply hn.ne',
          Nat.primeFactors_mul hm.ne' hn.ne', Finset.prod_union hdisj]

lemma qnu_prime {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1) : qnu p = 2 / (p : ℝ) := by
  rw [qnu_apply hp.ne_zero, hp.primeFactors, Finset.prod_singleton]
  simp [h4]

lemma mem_splitBelow_of_dvd {z d p : ℕ} (hd : d ∣ Pz z) (hp : p ∈ d.primeFactors) :
    p ∈ splitBelow z := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdv : p ∣ d := Nat.dvd_of_mem_primeFactors hp
  have hpP : p ∣ Pz z := hdv.trans hd
  have hmem : p ∈ (Pz z).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hpp, hpP, (Pz_squarefree z).ne_zero⟩
  rwa [Pz_primeFactors] at hmem

lemma ne_zero_of_dvd_Pz {z d : ℕ} (hd : d ∣ Pz z) : d ≠ 0 := by
  intro h0
  have h : 0 ∣ Pz z := h0 ▸ hd
  rw [zero_dvd_iff] at h
  exact (Pz_squarefree z).ne_zero h

lemma qnu_mul_eq_rho (z d : ℕ) (hd : d ∣ Pz z) : qnu d * (d : ℝ) = rho d := by
  have hsq : Squarefree d := Squarefree.squarefree_of_dvd hd (Pz_squarefree z)
  have hd0 : d ≠ 0 := ne_zero_of_dvd_Pz hd
  have hsub : ∀ p ∈ d.primeFactors, p % 4 = 1 :=
    fun p hp => (mem_splitBelow (mem_splitBelow_of_dvd hd hp)).2.1
  have hq : qnu d = (2 : ℝ) ^ (d.primeFactors).card / (d : ℝ) := by
    rw [qnu_apply hd0]
    have h1 : (∏ p ∈ d.primeFactors, (if p % 4 = 1 then 2 / (p : ℝ) else 0))
        = ∏ p ∈ d.primeFactors, (2 / (p : ℝ)) :=
      Finset.prod_congr rfl (fun p hp => by rw [if_pos (hsub p hp)])
    rw [h1, Finset.prod_div_distrib, ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree hsq, Finset.prod_const]
  have hr : rho d = (2 : ℝ) ^ (d.primeFactors).card := by
    rw [rho, roots_card_of_dvd z d hd]
    push_cast
    rfl
  rw [hq, hr]
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  field_simp

/-! ## The sieve -/

noncomputable def sieve (x z : ℕ) : BoundingSieve where
  support := (Ioc (x / 2) x).image f
  prodPrimes := Pz z
  prodPrimes_squarefree := Pz_squarefree z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := ((Ioc (x / 2) x).card : ℝ)
  nu := qnu
  nu_mult := qnu_mult
  nu_pos_of_prime := by
    intro p hp hdv
    have hmem : p ∈ (Pz z).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hdv, (Pz_squarefree z).ne_zero⟩
    rw [Pz_primeFactors] at hmem
    rw [qnu_prime hp (mem_splitBelow hmem).2.1]
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  nu_lt_one_of_prime := by
    intro p hp hdv
    have hmem : p ∈ (Pz z).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hdv, (Pz_squarefree z).ne_zero⟩
    rw [Pz_primeFactors] at hmem
    rw [qnu_prime hp (mem_splitBelow hmem).2.1]
    have h5 : (5 : ℝ) ≤ p := by exact_mod_cast (mem_splitBelow hmem).2.2.2
    rw [div_lt_one (by linarith)]
    linarith

lemma f_inj : Function.Injective f := by
  intro a b h
  unfold f at h
  nlinarith

lemma multSum_eq (x z d : ℕ) : (sieve x z).multSum d = (count (x / 2) x d : ℝ) := by
  have hinj : Set.InjOn f ((Ioc (x / 2) x : Finset ℕ) : Set ℕ) := fun a _ b _ h => f_inj h
  change ∑ n ∈ (Ioc (x / 2) x).image f, (if d ∣ n then (1 : ℝ) else 0) = _
  rw [Finset.sum_image hinj, Finset.sum_boole]
  rfl

lemma odd_of_dvd_Pz {z d : ℕ} (hd : d ∣ Pz z) : Odd d := by
  rw [Nat.odd_iff]
  obtain ⟨k, hk⟩ := Pz_odd z
  by_contra h
  have h0 : d % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
    · exact h0
    · exact absurd h1 h
  have h2P : 2 ∣ Pz z := (Nat.dvd_iff_mod_eq_zero.mpr h0).trans hd
  have hz0 : Pz z % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2P
  omega

lemma rem_eq (x z d : ℕ) (hd : d ∣ Pz z) :
    (sieve x z).rem d = (count (x / 2) x d : ℝ) - ((x - x / 2 : ℕ) : ℝ) * rho d / (d : ℝ) := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_Pz hd
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  have hq : qnu d = rho d / (d : ℝ) := by
    have h := qnu_mul_eq_rho z d hd
    rw [eq_div_iff hdR]
    exact h
  have hcard : ((Ioc (x / 2) x).card : ℝ) = ((x - x / 2 : ℕ) : ℝ) := by
    rw [Nat.card_Ioc]
  change (sieve x z).multSum d - qnu d * ((Ioc (x / 2) x).card : ℝ) = _
  rw [multSum_eq, hq, hcard]
  ring

lemma abs_rem_le (x z d : ℕ) (hd : d ∣ Pz z) : |(sieve x z).rem d| ≤ rho d := by
  rw [rem_eq x z d hd]
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (ne_zero_of_dvd_Pz hd)
  exact window_remainder (x / 2) x d (Nat.div_le_self x 2) hd1 (odd_of_dvd_Pz hd)

lemma errSum_le (x z D : ℕ) (hD : 1 ≤ D) :
    (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ Pz z), |(sieve x z).rem d|) ≤
      (D : ℝ) * (1 + Real.log D) := by
  have hsub : (Icc 1 D).filter (fun d => d ∣ Pz z) ⊆
      (Icc 1 D).filter (fun d => Odd d ∧ Squarefree d) := by
    intro d hd'
    obtain ⟨hI, hdv⟩ := Finset.mem_filter.mp hd'
    exact Finset.mem_filter.mpr
      ⟨hI, ⟨odd_of_dvd_Pz hdv, Squarefree.squarefree_of_dvd hdv (Pz_squarefree z)⟩⟩
  calc (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ Pz z), |(sieve x z).rem d|)
      = ∑ d ∈ (Icc 1 D).filter (fun d => d ∣ Pz z),
          |(count (x / 2) x d : ℝ) - ((x - x / 2 : ℕ) : ℝ) * rho d / (d : ℝ)| := by
        apply Finset.sum_congr rfl
        intro d hd'
        rw [rem_eq x z d (Finset.mem_filter.mp hd').2]
    _ ≤ ∑ d ∈ (Icc 1 D).filter (fun d => Odd d ∧ Squarefree d),
          |(count (x / 2) x d : ℝ) - ((x - x / 2 : ℕ) : ℝ) * rho d / (d : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
    _ ≤ (D : ℝ) * (1 + Real.log D) := main_bound (x / 2) x D (Nat.div_le_self x 2) hD

lemma siftedSum_eq (x z : ℕ) :
    (sieve x z).siftedSum =
      ((((Ioc (x / 2) x).filter (fun k => Nat.Coprime (Pz z) (f k))).card : ℕ) : ℝ) := by
  have hinj : Set.InjOn f ((Ioc (x / 2) x : Finset ℕ) : Set ℕ) := fun a _ b _ h => f_inj h
  change ∑ n ∈ (Ioc (x / 2) x).image f, (if Nat.Coprime (Pz z) n then (1 : ℝ) else 0) = _
  rw [Finset.sum_image hinj, Finset.sum_boole]

/-! ## The finite Rosser step -/

lemma siftedSum_lower {x z D : ℕ} {k : ℝ}
    (hD : ∀ p ∈ (sieve x z).prodPrimes.primeFactors, p < D)
    (hmain : k * (∏ p ∈ (sieve x z).prodPrimes.primeFactors, (1 - (sieve x z).nu p)) ≤
      (sieve x z).mainSum (lowerRosserWeight (sieve x z).prodPrimes D)) :
    k * (sieve x z).totalMass *
        (∏ p ∈ (sieve x z).prodPrimes.primeFactors, (1 - (sieve x z).nu p)) -
      (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ (sieve x z).prodPrimes), |(sieve x z).rem d|) ≤
      (sieve x z).siftedSum := by
  let S := sieve x z
  let P := S.prodPrimes
  let w := lowerRosserWeight P D
  have hcert := lowerRosserWeight_certificate S.prodPrimes_squarefree
    S.prodPrimes_ne_zero hD
  have hfinite := mainSum_sub_lowerErrSum_le_siftedSum (S := S) D w hcert
    (lowerRosserWeight_hasLowerLevelSupport P D)
  have hsub : P.divisors.filter (fun d => d < D) ⊆ (Icc 1 D).filter (fun d => d ∣ P) := by
    intro d hd
    obtain ⟨hdv, hlt⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdv, hlt.le⟩,
      Nat.dvd_of_mem_divisors hdv⟩
  have herr : lowerErrSum S D w ≤
      ∑ d ∈ (Icc 1 D).filter (fun d => d ∣ P), |S.rem d| := by
    calc
      _ ≤ ∑ d ∈ P.divisors.filter (fun d => d < D), |S.rem d| :=
        sum_le_sum fun d _ =>
          mul_le_of_le_one_left (abs_nonneg _) (abs_lowerRosserWeight_le_one P D d)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
  have hmass : 0 ≤ S.totalMass := by
    change 0 ≤ ((Ioc (x / 2) x).card : ℝ)
    exact Nat.cast_nonneg _
  have hlow := mul_le_mul_of_nonneg_left hmain hmass
  exact (sub_le_sub (by simpa only [mul_left_comm k, mul_assoc] using hlow) herr).trans hfinite

/-! ## Levels -/

noncomputable def Dlev (x : ℕ) : ℕ := ⌈(x : ℝ) ^ (22 / 25 : ℝ) * Real.log (x : ℝ)⌉₊

noncomputable def zlev (x : ℕ) : ℕ := ⌈((Dlev x : ℕ) : ℝ) ^ (1 / (11 / 5 : ℝ))⌉₊

lemma eventually_nat {P : ℝ → Prop} (h : ∀ᶠ t : ℝ in atTop, P t) :
    ∀ᶠ x : ℕ in atTop, P (x : ℝ) :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h

lemma eventually_pow_log_le {C : ℝ} (hC : 0 < C) {r s : ℝ} (hs : 0 < s) :
    ∀ᶠ t : ℝ in atTop, Real.log t ^ r ≤ C * t ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop r hs).const_mul_left (1 / C)
  filter_upwards [eventually_ge_atTop (1 : ℝ), h.eventuallyLE] with t ht1 ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_nonneg ht1) r)),
    abs_of_pos (Real.rpow_pos_of_pos (by linarith) s)] at ht
  calc Real.log t ^ r = C * ((1 / C) * Real.log t ^ r) := by field_simp
    _ ≤ C * t ^ s := mul_le_mul_of_nonneg_left ht hC.le

lemma eventually_facts {C : ℝ} (hC : 0 < C) {D₀ : ℕ} :
    ∀ᶠ x : ℕ in atTop,
      D₀ ≤ Dlev x ∧ 2 ≤ zlev x ∧
      ((Dlev x : ℕ) : ℝ) * (1 + Real.log ((Dlev x : ℕ) : ℝ)) ≤ C * (x : ℝ) / Real.log (x : ℝ) ∧
      Real.log ((zlev x : ℕ) : ℝ) ≤ 3 * Real.log (x : ℝ) ∧
      ((x : ℝ) ^ (2 / 5 : ℝ)) < ((zlev x : ℕ) : ℝ) := by
  have h1 : ∀ᶠ t : ℝ in atTop, 4 ≤ t := eventually_ge_atTop 4
  have h2 : ∀ᶠ t : ℝ in atTop, Real.log t ≤ t ^ (3 / 25 : ℝ) := by
    filter_upwards [eventually_ge_atTop (4 : ℝ),
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 25)).eventuallyLE] with t ht4 ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.log_pos (by linarith)),
      abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)] at ht
    exact ht
  have h3 : ∀ᶠ t : ℝ in atTop, Real.log t ^ (5 / 11 : ℝ) ≤ t ^ (3 / 5 : ℝ) := by
    filter_upwards [eventually_ge_atTop (4 : ℝ),
      (isLittleO_log_rpow_rpow_atTop (5 / 11 : ℝ)
        (by norm_num : (0 : ℝ) < 3 / 5)).eventuallyLE] with t ht4 ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _),
      abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)] at ht
    exact ht
  have h4 : ∀ᶠ t : ℝ in atTop, Real.log t ^ (3 : ℝ) ≤ C / 6 * t ^ (3 / 25 : ℝ) :=
    eventually_pow_log_le (C := C / 6) (by positivity) (r := 3) (s := 3 / 25) (by norm_num)
  have h5 : ∀ᶠ t : ℝ in atTop, (D₀ : ℝ) ≤ t ^ (22 / 25 : ℝ) * Real.log t := by
    have ht : Tendsto (fun t : ℝ => t ^ (22 / 25 : ℝ) * Real.log t) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 22 / 25)).atTop_mul_atTop₀ Real.tendsto_log_atTop
    exact ht.eventually_ge_atTop (D₀ : ℝ)
  filter_upwards [eventually_nat h1, eventually_nat h2, eventually_nat h3, eventually_nat h4,
    eventually_nat h5] with x hx1 hx2 hx3 hx4 hx5
  have hL1 : 1 ≤ Real.log (x : ℝ) := by
    have h4l : 1 ≤ Real.log 4 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    linarith [Real.log_le_log (by norm_num) hx1]
  have hL1' : 1 < Real.log (x : ℝ) := by
    have h4l : 1 < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 4) hx1]
  have hxpos : 0 < (x : ℝ) := by linarith
  have hLp : 0 < Real.log (x : ℝ) := by linarith
  set u : ℝ := (x : ℝ)
  set L : ℝ := Real.log u
  have hu22 : 1 ≤ u ^ (22 / 25 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hx4' : L ^ (3 : ℝ) ≤ C / 6 * u ^ (3 / 25 : ℝ) := hx4
  have hx5' : (D₀ : ℝ) ≤ u ^ (22 / 25 : ℝ) * L := hx5
  have hDle : ((Dlev x : ℕ) : ℝ) ≤ u ^ (22 / 25 : ℝ) * L + 1 := by
    have h := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ u ^ (22 / 25 : ℝ) * L)
    have h' : ((⌈u ^ (22 / 25 : ℝ) * L⌉₊ : ℕ) : ℝ) = ((Dlev x : ℕ) : ℝ) := rfl
    linarith
  have hDge : u ^ (22 / 25 : ℝ) * L ≤ ((Dlev x : ℕ) : ℝ) := by
    have h := Nat.le_ceil (u ^ (22 / 25 : ℝ) * L)
    have h' : ((⌈u ^ (22 / 25 : ℝ) * L⌉₊ : ℕ) : ℝ) = ((Dlev x : ℕ) : ℝ) := rfl
    linarith
  have hDbig : u ^ (22 / 25 : ℝ) < ((Dlev x : ℕ) : ℝ) := by
    have : u ^ (22 / 25 : ℝ) < u ^ (22 / 25 : ℝ) * L := by
      nlinarith
    linarith
  have hDpos : 0 < ((Dlev x : ℕ) : ℝ) := by linarith
  have hzlt : ((zlev x : ℕ) : ℝ) < ((Dlev x : ℕ) : ℝ) ^ (1 / (11 / 5 : ℝ)) + 1 :=
    Nat.ceil_lt_add_one (Real.rpow_nonneg hDpos.le _)
  have hzge : ((Dlev x : ℕ) : ℝ) ^ (1 / (11 / 5 : ℝ)) ≤ ((zlev x : ℕ) : ℝ) := Nat.le_ceil _
  have hstep : u ^ (2 / 5 : ℝ) < ((Dlev x : ℕ) : ℝ) ^ (1 / (11 / 5 : ℝ)) := by
    have heq : u ^ (2 / 5 : ℝ) = (u ^ (22 / 25 : ℝ)) ^ (1 / (11 / 5 : ℝ)) := by
      rw [← Real.rpow_mul hxpos.le]
      norm_num
    rw [heq]
    exact Real.rpow_lt_rpow (by positivity) hDbig (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : (D₀ : ℝ) ≤ ((Dlev x : ℕ) : ℝ) := by linarith [hx5', hDge]
    exact_mod_cast this
  · have hz1 : 1 < ((zlev x : ℕ) : ℝ) := by
      have : 1 ≤ u ^ (2 / 5 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      linarith
    have hz2 : 2 ≤ zlev x := by
      by_contra h
      have : zlev x ≤ 1 := by omega
      have : ((zlev x : ℕ) : ℝ) ≤ 1 := by exact_mod_cast this
      linarith
    exact hz2
  · -- error bound
    have hD2u : ((Dlev x : ℕ) : ℝ) ≤ 2 * u := by
      calc ((Dlev x : ℕ) : ℝ) ≤ u ^ (22 / 25 : ℝ) * L + 1 := hDle
        _ ≤ u ^ (22 / 25 : ℝ) * u ^ (3 / 25 : ℝ) + 1 := by gcongr
        _ = u + 1 := by rw [← Real.rpow_add hxpos]; norm_num
        _ ≤ 2 * u := by linarith
    have hlogD : Real.log ((Dlev x : ℕ) : ℝ) ≤ 2 * L := by
      have h := Real.log_le_log hDpos hD2u
      rw [Real.log_mul (by norm_num) hxpos.ne'] at h
      linarith [Real.log_two_lt_d9]
    have h1L : 1 + Real.log ((Dlev x : ℕ) : ℝ) ≤ 3 * L := by linarith
    have hL3 : L ^ 3 ≤ C / 6 * u ^ (3 / 25 : ℝ) := by
      rw [← Real.rpow_natCast L 3]
      exact hx4'
    have hkey : 6 * (u ^ (22 / 25 : ℝ)) * L ^ 3 ≤ C * u := by
      calc 6 * (u ^ (22 / 25 : ℝ)) * L ^ 3
          ≤ 6 * (u ^ (22 / 25 : ℝ)) * (C / 6 * u ^ (3 / 25 : ℝ)) := by gcongr
        _ = C * (u ^ (22 / 25 : ℝ) * u ^ (3 / 25 : ℝ)) := by ring
        _ = C * u := by rw [← Real.rpow_add hxpos]; norm_num
    have hstep1 : ((Dlev x : ℕ) : ℝ) * (1 + Real.log ((Dlev x : ℕ) : ℝ)) ≤
        6 * (u ^ (22 / 25 : ℝ)) * L ^ 2 := by
      calc ((Dlev x : ℕ) : ℝ) * (1 + Real.log ((Dlev x : ℕ) : ℝ))
          ≤ (u ^ (22 / 25 : ℝ) * L + 1) * (3 * L) :=
            mul_le_mul hDle h1L (by positivity) (by positivity)
        _ ≤ (2 * u ^ (22 / 25 : ℝ) * L) * (3 * L) := by
            gcongr
            nlinarith
        _ = 6 * (u ^ (22 / 25 : ℝ)) * L ^ 2 := by ring
    calc ((Dlev x : ℕ) : ℝ) * (1 + Real.log ((Dlev x : ℕ) : ℝ))
        ≤ 6 * (u ^ (22 / 25 : ℝ)) * L ^ 2 := hstep1
      _ = 6 * (u ^ (22 / 25 : ℝ)) * L ^ 3 / L := by field_simp
      _ ≤ C * u / L := by
          rw [div_le_div_iff_of_pos_right hLp]
          linarith
  · -- log z ≤ 3 log x
    have hDpow : ((Dlev x : ℕ) : ℝ) ^ (1 / (11 / 5 : ℝ)) ≤
        2 * u ^ (2 / 5 : ℝ) * L ^ (5 / 11 : ℝ) := by
      calc ((Dlev x : ℕ) : ℝ) ^ (1 / (11 / 5 : ℝ))
          ≤ (2 * (u ^ (22 / 25 : ℝ) * L)) ^ (1 / (11 / 5 : ℝ)) := by
            refine Real.rpow_le_rpow hDpos.le ?_ (by norm_num)
            have : 1 ≤ u ^ (22 / 25 : ℝ) * L := by nlinarith
            linarith
        _ = (2 : ℝ) ^ (1 / (11 / 5 : ℝ)) * (u ^ (22 / 25 : ℝ) * L) ^ (1 / (11 / 5 : ℝ)) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ (1 / (11 / 5 : ℝ)) * (u ^ (2 / 5 : ℝ) * L ^ (5 / 11 : ℝ)) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hxpos.le]
            norm_num
        _ ≤ 2 * (u ^ (2 / 5 : ℝ) * L ^ (5 / 11 : ℝ)) := by
            have h2le : (2 : ℝ) ^ (1 / (11 / 5 : ℝ)) ≤ 2 := by
              have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
                (by norm_num : (1 / (11 / 5) : ℝ) ≤ 1)
              rwa [Real.rpow_one] at hh
            gcongr
        _ = 2 * u ^ (2 / 5 : ℝ) * L ^ (5 / 11 : ℝ) := by ring
    have hzle : ((zlev x : ℕ) : ℝ) ≤ 3 * u := by
      have h2 : 2 * u ^ (2 / 5 : ℝ) * L ^ (5 / 11 : ℝ) ≤ 2 * u := by
        calc 2 * u ^ (2 / 5 : ℝ) * L ^ (5 / 11 : ℝ)
            ≤ 2 * u ^ (2 / 5 : ℝ) * u ^ (3 / 5 : ℝ) := by gcongr
          _ = 2 * (u ^ (2 / 5 : ℝ) * u ^ (3 / 5 : ℝ)) := by ring
          _ = 2 * u := by rw [← Real.rpow_add hxpos]; norm_num
      linarith
    have hzpos : 0 < ((zlev x : ℕ) : ℝ) := by
      have : 0 < u ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hxpos _
      linarith [hstep, hzge]
    have hlogz : Real.log ((zlev x : ℕ) : ℝ) ≤ Real.log (3 * u) :=
      Real.log_le_log hzpos hzle
    rw [Real.log_mul (by norm_num) hxpos.ne'] at hlogz
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    linarith
  · -- x^(2/5) < z
    exact lt_of_lt_of_le hstep hzge

lemma nthRoot_le_rpow (x : ℕ) :
    ((Nat.nthRoot 5 (x ^ 2) : ℕ) : ℝ) ≤ (x : ℝ) ^ (2 / 5 : ℝ) := by
  have h := (Nat.pow_nthRoot_le_iff (n := 5) (a := x ^ 2)).mpr (Or.inl (by norm_num))
  have hR : ((Nat.nthRoot 5 (x ^ 2) : ℕ) : ℝ) ^ 5 ≤ (x : ℝ) ^ 2 := by exact_mod_cast h
  have hx : (x : ℝ) ^ 2 = ((x : ℝ) ^ (2 / 5 : ℝ)) ^ 5 := by
    rw [← Real.rpow_natCast ((x : ℝ) ^ (2 / 5 : ℝ)) 5, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hx] at hR
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hR

/-! ## The sifted set is contained in the target set -/

lemma filter_subset_target (x z : ℕ) (hz : Nat.nthRoot 5 (x ^ 2) < z) :
    (Ioc (x / 2) x).filter (fun k => Nat.Coprime (Pz z) (f k)) ⊆
      (Ioc (x / 2) x).filter (fun k => Nat.nthRoot 5 (x ^ 2) < (f k).minFac) := by
  intro k hk
  obtain ⟨hI, hcop⟩ := Finset.mem_filter.mp hk
  refine Finset.mem_filter.mpr ⟨hI, ?_⟩
  have hk1 : 1 ≤ k := by
    have := Finset.mem_Ioc.mp hI
    omega
  have hfk : f k ≠ 1 := by
    unfold f
    nlinarith
  by_contra hle
  have hmin : (f k).minFac ≤ Nat.nthRoot 5 (x ^ 2) := Nat.le_of_not_lt hle
  set p := (f k).minFac
  have hp : p.Prime := Nat.minFac_prime hfk
  have hpdvd : p ∣ f k := Nat.minFac_dvd (f k)
  have hplt : p < z := lt_of_le_of_lt hmin hz
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hpdvd
    have hodd : Odd (f k) := ⟨2 * k ^ 2, by unfold f; ring⟩
    have hmod : f k % 2 = 1 := by
      rcases hodd with ⟨m, hm⟩
      omega
    have := Nat.dvd_iff_mod_eq_zero.mp hpdvd
    omega
  have hp4 : p % 4 = 1 := by
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · exact absurd h hp2
      · exact h
    have hcases : p % 4 = 1 ∨ p % 4 = 3 := by
      have := Nat.mod_lt p (by omega : 0 < 4)
      omega
    rcases hcases with h1 | h3
    · exact h1
    · exact absurd hpdvd (not_dvd_f_of_mod_four_eq_three hp h3)
  have hmem : p ∈ splitBelow z := Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr hplt, hp, hp4⟩
  have hdiv : p ∣ Pz z := Finset.dvd_prod_of_mem _ hmem
  have hg : Nat.gcd (Pz z) (f k) = 1 := hcop
  have hgp : p ∣ Nat.gcd (Pz z) (f k) := Nat.dvd_gcd hdiv hpdvd
  rw [hg] at hgp
  exact hp.not_dvd_one hgp

/-! ## Main theorem -/

theorem main_lower {K : ℝ} (hK : 2 ≤ K)
    (hprod : ∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime ∧ p % 4 = 1) →
      ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
        (∀ p ∈ s, z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂) →
        (∏ p ∈ s, (1 - 2 / (p : ℝ))⁻¹) ≤
          Real.log z₂ / Real.log z₁ * (1 + K / Real.log z₁)) :
    ∃ c : ℝ, 0 < c ∧ ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
      c * (x : ℝ) / Real.log (x : ℝ) ≤
        ((((Ioc (x / 2) x).filter
          (fun k => Nat.nthRoot 5 (x ^ 2) < (f k).minFac)).card : ℕ) : ℝ) := by
  obtain ⟨c₀, hc₀, D₀, hfix⟩ := RoughFifthSieve.fixedLowerDensity hK
  let c₁ : ℝ := Real.log 2 / (1 + K / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK1 : 0 < 1 + K / Real.log 2 := by
    have : 0 ≤ K := by linarith
    positivity
  have hc₁ : 0 < c₁ := by
    dsimp [c₁]
    positivity
  refine ⟨c₀ * c₁ / 16, by positivity, ?_⟩
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    (eventually_facts (C := c₀ * c₁ / 16) (by positivity) (D₀ := D₀))
  refine ⟨max X 4, ?_⟩
  intro x hx
  have hxX : X ≤ x := le_trans (le_max_left _ _) hx
  have hx4 : 4 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hD₀, hz2, herr, hlogz, hzlev⟩ := hX x hxX
  have hlogx : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  let D := Dlev x
  let z := zlev x
  have hzD : z = ⌈((Dlev x : ℕ) : ℝ) ^ (1 / (11 / 5 : ℝ))⌉₊ := rfl
  have hmem : ∀ p ∈ (sieve x z).prodPrimes.primeFactors, p.Prime ∧ p % 4 = 1 := by
    intro p hp
    have hp' : p ∈ (Pz z).primeFactors := hp
    rw [Pz_primeFactors] at hp'
    exact ⟨(mem_splitBelow hp').1, (mem_splitBelow hp').2.1⟩
  have hnu : ∀ p ∈ (sieve x z).prodPrimes.primeFactors, (sieve x z).nu p = 2 / (p : ℝ) :=
    fun p hp => qnu_prime (hmem p hp).1 (hmem p hp).2
  have hall : ∀ p ∈ (sieve x z).prodPrimes.primeFactors, p < z := by
    intro p hp
    have hp' : p ∈ (Pz z).primeFactors := hp
    rw [Pz_primeFactors] at hp'
    exact (mem_splitBelow hp').2.2.1
  have hloc : HasDimensionOneLocalProductBound (sieve x z) K := by
    intro z₁ z₂ hz₁ hz₁₂
    have hb := hprod _ (fun p hp => hmem p (Finset.mem_filter.mp hp).1) z₁ z₂ hz₁ hz₁₂
      (fun p hp => (Finset.mem_filter.mp hp).2)
    rw [Finset.prod_congr rfl (fun p hp => by rw [hnu p (Finset.mem_filter.mp hp).1])]
    exact hb
  have hmain0 : c₀ * suzukiVProduct (sieve x z) ((zlev x : ℕ) : ℝ) ≤
      LinearSieve.lowerRosserSetDensitySum (sieve x z).nu (Dlev x)
        (suzukiSupportedBelow (sieve x z) (zlev x)) :=
    hfix (Dlev x) hD₀ (sieve x z) hloc hz2
  have hmain : c₀ * (∏ p ∈ (sieve x z).prodPrimes.primeFactors, (1 - (sieve x z).nu p)) ≤
      (sieve x z).mainSum (lowerRosserWeight (sieve x z).prodPrimes D) := by
    have hm := hmain0
    rw [suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt _
        (fun p hp => by exact_mod_cast hall p hp),
      ← mainSum_lowerRosserWeight_eq_suzukiLowerDensity_of_all_lt _ _ hall] at hm
    exact hm
  have hD2 : 2 ≤ D := by
    by_contra h
    have hD1 : D ≤ 1 := by omega
    have hpow : ((D : ℕ) : ℝ) ^ (1 / (11 / 5 : ℝ)) ≤ 1 := by
      have : ((D : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hD1
      calc ((D : ℕ) : ℝ) ^ (1 / (11 / 5 : ℝ)) ≤ (1 : ℝ) ^ (1 / (11 / 5 : ℝ)) :=
            Real.rpow_le_rpow (by positivity) this (by norm_num)
        _ = 1 := Real.one_rpow _
    have hlt : ((z : ℕ) : ℝ) < ((D : ℕ) : ℝ) ^ (1 / (11 / 5 : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity) _)
    have hlt2 : ((z : ℕ) : ℝ) < 2 := by linarith
    have hzlt2 : z < 2 := by exact_mod_cast hlt2
    omega
  have hDcert : ∀ p ∈ (sieve x z).prodPrimes.primeFactors, p < D := by
    intro p hp
    have h1 : (p : ℝ) < ((D : ℕ) : ℝ) ^ (1 / (11 / 5 : ℝ)) := by
      have := hall p hp
      have : (p : ℝ) < ((z : ℕ) : ℝ) := by exact_mod_cast this
      have h2 : ((z : ℕ) : ℝ) < ((D : ℕ) : ℝ) ^ (1 / (11 / 5 : ℝ)) + 1 :=
        Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity) _)
      have h3 : ((z : ℕ) : ℝ) = (⌈((D : ℕ) : ℝ) ^ (1 / (11 / 5 : ℝ))⌉₊ : ℝ) := rfl
      rw [h3] at h2
      have h4 : p < ⌈((D : ℕ) : ℝ) ^ (1 / (11 / 5 : ℝ))⌉₊ := by exact_mod_cast this
      exact (Nat.lt_ceil).mp h4
    have hD1 : 1 < ((D : ℕ) : ℝ) := by exact_mod_cast (show 1 < D by omega)
    have h5 : ((D : ℕ) : ℝ) ^ (1 / (11 / 5 : ℝ)) < ((D : ℕ) : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hD1 (by norm_num)
    rw [Real.rpow_one] at h5
    exact_mod_cast (lt_trans h1 h5)
  have hV : c₁ / Real.log ((z : ℕ) : ℝ) ≤
      ∏ p ∈ (sieve x z).prodPrimes.primeFactors, (1 - (sieve x z).nu p) := by
    have hzpos : 0 < ((z : ℕ) : ℝ) := by exact_mod_cast (show 0 < z by omega)
    have hlogzpos : 0 < Real.log ((z : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
    have hb := hprod ((sieve x z).prodPrimes.primeFactors) hmem 2 ((z : ℕ) : ℝ) (by norm_num)
      (by exact_mod_cast hz2)
      (fun p hp => ⟨by
        have := (mem_splitBelow (by rw [← Pz_primeFactors]; exact hp)).2.2.2
        have : (5 : ℝ) ≤ p := by exact_mod_cast this
        linarith, by exact_mod_cast hall p hp⟩)
    have hposfac : ∀ p ∈ (sieve x z).prodPrimes.primeFactors, 0 < 1 - 2 / (p : ℝ) := by
      intro p hp
      have h5 : (5 : ℝ) ≤ p := by
        have := (mem_splitBelow (by rw [← Pz_primeFactors]; exact hp)).2.2.2
        exact_mod_cast this
      have : 2 / (p : ℝ) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      linarith
    have hApos : 0 < ∏ p ∈ (sieve x z).prodPrimes.primeFactors, (1 - 2 / (p : ℝ)) :=
      Finset.prod_pos hposfac
    have hinv : (∏ p ∈ (sieve x z).prodPrimes.primeFactors, (1 - 2 / (p : ℝ)))⁻¹ ≤
        Real.log ((z : ℕ) : ℝ) / Real.log 2 * (1 + K / Real.log 2) := by
      rw [← Finset.prod_inv_distrib]
      exact hb
    have hfin' : (Real.log ((z : ℕ) : ℝ) / Real.log 2 * (1 + K / Real.log 2))⁻¹ ≤
        ∏ p ∈ (sieve x z).prodPrimes.primeFactors, (1 - 2 / (p : ℝ)) := by
      have := inv_anti₀ (by positivity) hinv
      rwa [inv_inv] at this
    calc c₁ / Real.log ((z : ℕ) : ℝ)
        = (Real.log ((z : ℕ) : ℝ) / Real.log 2 * (1 + K / Real.log 2))⁻¹ := by
          dsimp [c₁]
          field_simp
      _ ≤ ∏ p ∈ (sieve x z).prodPrimes.primeFactors, (1 - 2 / (p : ℝ)) := hfin'
      _ = ∏ p ∈ (sieve x z).prodPrimes.primeFactors, (1 - (sieve x z).nu p) :=
          Finset.prod_congr rfl (fun p hp => by rw [hnu p hp])
  have hfin := siftedSum_lower (x := x) (z := z) (D := D) (k := c₀) hDcert hmain
  have herr' : (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ (sieve x z).prodPrimes),
      |(sieve x z).rem d|) ≤ ((D : ℕ) : ℝ) * (1 + Real.log ((D : ℕ) : ℝ)) :=
    errSum_le x z D (by omega)
  have htotal : (sieve x z).totalMass = ((x - x / 2 : ℕ) : ℝ) := by
    change ((Ioc (x / 2) x).card : ℝ) = _
    rw [Nat.card_Ioc]
  have hlen : (x : ℝ) / 2 ≤ ((x - x / 2 : ℕ) : ℝ) := by
    have h1 : ((x / 2 : ℕ) : ℝ) ≤ (x : ℝ) / 2 := Nat.cast_div_le
    have h2 : ((x - x / 2 : ℕ) : ℝ) = (x : ℝ) - ((x / 2 : ℕ) : ℝ) := by
      have hle : x / 2 ≤ x := Nat.div_le_self x 2
      have hsum : (x - x / 2 : ℕ) + x / 2 = x := Nat.sub_add_cancel hle
      have hcast : (((x - x / 2 : ℕ) : ℝ) + ((x / 2 : ℕ) : ℝ)) = (x : ℝ) := by exact_mod_cast hsum
      linarith
    linarith
  have hV2 : c₁ / (3 * Real.log (x : ℝ)) ≤
      ∏ p ∈ (sieve x z).prodPrimes.primeFactors, (1 - (sieve x z).nu p) := by
    calc c₁ / (3 * Real.log (x : ℝ)) ≤ c₁ / Real.log ((z : ℕ) : ℝ) := by
          have hlogzpos : 0 < Real.log ((z : ℕ) : ℝ) :=
            Real.log_pos (by exact_mod_cast (show 1 < z by omega))
          exact div_le_div_of_nonneg_left hc₁.le hlogzpos hlogz
      _ ≤ _ := hV
  have hlow1 : (c₀ * c₁ / 6) * (x : ℝ) / Real.log (x : ℝ) ≤
      c₀ * ((x - x / 2 : ℕ) : ℝ) *
        (∏ p ∈ (sieve x z).prodPrimes.primeFactors, (1 - (sieve x z).nu p)) := by
    have h1 : (x : ℝ) / 2 * (c₁ / (3 * Real.log (x : ℝ))) ≤
        ((x - x / 2 : ℕ) : ℝ) *
          (∏ p ∈ (sieve x z).prodPrimes.primeFactors, (1 - (sieve x z).nu p)) :=
      mul_le_mul hlen hV2 (by positivity) (by positivity)
    calc (c₀ * c₁ / 6) * (x : ℝ) / Real.log (x : ℝ)
        = c₀ * ((x : ℝ) / 2 * (c₁ / (3 * Real.log (x : ℝ)))) := by field_simp; ring
      _ ≤ c₀ * (((x - x / 2 : ℕ) : ℝ) *
          (∏ p ∈ (sieve x z).prodPrimes.primeFactors, (1 - (sieve x z).nu p))) :=
          mul_le_mul_of_nonneg_left h1 hc₀.le
      _ = c₀ * ((x - x / 2 : ℕ) : ℝ) *
          (∏ p ∈ (sieve x z).prodPrimes.primeFactors, (1 - (sieve x z).nu p)) := by ring
  have hlow2 : (c₀ * c₁ / 16) * (x : ℝ) / Real.log (x : ℝ) ≤
      c₀ * ((x - x / 2 : ℕ) : ℝ) *
        (∏ p ∈ (sieve x z).prodPrimes.primeFactors, (1 - (sieve x z).nu p)) -
        ((D : ℕ) : ℝ) * (1 + Real.log ((D : ℕ) : ℝ)) := by
    have herr2 : ((D : ℕ) : ℝ) * (1 + Real.log ((D : ℕ) : ℝ)) ≤
        (c₀ * c₁ / 16) * (x : ℝ) / Real.log (x : ℝ) := herr
    have hrel2 : (c₀ * c₁ / 16) * (x : ℝ) / Real.log (x : ℝ) ≤
        (c₀ * c₁ / 6) * (x : ℝ) / Real.log (x : ℝ) -
          (c₀ * c₁ / 16) * (x : ℝ) / Real.log (x : ℝ) := by
      have hM : 0 ≤ (x : ℝ) / Real.log (x : ℝ) := div_nonneg (Nat.cast_nonneg x) hlogx.le
      have hcc : c₀ * c₁ / 16 ≤ c₀ * c₁ / 6 - c₀ * c₁ / 16 := by
        have : 0 ≤ c₀ * c₁ := by positivity
        linarith
      calc (c₀ * c₁ / 16) * (x : ℝ) / Real.log (x : ℝ)
          = (c₀ * c₁ / 16) * ((x : ℝ) / Real.log (x : ℝ)) := by ring
        _ ≤ (c₀ * c₁ / 6 - c₀ * c₁ / 16) * ((x : ℝ) / Real.log (x : ℝ)) :=
            mul_le_mul_of_nonneg_right hcc hM
        _ = (c₀ * c₁ / 6) * (x : ℝ) / Real.log (x : ℝ) -
              (c₀ * c₁ / 16) * (x : ℝ) / Real.log (x : ℝ) := by ring
    linarith
  have hcard_le : ((((Ioc (x / 2) x).filter (fun k => Nat.Coprime (Pz z) (f k))).card : ℕ) : ℝ) ≤
      ((((Ioc (x / 2) x).filter
        (fun k => Nat.nthRoot 5 (x ^ 2) < (f k).minFac)).card : ℕ) : ℝ) := by
    have hsub := filter_subset_target x z (by
      have h1 : ((Nat.nthRoot 5 (x ^ 2) : ℕ) : ℝ) ≤ (x : ℝ) ^ (2 / 5 : ℝ) := nthRoot_le_rpow x
      have h2 : (x : ℝ) ^ (2 / 5 : ℝ) < ((z : ℕ) : ℝ) := hzlev
      have h3 : ((Nat.nthRoot 5 (x ^ 2) : ℕ) : ℝ) < ((z : ℕ) : ℝ) := lt_of_le_of_lt h1 h2
      exact_mod_cast h3)
    exact_mod_cast Finset.card_le_card hsub
  calc (c₀ * c₁ / 16) * (x : ℝ) / Real.log (x : ℝ)
      ≤ c₀ * (sieve x z).totalMass *
          (∏ p ∈ (sieve x z).prodPrimes.primeFactors, (1 - (sieve x z).nu p)) -
          ((D : ℕ) : ℝ) * (1 + Real.log ((D : ℕ) : ℝ)) := by
        rw [htotal]
        exact hlow2
    _ ≤ c₀ * (sieve x z).totalMass *
          (∏ p ∈ (sieve x z).prodPrimes.primeFactors, (1 - (sieve x z).nu p)) -
          (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ (sieve x z).prodPrimes),
            |(sieve x z).rem d|) := by
        gcongr
    _ ≤ (sieve x z).siftedSum := hfin
    _ = ((((Ioc (x / 2) x).filter (fun k => Nat.Coprime (Pz z) (f k))).card : ℕ) : ℝ) :=
        siftedSum_eq x z
    _ ≤ _ := hcard_le

end DMain

end Conjectures.Cuts.Task265b2a5865d8b2cdaff35858_aux

theorem Conjectures.Cuts.Task265b2a5865d8b2cdaff35858 :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → x1 * ↑x3 / Real.log ↑x3 ≤ ↑{x5 ∈ Finset.Ioc (x3 / (2 : ℕ)) x3 | Nat.nthRoot (5 : ℕ) (x3 ^ (2 : ℕ)) < ((4 : ℕ) * x5 ^ (2 : ℕ) + (1 : ℕ)).minFac}.card := by
  obtain ⟨K, hK, hprod⟩ :=
    Conjectures.Cuts.Task265b2a5865d8b2cdaff35858_aux.CProduct.split_interval_product
  obtain ⟨c, hc, X, hX⟩ :=
    Conjectures.Cuts.Task265b2a5865d8b2cdaff35858_aux.DMain.main_lower hK hprod
  exact ⟨c, hc, X, fun x hx => hX x hx⟩
