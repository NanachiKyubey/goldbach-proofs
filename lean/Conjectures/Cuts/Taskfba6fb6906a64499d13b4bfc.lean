import Mathlib
import Conjectures.Goldbach.FiniteMajorSincMass
import Conjectures.Goldbach.MajorArcAbelApproximation
import Conjectures.Goldbach.FiniteMajorRescaledIntervalKernel

namespace SincLower

open MeasureTheory Set Filter
open scoped Topology

private noncomputable def f (t : ℝ) := Real.sinc (Real.pi * t) ^ 2

private theorem continuous_f : Continuous f := by
  unfold f
  fun_prop

private theorem periodicMass (a : ℝ) :
    (∫ t in a..(a + 1), Real.sin (Real.pi * t) ^ 2) = 1/2 := by
  have hv := intervalIntegral.integral_comp_mul_left (a := a) (b := a+1)
    (fun u : ℝ => Real.sin u ^ 2) Real.pi_ne_zero
  rw [integral_sin_sq] at hv
  simp only [smul_eq_mul, mul_add, mul_one, Real.sin_add_pi, Real.cos_add_pi] at hv
  rw [hv]
  field_simp [Real.pi_ne_zero]
  ring

private theorem slab (a : ℝ) (ha : 0 < a) :
    1/(a+1) - 1/(a+2) ≤ 20 * ∫ t in a..(a+1), f t := by
  have hc : Continuous (fun t : ℝ => Real.sin (Real.pi*t)^2) := by fun_prop
  have hp : Real.pi^2 ≤ 10 := by
    have hh := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
    linarith
  have hmono : (∫ t in a..(a+1), Real.sin (Real.pi*t)^2) ≤
      ∫ t in a..(a+1), (10*(a+1)^2)*f t := by
    apply intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable ..)
      ((continuous_const.mul continuous_f).intervalIntegrable ..)
    intro t ht
    have htpos := ha.trans_le ht.1
    have hden : (Real.pi*t)^2 ≤ 10*(a+1)^2 := by
      rw [mul_pow]
      exact mul_le_mul hp (pow_le_pow_left₀ htpos.le ht.2 2) (sq_nonneg _) (by norm_num)
    have fit := mul_le_mul_of_nonneg_right hden (sq_nonneg (Real.sinc (Real.pi*t)))
    have hz : Real.pi*t ≠ 0 := mul_ne_zero Real.pi_ne_zero htpos.ne'
    have heq : (Real.pi*t)^2 * (Real.sinc (Real.pi*t))^2 = Real.sin (Real.pi*t)^2 := by
      rw [Real.sinc_of_ne_zero hz]
      field_simp
    rw [heq] at fit
    exact fit
  rw [periodicMass, intervalIntegral.integral_const_mul] at hmono
  have ha1 : 0 < a+1 := by linarith
  have ha2 : 0 < a+2 := by linarith
  calc
    _ ≤ 1/(a+1)^2 := by
      field_simp [ne_of_gt ha1, ne_of_gt ha2]
      nlinarith
    _ ≤ _ := (div_le_iff₀ (sq_pos_of_pos ha1)).mpr (by nlinarith only [hmono])

private theorem finiteSlabs (h : ℝ) (hh : 0 < h) (J : ℕ) :
    1/(h+1) - 1/(h + (J:ℝ) + 1) ≤ 20 * ∫ t in h..(h + (J:ℝ)), f t := by
  induction J with
  | zero => simp
  | succ j ih =>
    have hstep := slab (h + (j:ℝ)) (by positivity)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (a := h) (b := h + (j:ℝ)) (c := h + (j:ℝ) + 1)
      (μ := volume) (continuous_f.intervalIntegrable ..) (continuous_f.intervalIntegrable ..)
    rw [Nat.cast_succ, ← add_assoc]
    rw [show h + (j:ℝ) + 1 + 1 = h + (j:ℝ) + 2 by ring]
    linarith only [ih, hstep, hadd]

private theorem tailsFit (h R : ℝ) (hR : 0 < R) :
    2 * (∫ t in h..R, f t) ≤ 1 - ∫ t in (-h)..h, f t := by
  have hr : (∫ t in (-R)..(-h), f t) = ∫ t in h..R, f t := by
    rw [← intervalIntegral.integral_comp_neg]
    exact intervalIntegral.integral_congr fun t _ =>
      Conjectures.Goldbach.FiniteMajorSincMass_aux.sinc_sq_even t
  have hfirst := intervalIntegral.integral_add_adjacent_intervals
    (a := -R) (b := -h) (c := h) (μ := volume)
    (continuous_f.intervalIntegrable ..) (continuous_f.intervalIntegrable ..)
  have hlast := intervalIntegral.integral_add_adjacent_intervals
    (a := -R) (b := h) (c := R) (μ := volume)
    (continuous_f.intervalIntegrable ..) (continuous_f.intervalIntegrable ..)
  have htotal : (∫ t in (-R)..R, f t) ≤ 1 :=
    (Conjectures.Goldbach.FiniteMajorSincMass R hR).2.1
  linarith only [hr, hfirst, hlast, htotal]

theorem tail (h : ℝ) (hh : 0 < h) :
    1/(10*(h+1)) ≤ 1 - ∫ t in (-h)..h, Real.sinc (Real.pi*t)^2 := by
  have hfinite (j : ℕ) : (1/(h+1) - 1/(h+(j:ℝ)+1))/10 ≤
      1 - ∫ t in (-h)..h, f t := by
    linarith only [finiteSlabs h hh j, tailsFit h (h+(j:ℝ)) (by positivity)]
  have htop : Tendsto (fun j : ℕ => h + (j:ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => by linarith : ∀ j : ℕ, (j:ℝ) ≤ h + (j:ℝ) + 1)
      tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun j : ℕ => 1 / (h+(j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  have ht := (tendsto_const_nhds (x := 1/(h+1))).sub hzero
  have hb := le_of_tendsto (ht.div_const 10) (Eventually.of_forall hfinite)
  simpa only [f, sub_zero, div_div, mul_comm (h+1) 10] using hb

end SincLower

/- The endpoint certification and gcd reduction are adapted from 26day,
   FiniteMajorSignedKernelTable, commit a12a604a7b17b69c125d4928f633b3215b74799a. -/
namespace FiniteKernelWeights

private def ram (q t : ℕ) : ℤ :=
  ∑ d ∈ q.divisors.filter (fun d => d ∣ t), (d : ℤ) * ArithmeticFunction.moebius (q/d)
private def coef (q t : ℕ) : ℚ :=
  (ArithmeticFunction.moebius q : ℚ)^2 / (q.totient : ℚ)^2 * (ram q t : ℚ)
private def leftEnd (q : ℕ) : ℚ := if q ∣ 30 then ((q : ℚ)/(105+q) - (q : ℚ)/(105+100001*q))/10 else 0
private def rightEnd (q : ℕ) : ℚ := 2*(q : ℚ)/(9*105)
/- Entries are lower bounds in billionths. For each modulus we check both endpoints
   of the permitted weight interval, for every possible gcd of that modulus with n. -/
private def table : List ℤ := [0, 942397, 1868159, 1388389, 0, 1136113, 2702202, -411523, 0, 0, 2173663, -232805, 0, -191065, -823046, 1562375, 0, -140543, 0, -124111, 0, -617284, -465609, -100573, 0, 0, -382129, 0, 0, -78286, 2777652, -72899, 0, -349207, -281085, -514404, 0, -60422, -248221, -286597, 0, -54233, -1234568, -51591, 0, 0, -201146, -47009, 0, 0, 0, -210814, 0, -41483, 0, -291006, 0, -186166, -156571, -37119, 0, -35862, -145797, 0, 0, -238831, -698413, -32553, 0, -150860, -1028807, -30667, 0, -29803, -120844, 0, 0, -452675, -573193, -27482, 0, 0, -108466, -26125, 0, -175678, -103181, -117428, 0, -24324, 0, -445817, 0, -109348, -94018, -155138, 0, -22276, 0, 0, 0, -21376, -421627, -20953, 0, -771605]
private def minorant (q : ℕ) : ℚ := (table.getD q 0 : ℚ) / 1000000000
private def Certified (q : ℕ) : Prop := ∀ t ∈ q.divisors, q.gcd 30 ∣ t →
  minorant q ≤ coef q t * leftEnd q ∧ minorant q ≤ coef q t * rightEnd q
private instance (q : ℕ) : Decidable (Certified q) := inferInstanceAs (Decidable (∀ t ∈ q.divisors, q.gcd 30 ∣ t →
  minorant q ≤ coef q t * leftEnd q ∧ minorant q ≤ coef q t * rightEnd q))
private theorem cert1 : Certified 1 := by decide +kernel
private theorem cert2 : Certified 2 := by decide +kernel
private theorem cert3 : Certified 3 := by decide +kernel
private theorem cert4 : Certified 4 := by decide +kernel
private theorem cert5 : Certified 5 := by decide +kernel
private theorem cert6 : Certified 6 := by decide +kernel
private theorem cert7 : Certified 7 := by decide +kernel
private theorem cert8 : Certified 8 := by decide +kernel
private theorem cert9 : Certified 9 := by decide +kernel
private theorem cert10 : Certified 10 := by decide +kernel
private theorem cert11 : Certified 11 := by decide +kernel
private theorem cert12 : Certified 12 := by decide +kernel
private theorem cert13 : Certified 13 := by decide +kernel
private theorem cert14 : Certified 14 := by decide +kernel
private theorem cert15 : Certified 15 := by decide +kernel
private theorem cert16 : Certified 16 := by decide +kernel
private theorem cert17 : Certified 17 := by decide +kernel
private theorem cert18 : Certified 18 := by decide +kernel
private theorem cert19 : Certified 19 := by decide +kernel
private theorem cert20 : Certified 20 := by decide +kernel
private theorem cert21 : Certified 21 := by decide +kernel
private theorem cert22 : Certified 22 := by decide +kernel
private theorem cert23 : Certified 23 := by decide +kernel
private theorem cert24 : Certified 24 := by decide +kernel
private theorem cert25 : Certified 25 := by decide +kernel
private theorem cert26 : Certified 26 := by decide +kernel
private theorem cert27 : Certified 27 := by decide +kernel
private theorem cert28 : Certified 28 := by decide +kernel
private theorem cert29 : Certified 29 := by decide +kernel
private theorem cert30 : Certified 30 := by decide +kernel
private theorem cert31 : Certified 31 := by decide +kernel
private theorem cert32 : Certified 32 := by decide +kernel
private theorem cert33 : Certified 33 := by decide +kernel
private theorem cert34 : Certified 34 := by decide +kernel
private theorem cert35 : Certified 35 := by decide +kernel
private theorem cert36 : Certified 36 := by decide +kernel
private theorem cert37 : Certified 37 := by decide +kernel
private theorem cert38 : Certified 38 := by decide +kernel
private theorem cert39 : Certified 39 := by decide +kernel
private theorem cert40 : Certified 40 := by decide +kernel
private theorem cert41 : Certified 41 := by decide +kernel
private theorem cert42 : Certified 42 := by decide +kernel
private theorem cert43 : Certified 43 := by decide +kernel
private theorem cert44 : Certified 44 := by decide +kernel
private theorem cert45 : Certified 45 := by decide +kernel
private theorem cert46 : Certified 46 := by decide +kernel
private theorem cert47 : Certified 47 := by decide +kernel
private theorem cert48 : Certified 48 := by decide +kernel
private theorem cert49 : Certified 49 := by decide +kernel
private theorem cert50 : Certified 50 := by decide +kernel
private theorem cert51 : Certified 51 := by decide +kernel
private theorem cert52 : Certified 52 := by decide +kernel
private theorem cert53 : Certified 53 := by decide +kernel
private theorem cert54 : Certified 54 := by decide +kernel
private theorem cert55 : Certified 55 := by decide +kernel
private theorem cert56 : Certified 56 := by decide +kernel
private theorem cert57 : Certified 57 := by decide +kernel
private theorem cert58 : Certified 58 := by decide +kernel
private theorem cert59 : Certified 59 := by decide +kernel
private theorem cert60 : Certified 60 := by decide +kernel
private theorem cert61 : Certified 61 := by decide +kernel
private theorem cert62 : Certified 62 := by decide +kernel
private theorem cert63 : Certified 63 := by decide +kernel
private theorem cert64 : Certified 64 := by decide +kernel
private theorem cert65 : Certified 65 := by decide +kernel
private theorem cert66 : Certified 66 := by decide +kernel
private theorem cert67 : Certified 67 := by decide +kernel
private theorem cert68 : Certified 68 := by decide +kernel
private theorem cert69 : Certified 69 := by decide +kernel
private theorem cert70 : Certified 70 := by decide +kernel
private theorem cert71 : Certified 71 := by decide +kernel
private theorem cert72 : Certified 72 := by decide +kernel
private theorem cert73 : Certified 73 := by decide +kernel
private theorem cert74 : Certified 74 := by decide +kernel
private theorem cert75 : Certified 75 := by decide +kernel
private theorem cert76 : Certified 76 := by decide +kernel
private theorem cert77 : Certified 77 := by decide +kernel
private theorem cert78 : Certified 78 := by decide +kernel
private theorem cert79 : Certified 79 := by decide +kernel
private theorem cert80 : Certified 80 := by decide +kernel
private theorem cert81 : Certified 81 := by decide +kernel
private theorem cert82 : Certified 82 := by decide +kernel
private theorem cert83 : Certified 83 := by decide +kernel
private theorem cert84 : Certified 84 := by decide +kernel
private theorem cert85 : Certified 85 := by decide +kernel
private theorem cert86 : Certified 86 := by decide +kernel
private theorem cert87 : Certified 87 := by decide +kernel
private theorem cert88 : Certified 88 := by decide +kernel
private theorem cert89 : Certified 89 := by decide +kernel
private theorem cert90 : Certified 90 := by decide +kernel
private theorem cert91 : Certified 91 := by decide +kernel
private theorem cert92 : Certified 92 := by decide +kernel
private theorem cert93 : Certified 93 := by decide +kernel
private theorem cert94 : Certified 94 := by decide +kernel
private theorem cert95 : Certified 95 := by decide +kernel
private theorem cert96 : Certified 96 := by decide +kernel
private theorem cert97 : Certified 97 := by decide +kernel
private theorem cert98 : Certified 98 := by decide +kernel
private theorem cert99 : Certified 99 := by decide +kernel
private theorem cert100 : Certified 100 := by decide +kernel
private theorem cert101 : Certified 101 := by decide +kernel
private theorem cert102 : Certified 102 := by decide +kernel
private theorem cert103 : Certified 103 := by decide +kernel
private theorem cert104 : Certified 104 := by decide +kernel
private theorem cert105 : Certified 105 := by decide +kernel
private theorem lowerTable : (1/3000 : ℚ) < ∑ q ∈ Finset.Icc 1 105, minorant q := by decide +kernel

private theorem certified {q : ℕ} (hq : q ∈ Finset.Icc 1 105) : Certified q := by
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hq
  interval_cases q
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8
  · exact cert9
  · exact cert10
  · exact cert11
  · exact cert12
  · exact cert13
  · exact cert14
  · exact cert15
  · exact cert16
  · exact cert17
  · exact cert18
  · exact cert19
  · exact cert20
  · exact cert21
  · exact cert22
  · exact cert23
  · exact cert24
  · exact cert25
  · exact cert26
  · exact cert27
  · exact cert28
  · exact cert29
  · exact cert30
  · exact cert31
  · exact cert32
  · exact cert33
  · exact cert34
  · exact cert35
  · exact cert36
  · exact cert37
  · exact cert38
  · exact cert39
  · exact cert40
  · exact cert41
  · exact cert42
  · exact cert43
  · exact cert44
  · exact cert45
  · exact cert46
  · exact cert47
  · exact cert48
  · exact cert49
  · exact cert50
  · exact cert51
  · exact cert52
  · exact cert53
  · exact cert54
  · exact cert55
  · exact cert56
  · exact cert57
  · exact cert58
  · exact cert59
  · exact cert60
  · exact cert61
  · exact cert62
  · exact cert63
  · exact cert64
  · exact cert65
  · exact cert66
  · exact cert67
  · exact cert68
  · exact cert69
  · exact cert70
  · exact cert71
  · exact cert72
  · exact cert73
  · exact cert74
  · exact cert75
  · exact cert76
  · exact cert77
  · exact cert78
  · exact cert79
  · exact cert80
  · exact cert81
  · exact cert82
  · exact cert83
  · exact cert84
  · exact cert85
  · exact cert86
  · exact cert87
  · exact cert88
  · exact cert89
  · exact cert90
  · exact cert91
  · exact cert92
  · exact cert93
  · exact cert94
  · exact cert95
  · exact cert96
  · exact cert97
  · exact cert98
  · exact cert99
  · exact cert100
  · exact cert101
  · exact cert102
  · exact cert103
  · exact cert104
  · exact cert105

set_option maxRecDepth 4096 in
theorem lower_bound : let R := fun (q n : ℕ) => ∑ d ∈ q.divisors.filter (fun d => d ∣ n), (d:ℝ)*(ArithmeticFunction.moebius (q/d):ℝ); ∀ (n : ℕ) (K : ℕ → ℝ), 30 ∣ n → (∀ q ∈ Finset.Icc (1:ℕ) 105, 0≤K q ∧ K q≤2*(q:ℝ)/(9*105)) → (∀ q ∈ Finset.Icc (1:ℕ) 105, q ∣ 30 → ((q:ℝ)/(105+q) - (q:ℝ)/(105+100001*q))/10≤K q) → (1/3000:ℝ) < ∑ q ∈ Finset.Icc (1:ℕ) 105, (ArithmeticFunction.moebius q:ℝ)^2/(Nat.totient q:ℝ)^2*R q n*K q := by
  classical
  dsimp only
  intro n K hn hK hleft
  have total : (1/3000 : ℝ) < ∑ q ∈ Finset.Icc 1 105, (minorant q : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_sum] using (Rat.cast_lt (K := ℝ)).mpr lowerTable
  apply total.trans_le
  apply Finset.sum_le_sum
  intro q hq
  let t := q.gcd n
  have qpos : 0 < q := (Finset.mem_Icc.mp hq).1
  have ht : t ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, qpos.ne'⟩
  have hgt : q.gcd 30 ∣ t := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right q 30).trans hn)
  obtain ⟨hlo,hhi⟩ := certified hq t ht hgt
  have realLo : (minorant q : ℝ) ≤ (coef q t : ℝ) * (leftEnd q : ℝ) := by exact_mod_cast hlo
  have realHi : (minorant q : ℝ) ≤ (coef q t : ℝ) * (rightEnd q : ℝ) := by exact_mod_cast hhi
  have lowK : (leftEnd q : ℝ) ≤ K q := by
    by_cases hd : q ∣ 30
    · simpa [leftEnd,hd] using hleft q hq hd
    · simpa [leftEnd,hd] using (hK q hq).1
  have highK : K q ≤ (rightEnd q : ℝ) := by
    simpa [rightEnd] using (hK q hq).2
  have mid : (minorant q : ℝ) ≤ (coef q t : ℝ) * K q := by
    by_cases hc : 0 ≤ (coef q t : ℝ)
    · exact realLo.trans (mul_le_mul_of_nonneg_left lowK hc)
    · exact realHi.trans (mul_le_mul_of_nonpos_left highK (le_of_not_ge hc))
  have filterEq : q.divisors.filter (fun d => d ∣ t) = q.divisors.filter (fun d => d ∣ n) := by
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hd,hdt⟩; exact ⟨hd,hdt.trans (Nat.gcd_dvd_right q n)⟩
    · rintro ⟨hd,hdn⟩; exact ⟨hd,Nat.dvd_gcd (Nat.mem_divisors.mp hd).1 hdn⟩
  simpa [coef, ram, filterEq] using mid

end FiniteKernelWeights

/- Finite model expansion and error summation adapted from guo-xiao-yan's
Conjectures.Goldbach.FiniteMajorFixedModelBounds, commit 286f15284cf20213fe71010800b78f25c68dceb5. The Ramanujan identity
and the Riemann-sum kernel estimate are invoked from their public modules. -/
namespace RoundModel

open Finset MeasureTheory intervalIntegral

private noncomputable abbrev phase := abelE
private noncomputable abbrev polysum := abelK

noncomputable def coef (q : ℕ) : ℝ :=
  (ArithmeticFunction.moebius q : ℝ)^2 / (Nat.totient q : ℝ)^2

noncomputable def ram (q n : ℕ) : ℝ :=
  ∑ d ∈ q.divisors.filter (fun d => d ∣ n), (d:ℝ) * (ArithmeticFunction.moebius (q/d) : ℝ)

noncomputable def K (q : ℕ) : ℝ :=
  intervalIntegral (fun t : ℝ => Real.sinc (Real.pi*t)^2) (-(105/(q:ℝ))) (105/(q:ℝ)) MeasureTheory.volume


private theorem cc_nonneg (q : ℕ) : 0 ≤ coef q := by unfold coef; positivity

private theorem cc_le_one (q : ℕ) (hq : 0 < q) : coef q ≤ 1 := by
  unfold coef
  have h1 : (1:ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have h2 : (ArithmeticFunction.moebius q : ℝ)^2 ≤ 1 := by
    have := ArithmeticFunction.abs_moebius_le_one (n := q)
    have h3 : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by exact_mod_cast this
    nlinarith [abs_nonneg (ArithmeticFunction.moebius q : ℝ), sq_abs (ArithmeticFunction.moebius q : ℝ)]
  rw [div_le_one (by positivity)]
  nlinarith

private theorem cc_cast (q : ℕ) : ((coef q : ℝ) : ℂ) =
    ((ArithmeticFunction.moebius q:ℤ):ℂ)/(Nat.totient q:ℂ) * (((ArithmeticFunction.moebius q:ℤ):ℂ)/(Nat.totient q:ℂ)) := by
  unfold coef
  push_cast
  ring

private theorem M_sq (n q : ℕ) (β : ℝ) :
    (((ArithmeticFunction.moebius q:ℤ):ℂ)/(Nat.totient q:ℂ)*polysum n β)^2 =
      ((coef q : ℝ) : ℂ) * (polysum n β)^2 := by
  rw [cc_cast]; ring

private theorem phase_neg_conj (x : ℝ) : phase (-x) = (starRingEnd ℂ) (phase x) := by
  unfold phase abelE
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

private theorem phase_split (n a q : ℕ) (β : ℝ) :
    phase (-(n:ℝ)*((a:ℝ)/q+β)) = phase (-((n:ℝ)*(a:ℝ)/q)) * phase (-(n:ℝ)*β) := by
  rw [← class_split_aux_abelE_add]
  congr 1
  ring


private theorem ram_pos (n q : ℕ) (hq : 0 < q) :
    ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), phase ((n:ℝ)*(a:ℝ)/q) = ((ram q n : ℝ) : ℂ) := by
  rw [class_split_aux_ramanujan_divisor_formula q n hq, ← sum_filter]
  unfold ram
  push_cast
  rfl

theorem ram_real (n q : ℕ) (hq : 0 < q) :
    ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), phase (-((n:ℝ)*(a:ℝ)/q)) = ((ram q n : ℝ) : ℂ) := by
  simp_rw [phase_neg_conj]
  rw [← map_sum, ram_pos n q hq, Complex.conj_ofReal]

private theorem Rr_abs (n q : ℕ) (hq : 0 < q) : |ram q n| ≤ q := by
  have h := congrArg (fun z : ℂ => ‖z‖) (ram_real n q hq)
  simp only [Complex.norm_real, Real.norm_eq_abs] at h
  rw [← h]
  refine (norm_sum_le _ _).trans ?_
  simp only [class_split_aux_norm_abelE, sum_const, nsmul_eq_mul, mul_one]
  have : (((range q).filter (fun a => Nat.Coprime a q)).card : ℝ) ≤ q := by
    exact_mod_cast (card_filter_le _ _).trans (by simp)
  exact this

private theorem gb_inner_sum (n q : ℕ) (hq : 0 < q) (h : ℝ) :
    ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      (intervalIntegral (fun β : ℝ => (((ArithmeticFunction.moebius q:ℤ):ℂ)/(Nat.totient q:ℂ)*polysum n β)^2 *
          phase (-(n:ℝ)*((a:ℝ)/q+β))) (-h) h MeasureTheory.volume).re
    = coef q * ram q n * (intervalIntegral (fun β : ℝ => polysum n β^2 * phase (-(n:ℝ)*β)) (-h) h MeasureTheory.volume).re := by
  have step : ∀ a : ℕ, intervalIntegral (fun β : ℝ => (((ArithmeticFunction.moebius q:ℤ):ℂ)/(Nat.totient q:ℂ)*polysum n β)^2 *
          phase (-(n:ℝ)*((a:ℝ)/q+β))) (-h) h MeasureTheory.volume =
      ((coef q : ℝ) : ℂ) * phase (-((n:ℝ)*(a:ℝ)/q)) *
        intervalIntegral (fun β : ℝ => polysum n β^2 * phase (-(n:ℝ)*β)) (-h) h MeasureTheory.volume := by
    intro a
    rw [mul_assoc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro β _
    simp only
    rw [M_sq, phase_split]
    ring
  simp_rw [step]
  rw [← Complex.re_sum, ← Finset.sum_mul, ← Finset.mul_sum, ram_real n q hq, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul]

private theorem kern_re (n : ℕ) (h : ℝ) (hn : 0 < n) (hh : 0 ≤ h) :
    |(intervalIntegral (fun β : ℝ => polysum n β^2 * phase (-(n:ℝ)*β)) (-(h/n)) (h/n) MeasureTheory.volume).re / n -
      intervalIntegral (fun t : ℝ => Real.sinc (Real.pi*t)^2) (-h) h MeasureTheory.volume| ≤ 4*Real.pi*h^2/n :=
  (Conjectures.Goldbach.FiniteMajorRescaledIntervalKernel n h hn hh).2.1

private theorem err_le (q n : ℕ) (hq : 1 ≤ q) :
    4*Real.pi*(105/(q:ℝ))^2/n ≤ 16*105^2/n := by
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (105/(q:ℝ)) ≤ 105 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h0 : 0 ≤ (105/(q:ℝ)) := by positivity
  have h2 : (105/(q:ℝ))^2 ≤ 105^2 := by gcongr
  have h3 : 4*Real.pi*(105/(q:ℝ))^2 ≤ 16*105^2 := by
    nlinarith [Real.pi_lt_four, Real.pi_pos, sq_nonneg (105/(q:ℝ))]
  exact div_le_div_of_nonneg_right h3 (Nat.cast_nonneg n)

private theorem eps_small (n : ℕ) (hn : 4000000000000000000 ≤ n) : 16*105^2/(n:ℝ) ≤ 1/10^9 := by
  have hnR : (4000000000000000000:ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ (by linarith)]
  nlinarith

private theorem H_eq (q n : ℕ) : (105:ℝ)/((q:ℝ)*(n:ℝ)) = (105/(q:ℝ))/(n:ℝ) := by
  rw [div_div]

noncomputable def modelC (n : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 105, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    (intervalIntegral (fun β : ℝ => (((ArithmeticFunction.moebius q:ℤ):ℂ)/(Nat.totient q:ℂ)*polysum n β)^2 *
      phase (-(n:ℝ)*((a:ℝ)/q+β))) (-((105:ℝ)/((q:ℝ)*(n:ℝ)))) ((105:ℝ)/((q:ℝ)*(n:ℝ))) volume).re

noncomputable def modelT (n : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 105, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    ((ArithmeticFunction.moebius q : ℝ)/(Nat.totient q : ℝ))^2 *
      Real.cos (2*Real.pi*((n : ℝ)*a/q))

theorem modelT_eq (n : ℕ) :
    modelT n = ∑ q ∈ Icc 1 105, coef q * ram q n := by
  unfold modelT
  apply sum_congr rfl
  intro q hq
  rw [← mul_sum, div_pow]
  have hr := congrArg Complex.re (ram_pos n q (mem_Icc.mp hq).1)
  rw [Complex.re_sum] at hr
  simpa only [coef, phase, abelE, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re] using
    congrArg (fun z : ℝ => coef q * z) hr

private noncomputable def ee (n q : ℕ) : ℝ := (intervalIntegral (fun β : ℝ => polysum n β^2 * phase (-(n:ℝ)*β)) (-((105:ℝ)/((q:ℝ)*(n:ℝ)))) ((105:ℝ)/((q:ℝ)*(n:ℝ))) MeasureTheory.volume).re / n - K q

private theorem hebound (n : ℕ) (hn : 4000000000000000000 ≤ n) (q : ℕ)
    (hq : q ∈ Icc 1 105) : |ee n q| ≤ 1/10^9 := by
  have hq1 := (mem_Icc.mp hq).1
  have hqp : (0 : ℝ) < q := by exact_mod_cast hq1
  have hk := kern_re n (105/(q:ℝ)) (by omega) (by positivity)
  rw [← H_eq] at hk
  exact (hk.trans (err_le q n hq1)).trans (eps_small n hn)

private theorem normalize (N v k c r : ℝ) (hp : N ≠ 0) :
    c*r*v = N*(c*r*k) + N*(c*r*(v/N-k)) := by field_simp; ring

private noncomputable def piece (n q : ℕ) : ℝ :=
  ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
    (intervalIntegral (fun β : ℝ => (((ArithmeticFunction.moebius q:ℤ):ℂ)/(Nat.totient q:ℂ)*polysum n β)^2 *
      phase (-(n:ℝ)*((a:ℝ)/q+β))) (-((105:ℝ)/((q:ℝ)*(n:ℝ)))) ((105:ℝ)/((q:ℝ)*(n:ℝ))) volume).re

private theorem term_eq (n q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    piece n q = n * (coef q * ram q n * K q) + n * (coef q * ram q n * ee n q) := by
  unfold piece
  rw [gb_inner_sum n q hq]
  exact normalize (n:ℝ) _ _ _ _ (by exact_mod_cast hn.ne')

private theorem totalError (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    |∑ q ∈ Finset.Icc (1:ℕ) 105, coef q * ram q n * ee n q| ≤ 1/10^4 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ q ∈ Finset.Icc (1:ℕ) 105, |coef q * ram q n * ee n q| ≤ 105 * (1/10^9) := by
    intro q hq
    have hqp : 0 < q := (mem_Icc.mp hq).1
    have hq105 : (q:ℝ) ≤ 105 := by exact_mod_cast (mem_Icc.mp hq).2
    rw [abs_mul, abs_mul, abs_of_nonneg (cc_nonneg q)]
    have h1 := cc_le_one q hqp
    have h2 : |ram q n| ≤ 105 := (Rr_abs n q hqp).trans hq105
    have h3 := hebound n hn q hq
    have h4 : |ram q n| * |ee n q| ≤ 105 * (1/10^9) :=
      mul_le_mul h2 h3 (abs_nonneg _) (by norm_num)
    calc coef q * |ram q n| * |ee n q| = coef q * (|ram q n| * |ee n q|) := by ring
      _ ≤ 1 * (105 * (1/10^9)) := mul_le_mul h1 h4 (by positivity) (by norm_num)
      _ = _ := one_mul _
  refine (Finset.sum_le_sum this).trans ?_
  simp
  norm_num

private theorem sum_split (Q : Finset ℕ) (N : ℝ) (u v : ℕ → ℝ) :
    (∑ q ∈ Q, (N * u q + N * v q)) = N * (∑ q ∈ Q, u q) + N * (∑ q ∈ Q, v q) := by
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

private theorem sum_upper (Q : Finset ℕ) (N : ℝ) (f u v : ℕ → ℝ) (err : ℝ)
    (hN : 0 ≤ N) (hf : ∀ q ∈ Q, f q = N * u q + N * v q) (hv : (∑ q ∈ Q, v q) ≤ err) :
    (∑ q ∈ Q, f q) ≤ N * ((∑ q ∈ Q, u q) + err) := by
  calc
    _ = ∑ q ∈ Q, (N * u q + N * v q) := sum_congr rfl hf
    _ = N * (∑ q ∈ Q, u q) + N * (∑ q ∈ Q, v q) := sum_split Q N u v
    _ ≤ N * (∑ q ∈ Q, u q) + N * err := by exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hv hN)
    _ = _ := (mul_add N _ err).symm

theorem modelC_le (n : ℕ) (hn : 4000000000000000000 ≤ n) :
    modelC n ≤ (n : ℝ) * ((∑ q ∈ Icc 1 105, coef q * ram q n * K q) + 1/10^4) := by
  let u := fun q => coef q * ram q n * K q
  let v := fun q => coef q * ram q n * ee n q
  let Q := Icc 1 105
  change (∑ q ∈ Q, piece n q) ≤ (n : ℝ) * ((∑ q ∈ Q, u q) + 1/10^4)
  have hf (q : ℕ) (hq : q ∈ Q) : piece n q = (n:ℝ) * u q + n * v q :=
    term_eq n q (by omega) (mem_Icc.mp hq).1
  have hv : (∑ q ∈ Q, v q) ≤ (1/10^4 : ℝ) := by
    simpa only [Q, v] using (abs_le.mp (totalError n hn)).2
  exact sum_upper Q (n:ℝ) (piece n) u v (1/10^4) (Nat.cast_nonneg n) hf hv

end RoundModel

namespace FiniteModelComparison
open Finset

private theorem deficit_bounds (q : ℕ) (hq : q ∈ Icc 1 105) :
    0 ≤ 1 - RoundModel.K q ∧ 1 - RoundModel.K q ≤ 2 * (q : ℝ) / (9 * 105) := by
  have hpos : (0 : ℝ) < q := by exact_mod_cast (mem_Icc.mp hq).1
  have hh : (0 : ℝ) < 105 / (q : ℝ) := by positivity
  obtain ⟨_, hu, hl⟩ := Conjectures.Goldbach.FiniteMajorSincMass _ hh
  change RoundModel.K q ≤ 1 at hu
  change 1 - 2 / (9 * (105 / (q : ℝ))) ≤ RoundModel.K q at hl
  have scale : (2 : ℝ) / (9 * (105 / (q : ℝ))) = 2 * q / (9 * 105) := by
    field_simp [hpos.ne']
  rw [scale] at hl
  exact ⟨sub_nonneg.mpr hu, by linarith only [hl]⟩

private theorem deficit_lower (q : ℕ) (hq : q ∈ Icc 1 105) :
    ((q : ℝ) / (105 + q) - (q : ℝ) / (105 + 100001 * q)) / 10 ≤ 1 - RoundModel.K q := by
  have hpos : (0 : ℝ) < q := by exact_mod_cast (mem_Icc.mp hq).1
  have hh : (0 : ℝ) < 105 / (q : ℝ) := by positivity
  calc
    _ ≤ ((q : ℝ) / (105 + q)) / 10 := by
      have hp : (0 : ℝ) ≤ q / (105 + 100001 * (q : ℝ)) := by positivity
      linarith only [hp]
    _ = 1 / (10 * (105 / (q : ℝ) + 1)) := by
      field_simp [hpos.ne', show (105 + (q : ℝ)) ≠ 0 by positivity]
    _ ≤ _ := SincLower.tail _ hh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem bound (n : ℕ) (hn : 4000000000000000000 < n) (h30 : 30 ∣ n) :
    RoundModel.modelC n ≤ (n : ℝ) * RoundModel.modelT n := by
  have ht := FiniteKernelWeights.lower_bound n (fun q => 1 - RoundModel.K q) h30
    deficit_bounds (fun q hq _ => deficit_lower q hq)
  change (1/3000 : ℝ) < ∑ q ∈ Icc 1 105,
    RoundModel.coef q * RoundModel.ram q n * (1 - RoundModel.K q) at ht
  simp only [mul_sub, mul_one, sum_sub_distrib] at ht
  rw [RoundModel.modelT_eq]
  apply (RoundModel.modelC_le n hn.le).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  linarith only [ht]

end FiniteModelComparison

set_option maxRecDepth 4096 in
theorem Conjectures.Cuts.Taskfba6fb6906a64499d13b4bfc : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ := fun (x2 : ℕ) =>   ∑ x3 ∈ Finset.Icc (1 : ℕ) (105 : ℕ),     ∑ x4 ∈ Finset.range x3 with x4.Coprime x3,       have x5 : ℝ := (105 : ℝ) / (↑x3 * ↑x2);       (∫ (x6 : ℝ) in -x5..x5, (↑(ArithmeticFunction.moebius x3) / ↑x3.totient * ∑ x7 ∈ Finset.Icc (1 : ℕ) x2, x1 (↑x7 * x6)) ^ (2 : ℕ) * x1 (-↑x2 * (↑x4 / ↑x3 + x6))).re; have x3 : ℕ → ℝ := fun (x3 : ℕ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ x5 ∈ Finset.range x4 with x5.Coprime x4, (↑(ArithmeticFunction.moebius x4) / ↑x4.totient) ^ (2 : ℕ) * Real.cos ((2 : ℝ) * Real.pi * (↑x3 * ↑x5 / ↑x4)); ∀ (x4 : ℕ), (4000000000000000000 : ℕ) < x4 → (30 : ℕ) ∣ x4 → ↑x4 < Real.exp (Real.exp (19 / 5 : ℝ)) → x2 x4 ≤ ↑x4 * x3 x4) := by
  dsimp only
  intro n hn h30 _
  exact FiniteModelComparison.bound n hn h30
