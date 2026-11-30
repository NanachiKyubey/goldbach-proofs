import Mathlib
import Conjectures.Goldbach.MajorFixed144
import Conjectures.Goldbach.MajorArcAbelApproximation
-- Adapted from Conjectures.Goldbach.ExplicitMajorProgressionBudget.lean and
-- Conjectures.Goldbach.MajorArcAbelApproximation.lean, with the prime-sum error bound of
-- Conjectures.Goldbach.MajorFixed144.lean.

open Finset MeasureTheory Real Complex Set Filter
open scoped BigOperators Topology
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc
  (cutoff arcs phase primeWeight primeSum kernel unitMean prefixError errorEnvelope width
    centerErrorTerm shifted_sum_error cutoff_le_log_sq uniform_prefix_error envelope_saving
    cutoff_separated)

namespace Conjectures.Cuts.Taskdf66078f0d38b0a329672618_aux

noncomputable section

def win (n : ℕ) : Finset ℕ :=
  {m ∈ Finset.range (n + 1) | 3 * m ≤ 2 * n ∧ 2 * n ≤ 6 * m}

def SW (n : ℕ) (x : ℝ) : ℂ := ∑ m ∈ win n, (primeWeight m : ℂ) * phase ((m : ℝ) * x)

def TW (n : ℕ) (x : ℝ) : ℂ :=
  ∑ m ∈ Finset.range (n + 3), (primeWeight m : ℂ) * phase ((m : ℝ) * x)

def UU (n : ℕ) (x : ℝ) : ℂ := ∑ k ∈ Finset.range 3, phase (-(((n + 2 * k - 2 : ℕ) : ℝ) * x))

def KW (n : ℕ) (b : ℝ) : ℂ := ∑ m ∈ win n, phase ((m : ℝ) * b)

def KT (n : ℕ) (b : ℝ) : ℂ := ∑ m ∈ Finset.range (n + 3), phase ((m : ℝ) * b)

def F (n : ℕ) (x : ℝ) : ℂ := (SW n x * TW n x) * UU n x

def center (q a : ℕ) : ℝ := (a : ℝ) / q

def numerators (q : ℕ) : Finset ℕ := (Finset.range (q + 1)).filter (fun a => a.Coprime q)

def window (n q a : ℕ) : Set ℝ := Set.Icc (center q a - width n q) (center q a + width n q)

def mp (n q a : ℕ) (x : ℝ) : ℂ :=
  ((unitMean q a ^ 2 * KW n (x - center q a)) * KT n (x - center q a)) * UU n x

def model (n : ℕ) (x : ℝ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 (cutoff n), ∑ a ∈ numerators q,
    if |x - center q a| ≤ width n q then
      ((((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / ((q.totient : ℕ) : ℂ) ^ 2 *
          KW n (x - center q a)) * KT n (x - center q a)) * UU n x
    else 0

def cost (n q a : ℕ) : ℝ :=
  3 * (2 * prefixError n (center q a) (unitMean q a) *
        (1 + 2 * Real.pi * (n : ℝ) * width n q) * (4 * (n : ℝ) * Real.log (n : ℝ)) +
      2 * (n : ℝ) * (prefixError (n + 2) (center q a) (unitMean q a) *
        (1 + 2 * Real.pi * ((n + 2 : ℕ) : ℝ) * width n q)))

def leftEnd (n q a : ℕ) : ℝ := max (center q a - width n q) 0 - center q a
def rightEnd (n q a : ℕ) : ℝ := min (center q a + width n q) 1 - center q a

theorem width_nonneg (n q : ℕ) : 0 ≤ width n q := by
  unfold width
  positivity

theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem primeWeight_nonneg (k : ℕ) : 0 ≤ primeWeight k := by
  unfold primeWeight
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl

theorem win_eq_Ico (n : ℕ) : win n = Finset.Ico ((n + 2) / 3) (2 * n / 3 + 1) := by
  ext m
  simp only [win, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

theorem SW_eq (n : ℕ) (x : ℝ) (hn : 1 ≤ n) :
    SW n x = primeSum (2 * n / 3) x - primeSum ((n + 2) / 3 - 1) x := by
  have hN0 : 1 ≤ (n + 2) / 3 := by omega
  unfold SW primeSum
  rw [win_eq_Ico, Finset.sum_Ico_eq_sub _ (by omega)]
  have h : (n + 2) / 3 - 1 + 1 = (n + 2) / 3 := Nat.sub_add_cancel hN0
  rw [h]

theorem KW_eq (n : ℕ) (b : ℝ) (hn : 1 ≤ n) :
    KW n b = kernel (2 * n / 3) b - kernel ((n + 2) / 3 - 1) b := by
  have hN0 : 1 ≤ (n + 2) / 3 := by omega
  unfold KW kernel
  rw [win_eq_Ico, Finset.sum_Ico_eq_sub _ (by omega)]
  have h : (n + 2) / 3 - 1 + 1 = (n + 2) / 3 := Nat.sub_add_cancel hN0
  rw [h]

theorem TW_eq (n : ℕ) (x : ℝ) : TW n x = primeSum (n + 2) x := by
  unfold TW primeSum
  have h : n + 2 + 1 = n + 3 := by omega
  rw [h]

theorem KT_eq (n : ℕ) (b : ℝ) : KT n b = kernel (n + 2) b := by
  unfold KT kernel
  have h : n + 2 + 1 = n + 3 := by omega
  rw [h]

theorem prefixError_mono {N n : ℕ} (h : N ≤ n) (r : ℝ) (A : ℂ) :
    prefixError N r A ≤ prefixError n r A := by
  unfold prefixError
  apply Finset.sup'_le
  intro m hm
  have hm' : m ∈ Finset.range (n + 2) :=
    Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega)
  exact Finset.le_sup' (fun m => ‖∑ k ∈ Finset.range m, centerErrorTerm r A k‖) hm'

theorem prefixError_nonneg (n : ℕ) (r : ℝ) (A : ℂ) : 0 ≤ prefixError n r A := by
  have h0 : (0 : ℝ) ≤ ‖∑ k ∈ Finset.range (0 : ℕ), centerErrorTerm r A k‖ := norm_nonneg _
  have h1 : ‖∑ k ∈ Finset.range (0 : ℕ), centerErrorTerm r A k‖ ≤ prefixError n r A := by
    unfold prefixError
    exact Finset.le_sup' (s := Finset.range (n + 2))
      (fun m => ‖∑ k ∈ Finset.range m, centerErrorTerm r A k‖)
      (Finset.mem_range.mpr (show (0 : ℕ) < n + 2 by omega))
  linarith

theorem norm_UU (n : ℕ) (x : ℝ) : ‖UU n x‖ ≤ 3 := by
  unfold UU
  calc ‖∑ k ∈ Finset.range 3, phase (-(((n + 2 * k - 2 : ℕ) : ℝ) * x))‖
      ≤ ∑ k ∈ Finset.range 3, ‖phase (-(((n + 2 * k - 2 : ℕ) : ℝ) * x))‖ := norm_sum_le _ _
    _ = 3 := by simp [norm_phase]

theorem primeWeight_le {k n : ℕ} (hk : k ≤ n) (hn : 1 ≤ n) :
    primeWeight k ≤ Real.log (n : ℝ) := by
  unfold primeWeight
  split_ifs with h
  · exact Real.log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast hk)
  · exact Real.log_nonneg (by exact_mod_cast hn)

theorem norm_TW {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    ‖TW n x‖ ≤ 4 * (n : ℝ) * Real.log (n : ℝ) := by
  unfold TW
  calc ‖∑ m ∈ Finset.range (n + 3), (primeWeight m : ℂ) * phase ((m : ℝ) * x)‖
      ≤ ∑ m ∈ Finset.range (n + 3), ‖(primeWeight m : ℂ) * phase ((m : ℝ) * x)‖ :=
        norm_sum_le _ _
    _ = ∑ m ∈ Finset.range (n + 3), primeWeight m := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (primeWeight_nonneg m)]
    _ ≤ ∑ _m ∈ Finset.range (n + 3), Real.log ((n + 2 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm' := Finset.mem_range.mp hm
        exact primeWeight_le (by omega) (by omega)
    _ = ((n + 3 : ℕ) : ℝ) * Real.log ((n + 2 : ℕ) : ℝ) := by simp
    _ ≤ (2 * (n : ℝ)) * (2 * Real.log (n : ℝ)) := by
        have h1 : ((n + 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + 3 ≤ 2 * n)
        have h2 : Real.log ((n + 2 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
          have harg : ((n + 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
            have hnat : n + 2 ≤ n * n := by nlinarith
            have : ((n + 2 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hnat
            simpa [sq] using this
          have hl := Real.log_le_log (by positivity) harg
          rwa [Real.log_pow] at hl
        exact mul_le_mul h1 h2 (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 2)))
          (by positivity)
    _ = 4 * (n : ℝ) * Real.log (n : ℝ) := by ring

theorem norm_unitMean (q a : ℕ) (hq : 0 < q) : ‖unitMean q a‖ ≤ 1 := by
  let U := (Finset.range q).filter (fun r => r.Coprime q)
  have hcard : U.card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    have h : U = (Finset.range q).filter (fun r => q.Coprime r) := by
      ext k
      simp [U, Nat.coprime_comm]
    rw [h]
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  unfold unitMean
  rw [norm_div, Complex.norm_natCast, div_le_one hφ]
  refine (norm_sum_le _ _).trans ?_
  change ∑ r ∈ U, ‖phase ((r : ℝ) * ((a : ℝ) / q))‖ ≤ _
  simp only [phase, Complex.norm_exp_ofReal_mul_I, Finset.sum_const, nsmul_eq_mul, mul_one,
    hcard, le_refl]

theorem norm_AKW {n q a : ℕ} (hn : 1 ≤ n) (hq : 0 < q) (b : ℝ) :
    ‖unitMean q a * KW n b‖ ≤ 2 * (n : ℝ) := by
  have hu := norm_unitMean q a hq
  have h1 : ‖unitMean q a * KW n b‖ ≤ ‖KW n b‖ := by
    rw [norm_mul]
    have h2 : 0 ≤ ‖KW n b‖ := norm_nonneg _
    nlinarith
  have h3 : ‖KW n b‖ ≤ ((win n).card : ℝ) := by
    unfold KW
    calc ‖∑ m ∈ win n, phase ((m : ℝ) * b)‖
        ≤ ∑ m ∈ win n, ‖phase ((m : ℝ) * b)‖ := norm_sum_le _ _
      _ = ((win n).card : ℝ) := by simp [norm_phase]
  have hcard : (win n).card ≤ n + 1 := by
    calc (win n).card ≤ (Finset.range (n + 1)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = n + 1 := Finset.card_range _
  have h4 : ((win n).card : ℝ) ≤ 2 * (n : ℝ) := by
    have : (win n).card ≤ 2 * n := by omega
    exact_mod_cast this
  linarith

theorem unitMean_eq (q a : ℕ) (hq : 1 ≤ q) (ha : a.Coprime q) :
    unitMean q a = ((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((q.totient : ℕ) : ℂ) := by
  unfold unitMean
  have h' : (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      phase ((r : ℝ) * ((a : ℝ) / q))) = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
    rw [← class_split_aux_ramanujan q a hq ha]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold phase abelE
    congr 1
    push_cast
    ring
  rw [h']

theorem coeff_eq (q a : ℕ) (hq : 1 ≤ q) (ha : a.Coprime q) :
    unitMean q a ^ 2 =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / ((q.totient : ℕ) : ℂ) ^ 2 := by
  rw [unitMean_eq q a hq ha, div_pow]

theorem sw_error {n q a : ℕ} {b : ℝ} (hn : 1 ≤ n) (hq : 0 < q) :
    ‖SW n (center q a + b) - unitMean q a * KW n b‖ ≤
      2 * prefixError n (center q a) (unitMean q a) *
        (1 + 2 * Real.pi * (n : ℝ) * |b|) := by
  have hN1 : 2 * n / 3 ≤ n := by omega
  have hN0 : (n + 2) / 3 - 1 ≤ n := by omega
  have h1 := shifted_sum_error (2 * n / 3) (center q a) b (unitMean q a)
  have h2 := shifted_sum_error ((n + 2) / 3 - 1) (center q a) b (unitMean q a)
  have hp1 := prefixError_mono hN1 (center q a) (unitMean q a)
  have hp2 := prefixError_mono hN0 (center q a) (unitMean q a)
  have hD : 0 ≤ prefixError n (center q a) (unitMean q a) :=
    prefixError_nonneg n _ _
  have hN1r : ((2 * n / 3 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN1
  have hN0r : (((n + 2) / 3 - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN0
  have hb0 : 0 ≤ |b| := abs_nonneg b
  have hL1 : 1 + 2 * Real.pi * ((2 * n / 3 : ℕ) : ℝ) * |b| ≤
      1 + 2 * Real.pi * (n : ℝ) * |b| := by
    have hstep : 2 * Real.pi * ((2 * n / 3 : ℕ) : ℝ) * |b| ≤
        2 * Real.pi * (n : ℝ) * |b| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hN1r (by positivity)) hb0
    linarith
  have hL2 : 1 + 2 * Real.pi * (((n + 2) / 3 - 1 : ℕ) : ℝ) * |b| ≤
      1 + 2 * Real.pi * (n : ℝ) * |b| := by
    have hstep : 2 * Real.pi * (((n + 2) / 3 - 1 : ℕ) : ℝ) * |b| ≤
        2 * Real.pi * (n : ℝ) * |b| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hN0r (by positivity)) hb0
    linarith
  have e1 : ‖primeSum (2 * n / 3) (center q a + b) - unitMean q a * kernel (2 * n / 3) b‖ ≤
      prefixError n (center q a) (unitMean q a) * (1 + 2 * Real.pi * (n : ℝ) * |b|) :=
    h1.trans (mul_le_mul hp1 hL1 (by positivity) hD)
  have e2 : ‖primeSum ((n + 2) / 3 - 1) (center q a + b) -
      unitMean q a * kernel ((n + 2) / 3 - 1) b‖ ≤
      prefixError n (center q a) (unitMean q a) * (1 + 2 * Real.pi * (n : ℝ) * |b|) :=
    h2.trans (mul_le_mul hp2 hL2 (by positivity) hD)
  have hcomb : (primeSum (2 * n / 3) (center q a + b) - unitMean q a * kernel (2 * n / 3) b) -
      (primeSum ((n + 2) / 3 - 1) (center q a + b) -
        unitMean q a * kernel ((n + 2) / 3 - 1) b) =
      SW n (center q a + b) - unitMean q a * KW n b := by
    rw [SW_eq n _ hn, KW_eq n b hn]
    ring
  rw [← hcomb]
  calc ‖(primeSum (2 * n / 3) (center q a + b) - unitMean q a * kernel (2 * n / 3) b) -
      (primeSum ((n + 2) / 3 - 1) (center q a + b) -
        unitMean q a * kernel ((n + 2) / 3 - 1) b)‖
      ≤ ‖primeSum (2 * n / 3) (center q a + b) - unitMean q a * kernel (2 * n / 3) b‖ +
        ‖primeSum ((n + 2) / 3 - 1) (center q a + b) -
          unitMean q a * kernel ((n + 2) / 3 - 1) b‖ := norm_sub_le _ _
    _ ≤ 2 * (prefixError n (center q a) (unitMean q a) *
        (1 + 2 * Real.pi * (n : ℝ) * |b|)) := by linarith
    _ = _ := by ring

theorem tw_error {n q a : ℕ} {b : ℝ} :
    ‖TW n (center q a + b) - unitMean q a * KT n b‖ ≤
      prefixError (n + 2) (center q a) (unitMean q a) *
        (1 + 2 * Real.pi * ((n + 2 : ℕ) : ℝ) * |b|) := by
  rw [TW_eq, KT_eq]
  exact shifted_sum_error (n + 2) (center q a) b (unitMean q a)


theorem pointwise_bound {n q a : ℕ} {x : ℝ} (hn : 3 ≤ n) (hq : 0 < q) (hcop : a.Coprime q)
    (hx : |x - center q a| ≤ width n q) :
    ‖F n x - mp n q a x‖ ≤ cost n q a := by
  have hn1 : 1 ≤ n := by omega
  set b := x - center q a
  have hb : |b| ≤ width n q := hx
  have hxb : x = center q a + b := by dsimp [b]; ring
  have hD1 : 0 ≤ prefixError n (center q a) (unitMean q a) := prefixError_nonneg n _ _
  have hD2 : 0 ≤ prefixError (n + 2) (center q a) (unitMean q a) := prefixError_nonneg (n + 2) _ _
  have hL : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hw : 0 ≤ width n q := width_nonneg n q
  have hE1 : 0 ≤ 2 * prefixError n (center q a) (unitMean q a) *
      (1 + 2 * Real.pi * (n : ℝ) * width n q) := by positivity
  have hE2 : 0 ≤ prefixError (n + 2) (center q a) (unitMean q a) *
      (1 + 2 * Real.pi * ((n + 2 : ℕ) : ℝ) * width n q) := by positivity
  have h1 : ‖SW n x - unitMean q a * KW n b‖ ≤
      2 * prefixError n (center q a) (unitMean q a) *
        (1 + 2 * Real.pi * (n : ℝ) * width n q) := by
    rw [hxb]
    refine (sw_error hn1 hq).trans ?_
    have hstep : 1 + 2 * Real.pi * (n : ℝ) * |b| ≤
        1 + 2 * Real.pi * (n : ℝ) * width n q := by
      have := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * Real.pi * (n : ℝ))
      linarith
    have := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 2 * prefixError n
      (center q a) (unitMean q a))
    linarith
  have h2 : ‖TW n x - unitMean q a * KT n b‖ ≤
      prefixError (n + 2) (center q a) (unitMean q a) *
        (1 + 2 * Real.pi * ((n + 2 : ℕ) : ℝ) * width n q) := by
    rw [hxb]
    refine (tw_error).trans ?_
    have hstep : 1 + 2 * Real.pi * ((n + 2 : ℕ) : ℝ) * |b| ≤
        1 + 2 * Real.pi * ((n + 2 : ℕ) : ℝ) * width n q := by
      have := mul_le_mul_of_nonneg_left hb
        (by positivity : 0 ≤ 2 * Real.pi * ((n + 2 : ℕ) : ℝ))
      linarith
    have := mul_le_mul_of_nonneg_left hstep hD2
    linarith
  have hTW := norm_TW hn x
  have hKW := norm_AKW (a := a) hn1 hq b
  have hUU := norm_UU n x
  have hid : F n x - mp n q a x =
      ((SW n x - unitMean q a * KW n b) * TW n x +
        (unitMean q a * KW n b) * (TW n x - unitMean q a * KT n b)) * UU n x := by
    unfold F mp
    ring
  have hA : ‖(SW n x - unitMean q a * KW n b) * TW n x +
      (unitMean q a * KW n b) * (TW n x - unitMean q a * KT n b)‖ ≤
      (2 * prefixError n (center q a) (unitMean q a) *
        (1 + 2 * Real.pi * (n : ℝ) * width n q)) * (4 * (n : ℝ) * Real.log (n : ℝ)) +
      2 * (n : ℝ) * (prefixError (n + 2) (center q a) (unitMean q a) *
        (1 + 2 * Real.pi * ((n + 2 : ℕ) : ℝ) * width n q)) := by
    calc ‖(SW n x - unitMean q a * KW n b) * TW n x +
        (unitMean q a * KW n b) * (TW n x - unitMean q a * KT n b)‖
        ≤ ‖(SW n x - unitMean q a * KW n b) * TW n x‖ +
          ‖(unitMean q a * KW n b) * (TW n x - unitMean q a * KT n b)‖ := norm_add_le _ _
      _ = ‖SW n x - unitMean q a * KW n b‖ * ‖TW n x‖ +
          ‖unitMean q a * KW n b‖ * ‖TW n x - unitMean q a * KT n b‖ := by
            rw [norm_mul, norm_mul]
      _ ≤ _ := add_le_add
          (mul_le_mul h1 hTW (norm_nonneg _) hE1)
          (mul_le_mul hKW h2 (norm_nonneg _) (by positivity))
  rw [hid]
  calc ‖((SW n x - unitMean q a * KW n b) * TW n x +
        (unitMean q a * KW n b) * (TW n x - unitMean q a * KT n b)) * UU n x‖
      = ‖(SW n x - unitMean q a * KW n b) * TW n x +
        (unitMean q a * KW n b) * (TW n x - unitMean q a * KT n b)‖ * ‖UU n x‖ :=
          norm_mul _ _
    _ ≤ ((2 * prefixError n (center q a) (unitMean q a) *
        (1 + 2 * Real.pi * (n : ℝ) * width n q)) * (4 * (n : ℝ) * Real.log (n : ℝ)) +
      2 * (n : ℝ) * (prefixError (n + 2) (center q a) (unitMean q a) *
        (1 + 2 * Real.pi * ((n + 2 : ℕ) : ℝ) * width n q))) * 3 :=
        mul_le_mul hA hUU (norm_nonneg _) (add_nonneg (mul_nonneg hE1 (by positivity))
          (mul_nonneg (by positivity) hE2))
    _ = cost n q a := by unfold cost; ring

theorem mem_window (n q a : ℕ) (t : ℝ) :
    t ∈ window n q a ↔ |t - center q a| ≤ width n q := by
  change _ ∧ _ ↔ _
  rw [abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem center_in_unit {q a : ℕ} (hq : 0 < q) (ha : a ≤ q) :
    0 ≤ center q a ∧ center q a ≤ 1 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  exact ⟨by unfold center; positivity, (div_le_one hq').mpr (by exact_mod_cast ha)⟩

theorem clipped_order {n q a : ℕ} (hq : 0 < q) (ha : a ≤ q) :
    -width n q ≤ leftEnd n q a ∧ leftEnd n q a ≤ rightEnd n q a ∧
      rightEnd n q a ≤ width n q := by
  obtain ⟨h₁,h₂⟩ := center_in_unit hq ha
  have hw := width_nonneg n q
  unfold leftEnd rightEnd
  constructor
  · linarith [le_max_left (center q a - width n q) 0]
  constructor
  · apply sub_le_sub_right
    exact max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) zero_le_one)
  · linarith [min_le_left (center q a + width n q) 1]

theorem indicator_clipped {n q a : ℕ} (hq : 0 < q) (ha : a ≤ q) (G : ℝ → ℂ) :
    (∫ t in (0 : ℝ)..1, (window n q a).indicator G t) =
      ∫ b in leftEnd n q a..rightEnd n q a, G (center q a + b) := by
  rw [intervalIntegral.integral_comp_add_left]
  have h := (clipped_order (n := n) hq ha).2.1
  unfold leftEnd rightEnd at h ⊢
  simp only [add_sub_cancel]
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    window, MeasureTheory.integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, Set.Icc_inter_Icc,
    intervalIntegral.integral_of_le
      (by linarith : max (center q a - width n q) 0 ≤ min (center q a + width n q) 1),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]

theorem cost_nonneg {n q a : ℕ} (hn : 1 ≤ n) : 0 ≤ cost n q a := by
  unfold cost
  have h1 : 0 ≤ prefixError n (center q a) (unitMean q a) := prefixError_nonneg n _ _
  have h2 : 0 ≤ prefixError (n + 2) (center q a) (unitMean q a) :=
    prefixError_nonneg (n + 2) _ _
  have h3 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have h4 : 0 ≤ width n q := width_nonneg n q
  have h5 : (0 : ℝ) ≤ 1 + 2 * Real.pi * (n : ℝ) * width n q := by positivity
  have h6 : (0 : ℝ) ≤ 1 + 2 * Real.pi * ((n + 2 : ℕ) : ℝ) * width n q := by positivity
  have h7 : (0 : ℝ) ≤ 4 * (n : ℝ) * Real.log (n : ℝ) := by positivity
  have ha : 0 ≤ 2 * prefixError n (center q a) (unitMean q a) *
      (1 + 2 * Real.pi * (n : ℝ) * width n q) * (4 * (n : ℝ) * Real.log (n : ℝ)) := by
    positivity
  have hb : 0 ≤ 2 * (n : ℝ) * (prefixError (n + 2) (center q a) (unitMean q a) *
      (1 + 2 * Real.pi * ((n + 2 : ℕ) : ℝ) * width n q)) := by
    positivity
  exact mul_nonneg (by norm_num) (add_nonneg ha hb)

theorem arc_int_bound {n q a : ℕ} (hn : 3 ≤ n) (hq : 0 < q) (ha : a ≤ q)
    (hcop : a.Coprime q) :
    ‖∫ t in (0 : ℝ)..1, (window n q a).indicator (fun t => F n t - mp n q a t) t‖ ≤
      cost n q a * (2 * width n q) := by
  rw [indicator_clipped hq ha]
  have hord := clipped_order (n := n) hq ha
  have hC : ∀ b ∈ Set.uIoc (leftEnd n q a) (rightEnd n q a),
      ‖F n (center q a + b) - mp n q a (center q a + b)‖ ≤ cost n q a := by
    intro b hb
    have hb' : leftEnd n q a ≤ b ∧ b ≤ rightEnd n q a := by
      rw [Set.uIoc_of_le hord.2.1] at hb
      constructor
      · linarith [(Set.mem_Ioc.mp hb).1]
      · rcases (Set.mem_Ioc.mp hb).2 with h2 | h2 <;> linarith
    have hbw : |b| ≤ width n q := abs_le.mpr ⟨by linarith [hord.1], by linarith [hord.2.2]⟩
    have hxw : |center q a + b - center q a| ≤ width n q := by
      have : center q a + b - center q a = b := by ring
      rw [this]
      exact hbw
    exact pointwise_bound hn hq hcop hxw
  calc ‖∫ b in leftEnd n q a..rightEnd n q a,
        (F n (center q a + b) - mp n q a (center q a + b))‖
      ≤ cost n q a * |rightEnd n q a - leftEnd n q a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hC
    _ ≤ cost n q a * (2 * width n q) := by
        have hc := cost_nonneg (n := n) (q := q) (a := a) (by omega : 1 ≤ n)
        have habs : |rightEnd n q a - leftEnd n q a| ≤ 2 * width n q := by
          rw [abs_le]
          constructor <;> linarith [hord.1, hord.2.1, hord.2.2]
        exact mul_le_mul_of_nonneg_left habs hc

theorem mem_arcs {n : ℕ} {t : ℝ} :
    t ∈ arcs n ↔ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ cutoff n ∧ a ≤ q ∧ a.Coprime q ∧
      |t - center q a| ≤ width n q := by
  unfold arcs center width
  rfl

theorem model_eq_sum (n : ℕ) (x : ℝ) :
    model n x = ∑ q ∈ Finset.Icc 1 (cutoff n), ∑ a ∈ numerators q,
      (window n q a).indicator (mp n q a) x := by
  unfold model
  refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun a ha => ?_
  have hcop : a.Coprime q := (Finset.mem_filter.mp ha).2
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  by_cases hx : |x - center q a| ≤ width n q
  · rw [if_pos hx, Set.indicator_of_mem ((mem_window n q a x).mpr hx)]
    unfold mp
    rw [coeff_eq q a hq1 hcop]
  · rw [if_neg hx, Set.indicator_of_notMem (fun hm => hx ((mem_window n q a x).mp hm))]

theorem cross_eq_of_overlap {n q r a b : ℕ} {t : ℝ} (hn : 2 * (cutoff n) ^ 2 < n)
    (hq : q ∈ Finset.Icc 1 (cutoff n)) (hr : r ∈ Finset.Icc 1 (cutoff n))
    (ha : t ∈ window n q a) (hb : t ∈ window n r b) : a * r = b * q := by
  obtain ⟨hq₁,hqQ⟩ := Finset.mem_Icc.mp hq
  obtain ⟨hr₁,hrQ⟩ := Finset.mem_Icc.mp hr
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq₁
  have hrr : 0 < (r : ℝ) := by exact_mod_cast hr₁
  have hnr : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let QQ := cutoff n
  have hsmall : QQ * r + QQ * q < n := by
    nlinarith only [hn, Nat.mul_le_mul_left QQ hrQ, Nat.mul_le_mul_left QQ hqQ]
  have hradii : (QQ : ℝ) / (q * n) + QQ / (r * n) < 1 / (q * r) := by
    calc
      _ = ((QQ : ℝ) * r + QQ * q) / (q * r * n) := by field_simp
      _ < (n : ℝ) / (q * r * n) :=
        (div_lt_div_iff_of_pos_right (by positivity)).mpr (by exact_mod_cast hsmall)
      _ = _ := by field_simp
  by_contra hne
  have hsep : 1 / ((q : ℝ) * r) ≤ |(a : ℝ) / q - b / r| := by
    rw [show (a : ℝ) / q - b / r = (a * r - b * q) / (q * r) by field_simp,
      abs_div, abs_of_pos (mul_pos hqr hrr)]
    apply (div_le_div_iff_of_pos_right (mul_pos hqr hrr)).mpr
    rcases lt_or_gt_of_ne hne with hab | hba
    · have hgap : (a : ℝ) * r + 1 ≤ b * q := by exact_mod_cast Nat.succ_le_of_lt hab
      linarith [neg_le_abs ((a : ℝ) * r - b * q)]
    · have hgap : (b : ℝ) * q + 1 ≤ a * r := by exact_mod_cast Nat.succ_le_of_lt hba
      linarith [le_abs_self ((a : ℝ) * r - b * q)]
  have ht := abs_sub_le ((a : ℝ) / q) t ((b : ℝ) / r)
  rw [abs_sub_comm ((a : ℝ) / q) t] at ht
  have h₁ := (mem_window n q a t).mp ha
  have h₂ := (mem_window n r b t).mp hb
  change |t - (a : ℝ) / q| ≤ (QQ : ℝ) / (q * n) at h₁
  change |t - (b : ℝ) / r| ≤ (QQ : ℝ) / (r * n) at h₂
  dsimp [QQ] at hradii
  linarith

theorem center_unique {n q r a b : ℕ} {t : ℝ} (hn : 2 * (cutoff n) ^ 2 < n)
    (hq : q ∈ Finset.Icc 1 (cutoff n)) (hr : r ∈ Finset.Icc 1 (cutoff n))
    (ha : a ∈ numerators q) (hb : b ∈ numerators r)
    (hta : t ∈ window n q a) (htb : t ∈ window n r b) : q = r ∧ a = b := by
  have he := cross_eq_of_overlap hn hq hr hta htb
  have hc := (Finset.mem_filter.mp ha).2
  have hc' := (Finset.mem_filter.mp hb).2
  have hqr : q ∣ r := hc.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left q b)
  have hrq : r ∣ q := hc'.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left r a)
  obtain rfl := Nat.dvd_antisymm hqr hrq
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (Finset.mem_Icc.mp hq).1 he⟩

theorem arcs_indicator_sum {n : ℕ} (hn : 2 * (cutoff n) ^ 2 < n) (t : ℝ) :
    (arcs n).indicator (F n) t =
      ∑ q ∈ Finset.Icc 1 (cutoff n), ∑ a ∈ numerators q,
        (window n q a).indicator (F n) t := by
  classical
  by_cases ht : t ∈ arcs n
  · rw [Set.indicator_of_mem ht]
    obtain ⟨q,a,hq₁,hqQ,ha,hc,habs⟩ := (mem_arcs (n := n) (t := t)).mp ht
    have hq := Finset.mem_Icc.mpr ⟨hq₁,hqQ⟩
    have ha' : a ∈ numerators q :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hc⟩
    have hw := (mem_window n q a t).mpr habs
    symm
    calc
      _ = ∑ b ∈ numerators q, (window n q b).indicator (F n) t := by
        apply Finset.sum_eq_single_of_mem q hq
        intro r hr hrq
        exact Finset.sum_eq_zero fun b hb =>
          Set.indicator_of_notMem
            (fun ht' => hrq (center_unique hn hr hq hb ha' ht' hw).1) _
      _ = (window n q a).indicator (F n) t := by
        exact Finset.sum_eq_single_of_mem a ha' fun b hb hba =>
          Set.indicator_of_notMem
            (fun ht' => hba (center_unique hn hq hq hb ha' ht' hw).2) _
      _ = _ := Set.indicator_of_mem hw _
  · rw [Set.indicator_of_notMem ht]
    symm
    apply Finset.sum_eq_zero
    intro q hq
    apply Finset.sum_eq_zero
    intro a ha
    exact Set.indicator_of_notMem (fun hw => ht ((mem_arcs (n := n) (t := t)).mpr
      ⟨q,a,(Finset.mem_Icc.mp hq).1, (Finset.mem_Icc.mp hq).2,
        Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ha).1),
        (Finset.mem_filter.mp ha).2, (mem_window n q a t).mp hw⟩)) _

theorem continuous_F (n : ℕ) : Continuous (F n) := by
  unfold F SW TW UU phase
  fun_prop

theorem continuous_mp (n q a : ℕ) : Continuous (mp n q a) := by
  unfold mp KW KT UU phase
  fun_prop

theorem model_int (n : ℕ) :
    (∫ x in (0 : ℝ)..1, model n x) =
      ∑ q ∈ Finset.Icc 1 (cutoff n), ∑ a ∈ numerators q,
        ∫ x in (0 : ℝ)..1, (window n q a).indicator (mp n q a) x := by
  have hInt (q a : ℕ) : IntervalIntegrable ((window n q a).indicator (mp n q a))
      MeasureTheory.volume 0 1 :=
    ⟨((continuous_mp n q a).intervalIntegrable 0 1).1.indicator measurableSet_Icc,
      ((continuous_mp n q a).intervalIntegrable 0 1).2.indicator measurableSet_Icc⟩
  rw [show (fun x => model n x) = (fun x => ∑ q ∈ Finset.Icc 1 (cutoff n),
      ∑ a ∈ numerators q, (window n q a).indicator (mp n q a) x) from
    funext (model_eq_sum n)]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [intervalIntegral.integral_finsetSum (fun a _ => hInt q a)]
  · intro q _
    exact ⟨MeasureTheory.integrable_finsetSum _ (fun a _ => (hInt q a).1),
      MeasureTheory.integrable_finsetSum _ (fun a _ => (hInt q a).2)⟩

theorem arcs_int {n : ℕ} (hn : 2 * (cutoff n) ^ 2 < n) :
    (∫ x in (0 : ℝ)..1, (arcs n).indicator (F n) x) =
      ∑ q ∈ Finset.Icc 1 (cutoff n), ∑ a ∈ numerators q,
        ∫ x in (0 : ℝ)..1, (window n q a).indicator (F n) x := by
  have hcont := continuous_F n
  have hInt (q a : ℕ) : IntervalIntegrable ((window n q a).indicator (F n))
      MeasureTheory.volume 0 1 :=
    ⟨(hcont.intervalIntegrable 0 1).1.indicator measurableSet_Icc,
      (hcont.intervalIntegrable 0 1).2.indicator measurableSet_Icc⟩
  rw [show (fun x => (arcs n).indicator (F n) x) = (fun x => ∑ q ∈ Finset.Icc 1 (cutoff n),
      ∑ a ∈ numerators q, (window n q a).indicator (F n) x) from
    funext (arcs_indicator_sum hn)]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [intervalIntegral.integral_finsetSum (fun a _ => hInt q a)]
  · intro q _
    exact ⟨MeasureTheory.integrable_finsetSum _ (fun a _ => (hInt q a).1),
      MeasureTheory.integrable_finsetSum _ (fun a _ => (hInt q a).2)⟩

theorem total_pre {n : ℕ} (hn : 3 ≤ n) (hsep : 2 * (cutoff n) ^ 2 < n) :
    ‖(∫ x in (0 : ℝ)..1, model n x) - ∫ x in (0 : ℝ)..1, (arcs n).indicator (F n) x‖ ≤
      ∑ q ∈ Finset.Icc 1 (cutoff n), ∑ a ∈ numerators q, cost n q a * (2 * width n q) := by
  rw [model_int n, arcs_int hsep, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun q hq => ?_
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun a ha => ?_
  have hcop : a.Coprime q := (Finset.mem_filter.mp ha).2
  have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
  have haq : a ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  have hIntF : IntervalIntegrable ((window n q a).indicator (F n))
      MeasureTheory.volume 0 1 :=
    ⟨((continuous_F n).intervalIntegrable 0 1).1.indicator measurableSet_Icc,
      ((continuous_F n).intervalIntegrable 0 1).2.indicator measurableSet_Icc⟩
  have hIntM : IntervalIntegrable ((window n q a).indicator (mp n q a))
      MeasureTheory.volume 0 1 :=
    ⟨((continuous_mp n q a).intervalIntegrable 0 1).1.indicator measurableSet_Icc,
      ((continuous_mp n q a).intervalIntegrable 0 1).2.indicator measurableSet_Icc⟩
  rw [← intervalIntegral.integral_sub hIntM hIntF]
  have hfn : (fun x => (window n q a).indicator (mp n q a) x -
      (window n q a).indicator (F n) x) =
      (window n q a).indicator (fun y => mp n q a y - F n y) := by
    ext x
    rw [Set.indicator_sub]
  rw [hfn]
  have hneg : (window n q a).indicator (fun y => mp n q a y - F n y) =
      (fun t => -((window n q a).indicator (fun y => F n y - mp n q a y) t)) := by
    ext t
    by_cases ht : t ∈ window n q a
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
      ring
  rw [hneg, intervalIntegral.integral_neg, norm_neg]
  exact arc_int_bound hn hq0 haq hcop

theorem errorEnvelope_nonneg {M : ℝ} (hM : 0 ≤ M) {m : ℕ} (hL : 1 ≤ Real.log (m : ℝ)) :
    0 ≤ errorEnvelope M m := by
  unfold errorEnvelope
  have hL0 : 0 ≤ Real.log (m : ℝ) := by linarith
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h1 : 0 ≤ M * 2 ^ 16 * (m : ℝ) / (Real.log (m : ℝ)) ^ 16 := by positivity
  have h2 : 0 ≤ 32 * (Real.log (m : ℝ)) ^ 3 := by positivity
  have h3 : 0 ≤ 2 * Real.sqrt (m : ℝ) * Real.log (m : ℝ) := by positivity
  have h4 : 0 ≤ (Real.log 4 + 1) * (Real.sqrt (m : ℝ) + 1) := by positivity
  linarith

theorem cutoff_mono {m n : ℕ} (h : m ≤ n) : cutoff m ≤ cutoff n := by
  unfold cutoff
  have h1 : m + 2 ≤ n + 2 := by omega
  have h2 : Nat.log 2 (m + 2) ≤ Nat.log 2 (n + 2) := Nat.log_mono_right h1
  exact Nat.pow_le_pow_left h2 2

theorem cost_arc_bound {n q a : ℕ} {M : ℝ} (hn : 3 ≤ n) (hq : 0 < q) (hQ : q ≤ cutoff n)
    (hQ1 : 1 ≤ cutoff n) (hL : 1 ≤ Real.log (n : ℝ)) (hM : 0 ≤ M)
    (hpre : prefixError n (center q a) (unitMean q a) ≤ (q : ℝ) * errorEnvelope M n)
    (hpre2 : prefixError (n + 2) (center q a) (unitMean q a) ≤
      (q : ℝ) * errorEnvelope M (n + 2)) :
    cost n q a * (2 * width n q) ≤
      432 * ((cutoff n : ℝ)) ^ 2 *
        (Real.log (n : ℝ) * errorEnvelope M n + errorEnvelope M (n + 2)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQr : (1 : ℝ) ≤ (cutoff n : ℝ) := by exact_mod_cast hQ1
  have hL2 : 1 ≤ Real.log ((n + 2 : ℕ) : ℝ) := by
    have := Real.log_le_log (by positivity)
      (by exact_mod_cast (by omega : n ≤ n + 2) : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ))
    linarith
  have henv1 : 0 ≤ errorEnvelope M n := errorEnvelope_nonneg hM hL
  have henv2 : 0 ≤ errorEnvelope M (n + 2) := errorEnvelope_nonneg hM hL2
  have hw : 0 ≤ width n q := width_nonneg n q
  have hD1 : 0 ≤ prefixError n (center q a) (unitMean q a) := prefixError_nonneg n _ _
  have hD2 : 0 ≤ prefixError (n + 2) (center q a) (unitMean q a) :=
    prefixError_nonneg (n + 2) _ _
  have hnw : (n : ℝ) * width n q = (cutoff n : ℝ) / q := by
    unfold width
    field_simp
  have hdiv : (cutoff n : ℝ) / q ≤ (cutoff n : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < q)]
    nlinarith
  have hnw2 : ((n + 2 : ℕ) : ℝ) * width n q ≤ 2 * (cutoff n : ℝ) := by
    have h1 : ((n + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + 2 ≤ 2 * n)
    have h2 : (2 * (n : ℝ)) * width n q = 2 * ((cutoff n : ℝ) / q) := by
      have : (2 * (n : ℝ)) * width n q = 2 * ((n : ℝ) * width n q) := by ring
      rw [this, hnw]
    calc ((n + 2 : ℕ) : ℝ) * width n q ≤ (2 * (n : ℝ)) * width n q :=
        mul_le_mul_of_nonneg_right h1 hw
      _ = 2 * ((cutoff n : ℝ) / q) := h2
      _ ≤ 2 * (cutoff n : ℝ) := by linarith
  have hf1 : 1 + 2 * Real.pi * (n : ℝ) * width n q ≤ 9 * (cutoff n : ℝ) := by
    have hx : 2 * Real.pi * (n : ℝ) * width n q = 2 * Real.pi * ((cutoff n : ℝ) / q) := by
      rw [← hnw]
      ring
    rw [hx]
    have hpi : 2 * Real.pi ≤ 8 := by nlinarith [Real.pi_lt_four]
    have hstep : 2 * Real.pi * ((cutoff n : ℝ) / q) ≤ 8 * ((cutoff n : ℝ) / q) := by
      have := mul_le_mul_of_nonneg_left hpi
        (by positivity : (0 : ℝ) ≤ (cutoff n : ℝ) / q)
      linarith
    linarith
  have hf2 : 1 + 2 * Real.pi * ((n + 2 : ℕ) : ℝ) * width n q ≤ 20 * (cutoff n : ℝ) := by
    have hx : 2 * Real.pi * ((n + 2 : ℕ) : ℝ) * width n q =
        2 * Real.pi * (((n + 2 : ℕ) : ℝ) * width n q) := by ring
    rw [hx]
    have hstep : 2 * Real.pi * (((n + 2 : ℕ) : ℝ) * width n q) ≤
        2 * Real.pi * (2 * (cutoff n : ℝ)) :=
      mul_le_mul_of_nonneg_left hnw2 (by positivity)
    have hpi : 2 * Real.pi ≤ 8 := by nlinarith [Real.pi_lt_four]
    nlinarith
  have ht1 : 2 * prefixError n (center q a) (unitMean q a) *
      (1 + 2 * Real.pi * (n : ℝ) * width n q) * (4 * (n : ℝ) * Real.log (n : ℝ)) ≤
      72 * (q : ℝ) * (cutoff n : ℝ) * (n : ℝ) * Real.log (n : ℝ) * errorEnvelope M n := by
    have hA : 2 * prefixError n (center q a) (unitMean q a) ≤
        2 * ((q : ℝ) * errorEnvelope M n) := by linarith
    have hB : 0 ≤ 2 * ((q : ℝ) * errorEnvelope M n) := by positivity
    calc 2 * prefixError n (center q a) (unitMean q a) *
          (1 + 2 * Real.pi * (n : ℝ) * width n q) * (4 * (n : ℝ) * Real.log (n : ℝ))
        ≤ (2 * ((q : ℝ) * errorEnvelope M n)) * (9 * (cutoff n : ℝ)) *
          (4 * (n : ℝ) * Real.log (n : ℝ)) := by
          have := mul_le_mul hA hf1 (by positivity) hB
          exact mul_le_mul this le_rfl (by positivity) (by positivity)
      _ = 72 * (q : ℝ) * (cutoff n : ℝ) * (n : ℝ) * Real.log (n : ℝ) * errorEnvelope M n := by ring
  have ht2 : 2 * (n : ℝ) * (prefixError (n + 2) (center q a) (unitMean q a) *
      (1 + 2 * Real.pi * ((n + 2 : ℕ) : ℝ) * width n q)) ≤
      40 * (q : ℝ) * (cutoff n : ℝ) * (n : ℝ) * errorEnvelope M (n + 2) := by
    calc 2 * (n : ℝ) * (prefixError (n + 2) (center q a) (unitMean q a) *
          (1 + 2 * Real.pi * ((n + 2 : ℕ) : ℝ) * width n q))
        ≤ 2 * (n : ℝ) * ((q : ℝ) * errorEnvelope M (n + 2) * (20 * (cutoff n : ℝ))) := by
          have := mul_le_mul hpre2 hf2 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left this (by positivity)
      _ = 40 * (q : ℝ) * (cutoff n : ℝ) * (n : ℝ) * errorEnvelope M (n + 2) := by ring
  have hcost : cost n q a ≤ 216 * (q : ℝ) * (cutoff n : ℝ) * (n : ℝ) *
      (Real.log (n : ℝ) * errorEnvelope M n + errorEnvelope M (n + 2)) := by
    unfold cost
    calc 3 * ((2 * prefixError n (center q a) (unitMean q a) *
          (1 + 2 * Real.pi * (n : ℝ) * width n q) * (4 * (n : ℝ) * Real.log (n : ℝ))) +
        2 * (n : ℝ) * (prefixError (n + 2) (center q a) (unitMean q a) *
          (1 + 2 * Real.pi * ((n + 2 : ℕ) : ℝ) * width n q)))
        ≤ 3 * ((72 * (q : ℝ) * (cutoff n : ℝ) * (n : ℝ) * Real.log (n : ℝ) * errorEnvelope M n) +
          40 * (q : ℝ) * (cutoff n : ℝ) * (n : ℝ) * errorEnvelope M (n + 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by norm_num)
      _ = 216 * (q : ℝ) * (cutoff n : ℝ) * (n : ℝ) * Real.log (n : ℝ) * errorEnvelope M n +
          120 * (q : ℝ) * (cutoff n : ℝ) * (n : ℝ) * errorEnvelope M (n + 2) := by ring
      _ ≤ 216 * (q : ℝ) * (cutoff n : ℝ) * (n : ℝ) *
          (Real.log (n : ℝ) * errorEnvelope M n + errorEnvelope M (n + 2)) := by
          have hpos : 0 ≤ (q : ℝ) * (cutoff n : ℝ) * (n : ℝ) * errorEnvelope M (n + 2) := by
            positivity
          nlinarith
  have hqnn : (q : ℝ) * (n : ℝ) * width n q = (cutoff n : ℝ) := by
    have : (q : ℝ) * (n : ℝ) * width n q = (q : ℝ) * ((n : ℝ) * width n q) := by ring
    rw [this, hnw]
    field_simp
  calc cost n q a * (2 * width n q)
      ≤ (216 * (q : ℝ) * (cutoff n : ℝ) * (n : ℝ) *
          (Real.log (n : ℝ) * errorEnvelope M n + errorEnvelope M (n + 2))) * (2 * width n q) :=
        mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = 432 * ((q : ℝ) * (n : ℝ) * width n q) * (cutoff n : ℝ) *
        (Real.log (n : ℝ) * errorEnvelope M n + errorEnvelope M (n + 2)) := by ring
    _ = 432 * ((cutoff n : ℝ)) ^ 2 *
        (Real.log (n : ℝ) * errorEnvelope M n + errorEnvelope M (n + 2)) := by
      rw [hqnn]
      ring

theorem total_bound {n : ℕ} {M : ℝ} (hn : 3 ≤ n) (hsep : 2 * (cutoff n) ^ 2 < n)
    (hQ1 : 1 ≤ cutoff n) (hL : 1 ≤ Real.log (n : ℝ)) (hM : 0 ≤ M)
    (hpre : ∀ q a : ℕ, 0 < q → q ≤ cutoff n →
      prefixError n (center q a) (unitMean q a) ≤ (q : ℝ) * errorEnvelope M n)
    (hpre2 : ∀ q a : ℕ, 0 < q → q ≤ cutoff (n + 2) →
      prefixError (n + 2) (center q a) (unitMean q a) ≤
        (q : ℝ) * errorEnvelope M (n + 2)) :
    ‖(∫ x in (0 : ℝ)..1, model n x) - ∫ x in (0 : ℝ)..1, (arcs n).indicator (F n) x‖ ≤
      864 * 16 ^ 4 * ((Real.log (n : ℝ)) ^ 9 * errorEnvelope M n +
        (Real.log (n : ℝ)) ^ 8 * errorEnvelope M (n + 2)) := by
  have hL2 : 1 ≤ Real.log ((n + 2 : ℕ) : ℝ) := by
    have := Real.log_le_log (by positivity)
      (by exact_mod_cast (by omega : n ≤ n + 2) : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ))
    linarith
  have henv1 : 0 ≤ errorEnvelope M n := errorEnvelope_nonneg hM hL
  have henv2 : 0 ≤ errorEnvelope M (n + 2) := errorEnvelope_nonneg hM hL2
  set B := 432 * ((cutoff n : ℝ)) ^ 2 *
    (Real.log (n : ℝ) * errorEnvelope M n + errorEnvelope M (n + 2)) with hBdef
  have hB : 0 ≤ B := by positivity
  refine (total_pre hn hsep).trans ?_
  calc ∑ q ∈ Finset.Icc 1 (cutoff n), ∑ a ∈ numerators q, cost n q a * (2 * width n q)
      ≤ ∑ q ∈ Finset.Icc 1 (cutoff n), (((q : ℝ) + 1) * B) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq0 : 0 < q := (Finset.mem_Icc.mp hq).1
        have hqQ : q ≤ cutoff n := (Finset.mem_Icc.mp hq).2
        calc ∑ a ∈ numerators q, cost n q a * (2 * width n q)
            ≤ ∑ _a ∈ numerators q, B := by
              refine Finset.sum_le_sum fun a ha => ?_
              have hqQ2 : q ≤ cutoff (n + 2) :=
                le_trans hqQ (cutoff_mono (m := n) (n := n + 2) (by omega))
              exact cost_arc_bound hn hq0 hqQ hQ1 hL hM (hpre q a hq0 hqQ)
                (hpre2 q a hq0 hqQ2)
          _ = ((numerators q).card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((q : ℝ) + 1) * B := by
              have hcard : (numerators q).card ≤ q + 1 := by
                calc (numerators q).card ≤ (Finset.range (q + 1)).card :=
                    Finset.card_le_card (Finset.filter_subset _ _)
                  _ = q + 1 := Finset.card_range _
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB
    _ ≤ ∑ _q ∈ Finset.Icc 1 (cutoff n), (2 * (cutoff n : ℝ) * B) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqQ : q ≤ cutoff n := (Finset.mem_Icc.mp hq).2
        have h1 : (q : ℝ) + 1 ≤ 2 * (cutoff n : ℝ) := by
          have h2 : (q : ℝ) ≤ (cutoff n : ℝ) := by exact_mod_cast hqQ
          have h3 : (1 : ℝ) ≤ (cutoff n : ℝ) := by exact_mod_cast hQ1
          linarith
        exact mul_le_mul_of_nonneg_right h1 hB
    _ = ((Finset.Icc 1 (cutoff n)).card : ℝ) * (2 * (cutoff n : ℝ) * B) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (cutoff n : ℝ) * (2 * (cutoff n : ℝ) * B) := by
        have hcard : (Finset.Icc 1 (cutoff n)).card = cutoff n := by
          rw [Nat.card_Icc]
          omega
        rw [hcard]
    _ = 864 * ((cutoff n : ℝ)) ^ 4 *
        (Real.log (n : ℝ) * errorEnvelope M n + errorEnvelope M (n + 2)) := by
        rw [hBdef]
        ring
    _ ≤ 864 * (16 * (Real.log (n : ℝ)) ^ 2) ^ 4 *
        (Real.log (n : ℝ) * errorEnvelope M n + errorEnvelope M (n + 2)) := by
        have hp := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (cutoff n))
          (cutoff_le_log_sq (by omega)) 4
        have hnn : 0 ≤ Real.log (n : ℝ) * errorEnvelope M n + errorEnvelope M (n + 2) := by
          exact add_nonneg (mul_nonneg (by linarith) henv1) henv2
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp (by norm_num)) hnn
    _ = 864 * 16 ^ 4 * ((Real.log (n : ℝ)) ^ 9 * errorEnvelope M n +
        (Real.log (n : ℝ)) ^ 8 * errorEnvelope M (n + 2)) := by ring

theorem main (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ‖(∫ x in (0 : ℝ)..1, model n x) - ∫ x in (0 : ℝ)..1, (arcs n).indicator (F n) x‖ ≤
      ε * (n : ℝ) := by
  obtain ⟨M, hM, hpre⟩ := uniform_prefix_error
  have hpre2 : ∀ᶠ n : ℕ in atTop, ∀ q a : ℕ, 0 < q → q ≤ cutoff (n + 2) →
      prefixError (n + 2) (center q a) (unitMean q a) ≤
        (q : ℝ) * errorEnvelope M (n + 2) := by
    have h := (tendsto_add_atTop_nat 2).eventually hpre
    filter_upwards [h] with n hn q a hq hQ
    exact hn q a hq hQ
  have hsep : ∀ᶠ n : ℕ in atTop, 2 * (cutoff n) ^ 2 < n := cutoff_separated
  have hsave2 : Tendsto (fun n : ℕ => (Real.log ((n + 2 : ℕ) : ℝ)) ^ 10 *
      errorEnvelope M (n + 2) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h := (envelope_saving M).comp (tendsto_add_atTop_nat 2)
    simpa only [Function.comp_def] using h
  have hg : Tendsto (fun n : ℕ => 864 * 16 ^ 4 * 2 *
      ((Real.log (n : ℝ)) ^ 10 * errorEnvelope M n / (n : ℝ) +
        2 * ((Real.log ((n + 2 : ℕ) : ℝ)) ^ 10 * errorEnvelope M (n + 2) / ((n + 2 : ℕ) : ℝ))))
      atTop (𝓝 0) := by
    have h := ((envelope_saving M).add (hsave2.const_mul 2)).const_mul (864 * 16 ^ 4 * 2)
    simpa only [mul_zero, add_zero] using h
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hmain : ∀ᶠ n : ℕ in atTop,
      ‖(∫ x in (0 : ℝ)..1, model n x) - ∫ x in (0 : ℝ)..1, (arcs n).indicator (F n) x‖ ≤
        ε * (n : ℝ) := by
    filter_upwards [hpre, hpre2, hsep, hlog, eventually_ge_atTop (3 : ℕ),
      hg.eventually_lt_const hε] with n h1 h2 h3 h4 h5 h6
    have hQ1 : 1 ≤ cutoff n := by
      unfold cutoff
      have h : 1 ≤ Nat.log 2 (n + 2) := by
        have := Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ n + 2)
        omega
      calc 1 = 1 ^ 2 := rfl
        _ ≤ (Nat.log 2 (n + 2)) ^ 2 := Nat.pow_le_pow_left h 2
    have hb := total_bound h5 h3 hQ1 h4 hM.le
      (fun q a hq hQ => h1 q a hq hQ) (fun q a hq hQ => h2 q a hq hQ)
    have hL2 : 1 ≤ Real.log ((n + 2 : ℕ) : ℝ) := by
      have := Real.log_le_log (by positivity)
        (by exact_mod_cast (by omega : n ≤ n + 2) : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ))
      linarith
    have henv1 : 0 ≤ errorEnvelope M n := errorEnvelope_nonneg hM.le h4
    have henv2 : 0 ≤ errorEnvelope M (n + 2) := errorEnvelope_nonneg hM.le hL2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn2p : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hstep1 : (Real.log (n : ℝ)) ^ 9 * errorEnvelope M n ≤
        (Real.log (n : ℝ)) ^ 10 * errorEnvelope M n := by
      have hp : (Real.log (n : ℝ)) ^ 9 ≤ (Real.log (n : ℝ)) ^ 10 :=
        pow_le_pow_right₀ h4 (by decide)
      exact mul_le_mul_of_nonneg_right hp henv1
    have hstep2 : (Real.log (n : ℝ)) ^ 8 * errorEnvelope M (n + 2) ≤
        (Real.log ((n + 2 : ℕ) : ℝ)) ^ 10 * errorEnvelope M (n + 2) := by
      have hmono : Real.log (n : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity)
          (by exact_mod_cast (by omega : n ≤ n + 2) : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ))
      have hp : (Real.log (n : ℝ)) ^ 8 ≤ (Real.log ((n + 2 : ℕ) : ℝ)) ^ 8 :=
        pow_le_pow_left₀ (by linarith) hmono 8
      have hp2 : (Real.log ((n + 2 : ℕ) : ℝ)) ^ 8 ≤ (Real.log ((n + 2 : ℕ) : ℝ)) ^ 10 :=
        pow_le_pow_right₀ hL2 (by decide)
      exact mul_le_mul_of_nonneg_right (hp.trans hp2) henv2
    have hA : (Real.log (n : ℝ)) ^ 10 * errorEnvelope M n ≤
        ((Real.log (n : ℝ)) ^ 10 * errorEnvelope M n / (n : ℝ) +
          2 * ((Real.log ((n + 2 : ℕ) : ℝ)) ^ 10 * errorEnvelope M (n + 2) / ((n + 2 : ℕ) : ℝ))) *
          (n : ℝ) := by
      have hdiv : (Real.log (n : ℝ)) ^ 10 * errorEnvelope M n / (n : ℝ) * (n : ℝ) =
          (Real.log (n : ℝ)) ^ 10 * errorEnvelope M n := div_mul_cancel₀ _ hn0.ne'
      have hpos : 0 ≤ 2 * ((Real.log ((n + 2 : ℕ) : ℝ)) ^ 10 * errorEnvelope M (n + 2) /
          ((n + 2 : ℕ) : ℝ)) * (n : ℝ) := by positivity
      linarith
    have hB : (Real.log ((n + 2 : ℕ) : ℝ)) ^ 10 * errorEnvelope M (n + 2) ≤
        ((Real.log (n : ℝ)) ^ 10 * errorEnvelope M n / (n : ℝ) +
          2 * ((Real.log ((n + 2 : ℕ) : ℝ)) ^ 10 * errorEnvelope M (n + 2) / ((n + 2 : ℕ) : ℝ))) *
          (n : ℝ) := by
      have key : (Real.log ((n + 2 : ℕ) : ℝ)) ^ 10 * errorEnvelope M (n + 2) ≤
          ((Real.log ((n + 2 : ℕ) : ℝ)) ^ 10 * errorEnvelope M (n + 2) / ((n + 2 : ℕ) : ℝ)) *
            (2 * (n : ℝ)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hn2p]
        have hnn : (2 : ℝ) * (n : ℝ) ≥ ((n + 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * n ≥ n + 2)
        have hX : 0 ≤ (Real.log ((n + 2 : ℕ) : ℝ)) ^ 10 * errorEnvelope M (n + 2) := by positivity
        nlinarith
      have hpos : 0 ≤ (Real.log (n : ℝ)) ^ 10 * errorEnvelope M n / (n : ℝ) * (n : ℝ) := by
        positivity
      nlinarith
    calc ‖(∫ x in (0 : ℝ)..1, model n x) - ∫ x in (0 : ℝ)..1, (arcs n).indicator (F n) x‖
        ≤ 864 * 16 ^ 4 * ((Real.log (n : ℝ)) ^ 9 * errorEnvelope M n +
            (Real.log (n : ℝ)) ^ 8 * errorEnvelope M (n + 2)) := hb
      _ ≤ 864 * 16 ^ 4 * ((Real.log (n : ℝ)) ^ 10 * errorEnvelope M n +
            (Real.log ((n + 2 : ℕ) : ℝ)) ^ 10 * errorEnvelope M (n + 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hstep1 hstep2) (by positivity)
      _ ≤ 864 * 16 ^ 4 * (((Real.log (n : ℝ)) ^ 10 * errorEnvelope M n / (n : ℝ) +
            2 * ((Real.log ((n + 2 : ℕ) : ℝ)) ^ 10 * errorEnvelope M (n + 2) /
              ((n + 2 : ℕ) : ℝ))) * (n : ℝ) +
            ((Real.log (n : ℝ)) ^ 10 * errorEnvelope M n / (n : ℝ) +
            2 * ((Real.log ((n + 2 : ℕ) : ℝ)) ^ 10 * errorEnvelope M (n + 2) /
              ((n + 2 : ℕ) : ℝ))) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)
      _ = (864 * 16 ^ 4 * 2 * ((Real.log (n : ℝ)) ^ 10 * errorEnvelope M n / (n : ℝ) +
            2 * ((Real.log ((n + 2 : ℕ) : ℝ)) ^ 10 * errorEnvelope M (n + 2) /
              ((n + 2 : ℕ) : ℝ)))) * (n : ℝ) := by ring
      _ ≤ ε * (n : ℝ) := mul_le_mul_of_nonneg_right (le_of_lt h6) (Nat.cast_nonneg n)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmain
  exact ⟨N, fun n hn => hN n hn⟩

end

end Conjectures.Cuts.Taskdf66078f0d38b0a329672618_aux

theorem Conjectures.Cuts.Taskdf66078f0d38b0a329672618 :
    ∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           Even x4 →             have x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ);             have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x8) * Complex.I);             have x9 : Finset ℕ := {x9 ∈ Finset.range (x4 + (1 : ℕ)) | (3 : ℕ) * x9 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x9};             have x10 : ℝ → ℂ := fun (x10 : ℝ) => ((∑ x11 ∈ x9, ↑(x7 x11) * x8 (↑x11 * x10)) * ∑ x11 ∈ Finset.range (x4 + (3 : ℕ)), ↑(x7 x11) * x8 (↑x11 * x10)) * ∑ x11 ∈ Finset.range (3 : ℕ), x8 (-(↑(x4 + (2 : ℕ) * x11 - (2 : ℕ)) * x10));             have x11 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);             have x12 : Set ℝ := {x12 : ℝ | ∃ (x13 : ℕ) (x14 : ℕ), (1 : ℕ) ≤ x13 ∧ x13 ≤ x11 ∧ x14 ≤ x13 ∧ x14.Coprime x13 ∧ |x12 - ↑x14 / ↑x13| ≤ ↑x11 / (↑x13 * ↑x4)};             have x13 : ℝ → ℂ := fun (x13 : ℝ) => ∑ x14 ∈ Finset.Icc (1 : ℕ) x11, ∑ x15 ∈ Finset.range (x14 + (1 : ℕ)) with x15.Coprime x14, if |x13 - ↑x15 / ↑x14| ≤ ↑x11 / (↑x14 * ↑x4) then ((↑(ArithmeticFunction.moebius x14) ^ (2 : ℕ) / ↑x14.totient ^ (2 : ℕ) * ∑ x16 ∈ x9, x8 (↑x16 * (x13 - ↑x15 / ↑x14))) * ∑ x16 ∈ Finset.range (x4 + (3 : ℕ)), x8 (↑x16 * (x13 - ↑x15 / ↑x14))) * ∑ x16 ∈ Finset.range (3 : ℕ), x8 (-(↑(x4 + (2 : ℕ) * x16 - (2 : ℕ)) * x13)) else (0 : ℂ);             (∫ (x14 : ℝ) in (0 : ℝ)..(1 : ℝ), x13 x14).re ≤ (∫ (x14 : ℝ) in (0 : ℝ)..(1 : ℝ), x12.indicator x10 x14).re + x1 * ↑x4 := by
  intro x1 hx1
  obtain ⟨N, hN⟩ := Conjectures.Cuts.Taskdf66078f0d38b0a329672618_aux.main x1 hx1
  refine ⟨N, fun n hn heven => ?_⟩
  dsimp only
  change (∫ x in (0 : ℝ)..1, Conjectures.Cuts.Taskdf66078f0d38b0a329672618_aux.model n x).re ≤
    (∫ x in (0 : ℝ)..1,
      (arcs n).indicator
        (Conjectures.Cuts.Taskdf66078f0d38b0a329672618_aux.F n) x).re + x1 * (n : ℝ)
  have hb := hN n hn
  have hre : ((∫ x in (0 : ℝ)..1, Conjectures.Cuts.Taskdf66078f0d38b0a329672618_aux.model n x) -
      ∫ x in (0 : ℝ)..1,
        (arcs n).indicator
          (Conjectures.Cuts.Taskdf66078f0d38b0a329672618_aux.F n) x).re ≤
      ‖(∫ x in (0 : ℝ)..1, Conjectures.Cuts.Taskdf66078f0d38b0a329672618_aux.model n x) -
        ∫ x in (0 : ℝ)..1,
          (arcs n).indicator
            (Conjectures.Cuts.Taskdf66078f0d38b0a329672618_aux.F n) x‖ := Complex.re_le_norm _
  have hre2 : ((∫ x in (0 : ℝ)..1, Conjectures.Cuts.Taskdf66078f0d38b0a329672618_aux.model n x) -
      ∫ x in (0 : ℝ)..1,
        (arcs n).indicator
          (Conjectures.Cuts.Taskdf66078f0d38b0a329672618_aux.F n) x).re =
      (∫ x in (0 : ℝ)..1, Conjectures.Cuts.Taskdf66078f0d38b0a329672618_aux.model n x).re -
      (∫ x in (0 : ℝ)..1,
        (arcs n).indicator
          (Conjectures.Cuts.Taskdf66078f0d38b0a329672618_aux.F n) x).re := by simp
  linarith
