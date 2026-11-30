import Mathlib
import Conjectures.Goldbach.PacketProgressionLeakage
import Conjectures.Goldbach.PacketLagEnergyIdentity
import Conjectures.Goldbach.PacketShortWheelError
import Conjectures.Goldbach.CosetUnitCrt
import Conjectures.Goldbach.UnitPrimeAway
import Conjectures.Goldbach.UnitPrimeDivides

/-!
The modulus-seven character projector and the full modulus-210 long-lag reduction.

The signed grouping and the local character kernel follow Section 2 of
Our Proof Project, The global 1+2 Goldbach conjecture, especially (2.12).
The analytic estimates of that paper are independent of this argument.
https://github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture/blob/d5de7d8279fa276736c7413eae9557bd59670378/section-4/analytic-bounds.tex#L414-L419

The divisor-grid estimate below is from our proof of
L-goldbach-cut-fd5e9fa060c201ab25706482. Its three analytic inputs were
proved by SaladDay. The wheel calibration uses the same CRT and unit-pair
counts as our reduction L-goldbach-cut-4884ab4a0ee99099642d4c8d.
-/

noncomputable section

open MeasureTheory
open Conjectures.Goldbach.PacketProgressionLeakage_aux
open Conjectures.Goldbach.PacketShortWheelError_aux
open Conjectures.Goldbach.PacketShortWheelError_aux.GoldbachPacket

namespace Conjectures.Cuts.DivisorGridFourier

private def weight (d k : ℕ) : ℝ := if 0 < k ∧ d ∣ k then 1 else 0

private def grid (d h : ℕ) : ℝ := if d ∣ h then 1 else 0

private def lags (n : ℕ) := Finset.Icc ((length n)^2 + 1) n

private def gridSum (n d : ℕ) : ℝ :=
  ∑ h ∈ lags n, grid d h * ((n+1-h : ℕ) * cosineMoment n h)

private def corrSum (n d : ℕ) : ℝ :=
  ∑ h ∈ lags n, correlation n h (weight d) * cosineMoment n h

private theorem sum_multiples {A : Type*} [AddCommMonoid A] (d m : ℕ) (hd : 0 < d)
    (f : ℕ → A) :
    (∑ k ∈ Finset.range (m+1), if 0 < k ∧ d ∣ k then f k else 0) =
      ∑ j ∈ Finset.range (m/d), f (d*(j+1)) := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun j _ => d*(j+1))
  · intro j hj
    have hj' : j+1 ≤ m/d := Finset.mem_range.mp hj
    have hle := (Nat.le_div_iff_mul_le hd).mp hj'
    have hkm : d*(j+1) ≤ m := by simpa only [Nat.mul_comm d] using hle
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkm),
      Nat.mul_pos hd (Nat.succ_pos j), dvd_mul_right d _⟩
  · intro i _ j _ hij
    exact Nat.succ.inj (Nat.mul_left_cancel hd hij)
  · intro k hk
    obtain ⟨hkm, hkpos, j, rfl⟩ := Finset.mem_filter.mp hk
    cases j with
    | zero => simp at hkpos
    | succ j =>
      refine ⟨j, Finset.mem_range.mpr ?_, rfl⟩
      apply (Nat.le_div_iff_mul_le hd).mpr
      simpa [Nat.mul_comm] using Nat.le_of_lt_succ (Finset.mem_range.mp hkm)
  · intro j _
    rfl

private theorem spectrum (n d : ℕ) (hd : 0 < d) (t : ℝ) :
    GoldbachBudget.spec n (weight d) t = Pf d (n/d) t := by
  unfold GoldbachBudget.spec
  calc
    _ = ∑ k ∈ Finset.range (n+1),
          if 0 < k ∧ d ∣ k then Ef ((k:ℝ)*t) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : 0 < k ∧ d ∣ k <;> simp [weight, hk, GoldbachBudget.phase, Ef]
    _ = ∑ j ∈ Finset.range (n/d), Ef (((d*(j+1):ℕ):ℝ)*t) :=
      sum_multiples d n hd (fun k => Ef ((k:ℝ)*t))
    _ = _ := by
      unfold Pf
      apply Finset.sum_congr rfl
      intro j _
      unfold Ef
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring

private theorem correlation_eq (n h d : ℕ) (hh : h ≤ n) (hd : 0 < d) :
    correlation n h (weight d) = if d ∣ h then (((n-h)/d : ℕ) : ℝ) else 0 := by
  unfold correlation
  rw [show n+1-h = (n-h)+1 by omega]
  by_cases hhg : d ∣ h
  · rw [ite_eq_left hhg]
    calc
      _ = ∑ k ∈ Finset.range ((n-h)+1), if 0 < k ∧ d ∣ k then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : 0 < k ∧ d ∣ k
        · have hk' : 0 < k+h ∧ d ∣ k+h := ⟨by omega, dvd_add hk.2 hhg⟩
          simp [weight, hk, hk']
        · simp [weight, hk]
      _ = _ := by rw [sum_multiples d (n-h) hd (fun _ => (1:ℝ))]; simp
  · rw [ite_eq_right hhg]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : 0 < k ∧ d ∣ k
    · have hk' : ¬ d ∣ k+h := fun hc => hhg ((Nat.dvd_add_right hk.2).mp hc)
      simp [weight, hk, hk']
    · simp [weight, hk]

/-- On a divisible lag the endpoint discrepancy is the remainder plus one. -/
private theorem rounding (n h d : ℕ) (hh : h ≤ n) (hd : 0 < d) :
    |grid d h * ((n+1-h:ℕ):ℝ) - d * correlation n h (weight d)| ≤ d := by
  rw [correlation_eq n h d hh hd]
  by_cases hg : d ∣ h
  · simp only [grid, hg, ↓reduceIte, one_mul]
    have he : Nat.mod (n-h) d + d * ((n-h)/d) = n-h := Nat.mod_add_div _ _
    have hr : (Nat.mod (n-h) d : ℝ) + d * (((n-h)/d:ℕ):ℝ) = ((n-h:ℕ):ℝ) := by
      exact_mod_cast he
    have hlt : Nat.mod (n-h) d + 1 ≤ d := Nat.mod_lt _ hd
    have hlt' : (Nat.mod (n-h) d : ℝ) + 1 ≤ d := by exact_mod_cast hlt
    rw [show n+1-h = (n-h)+1 by omega, Nat.cast_add, Nat.cast_one]
    rw [show ((n-h:ℕ):ℝ) + 1 - d * (((n-h)/d:ℕ):ℝ) = (Nat.mod (n-h) d : ℝ) + 1 by linarith]
    exact (abs_of_nonneg (by positivity)).le.trans hlt'
  · simp [grid, hg]

private theorem rounding_sum (n d : ℕ) (hd : 0 < d) :
    |gridSum n d - d*corrSum n d| ≤ n * (d * cosineMoment n 0) := by
  have hm : 0 ≤ cosineMoment n 0 := (abs_nonneg _).trans (cosineMomentBound n 0)
  have hc : (lags n).card ≤ n := by
    rw [lags, Nat.card_Icc]
    omega
  unfold gridSum corrSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _h ∈ lags n, (d:ℝ)*cosineMoment n 0 := by
      apply Finset.sum_le_sum
      intro h hh
      have hhn := (Finset.mem_Icc.mp hh).2
      rw [show grid d h * (((n+1-h:ℕ):ℝ) * cosineMoment n h) -
          d * (correlation n h (weight d) * cosineMoment n h) =
          (grid d h * ((n+1-h:ℕ):ℝ) - d * correlation n h (weight d)) * cosineMoment n h by ring,
        abs_mul]
      exact mul_le_mul (rounding n h d hhn hd) (cosineMomentBound n h) (abs_nonneg _)
        (Nat.cast_nonneg d)
    _ = ((lags n).card:ℝ) * (d * cosineMoment n 0) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

private def energy (n d : ℕ) : ℝ :=
  ∫ t in (0:ℝ)..1, (resonant n).indicator (fun u => ‖Pf d (n/d) u‖^2) t

private theorem energy_eq (n d : ℕ) (hd : 0 < d) :
    energy n d = shortPart n (weight d) + 2*corrSum n d := by
  have hi : (∫ t in (0:ℝ)..1, (resonant n).indicator
      (fun u => ‖GoldbachBudget.spec n (weight d) u‖^2) t) =
      shortPart n (weight d) + 2*corrSum n d :=
    Conjectures.Goldbach.PacketLagEnergyIdentity n (weight d)
  simpa only [energy, spectrum n d hd] using hi

private theorem energy_nonneg (n d : ℕ) : 0 ≤ energy n d :=
  intervalIntegral.integral_nonneg (by norm_num) fun t _ =>
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) t

/-- The resonant set is contained in the minor arcs, where progression leakage is small. -/
private theorem energy_le (n d : ℕ) (hn : 0 < n) (hd : 0 < d) (hdQ : d ≤ Qf n) :
    energy n d ≤ 2*Real.pi*n/(Qf n) := by
  have hc : Continuous (fun t => packet (length n) t / (length n:ℝ)) := by
    unfold packet
    fun_prop
  have hm : MeasurableSet (resonant n) := (arcsf_measurable n).compl.inter
    (isOpen_lt (continuous_const : Continuous (fun _ : ℝ => (1:ℝ)/2)) hc).measurableSet
  have hs : resonant n ⊆ (arcsf n)ᶜ := fun _ ht => ht.1
  have hi {s : Set ℝ} (h : MeasurableSet s) :
      IntervalIntegrable (s.indicator (fun t => ‖Pf d (n/d) t‖^2)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact ((Pf_cont d (n/d)).intervalIntegrable (μ := volume) 0 1).1.indicator h
  apply le_trans _ (main_bound n d (n/d) hn hd hdQ)
  apply intervalIntegral.integral_mono_on (by norm_num) (hi hm) (hi (arcsf_measurable n).compl)
  exact fun t _ => Set.indicator_le_indicator_of_subset hs (fun u => sq_nonneg _) t

private theorem eventually_energy (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ d, 0 < d → d ≤ 210 → energy n d ≤ η*n := by
  obtain ⟨K,hK⟩ := exists_nat_ge (2*Real.pi/η)
  refine ⟨2^(max 210 K), ?_⟩
  intro n hn d hd hcap
  have hnpos : 0 < n := lt_of_lt_of_le (pow_pos (by decide : 0 < 2) _) hn
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (show 2^(max 210 K) ≤ n+2 by omega)
  have hQ : max 210 K ≤ Qf n := hlog.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hdQ := hcap.trans ((le_max_left 210 K).trans hQ)
  have hQpos : (0:ℝ) < Qf n := by exact_mod_cast hd.trans_le hdQ
  have hKQ : (K:ℝ) ≤ Qf n := by exact_mod_cast (le_max_right 210 K).trans hQ
  have hpi := (div_le_iff₀ hη).mp (hK.trans hKQ)
  apply (energy_le n d hnpos hd hdQ).trans
  apply (div_le_iff₀ hQpos).mpr
  calc
    _ ≤ ((Qf n:ℝ)*η)*n := mul_le_mul_of_nonneg_right hpi (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The triangular divisor-grid sum is sublinear uniformly for all needed denominators. -/
private theorem eventually_grid (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ d, 0 < d → d ≤ 210 → |gridSum n d| ≤ ε*n := by
  let η := ε/420
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨E,hE⟩ := eventually_energy η hη
  obtain ⟨S,hS⟩ := maskLogDecay 4 (η/288) (by positivity)
  obtain ⟨Z,hZ⟩ := maskLogDecay 0 η hη
  refine ⟨max 1 (max E (max S Z)), ?_⟩
  intro n hn d hd hcap
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hwt (k : ℕ) (_hk : k ≤ n) : |weight d k| ≤ 4*(1+Real.log (n:ℝ)) := by
    unfold weight
    split <;> norm_num <;> linarith
  have harea := hS n (by omega)
  rw [← zeroMoment] at harea
  have hshort : |shortPart n (weight d)| ≤ η*n := by
    apply (shortAtLogScale n hn1 _ hwt).trans
    have hb := mul_le_mul_of_nonneg_left harea hn0
    linarith only [hb]
  have henergy : |energy n d| ≤ η*n := by
    rw [abs_of_nonneg (energy_nonneg n d)]
    exact hE n (by omega) d hd hcap
  have hcorr : |corrSum n d| ≤ η*n := by
    have h := abs_sub (energy n d) (shortPart n (weight d))
    rw [show energy n d - shortPart n (weight d) = 2*corrSum n d by
      linarith only [energy_eq n d hd], abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
    linarith only [h,hshort,henergy]
  have hzero : cosineMoment n 0 ≤ η := by
    simpa only [pow_zero, one_mul, ← zeroMoment] using hZ n (by omega)
  have hm : 0 ≤ cosineMoment n 0 := (abs_nonneg _).trans (cosineMomentBound n 0)
  have hdR : (d:ℝ) ≤ 210 := by exact_mod_cast hcap
  have hr : |gridSum n d - d*corrSum n d| ≤ 210*(η*n) := calc
    _ ≤ n * (d * cosineMoment n 0) := rounding_sum n d hd
    _ ≤ n * (210*η) := mul_le_mul_of_nonneg_left (mul_le_mul hdR hzero hm (by norm_num)) hn0
    _ = _ := by ring
  have hc : |(d:ℝ)*corrSum n d| ≤ 210*(η*n) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    exact mul_le_mul hdR hcorr (abs_nonneg _) (by norm_num)
  have ht := abs_add_le (gridSum n d - d*corrSum n d) (d*corrSum n d)
  rw [sub_add_cancel] at ht
  dsimp [η] at hr hc
  linarith only [ht,hr,hc]

end Conjectures.Cuts.DivisorGridFourier

open scoped Classical
open MeasureTheory
open Conjectures.Goldbach.PacketShortWheelError_aux.GoldbachBudget

namespace PrimePairProjector

/-- The high band already deletes every prime factor of 210 once n reaches 343. -/
theorem high_coprime {n k : ℕ} (hn : 343 ≤ n) (ha : high n k ≠ 0) : k.Coprime 210 := by
  by_cases hp : k.Prime
  · have hk : 7 < k := by
      by_contra! h
      have hsmall := (Nat.pow_le_pow_left h 3).trans hn
      exact ha (by simp [high, low, hsmall])
    apply hp.coprime_iff_not_dvd.mpr
    rw [show 210 = 2*3*5*7 by decide, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul]
    rintro (((h | h) | h) | h) <;>
      have := Nat.le_of_dvd (by decide) h <;> omega
  · exact (ha (by simp [high, low, w, hp])).elim

/-- All lifts of a given character to divisors of 210 agree on the high prime weight. -/
theorem high_changeLevel {n k u v : ℕ} (hn : 343 ≤ n) (huv : u ∣ v) (hv : v ∣ 210)
    (χ : DirichletCharacter ℂ u) :
    (high n k : ℂ) * (χ.changeLevel huv) (k : ZMod v) = (high n k : ℂ) * χ (k : ZMod u) := by
  by_cases hk : high n k = 0
  · simp [hk]
  · have hc := (high_coprime hn hk).of_dvd_right hv
    have h := χ.changeLevel_eq_cast_of_dvd' huv (Nat.isCoprime_iff_coprime.mpr hc)
    simpa only [Int.cast_natCast] using congrArg (fun z : ℂ => (high n k : ℂ)*z) h

private abbrev Ch := DirichletCharacter ℂ 7

private def kernel7 (χ : Ch) (k h : ℕ) : ℂ :=
  χ ((k : ZMod 7)⁻¹) * χ ((k+h : ℕ) : ZMod 7)

/-- The unnormalized specialization of the paper's formula (2.12) to the prime seven. -/
theorem kernel7_sum (k h : ℕ) (hk : k.Coprime 7) (hj : (k+h).Coprime 7) :
    ∑ χ ∈ (Finset.univ.erase (1 : Ch)), kernel7 χ k h =
      (if 7 ∣ h then (6:ℂ) else 0) - 1 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hu := (ZMod.isUnit_iff_coprime k 7).mpr hk
  have hv := (ZMod.isUnit_iff_coprime (k+h) 7).mpr hj
  have heq : (k : ZMod 7) = ((k+h : ℕ) : ZMod 7) ↔ 7 ∣ h := by
    simp [Nat.cast_add, ZMod.natCast_eq_zero_iff]
  have h1 : kernel7 (1 : Ch) k h = 1 := by
    simp only [kernel7, MulChar.one_apply hu.inv, MulChar.one_apply hv, one_mul]
  apply eq_sub_of_add_eq
  calc
    _ = ∑ χ : Ch, kernel7 χ k h := by
      simpa only [h1] using
        (Finset.sum_erase_add Finset.univ (fun χ : Ch => kernel7 χ k h) (Finset.mem_univ 1))
    _ = _ := by
      simpa only [kernel7, heq, show Nat.totient 7 = 6 by decide, Nat.cast_ofNat] using
        DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (((k+h : ℕ) : ZMod 7))

/-- An exact identity for every lag, including at the ends of the summation interval. -/
theorem high_pair_projector (n h : ℕ) (hn : 343 ≤ n) :
    (∑ χ ∈ (Finset.univ.erase (1 : Ch)), ∑ k ∈ Finset.range (n+1-h),
      ((high n k * high n (k+h) : ℝ) : ℂ) * kernel7 χ k h) =
      ((if 7 ∣ h then (6:ℂ) else 0) - 1) *
        ∑ k ∈ Finset.range (n+1-h), ((high n k * high n (k+h) : ℝ) : ℂ) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum]
  by_cases hk : high n k = 0
  · simp [hk]
  by_cases hj : high n (k+h) = 0
  · simp [hj]
  have hd : 7 ∣ 210 := by decide
  rw [kernel7_sum _ _ ((high_coprime hn hk).of_dvd_right hd) ((high_coprime hn hj).of_dvd_right hd),
    mul_comm]

open Conjectures.Goldbach.PacketShortWheelError_aux.GoldbachPacket

def realWeight (n : ℕ) (χ : Ch) (k : ℕ) : ℝ := high n k * (χ (k : ZMod 7)).re
def imagWeight (n : ℕ) (χ : Ch) (k : ℕ) : ℝ := high n k * (χ (k : ZMod 7)).im

private theorem kernel_real (n k h : ℕ) (χ : Ch) :
    (((high n k * high n (k+h) : ℝ) : ℂ) * kernel7 χ k h).re =
      realWeight n χ k * realWeight n χ (k+h) + imagWeight n χ k * imagWeight n χ (k+h) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  unfold kernel7 realWeight imagWeight
  rw [← MulChar.inv_apply', ← MulChar.star_apply']
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, zero_mul, sub_zero]
  ring

/-- This allows the actual signed cosine mask and any choice of long-lag cutoff. -/
theorem signed_projection (n : ℕ) (hn : 343 ≤ n) (H : Finset ℕ) (V : ℕ → ℝ) :
    (∑ χ ∈ (Finset.univ.erase (1 : Ch)), ∑ h ∈ H,
      (correlation n h (realWeight n χ) + correlation n h (imagWeight n χ)) * V h) =
    ∑ h ∈ H, (((if 7 ∣ h then (6:ℝ) else 0) - 1) * correlation n h (high n)) * V h := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  rw [← Finset.sum_mul]
  apply congrArg (fun b : ℝ => b * V h)
  have he := congrArg Complex.re (high_pair_projector n h hn)
  simp only [Complex.re_sum, kernel_real, Finset.sum_add_distrib] at he
  by_cases hh : 7 ∣ h <;>
    simpa [Complex.re_sum, Finset.sum_add_distrib, correlation, hh, Complex.mul_re] using he

def unitPairs (q h : ℕ) := ((Finset.range q).filter fun r =>
  r.Coprime q ∧ (h+q-r).Coprime q).card

def density30 (h : ℕ) : ℝ := (30 / 8^2 : ℝ) * unitPairs 30 h
def density210 (h : ℕ) : ℝ := (210 / 48^2 : ℝ) * unitPairs 210 h

/-- The wheel-model contribution in the five nonprincipal characters is exactly
35 times the mod-210 correction, including at lags divisible by seven. -/
theorem projected_density (h : ℕ) :
    ((if 7 ∣ h then (6:ℝ) else 0) - 1)*density210 h = 35*(density210 h - density30 h) := by
  have hCRT : unitPairs 210 h = unitPairs 30 h * unitPairs 7 h := by
    simpa only [unitPairs, ZMod.coprime_mod_iff_coprime] using
      Conjectures.Goldbach.CosetUnitCrt h 30 7 (by decide) (by decide) (by decide)
  unfold density210 density30
  rw [hCRT, Nat.cast_mul]
  by_cases hh : 7 ∣ h
  · have hc : unitPairs 7 h = 6 :=
      Conjectures.Goldbach.UnitPrimeDivides 7 h (by decide) hh
    rw [hc]
    simp [hh]
    ring
  · have hc : unitPairs 7 h = 5 :=
      Conjectures.Goldbach.UnitPrimeAway 7 h (by decide) hh
    rw [hc]
    simp [hh]
    ring

def longLags (n : ℕ) := Finset.Icc ((length n)^2+1) n

private theorem high_bound (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ n) :
    |high n k| ≤ 4*(1+Real.log (n:ℝ)) := by
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  unfold high low
  by_cases hsmall : k^3 ≤ n
  · simp [hsmall]; linarith
  · simp only [hsmall, ↓reduceIte, sub_zero, w]
    by_cases hp : k.Prime
    · have hp1 : (1:ℝ) ≤ k := by exact_mod_cast hp.one_lt.le
      rw [ite_eq_left hp, abs_of_nonneg (Real.log_nonneg hp1)]
      linarith [Real.log_le_log (by linarith : 0 < (k:ℝ)) (by exact_mod_cast hk : (k:ℝ) ≤ n)]
    · simp [hp]; linarith

private theorem short_and_energy (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a : ℕ → ℝ, (∀ k ≤ n, |a k| ≤ 4*(1+Real.log (n:ℝ))) →
      -(ε*n) ≤ 2*∑ h ∈ longLags n, correlation n h a * cosineMoment n h := by
  obtain ⟨S,hS⟩ := maskLogDecay 4 (ε/288) (by positivity)
  refine ⟨max 1 S, ?_⟩
  intro n hn a ha
  have harea := hS n (by omega)
  rw [← zeroMoment] at harea
  have hshort := shortAtLogScale n (by omega) a ha
  have hb := mul_le_mul_of_nonneg_left harea (Nat.cast_nonneg (α := ℝ) n)
  let E := ∫ t in (0:ℝ)..1, (resonant n).indicator (fun x => ‖spec n a x‖^2) t
  have he : E = shortPart n a + 2*∑ h ∈ longLags n, correlation n h a * cosineMoment n h :=
    Conjectures.Goldbach.PacketLagEnergyIdentity n a
  have he0 : 0 ≤ E := intervalIntegral.integral_nonneg (by norm_num) fun t _ =>
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) t
  linarith only [hb, hshort, le_abs_self (shortPart n a), he, he0]

/-- With the actual mask, the signed long-lag projection has lower bound minus o(n). -/
theorem projected_prime_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, -(ε*n) ≤ 2*∑ h ∈ longLags n,
      (((if 7 ∣ h then (6:ℝ) else 0) - 1) * correlation n h (high n)) * cosineMoment n h := by
  obtain ⟨S,hS⟩ := short_and_energy (ε/10) (by positivity)
  refine ⟨max 343 S, ?_⟩
  intro n hn
  have hcard : (Finset.univ.erase (1:Ch)).card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 7]
    decide
  rw [← signed_projection n (by omega) (longLags n) (cosineMoment n), Finset.mul_sum]
  calc
    _ = ∑ _χ ∈ (Finset.univ.erase (1:Ch)), (-(ε/10*n) + -(ε/10*n)) := by
      simp [hcard]; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro χ _
      simp only [add_mul, Finset.sum_add_distrib, mul_add]
      apply add_le_add
      · apply hS n (by omega) (realWeight n χ)
        intro k hk
        unfold realWeight
        rw [abs_mul]
        apply le_trans _ (high_bound n (by omega) k hk)
        exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
          (χ.norm_le_one _)) (abs_nonneg _)).trans_eq (mul_one _)
      · apply hS n (by omega) (imagWeight n χ)
        intro k hk
        unfold imagWeight
        rw [abs_mul]
        apply le_trans _ (high_bound n (by omega) k hk)
        exact (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans
          (χ.norm_le_one _)) (abs_nonneg _)).trans_eq (mul_one _)

def residual (n h : ℕ) : ℝ :=
  correlation n h (high n) - ((n+1-h:ℕ):ℝ)*density210 h

def totalExcess (n : ℕ) : ℝ := 2*∑ h ∈ longLags n, residual n h * cosineMoment n h
def sameClassExcess (n : ℕ) : ℝ := 2*∑ h ∈ (longLags n).filter (fun h => 7 ∣ h),
  residual n h * cosineMoment n h
def modelShift (n : ℕ) : ℝ := 2*∑ h ∈ longLags n,
  (((n+1-h:ℕ):ℝ)*(density210 h - density30 h)) * cosineMoment n h

private theorem split_excess (n : ℕ) :
    6*sameClassExcess n - totalExcess n + 35*modelShift n =
      2*∑ h ∈ longLags n,
        (((if 7 ∣ h then (6:ℝ) else 0) - 1) * correlation n h (high n)) * cosineMoment n h := by
  unfold sameClassExcess totalExcess modelShift
  rw [Finset.sum_filter]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  unfold residual
  have hm := projected_density h
  by_cases hh : 7 ∣ h <;> simp only [hh, ↓reduceIte] at hm ⊢ <;>
    linear_combination -2 * ((n+1-h:ℕ):ℝ) * cosineMoment n h * hm

open Conjectures.Cuts.DivisorGridFourier

private theorem density_grid_formula (h : ℕ) :
    2*(density210 h - density30 h) = (5/192:ℝ) *
      (3*(7*grid 14 h - grid 2 h) + 3*(7*grid 42 h - grid 6 h) +
        (7*grid 70 h - grid 10 h) + (7*grid 210 h - grid 30 h)) := by
  have count_mul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
      unitPairs (a*b) h = unitPairs a h * unitPairs b h := by
    simpa only [unitPairs, ZMod.coprime_mod_iff_coprime] using
      Conjectures.Goldbach.CosetUnitCrt h a b ha hb hab
  have count_prime (p : ℕ) (hp : p.Prime) :
      (unitPairs p h : ℝ) = ((p : ℝ) - 2) + grid p h := by
    by_cases hd : p ∣ h
    · have hc : unitPairs p h = p-1 := Conjectures.Goldbach.UnitPrimeDivides p h hp hd
      rw [hc, Nat.cast_sub (le_trans (by decide : 1 ≤ 2) hp.two_le)]
      simp [grid, hd]; ring
    · have hc : unitPairs p h = p-2 := Conjectures.Goldbach.UnitPrimeAway p h hp hd
      rw [hc, Nat.cast_sub hp.two_le]; simp [grid, hd]
  have grid_mul (a b : ℕ) (hab : a.Coprime b) : grid (a*b) h = grid a h * grid b h := by
    have he : a*b ∣ h ↔ a ∣ h ∧ b ∣ h :=
      ⟨fun hh => ⟨(dvd_mul_right a b).trans hh, (dvd_mul_left b a).trans hh⟩,
       fun hh => hab.mul_dvd_of_dvd_of_dvd hh.1 hh.2⟩
    by_cases ha : a ∣ h <;> by_cases hb : b ∣ h <;> simp [grid, he, ha, hb]
  unfold density210 density30
  rw [count_mul 30 7 (by decide) (by decide) (by decide),
    count_mul 6 5 (by decide) (by decide) (by decide),
    count_mul 2 3 (by decide) (by decide) (by decide)]
  push_cast
  rw [count_prime 7 (by decide), count_prime 5 (by decide), count_prime 3 (by decide),
    count_prime 2 (by decide), grid_mul 7 30 (by decide), grid_mul 7 10 (by decide),
    grid_mul 7 6 (by decide), grid_mul 7 2 (by decide), grid_mul 6 5 (by decide),
    grid_mul 2 5 (by decide), grid_mul 2 3 (by decide)]
  ring

theorem model_shift_sublinear (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, modelShift n ≤ ε*n := by
  obtain ⟨N,hN⟩ := eventually_grid (ε/2) (by positivity)
  refine ⟨N, ?_⟩
  intro n hn
  have he : modelShift n = (5/192:ℝ) *
      (3*(7*gridSum n 14 - gridSum n 2) + 3*(7*gridSum n 42 - gridSum n 6) +
        (7*gridSum n 70 - gridSum n 10) + (7*gridSum n 210 - gridSum n 30)) := by
    simp only [modelShift, gridSum, lags, longLags, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h _
    linear_combination ((n+1-h:ℕ):ℝ) * cosineMoment n h * density_grid_formula h
  have hb (d : ℕ) (hd : 0 < d) (h30 : d ≤ 30) :
      7*gridSum n (7*d) - gridSum n d ≤ 8*((ε/2)*n) := by
    have h1 := (abs_le.mp (hN n hn (7*d) (by omega) (by omega))).2
    have h2 := (abs_le.mp (hN n hn d hd (by omega))).1
    linarith only [h1,h2]
  linarith only [he, hb 2 (by decide) (by decide), hb 6 (by decide) (by decide),
    hb 10 (by decide) (by decide), hb 30 (by decide) (by decide),
    mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)]

/-- For every positive epsilon the comparison holds for all sufficiently large n. -/
theorem comparison (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, totalExcess n ≤ 6*sameClassExcess n + ε*n := by
  obtain ⟨M,hM⟩ := model_shift_sublinear (ε/36) (by positivity)
  obtain ⟨S,hS⟩ := projected_prime_lower (ε/36) (by positivity)
  refine ⟨max M S, ?_⟩
  intro n hn
  linarith only [split_excess n, hM n (by omega), hS n (by omega)]

/-- Both excesses include the factor two and the precise triangular endpoint weights. -/
theorem only_seven_multiples_needed
    (hprime : ∃ P : ℕ, ∀ n ≥ P, Even n → sameClassExcess n ≤ (n:ℝ)/55296) :
    ∃ N : ℕ, ∀ n ≥ N, Even n → totalExcess n ≤ (n:ℝ)/4608 := by
  obtain ⟨S,hS⟩ := comparison (1/9216) (by norm_num)
  obtain ⟨P,hP⟩ := hprime
  refine ⟨max S P, ?_⟩
  intro n hn he
  linarith only [hS n (by omega), hP n (by omega) he]

end PrimePairProjector

/-! Centering on the 48 unit classes modulo 210 gives a positive quadratic form. -/
namespace PrimePairProjector

open Conjectures.Cuts.DivisorGridFourier
open Conjectures.Goldbach.PacketShortWheelError_aux.GoldbachPacket

private def unitClasses := (Finset.range 210).filter (fun r => r.Coprime 210)

private theorem forty_eight : unitClasses.card = 48 := by decide

private def classMark (r k : ℕ) : ℝ := if r = Nat.mod k 210 then 1 else 0

private def centeredClass (n r k : ℕ) : ℝ := high n k * (classMark r k - 1/48)

private theorem mark_sum (k : ℕ) (hk : k.Coprime 210) :
    ∑ r ∈ unitClasses, classMark r k = 1 := by
  have hm : Nat.mod k 210 ∈ unitClasses := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)), (ZMod.coprime_mod_iff_coprime ..).mpr hk⟩
  simp [classMark, hm]

private theorem same_residue (k h : ℕ) :
    Nat.mod k 210 = Nat.mod (k+h) 210 ↔ 210 ∣ h := by
  change Nat.ModEq 210 k (k+h) ↔ _
  rw [← ZMod.natCast_eq_natCast_iff]
  simp [ZMod.natCast_eq_zero_iff]

private theorem mark_product (k h : ℕ) (hk : k.Coprime 210) :
    ∑ r ∈ unitClasses, classMark r k * classMark r (k+h) = grid 210 h := by
  have hm : Nat.mod k 210 ∈ unitClasses := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)), (ZMod.coprime_mod_iff_coprime ..).mpr hk⟩
  calc
    _ = ∑ r ∈ unitClasses, if r = Nat.mod k 210 then classMark r (k+h) else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r = Nat.mod k 210 <;> simp [classMark,hr]
    _ = _ := by simp [Finset.sum_ite_eq', hm, classMark, grid, same_residue]

private theorem centered_mark_sum (k h : ℕ) (hk : k.Coprime 210) (hj : (k+h).Coprime 210) :
    (∑ r ∈ unitClasses, (classMark r k - 1/48)*(classMark r (k+h) - 1/48)) =
      grid 210 h - 1/48 := by
  calc
    _ = ∑ r ∈ unitClasses, (classMark r k * classMark r (k+h) -
        (1/48)*classMark r k - (1/48)*classMark r (k+h) + 1/48^2) := by
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        mark_product k h hk, mark_sum k hk, mark_sum (k+h) hj, Finset.sum_const,
        forty_eight, nsmul_eq_mul]
      ring

private theorem centered_pair (n k h : ℕ) (hn : 343 ≤ n) :
    48*(∑ r ∈ unitClasses, centeredClass n r k * centeredClass n r (k+h)) =
      (48*grid 210 h - 1) * (high n k * high n (k+h)) := by
  by_cases hk : high n k = 0
  · simp [centeredClass,hk]
  by_cases hj : high n (k+h) = 0
  · simp [centeredClass,hj]
  have he : (∑ r ∈ unitClasses, centeredClass n r k * centeredClass n r (k+h)) =
      (high n k * high n (k+h)) * ∑ r ∈ unitClasses,
        (classMark r k - 1/48) * (classMark r (k+h) - 1/48) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    unfold centeredClass
    ring
  rw [he, centered_mark_sum k h (high_coprime hn hk) (high_coprime hn hj)]
  ring

private theorem centered_correlation (n h : ℕ) (hn : 343 ≤ n) :
    48*(∑ r ∈ unitClasses, correlation n h (centeredClass n r)) =
      (48*grid 210 h - 1)*correlation n h (high n) := by
  unfold correlation
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => centered_pair n k h hn

private def primeProjection210 (n : ℕ) : ℝ := 2*∑ h ∈ longLags n,
  ((48*grid 210 h - 1)*correlation n h (high n)) * cosineMoment n h

private theorem prime_projection_210_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, -(ε*n) ≤ primeProjection210 n := by
  obtain ⟨S,hS⟩ := short_and_energy (ε/2304) (by positivity)
  refine ⟨max 343 S, ?_⟩
  intro n hn
  have hnlarge : 343 ≤ n := by omega
  have col (r : ℕ) : -(ε/2304*n) ≤ 2*∑ h ∈ longLags n,
      correlation n h (centeredClass n r) * cosineMoment n h := by
    apply hS n (by omega)
    intro k hk
    have hmark : |classMark r k - 1/48| ≤ 1 := by
      unfold classMark
      split <;> norm_num
    unfold centeredClass
    rw [abs_mul]
    exact ((mul_le_mul_of_nonneg_left hmark (abs_nonneg _)).trans_eq (mul_one _)).trans
      (high_bound n (by omega) k hk)
  calc
    _ = 48*∑ _r ∈ unitClasses, -(ε/2304*n) := by simp [forty_eight]; ring
    _ ≤ 48*∑ r ∈ unitClasses, 2*∑ h ∈ longLags n,
        correlation n h (centeredClass n r)*cosineMoment n h := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => col r)) (by norm_num)
    _ = _ := by
      unfold primeProjection210
      simp_rw [← centered_correlation n _ hnlarge]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (s := longLags n) (t := unitClasses)]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro h _
      ring

private theorem density210_grid (h : ℕ) : density210 h = (35/384:ℝ)*
    (15*grid 2 h + 15*grid 6 h + 5*grid 10 h + 5*grid 30 h +
      3*grid 14 h + 3*grid 42 h + grid 70 h + grid 210 h) := by
  have product (d : ℕ) (hc : (7:ℕ).Coprime d) : grid (7*d) h = grid 7 h * grid d h := by
    have he : 7*d ∣ h ↔ 7 ∣ h ∧ d ∣ h :=
      ⟨fun hh => ⟨(dvd_mul_right 7 d).trans hh,(dvd_mul_left d 7).trans hh⟩,
        fun hh => hc.mul_dvd_of_dvd_of_dvd hh.1 hh.2⟩
    by_cases h7 : 7 ∣ h <;> by_cases hd : d ∣ h <;> simp [grid,he,h7,hd]
  have hc := density_grid_formula h
  have hp := projected_density h
  rw [product 2 (by decide), product 6 (by decide), product 10 (by decide),
    product 30 (by decide)] at hc ⊢
  by_cases h7 : 7 ∣ h
  · have hg : grid 7 h = 1 := by simp [grid,h7]
    simp only [hg, one_mul, h7, ↓reduceIte] at hc hp ⊢
    linarith only [hc,hp]
  · have hg : grid 7 h = 0 := by simp [grid,h7]
    simp only [hg, zero_mul, h7, ↓reduceIte] at hc hp ⊢
    linarith only [hc,hp]

theorem density_on_multiples {h : ℕ} (hh : 210 ∣ h) : density210 h = 35/8 := by
  have g (d : ℕ) (hd : d ∣ 210) : grid d h = 1 := by simp [grid,hd.trans hh]
  rw [density210_grid, g 2 (by decide), g 6 (by decide), g 10 (by decide), g 30 (by decide),
    g 14 (by decide), g 42 (by decide), g 70 (by decide), g 210 (by decide)]
  norm_num

private def modelProjection210 (n : ℕ) : ℝ := 2*∑ h ∈ longLags n,
  ((48*grid 210 h - 1)*(((n+1-h:ℕ):ℝ)*density210 h)) * cosineMoment n h

private theorem model_projection_210_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, modelProjection210 n ≤ ε*n := by
  obtain ⟨N,hN⟩ := eventually_grid (ε/500) (by positivity)
  refine ⟨N, ?_⟩
  intro n hn
  have point (h : ℕ) : (48*grid 210 h - 1)*density210 h = 210*grid 210 h - density210 h := by
    by_cases hh : 210 ∣ h
    · rw [density_on_multiples hh]; norm_num [grid,hh]
    · simp [grid,hh]
  have he : modelProjection210 n = 2*(210*gridSum n 210 - (35/384:ℝ)*
      (15*gridSum n 2 + 15*gridSum n 6 + 5*gridSum n 10 + 5*gridSum n 30 +
        3*gridSum n 14 + 3*gridSum n 42 + gridSum n 70 + gridSum n 210)) := by
    simp only [modelProjection210, gridSum, lags, longLags, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro h _
    linear_combination 2*((n+1-h:ℕ):ℝ)*cosineMoment n h * point h -
      2*((n+1-h:ℕ):ℝ)*cosineMoment n h * density210_grid h
  have bound (d : ℕ) (hd : 0 < d) (hcap : d ≤ 210) := abs_le.mp (hN n hn d hd hcap)
  linarith only [he,(bound 210 (by decide) (by decide)).2, (bound 210 (by decide) (by decide)).1,
    (bound 2 (by decide) (by decide)).1, (bound 6 (by decide) (by decide)).1,
    (bound 10 (by decide) (by decide)).1, (bound 30 (by decide) (by decide)).1,
    (bound 14 (by decide) (by decide)).1, (bound 42 (by decide) (by decide)).1,
    (bound 70 (by decide) (by decide)).1, mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)]

/-- On the retained lags the unit-pair density has the single value 35/8. -/
def sameClass210 (n : ℕ) : ℝ := 2*∑ h ∈ (longLags n).filter (fun h => 210 ∣ h),
  (correlation n h (high n) - ((n+1-h:ℕ):ℝ)*(35/8)) * cosineMoment n h

private theorem split_full_wheel (n : ℕ) :
    48*sameClass210 n - totalExcess n + modelProjection210 n = primeProjection210 n := by
  unfold sameClass210 totalExcess modelProjection210 primeProjection210
  rw [Finset.sum_filter]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  unfold residual
  by_cases hh : 210 ∣ h
  · simp only [grid,hh,↓reduceIte,density_on_multiples hh]
    ring
  · simp only [grid,hh,↓reduceIte]
    ring

/-- Only lags divisible by the full wheel modulus are needed for an upper bound. -/
theorem comparison210 (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, totalExcess n ≤ 48*sameClass210 n + ε*n := by
  obtain ⟨M,hM⟩ := model_projection_210_upper (ε/2) (by positivity)
  obtain ⟨S,hS⟩ := prime_projection_210_lower (ε/2) (by positivity)
  refine ⟨max S M, ?_⟩
  intro n hn
  linarith only [split_full_wheel n, hM n (by omega), hS n (by omega)]

theorem only_wheel_multiples_needed
    (hprime : ∃ P : ℕ, ∀ n ≥ P, Even n → sameClass210 n ≤ (n:ℝ)/442368) :
    ∃ N : ℕ, ∀ n ≥ N, Even n → totalExcess n ≤ (n:ℝ)/4608 := by
  obtain ⟨S,hS⟩ := comparison210 (1/9216) (by norm_num)
  obtain ⟨P,hP⟩ := hprime
  refine ⟨max S P, ?_⟩
  intro n hn he
  linarith only [hS n (by omega), hP n (by omega) he]

end PrimePairProjector

namespace PrimePairProjector

open Conjectures.Cuts.DivisorGridFourier
open Conjectures.Goldbach.PacketShortWheelError_aux.GoldbachPacket

def apWeight (n r k : ℕ) : ℝ := high n k * classMark r k
def apEnergy (n r : ℕ) : ℝ :=
  ∫ t in (0:ℝ)..1, (resonant n).indicator (fun u => ‖spec n (apWeight n r) u‖^2) t

private theorem ap_correlation (n h : ℕ) (hn : 343 ≤ n) :
    (∑ r ∈ unitClasses, correlation n h (apWeight n r)) = grid 210 h * correlation n h (high n) := by
  unfold correlation
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : high n k = 0
  · simp [apWeight,hk]
  calc
    _ = (high n k * high n (k+h)) * ∑ r ∈ unitClasses, classMark r k * classMark r (k+h) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      unfold apWeight
      ring
    _ = _ := by rw [mark_product k h (high_coprime hn hk)]; ring

theorem exact_class_energy (n : ℕ) (hn : 343 ≤ n) :
    (∑ r ∈ unitClasses, apEnergy n r) - sameClass210 n =
      (∑ r ∈ unitClasses, shortPart n (apWeight n r)) + (35/4)*gridSum n 210 := by
  let raw := 2*∑ h ∈ (longLags n).filter (fun h => 210 ∣ h), correlation n h (high n)*cosineMoment n h
  have he (r : ℕ) : apEnergy n r = shortPart n (apWeight n r) +
      2*∑ h ∈ longLags n, correlation n h (apWeight n r)*cosineMoment n h :=
    Conjectures.Goldbach.PacketLagEnergyIdentity n (apWeight n r)
  have hsum : (∑ r ∈ unitClasses, apEnergy n r) = (∑ r ∈ unitClasses, shortPart n (apWeight n r)) + raw := by
    simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum]
    apply congrArg (fun x : ℝ => (∑ r ∈ unitClasses, shortPart n (apWeight n r)) + x)
    unfold raw
    rw [Finset.sum_filter, Finset.sum_comm]
    apply congrArg (fun x : ℝ => 2*x)
    apply Finset.sum_congr rfl
    intro h _
    rw [← Finset.sum_mul, ap_correlation n h hn]
    by_cases hh : 210 ∣ h <;> simp [grid,hh]
  have hsame : sameClass210 n = raw - (35/4)*gridSum n 210 := by
    unfold sameClass210 raw gridSum
    simp only [longLags, lags, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hh : 210 ∣ h <;> simp only [grid,hh,↓reduceIte] <;> ring
  linarith only [hsum,hsame]

/-- The remaining same-class excess is the full masked second moment in the 48 arithmetic
progressions, up to an error of absolute size o(n). -/
theorem energy_equivalence (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      |sameClass210 n - ∑ r ∈ unitClasses, apEnergy n r| ≤ ε*n := by
  obtain ⟨M,hM⟩ := maskLogDecay 4 (ε/(96*288)) (by positivity)
  obtain ⟨G,hG⟩ := eventually_grid (ε/18) (by positivity)
  refine ⟨max 343 (max M G), ?_⟩
  intro n hn
  have hmass := hM n (by omega)
  rw [← zeroMoment] at hmass
  have hmassn := mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg (α := ℝ) n)
  have hshort (r : ℕ) : |shortPart n (apWeight n r)| ≤ (ε/96)*n := by
    have hwt (k : ℕ) (hk : k ≤ n) : |apWeight n r k| ≤ 4*(1+Real.log (n:ℝ)) := by
      have hb := high_bound n (by omega) k hk
      by_cases he : r = Nat.mod k 210
      · simpa [apWeight,classMark,he] using hb
      · simpa [apWeight,classMark,he] using (abs_nonneg _).trans hb
    linarith only [shortAtLogScale n (by omega) _ hwt, hmassn]
  have hsum : |∑ r ∈ unitClasses, shortPart n (apWeight n r)| ≤ (ε/2)*n := calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ unitClasses, (ε/96)*n := Finset.sum_le_sum (fun r _ => hshort r)
    _ = _ := by simp [forty_eight]; ring
  have hg := hG n (by omega) 210 (by decide) (by decide)
  rw [abs_sub_comm, exact_class_energy n (by omega)]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 35/4)]
  linarith only [hsum,hg,mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)]

end PrimePairProjector

/-- The first premise of the accepted mod-210 reduction. -/
theorem Conjectures.Cuts.Task2165a42022a6926eccb9672b : (have x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) (x1 + (2 : ℕ)) ^ (2 : ℕ); have x2 : ℕ → Set ℝ := fun (x2 : ℕ) => {x3 : ℝ | ∃ (x4 : ℕ) (x5 : ℕ), (1 : ℕ) ≤ x4 ∧ x4 ≤ x1 x2 ∧ x5 ≤ x4 ∧ x5.Coprime x4 ∧ |x3 - (↑x5 : ℝ) / (↑x4 : ℝ)| ≤ (↑(x1 x2) : ℝ) / ((↑x4 : ℝ) * (↑x2 : ℝ))}; have x3 : ℕ → ℕ := fun (x3 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ)); have x4 : ℕ → ℝ → ℝ := fun (x4 : ℕ) (x5 : ℝ) => (∑ x6 ∈ Finset.range (x3 x4), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x6 + (1 : ℕ)) * x5)) / (↑(x3 x4) : ℝ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | x6 ∉ x2 x5 ∧ (1 / 2 : ℝ) < x4 x5 x6}; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => intervalIntegral ((x5 x6).indicator fun (x8 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * (↑x7 : ℝ) * x8)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log (↑x7 : ℝ) else (0 : ℝ); have x8 : ℕ → ℕ → ℝ := fun (x8 x9 : ℕ) => if x9 ^ (3 : ℕ) ≤ x8 then x7 x9 else (0 : ℝ); have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => x7 x10 - x8 x9 x10; have x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => ∑ x12 ∈ Finset.range (x10 + (1 : ℕ) - x11), x9 x10 x12 * x9 x10 (x12 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => (210 : ℝ) / (48 : ℝ) ^ (2 : ℕ) * (↑{x12 ∈ Finset.range (210 : ℕ) | x12.Coprime (210 : ℕ) ∧ (x11 + (210 : ℕ) - x12).Coprime (210 : ℕ)}.card : ℝ); have x12 : ℕ → Finset ℕ := fun (x12 : ℕ) => Finset.Icc (x3 x12 ^ (2 : ℕ) + (1 : ℕ)) x12; have x13 : ℕ → ℝ := fun (x13 : ℕ) => (2 : ℝ) * ∑ x14 ∈ x12 x13, (x10 x13 x14 - (↑(x13 + (1 : ℕ) - x14) : ℝ) * x11 x14) * x6 x13 x14; have x14 : ℕ → ℝ := fun (x14 : ℕ) => (2 : ℝ) * ∑ x15 ∈ x12 x14 with (210 : ℕ) ∣ x15, (x10 x14 x15 - (↑(x14 + (1 : ℕ) - x15) : ℝ) * (35 / 8 : ℝ)) * x6 x14 x15; ∀ (x15 : ℝ), (0 : ℝ) < x15 → ∃ (x17 : ℕ), ∀ x18 ≥ x17, x13 x18 ≤ (48 : ℝ) * x14 x18 + x15 * (↑x18 : ℝ)) := by
  classical
  exact PrimePairProjector.comparison210
