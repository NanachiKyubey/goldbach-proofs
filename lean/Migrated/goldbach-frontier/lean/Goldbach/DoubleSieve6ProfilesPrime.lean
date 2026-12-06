import Goldbach.DoubleSieve6Profiles
import Goldbach.DoubleSieve5MeanAuxPrime

/-! The prime atom has mass one and uses the same ramp as every whole
factor in its slot. -/

namespace Goldbach.DS6

open Finset Filter MeasureTheory
open scoped Classical Topology

noncomputable section

def sharpPrime (s : Slot) (t : ℝ) : DSWeight := fun X n =>
  if n ∈ s.support X ∧ n.Prime ∧ sr2Z (Y X) t ≤ n then Real.log (x X) else 0

def primeWeight (s : Slot) (t : ℝ) : DSWeight := fun X n =>
  commonCutoff s X n * sharpPrime s t X n

private def primeDensity (X : ℕ) (u : ℝ) : ℝ :=
  Real.log (x X) / Real.log (max (x X / 16) u)

private def primeAverage (X n : ℕ) : ℝ :=
  ∫ u in ((n : ℝ) - 1)..n, primeDensity X u

/-- On the support, this is the exact continuous unit increment of the
prime box. The extension below (X/16) makes the density bounded everywhere. -/
def primeProfile (s : Slot) : DSWeight := fun X n =>
  commonCutoff s X n * primeAverage X n

theorem support_bounds (s : Slot) {X n : ℕ} (hn : n ∈ s.support X) :
    x X / 4 < (n : ℝ) ∧ n ≤ X := by
  have hn₀ : X < 4 * n ∧ n ≤ X := by
    cases s <;> simp [Slot.support, dsIv, dsLo, dsHi] at hn <;> omega
  have hr : (X : ℝ) < 4 * (n : ℝ) := by exact_mod_cast hn₀.1
  exact ⟨by change (X : ℝ) / 4 < n; linarith, hn₀.2⟩

theorem slot_interval_support (s : Slot) : DS5Mean.IntervalSupport s.support := by
  intro X a b c hab hbc ha hc
  exact mem_Ioc.mpr ⟨(mem_Ioc.mp ha).1.trans_le hab, hbc.trans (mem_Ioc.mp hc).2⟩

theorem cutoff_below_slot {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    sr2Eventually fun X => max 2 (sr2Z (Y X) t : ℝ) ≤ x X / 16 := by
  obtain ⟨X₀, hX₀, hBud⟩ := ps_log_budget_of 48 (1 - t) 0 (by linarith)
  refine ⟨X₀, hX₀, fun X hX => ?_⟩
  have hx₁ : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx : 0 < x X := zero_lt_one.trans_le hx₁
  have hPow : 1 ≤ x X ^ t := Real.one_le_rpow hx₁ ht.le
  have hTop : 48 * x X ^ t ≤ x X := by
    have hb := hBud X hX
    norm_num at hb
    rwa [Real.rpow_sub hx, Real.rpow_one, le_div_iff₀ (Real.rpow_pos_of_pos hx _)] at hb
  have hY : x (Y X) = 2 * x X := by simp [Y, x]
  have hRough : (sr2Z (Y X) t : ℝ) ≤ 3 * x X ^ t := by
    calc
      _ ≤ x (Y X) ^ t + 1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)).le
      _ = (2 : ℝ) ^ t * x X ^ t + 1 := by rw [hY, Real.mul_rpow (by norm_num) hx.le]
      _ ≤ 2 * x X ^ t + 1 := by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ht₁.le
        rw [Real.rpow_one] at h
        gcongr
      _ ≤ _ := by linarith
  exact max_le (by linarith) (by linarith)

/-- The prime atom's uniform signed-mean input has coefficient one. -/
theorem sharpPrime_mean (H : DirichletLZerosOnLine) (s : Slot) {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    DS5Plan.SubintervalMean (sharpPrime s t) s.support 1 := by
  have hsupport := DS5Mean.prime_support_mean H (slot_interval_support s) (fun X _ n hn => by
    obtain ⟨hl, hh⟩ := support_bounds s hn
    exact ⟨by linarith [show 0 ≤ x X from Nat.cast_nonneg X], hh.trans (by unfold Y; omega)⟩)
  intro ε hε
  obtain ⟨Xm, hXm, hm⟩ := hsupport ε hε
  obtain ⟨Xr, _, hr⟩ := cutoff_below_slot ht ht₁
  refine ⟨max Xm Xr, hXm.trans (le_max_left ..), fun X hX lo hi hlo hhi => ?_⟩
  have heq (n : ℕ) : sharpPrime s t X n = if n ∈ s.support X ∧ n.Prime then Real.log (x X) else 0 := by
    by_cases hn : n ∈ s.support X
    · have hnr : sr2Z (Y X) t ≤ n := by
        have hl := (support_bounds s hn).1
        apply (Nat.cast_le (α := ℝ)).mp
        exact (le_max_right 2 _).trans ((hr X ((le_max_right ..).trans hX)).trans (by
          linarith [show 0 ≤ x X from Nat.cast_nonneg X]))
      simp [sharpPrime, hn, hnr]
    · simp [sharpPrime, hn]
  simpa only [dsMassIv, heq] using hm X ((le_max_left ..).trans hX) lo hi hlo hhi

private theorem primeDensity_bounds {X : ℕ} (hX : 1 < X) (hlog : 8 ≤ Real.log (x X)) :
    (∀ v, 0 ≤ primeDensity X v ∧ primeDensity X v ≤ 2) ∧ Antitone (primeDensity X) := by
  let ℓ := Real.log (x X)
  have hℓ : 0 < ℓ := by dsimp [ℓ]; linarith
  have hx := (show 0 < x X from Nat.cast_pos.mpr (by omega))
  have hLow : ℓ / 2 ≤ Real.log (x X / 16) := by
    have hh := DS5Profile.log_scaled_close hX (v := x X / 16) le_rfl (by linarith)
    have hh' := (abs_le.mp hh).1
    change -(4 / ℓ) ≤ Real.log (x X / 16) / ℓ - 1 at hh'
    have he : -4 / ℓ ≤ (Real.log (x X / 16) - ℓ) / ℓ := by
      rw [neg_div, sub_div, div_self hℓ.ne']
      exact hh'
    linarith [(div_le_div_iff_of_pos_right hℓ).mp he]
  have hLog (v : ℝ) : ℓ / 2 ≤ Real.log (max (x X / 16) v) :=
    hLow.trans (Real.log_le_log (by positivity) (le_max_left ..))
  have hPos (v : ℝ) : 0 < Real.log (max (x X / 16) v) := (by positivity : 0 < ℓ / 2).trans_le (hLog v)
  refine ⟨fun v => ⟨div_nonneg hℓ.le (hPos v).le, (div_le_iff₀ (hPos v)).mpr (by linarith [hLog v])⟩, ?_⟩
  intro a b hab
  exact div_le_div_of_nonneg_left hℓ.le (hPos a)
    (Real.log_le_log ((div_pos hx (by norm_num)).trans_le (le_max_left ..)) (max_le_max_left _ hab))

private theorem primeAverage_bounds {X : ℕ} (hX : 1 < X) (hlog : 8 ≤ Real.log (x X)) :
    (∀ n, 0 ≤ primeAverage X n ∧ primeAverage X n ≤ 2) ∧ Antitone (primeAverage X) := by
  obtain ⟨h, hm⟩ := primeDensity_bounds hX hlog
  have hMeas : Measurable (primeDensity X) :=
    measurable_const.div (Real.measurable_log.comp (measurable_const.max measurable_id))
  have hInt (a b δ : ℝ) : IntervalIntegrable (fun u => primeDensity X (u + δ)) volume a b :=
    DSBox.intervalIntegrable_of_bdd (hMeas.comp (measurable_id.add_const δ))
      (fun u => (abs_of_nonneg (h _).1).trans_le (h _).2) a b
  have he (n : ℕ) : primeAverage X n = ∫ u in (0 : ℝ)..1, primeDensity X (u + ((n : ℝ) - 1)) := by
    rw [intervalIntegral.integral_comp_add_right]
    simp [primeAverage]
  constructor
  · intro n
    rw [he]
    constructor
    · exact intervalIntegral.integral_nonneg (by norm_num) (fun u _ => (h _).1)
    · have hb := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        (hInt 0 1 ((n : ℝ) - 1)) intervalIntegrable_const (fun u _ => (h _).2)
      simpa using hb
  · intro a b hab
    rw [he, he]
    exact intervalIntegral.integral_mono_on (by norm_num)
      (hInt 0 1 ((b : ℝ) - 1)) (hInt 0 1 ((a : ℝ) - 1))
      (fun u _ => by
        have hab' : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
        exact hm (by linarith))

private theorem primeAverage_close (s : Slot) {X n : ℕ} (hX : 16 ≤ X)
    (hlog : 8 ≤ Real.log (x X)) (hn : commonCutoff s X n ≠ 0) :
    |primeAverage X n - 1| ≤ 8 / Real.log (x X) := by
  let ℓ := Real.log (x X)
  have hℓ : 0 < ℓ := by dsimp [ℓ]; linarith
  have hv (v : ℝ) (hv : v ∈ Set.uIoc ((n : ℝ) - 1) n) :
      x X / 16 ≤ v ∧ v ≤ 2 * x X := by
    rw [Set.uIoc_of_le (by linarith : (n : ℝ) - 1 ≤ n)] at hv
    obtain ⟨hl, hh⟩ := support_bounds s (cutoff_support s (by omega) hn)
    have hX₁ : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
    have hnX : (n : ℝ) ≤ x X := Nat.cast_le.mpr hh
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hpoint (v : ℝ) (hv₀ : v ∈ Set.uIoc ((n : ℝ) - 1) n) :
      |primeDensity X v - 1| ≤ 8 / ℓ := by
    obtain ⟨hlo, hhi⟩ := hv v hv₀
    have h := DS5Profile.log_scaled_close (by omega : 1 < X) hlo hhi
    rw [← div_self hℓ.ne', ← sub_div, abs_div, abs_of_pos hℓ] at h
    have h' : |Real.log v - ℓ| ≤ 4 := (div_le_div_iff_of_pos_right hℓ).mp h
    have hLv : ℓ / 2 ≤ Real.log v := by
      linarith only [(abs_le.mp h').1, hlog]
    have hLv₀ : 0 < Real.log v := (by positivity : 0 < ℓ / 2).trans_le hLv
    rw [primeDensity, max_eq_right hlo, ← div_self hLv₀.ne', ← sub_div, abs_div, abs_of_pos hLv₀,
      abs_sub_comm]
    exact (div_le_div_of_nonneg_right h' hLv₀.le).trans
      ((div_le_div_of_nonneg_left (by norm_num) (by positivity : 0 < ℓ / 2) hLv).trans_eq (by ring))
  have hB := (primeDensity_bounds (by omega : 1 < X) hlog).1
  have hInt : IntervalIntegrable (primeDensity X) volume ((n : ℝ) - 1) n :=
    DSBox.intervalIntegrable_of_bdd
      (measurable_const.div (Real.measurable_log.comp (measurable_const.max measurable_id)))
      (fun u => (abs_of_nonneg (hB u).1).trans_le (hB u).2) _ _
  have he : primeAverage X n - 1 = ∫ u in ((n : ℝ) - 1)..n, (primeDensity X u - 1) := by
    rw [intervalIntegral.integral_sub hInt intervalIntegrable_const]
    simp [primeAverage]
  rw [he, ← Real.norm_eq_abs]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u => primeDensity X u - 1) (a := (n : ℝ) - 1) (b := n)
    (fun u hu => by simpa only [Real.norm_eq_abs] using hpoint u hu)
  simpa only [show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring, abs_one, mul_one] using hh

theorem primeProfile_uniform (s : Slot) : DS5Plan.UniformProfile (primeProfile s) (commonCutoff s) 1 := by
  intro ε hε
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    (max 8 (8 / ε))
  obtain ⟨X₀, h₀⟩ := eventually_atTop.mp hlog
  refine ⟨max 16 X₀, by omega, fun X hX n _ => ?_⟩
  have hℓ : max 8 (8 / ε) ≤ Real.log (x X) := h₀ X ((le_max_right ..).trans hX)
  by_cases hn : commonCutoff s X n = 0
  · simp [primeProfile, hn, hε.le]
  have ha := primeAverage_close s ((le_max_left ..).trans hX) ((le_max_left ..).trans hℓ) hn
  have hℓ₀ : 0 < Real.log (x X) := by linarith [le_max_left (8 : ℝ) (8 / ε)]
  have hErr : 8 / Real.log (x X) ≤ ε :=
    (div_le_iff₀ hℓ₀).mpr (by linarith [(div_le_iff₀ hε).mp ((le_max_right ..).trans hℓ)])
  rw [primeProfile, show commonCutoff s X n * primeAverage X n - 1 * commonCutoff s X n =
    commonCutoff s X n * (primeAverage X n - 1) by ring, abs_mul, abs_of_nonneg (cutoff_nonneg s X n)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one s X n)).trans (ha.trans hErr)

theorem primeProfile_regular (s : Slot) : DS5Plan.ProfileRegular (primeProfile s) := by
  obtain ⟨X₀, h₀⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 8)
  refine ⟨4002, by norm_num, max 16 X₀, by omega, fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := (le_max_right ..).trans hX
  have hX₁ : 16 ≤ X := (le_max_left ..).trans hX
  obtain ⟨hB, hAnti⟩ := primeAverage_bounds (by omega : 1 < X) (h₀ X hX₀)
  have hY : 1 ≤ Y X := by unfold Y; omega
  constructor
  · intro n _
    refine ⟨mul_nonneg (cutoff_nonneg s X n) (hB n).1, ?_⟩
    exact (mul_le_of_le_one_left (hB n).1 (cutoff_le_one s X n)).trans ((hB n).2.trans (by norm_num))
  have hpoint (n : ℕ) : |primeProfile s X (n + 1) - primeProfile s X n| ≤
      (primeAverage X n - primeAverage X (n + 1)) + 2 * (1000 / x X) := by
    have ha := hAnti (Nat.le_succ n)
    unfold primeProfile
    rw [show commonCutoff s X (n + 1) * primeAverage X (n + 1) -
        commonCutoff s X n * primeAverage X n =
      commonCutoff s X (n + 1) * (primeAverage X (n + 1) - primeAverage X n) +
        (commonCutoff s X (n + 1) - commonCutoff s X n) * primeAverage X n by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (cutoff_nonneg s X (n + 1)), abs_of_nonneg (hB n).1,
      abs_of_nonpos (sub_nonpos.mpr ha), neg_sub, mul_comm 2]
    exact add_le_add (mul_le_of_le_one_left (sub_nonneg.mpr ha) (cutoff_le_one s X (n + 1)))
      (mul_le_mul (cutoff_succ_bound s (by omega) n) (hB n).2 (hB n).1
        (div_nonneg (by norm_num) (Nat.cast_nonneg X)))
  have hTele : (∑ n ∈ Icc 1 (Y X), (primeAverage X n - primeAverage X (n + 1))) =
      primeAverage X 1 - primeAverage X (Y X + 1) := by
    have he : Icc 1 (Y X) = Ico 1 (Y X + 1) := by ext n; simp only [mem_Icc, mem_Ico]; omega
    rw [he]
    have hAll (b : ℕ) (hb : 1 ≤ b) :
        (∑ n ∈ Ico 1 b, (primeAverage X n - primeAverage X (n + 1))) =
          primeAverage X 1 - primeAverage X b := by
      induction b, hb using Nat.le_induction with
      | base => simp
      | succ b hb ih => rw [sum_Ico_succ_top hb, ih]; ring
    exact hAll _ (by omega)
  calc
    _ ≤ ∑ n ∈ Icc 1 (Y X), ((primeAverage X n - primeAverage X (n + 1)) + 2 * (1000 / x X)) :=
      sum_le_sum fun n _ => hpoint n
    _ ≤ 4002 := by
      rw [sum_add_distrib, hTele]
      have he : (∑ _n ∈ Icc 1 (Y X), (2 : ℝ) * (1000 / x X)) = 4000 := by
        simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Y, x, Nat.cast_mul,
          Nat.cast_ofNat]
        have hx : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
        norm_num
      rw [he]
      linarith only [(hB 1).2, (hB (Y X + 1)).1]

end

end Goldbach.DS6
