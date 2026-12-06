import Goldbach.DoubleSieve5MeanAuxHarmonic
import Goldbach.DoubleSieve5MeanAuxIntervals
import Goldbach.SieveRange2MeanAuxWindow
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The discrete and continuous reciprocal prime measures in the exponent variable. -/

namespace Goldbach.DS5Mean

open Finset MeasureTheory
open SieveRange2Mean (primeExponent le_primeExponent_iff primeExponent_le_iff)
open scoped Classical ENNReal Interval

noncomputable section

def roughPrimes (X Z : ℕ) : Finset ℕ := (Icc Z (Y X)).filter Nat.Prime

def reciprocalPrimeMeasure (X Z : ℕ) : Measure ℝ :=
  ∑ p ∈ roughPrimes X Z, ENNReal.ofReal ((p : ℝ)⁻¹) • Measure.dirac (primeExponent X p)

instance (X Z : ℕ) : IsFiniteMeasure (reciprocalPrimeMeasure X Z) := by
  refine ⟨?_⟩
  rw [reciprocalPrimeMeasure, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top

private theorem primeMeasure_apply (X Z : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    reciprocalPrimeMeasure X Z S =
      ∑ p ∈ (roughPrimes X Z).filter (fun p => primeExponent X p ∈ S), ENNReal.ofReal ((p : ℝ)⁻¹) := by
  rw [reciprocalPrimeMeasure, Measure.finsetSum_apply, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
  by_cases hp : primeExponent X p ∈ S <;> simp [hp]

private theorem primeMeasure_real (X Z : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    (reciprocalPrimeMeasure X Z).real S =
      ∑ p ∈ (roughPrimes X Z).filter (fun p => primeExponent X p ∈ S), (p : ℝ)⁻¹ := by
  rw [measureReal_def, primeMeasure_apply X Z hS, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  exact sum_congr rfl fun p _ => ENNReal.toReal_ofReal (by positivity)

private theorem exponent_mono {X p q : ℕ} (hX : 1 < X) (hp : 0 < p) (hpq : p ≤ q) :
    primeExponent X p ≤ primeExponent X q := by
  unfold primeExponent
  exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hpq))
    (Real.log_pos (Nat.one_lt_cast.mpr hX : 1 < x X)).le

private theorem exponent_injective {X p q : ℕ} (hX : 1 < X) (hp : 0 < p) (hq : 0 < q)
    (he : primeExponent X p = primeExponent X q) : p = q := by
  unfold primeExponent at he
  have hℓ := Real.log_pos (Nat.one_lt_cast.mpr hX : 1 < x X)
  have h := (div_left_inj' hℓ.ne').mp he
  have hp₀ : (p : ℝ) ∈ Set.Ioi 0 := Set.mem_Ioi.mpr (Nat.cast_pos.mpr hp)
  have hq₀ : (q : ℝ) ∈ Set.Ioi 0 := Set.mem_Ioi.mpr (Nat.cast_pos.mpr hq)
  exact Nat.cast_injective (Real.log_injOn_pos hp₀ hq₀ h)

theorem primeMeasure_supported {X Z : ℕ} (hX : 1 < X) (hZ : 0 < Z) :
    reciprocalPrimeMeasure X Z (Set.Icc (primeExponent X Z) (primeExponent X (Y X)))ᶜ = 0 := by
  rw [primeMeasure_apply X Z measurableSet_Icc.compl]
  apply sum_eq_zero
  intro p hp
  simp only [roughPrimes, mem_filter, mem_Icc, Set.mem_compl_iff, Set.mem_Icc] at hp
  obtain ⟨⟨⟨hzp, hpY⟩, _⟩, hnot⟩ := hp
  exact False.elim (hnot ⟨exponent_mono hX hZ hzp, exponent_mono hX (hZ.trans_le hzp) hpY⟩)

private theorem primeMeasure_atom_le {X Z : ℕ} (hX : 1 < X) (hZ : 0 < Z) (u : ℝ) :
    (reciprocalPrimeMeasure X Z).real {u} ≤ (Z : ℝ)⁻¹ := by
  rw [primeMeasure_real X Z (measurableSet_singleton _)]
  let P := (roughPrimes X Z).filter (fun p => primeExponent X p ∈ ({u} : Set ℝ))
  change (∑ p ∈ P, (p : ℝ)⁻¹) ≤ _
  have hcard : P.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hpP, hpu⟩ := mem_filter.mp hp
    obtain ⟨hqP, hqu⟩ := mem_filter.mp hq
    exact exponent_injective hX (mem_filter.mp hpP).2.pos (mem_filter.mp hqP).2.pos (hpu.trans hqu.symm)
  calc _ ≤ ∑ _p ∈ P, (Z : ℝ)⁻¹ := by
         refine sum_le_sum fun p hp => inv_anti₀ (Nat.cast_pos.mpr hZ) ?_
         exact Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
       _ = (P.card : ℝ) * (Z : ℝ)⁻¹ := by simp [nsmul_eq_mul]
       _ ≤ _ := by
         have hcast : (P.card : ℝ) ≤ 1 := by exact_mod_cast hcard
         simpa only [one_mul] using mul_le_mul_of_nonneg_right hcast (by positivity : 0 ≤ (Z : ℝ)⁻¹)

def reciprocalDensity (l h : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc l h)).withDensity (fun u => ENNReal.ofReal u⁻¹)

private theorem inv_integrable_closed {l h : ℝ} (hl : 0 < l) :
    IntegrableOn (fun u : ℝ => u⁻¹) (Set.Icc l h) := by
  apply ContinuousOn.integrableOn_Icc
  intro u hu
  exact (continuousAt_inv₀ (hl.trans_le hu.1).ne').continuousWithinAt

theorem reciprocalDensity_finite {l h : ℝ} (hl : 0 < l) : IsFiniteMeasure (reciprocalDensity l h) :=
  isFiniteMeasure_withDensity_ofReal (inv_integrable_closed (h := h) hl).2

theorem reciprocalDensity_supported (l h : ℝ) : reciprocalDensity l h (Set.Icc l h)ᶜ = 0 := by
  rw [reciprocalDensity, withDensity_apply _ measurableSet_Icc.compl, Measure.restrict_restrict measurableSet_Icc.compl,
    Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]

private theorem density_noAtom (l h u : ℝ) : (reciprocalDensity l h).real {u} = 0 := by
  rw [measureReal_def, reciprocalDensity, withDensity_apply _ (measurableSet_singleton _),
    Measure.restrict_restrict (measurableSet_singleton _)]
  have hnull : volume (({u} : Set ℝ) ∩ Set.Icc l h) = 0 :=
    measure_mono_null Set.inter_subset_left (measure_singleton _)
  rw [Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure, ENNReal.toReal_zero]

theorem density_real {l h : ℝ} (hl : 0 < l) {S : Set ℝ} (hS : MeasurableSet S) :
    (reciprocalDensity l h).real S = ∫ u in S ∩ Set.Icc l h, u⁻¹ := by
  rw [measureReal_def, reciprocalDensity, withDensity_apply _ hS, Measure.restrict_restrict hS, ← integral_toReal]
  · apply setIntegral_congr_fun (hS.inter measurableSet_Icc)
    intro u hu
    exact ENNReal.toReal_ofReal (inv_nonneg.mpr (hl.le.trans hu.2.1))
  · exact measurable_id.inv.ennreal_ofReal.aemeasurable
  · exact .of_forall fun _ => ENNReal.ofReal_lt_top

theorem density_mass_le {l h : ℝ} (hl : 0 < l) (hlh : l ≤ h) :
    (reciprocalDensity l h).real Set.univ ≤ (h - l) * l⁻¹ := by
  rw [density_real hl MeasurableSet.univ, Set.univ_inter]
  have hpt (u : ℝ) (hu : u ∈ Set.Icc l h) : ‖u⁻¹‖ ≤ l⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hl.le.trans hu.1))]
    exact inv_anti₀ hl hu.1
  have hfinite : (volume : Measure ℝ) (Set.Icc l h) < ⊤ := isCompact_Icc.measure_lt_top
  have hh := norm_setIntegral_le_of_norm_le_const hfinite hpt
  rw [Real.norm_eq_abs, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlh)] at hh
  exact (le_abs_self _).trans (hh.trans_eq (mul_comm _ _))

private theorem exponent_rpow {X : ℕ} (hX : 1 < X) {p : ℝ} (hp : 0 < p) :
    x X ^ (Real.log p / Real.log (x X)) = p := by
  have hx : 1 < x X := Nat.one_lt_cast.mpr hX
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hx), mul_comm, div_mul_cancel₀ _ (Real.log_pos hx).ne',
    Real.exp_log hp]

/-- Principal GRH compares the actual cutoff prime measure to its continuous
reciprocal density on every real interval, with its endpoint atoms included. -/
theorem exponent_prime_discrepancy (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Z : ℕ, 3 ≤ X → 3 ≤ Z → Z ≤ Y X →
      IntervalDiscrepancy (reciprocalPrimeMeasure X Z)
        (reciprocalDensity (primeExponent X Z) (primeExponent X (Y X)))
        (C * L X ^ 3 / Real.sqrt Z + (Z : ℝ)⁻¹) := by
  obtain ⟨C, hC, hP⟩ := reciprocal_prime_interval H
  refine ⟨C, hC, ?_⟩
  intro X Z hX hZ hZY
  let l := primeExponent X Z
  let h := primeExponent X (Y X)
  have hX₁ : 1 < X := by omega
  have hx : 1 < x X := Nat.one_lt_cast.mpr hX₁
  have hlog := Real.log_pos hx
  have hl : 0 < l := div_pos (Real.log_pos (Nat.one_lt_cast.mpr (by omega))) hlog
  have hZ₀ : 0 < Z := by omega
  have hY₀ : 0 < Y X := hZ₀.trans_le hZY
  have hpow := Real.strictMono_rpow_of_base_gt_one hx
  have hpl : x X ^ l = Z := exponent_rpow hX₁ (Nat.cast_pos.mpr hZ₀)
  have hph : x X ^ h = Y X := exponent_rpow hX₁ (Nat.cast_pos.mpr hY₀)
  have := reciprocalDensity_finite (h := h) hl
  have hLX := (PowerSavingGap.one_le_L X).trans' zero_le_one
  apply intervalDiscrepancy_of_Ioc (E := C * L X ^ 3 / Real.sqrt Z) (A := (Z : ℝ)⁻¹)
    (by positivity) (by positivity)
    (primeMeasure_supported hX₁ hZ₀) (reciprocalDensity_supported l h) (primeMeasure_atom_le hX₁ hZ₀) (density_noAtom l h)
  intro c d hlc hcd hdh
  let a := x X ^ c
  let b := x X ^ d
  have hZa : (Z : ℝ) ≤ a := hpl ▸ hpow.monotone hlc
  have hab : a ≤ b := hpow.monotone hcd
  have hbY : b ≤ (Y X : ℝ) := (hpow.monotone hdh).trans_eq hph
  have hbX : b ≤ 2 * x X := by simpa [Y, x] using hbY
  have ha₃ : 3 ≤ a := (Nat.cast_le.mpr hZ : (3 : ℝ) ≤ Z).trans hZa
  have ha₀ : 0 < a := by linarith
  have hb₀ := ha₀.trans_le hab
  have hAtom : (reciprocalPrimeMeasure X Z).real (Set.Ioc c d) =
      ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ := by
    rw [primeMeasure_real X Z measurableSet_Ioc]
    congr 1
    ext p
    simp only [roughPrimes, mem_filter, mem_Icc, mem_Ioc, Set.mem_Ioc, Nat.floor_lt ha₀.le,
      Nat.le_floor_iff hb₀.le]
    constructor
    · rintro ⟨⟨_, hp⟩, hpc, hpd⟩
      exact ⟨⟨lt_of_not_ge fun hz => (not_le_of_gt hpc) ((primeExponent_le_iff hx hp.pos).mpr hz),
        (primeExponent_le_iff hx hp.pos).mp hpd⟩, hp⟩
    · rintro ⟨⟨hpa, hpb⟩, hp⟩
      refine ⟨⟨⟨Nat.cast_le.mp (hZa.trans hpa.le), Nat.cast_le.mp (hpb.trans hbY)⟩, hp⟩,
        lt_of_not_ge fun hc => (not_le_of_gt hpa) ((primeExponent_le_iff hx hp.pos).mp hc),
        (primeExponent_le_iff hx hp.pos).mpr hpb⟩
  have hc₀ := hl.trans_le hlc
  have hd₀ := hc₀.trans_le hcd
  have hDensity : (reciprocalDensity l h).real (Set.Ioc c d) = Real.log (Real.log b) - Real.log (Real.log a) := by
    have hsub : Set.Ioc c d ⊆ Set.Icc l h := fun _ hu => ⟨hlc.trans hu.1.le, hu.2.trans hdh⟩
    rw [density_real hl measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
      ← intervalIntegral.integral_of_le hcd, integral_inv_of_pos hc₀ hd₀]
    dsimp only [a, b]
    rw [Real.log_rpow (zero_lt_one.trans hx), Real.log_rpow (zero_lt_one.trans hx),
      Real.log_mul hd₀.ne' hlog.ne', Real.log_mul hc₀.ne' hlog.ne', Real.log_div hd₀.ne' hc₀.ne']
    ring
  rw [hAtom, hDensity]
  exact (hP X a b ha₃ hab hbX).trans
    (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hZ₀))
      (Real.sqrt_le_sqrt hZa))

end

end Goldbach.DS5Mean
