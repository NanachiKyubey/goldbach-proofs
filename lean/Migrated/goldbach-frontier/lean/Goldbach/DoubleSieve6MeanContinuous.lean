import Goldbach.DoubleSieve6MeanDiscrete
import Goldbach.DoubleSieve5MeanAuxComposite
import Batteries.Tactic.OpenPrivate

/-! Signed composite means with the exact sorted normalization. -/

namespace Goldbach.DS6

open Finset Filter MeasureTheory DS5Plan DS5Mean DS5Profile
open SieveRange2Mean (primeExponent primeExponent_le_iff)
open scoped Classical Topology

noncomputable section

open private eventual_ratio_budget rough_ceiling_bounds reciprocal_gap_bound cutoff_width_bounds
  from Goldbach.DoubleSieve5MeanAuxComposite

/-- A sorted composite degree has its exact signed subinterval mean. -/
theorem ordered_degree_mean (H : DirichletLZerosOnLine) {g : Layout}
    (ht : 1 / 8 < g.cutoff) (ht' : g.cutoff ≤ 1 / 7)
    {grid : Grid} {F : RoughType → ℝ} (hF : ChamberScore grid F)
    {j : ℕ} (hj : 1 ≤ j) {B : ℝ} (hB : 0 ≤ B)
    (hcap : ∀ u : Fin (j + 1) → ℝ, |F (.composite (j + 1) u)| ≤ B)
    (η : ℝ) (hη : 0 < η) :
    sr2Eventually fun X => ∀ a b : ℕ, x X / 16 ≤ (a : ℝ) → a ≤ b → b ≤ Y X →
      |(∑ n ∈ Ioc a b, if Squarefree n then orderedDegree g F X (j + 1) n else 0) -
        ((b : ℝ) - a) * (relativeSlice g.cutoff (sortedScore F (k := j + 1)))| ≤ η * x X := by
  let k := j + 1
  let A : ℝ := 96 * (B * 9 ^ (j + 1) * ((j + 1 : ℕ) : ℝ))
  let R : ℝ := 2 * (k : ℝ) * 20 ^ k * (Fintype.card (grid.Wall k → Bool) : ℝ) * B
  let ε := η / 3
  have hε : 0 < ε := by positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have ht₁ : 1 / 9 ≤ g.cutoff := by linarith
  have ht₀ : 0 < g.cutoff := by linarith
  obtain ⟨C, hC, hDis⟩ := exponent_prime_discrepancy H
  have hBmass := eventual_ratio_budget (K := C + 1) (h := 1 / 18) (ε := 1) (by positivity)
    (by norm_num) (by norm_num) 3
  have hBreplacement := eventual_ratio_budget (K := R * (C + 1)) (h := 1 / 18)
    (mul_nonneg hR (by positivity)) (by norm_num) hε 4
  have hBdelete := eventual_ratio_budget (K := 4 * B) (h := g.cutoff) (by positivity) ht₀ hε 1
  have hzlarge : ∀ᶠ X : ℕ in atTop, 3 ≤ x X ^ (1 / 9 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 9)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 3
  have hloglarge : ∀ᶠ X : ℕ in atTop, max 8 (A / ε) ≤ Real.log (x X) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop _
  have hEvent : ∀ᶠ X : ℕ in atTop, 16 ≤ X ∧
      (C + 1) * L X ^ 3 / x X ^ (1 / 18 : ℝ) ≤ 1 ∧
      (R * (C + 1)) * L X ^ 4 / x X ^ (1 / 18 : ℝ) ≤ ε ∧
      (4 * B) * L X ^ 1 / x X ^ g.cutoff ≤ ε ∧
      3 ≤ x X ^ (1 / 9 : ℝ) ∧ max 8 (A / ε) ≤ Real.log (x X) := by
    filter_upwards [eventually_ge_atTop 16, hBmass, hBreplacement, hBdelete, hzlarge, hloglarge]
      with X hX hm hr hd hz hl
    exact ⟨hX, hm, hr, hd, hz, hl⟩
  obtain ⟨X₀, h₀⟩ := eventually_atTop.mp hEvent
  refine ⟨max 16 X₀, by omega, ?_⟩
  intro X hXE a b ha hab hb
  obtain ⟨hX, hMass, hReplace, hDelete, hGrow, hLog⟩ := h₀ X ((le_max_right ..).trans hXE)
  let Z := sr2Z (Y X) g.cutoff
  let z := movingCutoff g X
  let u := primeExponent X (Y X)
  let ℓ := Real.log (x X)
  let d := relativeSlice g.cutoff (sortedScore F (k := k))
  let E := C * L X ^ 3 / Real.sqrt Z + (Z : ℝ)⁻¹
  let μ := reciprocalPrimeMeasure X Z
  let ν := reciprocalDensity z u
  let W (s : ℝ) := ℓ * x X ^ s
  let integrand := windowIntegrand z (primeExponent X a) (primeExponent X b) (sortedScore F (k := k)) W
  let D := ∫ y, integrand y ∂Measure.pi (fun _ : Fin k => μ)
  let G := ∫ y, integrand y ∂Measure.pi (fun _ : Fin k => ν)
  have hX₃ : 3 ≤ X := by omega
  have hx : 1 < x X := Nat.one_lt_cast.mpr (by omega)
  have hx₀ := zero_lt_one.trans hx
  have hL := PowerSavingGap.one_le_L X
  have hL₀ := zero_le_one.trans hL
  have hℓ : 0 < ℓ := Real.log_pos hx
  have hℓL : ℓ ≤ L X := SieveRangeGap.log_X_le_L (by omega)
  have ha₁ : 1 ≤ a := by
    have h₁ : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
    have h₂ : (1 : ℝ) ≤ a := by linarith only [h₁, ha]
    exact_mod_cast h₂
  have ha₀ : 0 < a := by omega
  have hb₀ : 0 < b := ha₀.trans_le hab
  have hZ₃ : 3 ≤ Z := by
    have h := hGrow.trans (rough_ceiling_bounds ht₁ ht' hX₃).1
    exact_mod_cast h
  have hZY : Z ≤ Y X := (rough_ceiling_bounds ht₁ ht' hX₃).2
  obtain ⟨hz₁, hzu, hu⟩ := cutoff_width_bounds ht₁ ht' hX₃ hZ₃
  have hz : 0 < z := by change 1 / 9 ≤ z at hz₁; linarith
  have hνfinite : IsFiniteMeasure ν := reciprocalDensity_finite hz
  have hεE : 0 ≤ E := by dsimp [E]; positivity
  have hDisX : IntervalDiscrepancy μ ν E := hDis X Z hX₃ hZ₃ hZY
  have hE := reciprocal_gap_bound ht₁ ht' hC.le hX₃
  have hνmass : ν.real Set.univ ≤ 18 := by
    have hi : z⁻¹ ≤ 9 := (inv_anti₀ (show (0 : ℝ) < 1 / 9 by norm_num) hz₁).trans_eq (by norm_num)
    have hw : u - z ≤ 2 := by change u ≤ 2 at hu; linarith
    refine (density_mass_le hz hzu).trans ?_
    exact (mul_le_mul hw hi (by positivity) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by norm_num)
  have hμmass : μ.real Set.univ ≤ 20 := by
    have h := (abs_le.mp (hDisX Set.univ MeasurableSet.univ Set.ordConnected_univ)).2
    have hE₁ : E ≤ 1 := hE.trans hMass
    linarith only [h, hE₁, hνmass]
  have hWm : Measurable W :=
    (continuous_const.mul (continuous_const.rpow continuous_id (fun _ => Or.inl hx₀.ne'))).measurable
  have hpow := Real.strictMono_rpow_of_base_gt_one hx
  have hmono : Monotone W := fun s t hst => mul_le_mul_of_nonneg_left (hpow.monotone hst) hℓ.le
  have hhb : (b : ℝ) ≤ 2 * x X := by simpa [Y, x] using (Nat.cast_le.mpr hb : (b : ℝ) ≤ (Y X : ℝ))
  have hGcap (s : ℝ) (hs : s ∈ Set.Ioc (primeExponent X a) (primeExponent X b)) : 0 ≤ W s ∧ W s ≤ 2 * ℓ * x X := by
    have hpowb : x X ^ primeExponent X b = (b : ℝ) := by
      rw [primeExponent, Real.rpow_def_of_pos hx₀, mul_comm, div_mul_cancel₀ _ hℓ.ne',
        Real.exp_log (Nat.cast_pos.mpr hb₀)]
    have h := mul_le_mul_of_nonneg_left (((hpow.monotone hs.2).trans_eq hpowb).trans hhb) hℓ.le
    exact ⟨by dsimp [W]; positivity, h.trans_eq (by ring)⟩
  have hDG : |D - G| ≤ ε * x X := by
    have h := ordered_product_replacement (k := k) hF hB hcap (by norm_num : (1 : ℝ) ≤ 20)
      hμmass (hνmass.trans (by norm_num)) hεE hDisX hz hWm (hmono.monotoneOn _) (by positivity) hGcap
    change |D - G| ≤ _ at h
    refine h.trans ?_
    have hr : (k : ℝ) * 20 ^ k * ((Fintype.card (grid.Wall k → Bool) : ℝ) * B * (2 * ℓ * x X) * E) =
        (R * ℓ * E) * x X := by dsimp only [R]; ring
    rw [hr]
    apply mul_le_mul_of_nonneg_right _ hx₀.le
    calc
      R * ℓ * E ≤ R * L X * ((C + 1) * L X ^ 3 / x X ^ (1 / 18 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hℓL hR) hE hεE (mul_nonneg hR hL₀)
      _ = (R * (C + 1)) * L X ^ 4 / x X ^ (1 / 18 : ℝ) := by ring
      _ ≤ _ := hReplace
  have hG : |G - ((b : ℝ) - a) * d| ≤ ε * x X := by
    have hbu : primeExponent X b ≤ u := by
      unfold u primeExponent
      exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hb₀) (Nat.cast_le.mpr hb)) hℓ.le
    have hden : G = signedExponentMass z (primeExponent X a) (primeExponent X b) (sortedScore F) W :=
      density_window_integral hz hbu _ _
    rw [hden]
    have h := signed_continuous_subinterval hj ht₁ ht' hX ((le_max_left ..).trans hLog) ha
      (Nat.cast_le.mpr hab) hhb hB (sortedScore_measurable hF k) (sortedScore_abs_le hB hcap)
    change |signedExponentMass z (primeExponent X a) (primeExponent X b) (sortedScore F) W -
      ((b : ℝ) - a) * d| ≤ A * x X / ℓ at h
    exact h.trans (by
      have hratio : A / ℓ ≤ ε := (div_le_iff₀ hℓ).mpr (by
        have ht := (div_le_iff₀ hε).mp ((le_max_right ..).trans hLog)
        linarith only [ht])
      calc A * x X / ℓ = (A / ℓ) * x X := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right hratio hx₀.le)
  have hDeletion : |(∑ n ∈ Ioc a b, orderedDegree g F X k n) -
      ∑ n ∈ Ioc a b, if Squarefree n then orderedDegree g F X k n else 0| ≤ ε * x X := by
    refine (orderedDegree_squarefree_error ht₀.le hB hX₃ ha₁ hb hcap).trans ?_
    rw [Real.rpow_sub hx₀, Real.rpow_one]
    calc _ = ((4 * B) * L X ^ 1 / x X ^ g.cutoff) * x X := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hDelete hx₀.le
  have hAtom : D = ∑ n ∈ Ioc a b, orderedDegree g F X k n :=
    ordered_prime_window_atomic F hX₃ ha₁ hab k
  rw [← hAtom] at hDeletion
  let S := ∑ n ∈ Ioc a b, if Squarefree n then orderedDegree g F X k n else 0
  have hMain : |D - ((b : ℝ) - a) * d| ≤ 2 * ε * x X :=
    ((abs_sub_le D G _).trans (add_le_add hDG hG)).trans_eq (by ring)
  change |S - ((b : ℝ) - a) * d| ≤ _
  exact ((abs_sub_le S D _).trans (add_le_add
    (by simpa only [abs_sub_comm S] using hDeletion) hMain)).trans_eq (by dsimp [ε]; ring)

end

end Goldbach.DS6
