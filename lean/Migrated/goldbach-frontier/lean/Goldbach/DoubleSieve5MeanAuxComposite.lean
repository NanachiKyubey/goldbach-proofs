import Goldbach.DoubleSieve5MeanAuxDiscrete
import Goldbach.DoubleSieve5MeanAuxContinuousLimit

/-! Uniform signed composite means by reciprocal prime replacement. -/

namespace Goldbach.DS5Mean

open Finset Filter MeasureTheory DS5Plan DS5Profile
open SieveRange2Mean (primeExponent primeExponent_le_iff)
open scoped Classical Topology

noncomputable section

private theorem eventual_ratio_budget {K h ε : ℝ} (hK : 0 ≤ K) (hh : 0 < h) (hε : 0 < ε)
    (n : ℕ) : ∀ᶠ X : ℕ in atTop, K * L X ^ n / x X ^ h ≤ ε := by
  obtain ⟨X₀, hX₀, hB⟩ := ps_log_budget_of (K / ε) h n hh
  filter_upwards [eventually_ge_atTop X₀] with X hX
  have hx : 0 < x X ^ h := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  apply (div_le_iff₀ hx).mpr
  have hb := mul_le_mul_of_nonneg_left (hB X hX) hε.le
  rw [abs_of_nonneg (div_nonneg hK hε.le), show ε * (K / ε * L X ^ n) = K * L X ^ n by field_simp] at hb
  exact hb

private theorem rough_ceiling_bounds {g : Layout} (ht : 1 / 9 ≤ g.cutoff) (ht' : g.cutoff ≤ 1 / 7)
    {X : ℕ} (hX : 3 ≤ X) :
    x X ^ (1 / 9 : ℝ) ≤ (sr2Z (Y X) g.cutoff : ℝ) ∧ sr2Z (Y X) g.cutoff ≤ Y X := by
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hY : x X ≤ x (Y X) := Nat.cast_le.mpr (by unfold Y; omega)
  refine ⟨?_, Nat.ceil_le.mpr ?_⟩
  · exact ((Real.rpow_le_rpow_of_exponent_le hx ht).trans
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hY (by linarith))).trans (Nat.le_ceil _)
  · exact (Real.rpow_le_rpow_of_exponent_le (hx.trans hY) (by linarith : g.cutoff ≤ 1)).trans_eq (Real.rpow_one _)

private theorem reciprocal_gap_bound {g : Layout} (ht : 1 / 9 ≤ g.cutoff) (ht' : g.cutoff ≤ 1 / 7)
    {C : ℝ} (hC : 0 ≤ C) {X : ℕ} (hX : 3 ≤ X) :
    let Z := sr2Z (Y X) g.cutoff
    C * L X ^ 3 / Real.sqrt Z + (Z : ℝ)⁻¹ ≤ (C + 1) * L X ^ 3 / x X ^ (1 / 18 : ℝ) := by
  dsimp only
  let Z := sr2Z (Y X) g.cutoff
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx₀ := zero_lt_one.trans_le hx
  have hpow := (rough_ceiling_bounds ht ht' hX).1
  have hden : 0 < x X ^ (1 / 18 : ℝ) := Real.rpow_pos_of_pos hx₀ _
  have hsqrt : x X ^ (1 / 18 : ℝ) ≤ Real.sqrt Z := by
    rw [Real.sqrt_eq_rpow]
    calc _ = (x X ^ (1 / 9 : ℝ)) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul hx₀.le]; norm_num
         _ ≤ _ := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  have hZ : x X ^ (1 / 18 : ℝ) ≤ (Z : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)).trans hpow
  have hL := PowerSavingGap.one_le_L X
  have hL₀ := zero_le_one.trans hL
  calc _ ≤ C * L X ^ 3 / x X ^ (1 / 18 : ℝ) + (x X ^ (1 / 18 : ℝ))⁻¹ :=
         add_le_add (div_le_div_of_nonneg_left (by positivity) hden hsqrt) (inv_anti₀ hden hZ)
       _ ≤ C * L X ^ 3 / x X ^ (1 / 18 : ℝ) + L X ^ 3 / x X ^ (1 / 18 : ℝ) := by
         rw [← one_div]
         gcongr
         exact one_le_pow₀ hL
       _ = _ := by ring

private theorem cutoff_width_bounds {g : Layout} (ht : 1 / 9 ≤ g.cutoff) (ht' : g.cutoff ≤ 1 / 7)
    {X : ℕ} (hX : 3 ≤ X) (hZ : 3 ≤ sr2Z (Y X) g.cutoff) :
    let z := movingCutoff g X
    let u := primeExponent X (Y X)
    1 / 9 ≤ z ∧ z ≤ u ∧ u ≤ 2 := by
  dsimp only
  let Z := sr2Z (Y X) g.cutoff
  have hx : 1 < x X := Nat.one_lt_cast.mpr (by omega)
  have hY₀ : 0 < Y X := by unfold Y; omega
  have hZY := (rough_ceiling_bounds ht ht' hX).2
  refine ⟨ht.trans (movingCutoff_close (by omega) (by linarith : 0 < g.cutoff)).1, ?_, ?_⟩
  · change primeExponent X Z ≤ primeExponent X (Y X)
    unfold primeExponent
    exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < Z))
      (Nat.cast_le.mpr hZY)) (Real.log_pos hx).le
  · apply (primeExponent_le_iff hx hY₀).mpr
    have hY : (Y X : ℝ) = 2 * x X := by simp [Y, x]
    rw [hY, Real.rpow_two]
    have hx₃ : 3 ≤ x X := by unfold x; exact_mod_cast hX
    nlinarith only [hx₃, mul_nonneg (show 0 ≤ x X from Nat.cast_nonneg X) (show 0 ≤ x X - 2 by linarith)]

/-- Every composite degree has the exact normalized signed subinterval mean,
uniformly in the endpoints of the support. -/
theorem composite_degree_mean (H : DirichletLZerosOnLine) {g : Layout} (hH : 0 < g.H)
    (ht : 1 / 8 < g.cutoff) (ht' : g.cutoff ≤ 1 / 7) {τ : Table} (hτ : TableOK τ) (cover : Bool)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 6) (η : ℝ) (hη : 0 < η) :
    sr2Eventually fun X => ∀ a b : ℕ, x X / 16 ≤ (a : ℝ) → a ≤ b → b ≤ Y X →
      |(∑ n ∈ Ioc a b, if Squarefree n then undeletedDegree g τ cover X (j + 1) n else 0) -
        ((b : ℝ) - a) * (relativeSlice g.cutoff (markedScore g τ cover (k := j + 1)) / (j + 1).factorial)| ≤ η * x X := by
  let k := j + 1
  let B : ℝ := 129 * 10 ^ 5
  let A : ℝ := 96 * (B * 9 ^ (j + 1) * ((j + 1 : ℕ) : ℝ))
  let R : ℝ := 2 * (k : ℝ) * 20 ^ k * (fibreCellCount g k : ℝ) * B
  let ε := η / 3
  have hε : 0 < ε := by positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have ht₁ : 1 / 9 ≤ g.cutoff := by linarith
  have ht₀ : 0 < g.cutoff := by linarith
  have hk : k ≤ 7 := by dsimp [k]; omega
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
  let d := relativeSlice g.cutoff (markedScore g τ cover (k := k))
  let E := C * L X ^ 3 / Real.sqrt Z + (Z : ℝ)⁻¹
  let μ := reciprocalPrimeMeasure X Z
  let ν := reciprocalDensity z u
  let W (s : ℝ) := ℓ * x X ^ s
  let F := windowIntegrand z (primeExponent X a) (primeExponent X b) (markedScore (k := k) g τ cover) W
  let D := ∫ y, F y ∂Measure.pi (fun _ : Fin k => μ)
  let G := ∫ y, F y ∂Measure.pi (fun _ : Fin k => ν)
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
    have h := marked_product_replacement (k := k) g hH hτ hk cover (by norm_num : (1 : ℝ) ≤ 20)
      hμmass (hνmass.trans (by norm_num)) hεE hDisX hz hWm (hmono.monotoneOn _) (by positivity) hGcap
    change |D - G| ≤ _ at h
    refine h.trans ?_
    have hr : (k : ℝ) * 20 ^ k * ((fibreCellCount g k : ℝ) * B * (2 * ℓ * x X) * E) =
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
    have hden : G = signedExponentMass z (primeExponent X a) (primeExponent X b) (markedScore g τ cover) W :=
      density_window_integral hz hbu _ _
    rw [hden]
    have h := signed_continuous_subinterval hj ht₁ ht' hX ((le_max_left ..).trans hLog) ha
      (Nat.cast_le.mpr hab) hhb hB (markedScore_measurable g τ cover) (markedScore_bound hk g hτ cover)
    change |signedExponentMass z (primeExponent X a) (primeExponent X b) (markedScore g τ cover) W -
      ((b : ℝ) - a) * d| ≤ A * x X / ℓ at h
    exact h.trans (by
      have hratio : A / ℓ ≤ ε := (div_le_iff₀ hℓ).mpr (by
        have ht := (div_le_iff₀ hε).mp ((le_max_right ..).trans hLog)
        linarith only [ht])
      calc A * x X / ℓ = (A / ℓ) * x X := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right hratio hx₀.le)
  have hDeletion : |(∑ n ∈ Ioc a b, undeletedDegree g τ cover X k n) -
      ∑ n ∈ Ioc a b, if Squarefree n then undeletedDegree g τ cover X k n else 0| ≤ ε * x X := by
    refine (undeletedDegree_squarefree_error ht₀.le hτ cover hX₃ hk hb).trans ?_
    rw [Real.rpow_sub hx₀, Real.rpow_one]
    calc _ = ((4 * B) * L X ^ 1 / x X ^ g.cutoff) * x X := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hDelete hx₀.le
  have hAtom : D / (k.factorial : ℝ) = ∑ n ∈ Ioc a b, undeletedDegree g τ cover X k n :=
    prime_window_atomic τ cover hX₃ ha₁ hab k
  rw [← hAtom] at hDeletion
  let S := ∑ n ∈ Ioc a b, if Squarefree n then undeletedDegree g τ cover X k n else 0
  have hfact : (1 : ℝ) ≤ k.factorial := by exact_mod_cast (Nat.succ_le_of_lt (Nat.factorial_pos k))
  have hMain : |D / (k.factorial : ℝ) - ((b : ℝ) - a) * (d / (k.factorial : ℝ))| ≤ 2 * ε * x X := by
    rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ (k.factorial : ℝ))]
    exact (div_le_self (abs_nonneg _) hfact).trans
      (((abs_sub_le D G _).trans (add_le_add hDG hG)).trans_eq (by ring))
  change |S - ((b : ℝ) - a) * (d / (k.factorial : ℝ))| ≤ _
  exact ((abs_sub_le S (D / (k.factorial : ℝ)) _).trans (add_le_add
    (by simpa only [abs_sub_comm S] using hDeletion) hMain)).trans_eq (by dsimp [ε]; ring)

/-- Sum the six composite degrees on any clipped physical subinterval. -/
theorem composite_core_subinterval (H : DirichletLZerosOnLine) {g : Layout} (hH : 0 < g.H)
    (ht : 1 / 8 < g.cutoff) (ht' : g.cutoff ≤ 1 / 7) {τ : Table} (hτ : TableOK τ) (cover : Bool)
    (η : ℝ) (hη : 0 < η) :
    sr2Eventually fun X => ∀ a b : ℕ, x X / 16 ≤ (a : ℝ) → a ≤ b → b ≤ Y X →
      |dsMassIv (compositeCore g τ cover) X a b -
        ((b : ℝ) - a) * compositeIntegral g (fun _ => markedScore g τ cover)| ≤ η * x X := by
  let J := Icc (1 : ℕ) 6
  let ε := η / 6
  have hε : 0 < ε := by positivity
  let V (j : ℕ) := relativeSlice g.cutoff (markedScore (k := j + 1) g τ cover) / ((j + 1).factorial : ℝ)
  let U (j X n : ℕ) := if Squarefree n then undeletedDegree g τ cover X (j + 1) n else 0
  have hD (j : ℕ) (hj : j ∈ J) :
      ∀ᶠ X : ℕ in atTop, ∀ a b : ℕ, x X / 16 ≤ (a : ℝ) → a ≤ b → b ≤ Y X →
        |(∑ n ∈ Ioc a b, U j X n) - ((b : ℝ) - a) * V j| ≤ ε * x X := by
    obtain ⟨X₀, _, h⟩ := composite_degree_mean H hH ht ht' hτ cover (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 ε hε
    exact eventually_atTop.mpr ⟨X₀, h⟩
  have hJ := (eventually_all_finset (I := J)).mpr hD
  obtain ⟨X₀, h₀⟩ := eventually_atTop.mp hJ
  refine ⟨max 16 X₀, by omega, ?_⟩
  intro X hX a b ha hab hb
  have hX₁ : 16 ≤ X := (le_max_left ..).trans hX
  have hX₃ : 3 ≤ X := by omega
  have ha₀ : 1 ≤ a := by
    have h₁ : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX₁
    have h₂ : (1 : ℝ) ≤ a := by linarith only [h₁, ha]
    exact_mod_cast h₂
  have hsum : dsMassIv (compositeCore g τ cover) X a b = ∑ j ∈ J, ∑ n ∈ Ioc a b, U j X n := by
    unfold dsMassIv
    rw [sum_comm]
    apply sum_congr rfl
    intro n hn
    exact compositeCore_eq_degrees ht τ cover hX₃ (ha₀.trans_lt (mem_Ioc.mp hn).1)
      ((mem_Ioc.mp hn).2.trans hb)
  have hmean : compositeIntegral g (fun _ => markedScore g τ cover) = ∑ j ∈ J, V j := by
    unfold compositeIntegral
    refine sum_congr rfl fun j _ => ?_
    change (1 / ((j + 1).factorial : ℝ)) * relativeSlice g.cutoff (markedScore (k := j + 1) g τ cover) = V j
    dsimp [V]
    ring
  rw [hsum, hmean, mul_sum, ← sum_sub_distrib]
  calc _ ≤ ∑ j ∈ J, |(∑ n ∈ Ioc a b, U j X n) - ((b : ℝ) - a) * V j| := abs_sum_le_sum_abs _ _
       _ ≤ ∑ _j ∈ J, ε * x X := sum_le_sum fun j hj => h₀ X ((le_max_right ..).trans hX) j hj a b ha hab hb
       _ = _ := by norm_num [ε, J, nsmul_eq_mul, Nat.card_Icc]; ring

end

end Goldbach.DS5Mean
