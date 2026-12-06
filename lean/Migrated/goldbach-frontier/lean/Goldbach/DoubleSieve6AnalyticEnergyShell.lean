import Goldbach.DoubleSieve6AnalyticEnergyPrincipal
import Goldbach.DoubleSieve5TypeI2ShellRetained
import Batteries.Tactic.OpenPrivate

/-! The retained shell on a measurable union with explicit height and volume bounds. -/

namespace Goldbach.DS6

open Finset MeasureTheory Function DS5Plan DoubleSieve5TypeI2Shell
open scoped Classical

noncomputable section

open private retained_offset_scale from Goldbach.DoubleSieve5TypeI2ShellTaperedTop
open private integrate_chart_split chartSquare from Goldbach.DoubleSieve5TypeI2ShellRetained

private theorem tapered_fourth_of_charts {r K ε : ℝ} {family : ℕ → Set TwoSmoothBox}
    (hr : 0 < r) (hr' : r < 1 / 400) (hK : 1 ≤ K) (hε : 0 < ε)
    (hf : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ (b : TwoSmoothBox) (E : BoxEndpoints) (R : ℝ) (U : wideCentres X → Set ℝ),
        b ∈ family X → FixedBox X b K → RetainedSides X b r →
        (∀ i, U i ⊆ wideCell X R i.val) →
        (∑ i : wideCentres X, ∫ α in U i,
          ‖taperedTop X b E (x X ^ (-10 * r)) r i.val.1 i.val.2.1 (α - centre i.val)‖ ^ 4) ≤
        C * x X ^ (2 + 180 * r + ε) * (1 + b.short ^ 4 / Real.sqrt (x X)) := by
  obtain ⟨Derv, hDerv⟩ := smoothedAmplitude_derivatives K r hK hr
  obtain ⟨C, hC, X₁, _, h₁⟩ := retained_poisson_fourth Derv hr hr' hK hε hf
  refine ⟨12 * C, by positivity, max 3 X₁, by omega, ?_⟩
  intro X hX b E R U hb hf' hs hc
  have hX₃ : 3 ≤ X := by omega
  have hx := zero_lt_one.trans (SieveRangePieces.one_lt_x hX₃)
  let δ := x X ^ (-10 * r)
  let T := taperedTop X b E δ r
  let L₀ := C * x X ^ (2 + 180 * r + ε) * (1 + b.short ^ 4 / Real.sqrt (x X))
  have hδ : 0 < δ := Real.rpow_pos_of_pos hx _
  have hl₀ := zero_lt_one.trans_le hf'.2.1
  have hr₀ := zero_lt_one.trans_le hf'.2.2.1
  have hL₀ : 0 ≤ L₀ := by dsimp [L₀]; positivity
  have hT : ∀ q a, Continuous (T q a) := continuous_taperedTop X b E δ r
  have hFourth (q : ℕ) (hq : q ∈ Finset.Icc 1 (Q X)) (β : ℝ) (hβ : β ∈ wideOffset X q) :
      (∑ a ∈ reducedNumerators q, ‖T q a β‖ ^ 4) ≤ q * L₀ := by
    let : NeZero q := ⟨by have := (Finset.mem_Icc.mp hq).1; omega⟩
    unfold T taperedTop
    rw [sum_onNumerator (taperedTopUnit X b E δ r) q β (fun z => ‖z‖ ^ (4 : ℕ))]
    by_cases hh : x X ^ (1 / 2 - r) < (q : ℝ)
    · simp only [taperedTopUnit, if_pos hh]
      have ht := h₁ X (by omega) b q (fun _ => smoothedAmplitude X b E δ β) hb hf' hs hh
        (Finset.mem_Icc.mp hq).2
        (fun i _ n => smoothedAmplitude_contDiff X b E δ β n)
        (fun i _ n u v huv => smoothedAmplitude_support hδ hl₀ hr₀ n u v huv)
        (fun i _ n j z => hDerv X b E β hX₃ hf' hs (retained_offset_scale hx hh hβ) n j z)
      exact ht.trans_eq (by unfold L₀; ring)
    · simp only [taperedTopUnit, if_neg hh, norm_zero, zero_pow (by decide : (4 : ℕ) ≠ 0), Finset.sum_const_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hL₀
  have ht := assigned_full_unit_fourth_le (M := L₀) (show 1 ≤ X by omega) hL₀ hc hT hFourth
  exact ht.trans_eq (by unfold L₀; ring)

private theorem top_budget {X : ℕ} {y a σ r C : ℝ} (hx : 1 ≤ x X)
    (hC : 0 ≤ C) (hy : 0 ≤ y) (hr : 0 < r)
    (ha : 2000 * r ≤ a) (hσ : 2000 * r ≤ σ)
    (hshort : y ≤ x X ^ (1 / 8 + a / 4 - σ)) :
    Real.sqrt (x X ^ (r / 4 - a)) *
      Real.sqrt (C * x X ^ (2 + 180 * r + r / 4) * (1 + y ^ 4 / Real.sqrt (x X))) ≤
      2 * Real.sqrt C * x X ^ (1 - 3 * r / 4) := by
  have hx₀ := zero_lt_one.trans_le hx
  let G := y ^ 2 / x X ^ (1 / 4 : ℝ)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hG' : y ^ 4 / Real.sqrt (x X) = G ^ (2 : ℕ) := by
    dsimp [G]
    rw [div_pow, ← Real.rpow_mul_natCast hx₀.le, Real.sqrt_eq_rpow]
    norm_num
    ring
  have hRoot : Real.sqrt (1 + y ^ 4 / Real.sqrt (x X)) ≤ 1 + G := by
    rw [hG', Real.sqrt_le_iff]
    exact ⟨by linarith only [hG], by nlinarith only [hG]⟩
  let v := 1 + 90 * r + r / 4 - a / 2
  have hBase : x X ^ v ≤ x X ^ (1 - 3 * r / 4) :=
    Real.rpow_le_rpow_of_exponent_le hx (by dsimp [v]; linarith)
  have hPair : x X ^ v * G ≤ x X ^ (1 - 3 * r / 4) := calc
    _ ≤ x X ^ v * (x X ^ (1 / 8 + a / 4 - σ)) ^ (2 : ℕ) / x X ^ (1 / 4 : ℝ) := by
      dsimp only [G]
      rw [← mul_div_assoc]
      gcongr
    _ = x X ^ (1 + 90 * r + r / 4 - 2 * σ) := by
      rw [← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_add hx₀, ← Real.rpow_sub hx₀]
      push_cast
      apply congrArg (fun z : ℝ => x X ^ z)
      dsimp [v]
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  calc
    _ = Real.sqrt C * x X ^ v * Real.sqrt (1 + y ^ 4 / Real.sqrt (x X)) := by
      rw [Real.sqrt_mul (mul_nonneg hC (Real.rpow_nonneg hx₀.le _)), Real.sqrt_mul hC,
        Real.sqrt_eq_rpow (x X ^ (2 + 180 * r + r / 4)),
        Real.sqrt_eq_rpow (x X ^ (r / 4 - a)), ← Real.rpow_mul hx₀.le, ← Real.rpow_mul hx₀.le]
      rw [show x X ^ ((r / 4 - a) * (1 / 2)) * (Real.sqrt C *
          x X ^ ((2 + 180 * r + r / 4) * (1 / 2)) * Real.sqrt (1 + y ^ 4 / Real.sqrt (x X))) =
          Real.sqrt C * (x X ^ ((r / 4 - a) * (1 / 2)) *
            x X ^ ((2 + 180 * r + r / 4) * (1 / 2))) * Real.sqrt (1 + y ^ 4 / Real.sqrt (x X)) by ring,
        ← Real.rpow_add hx₀]
      congr 3
      dsimp [v]
      ring
    _ ≤ Real.sqrt C * x X ^ v * (1 + G) := mul_le_mul_of_nonneg_left hRoot (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, mul_add, mul_one, mul_comm (2 : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith only [hBase, hPair]) (Real.sqrt_nonneg _)

/-- The retained shell uses the actual continuum lifted from the grid.
The fourth moment uses the smooth amplitude with differentiability order `∞`. -/
theorem retained_square_of_charts (H : DirichletLZerosOnLine) {r K a σ : ℝ}
    {family : ℕ → Set TwoSmoothBox} (hr : 0 < r) (hr' : r < 1 / 400)
    (ha : 2000 * r ≤ a) (hσ : 2000 * r ≤ σ) (ha' : a < 1 / 6)
    (hK : 1 ≤ K) (hf : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ (b : TwoSmoothBox) (S : Set ℝ) (R : ℝ) (U : wideCentres X → Set ℝ),
        b ∈ family X → FixedBox X b K → RetainedSides X b r →
        b.short ≤ x X ^ (1 / 8 + a / 4 - σ) →
        S ⊆ Set.Ico (0 : ℝ) 1 → (∀ i, MeasurableSet (U i)) → Pairwise (Disjoint on U) →
        (⋃ i, U i) = S → (∀ i, U i ⊆ wideCell X R i.val) →
        (volume S).toReal ≤ x X ^ (r / 4 - a) →
        (∑ i : wideCentres X, ∫ α in U i, (x X / chartHeight X i.val.1 (α - centre i.val)) ^ 2) ≤
          8 * x X ^ (1 - r) →
        (∫ α in S, ‖boxSum X b α‖ ^ 2) ≤ C * x X ^ (1 - 3 * r / 4) := by
  have hε : 0 < r / 4 := by positivity
  obtain ⟨Cp, hCp, Xp, _, hp⟩ := tapered_principal_of_height H hK hε hf
  obtain ⟨Cd, hCd, Xd, _, hd⟩ := tapered_discard_energy (r := r) H hK hε hf
  obtain ⟨Ct, hCt, Xt, _, ht⟩ := tapered_fourth_of_charts hr hr' hK hε hf
  obtain ⟨Ce, hCe, Xe, _, he⟩ := smoothing_error_parseval hr hr' hK hε hf
  refine ⟨2 * (4 * (9 * Cp + 2 * Cd + 2 * Real.sqrt Ct) + Ce), by positivity,
    max 3 (max Xp (max Xd (max Xt Xe))), by omega, ?_⟩
  intro X hX b S R U hb hBox hSide hshort hS hU hdis hUnion hc hVolume hHeight
  have hx₁ : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx := zero_lt_one.trans_le hx₁
  obtain ⟨E, hE, _, hhi⟩ := fixedBox_endpoints hBox
  let δ := x X ^ (-10 * r)
  let p (i : wideCentres X) (α : ℝ) := taperedPrincipalMean X b E δ i.val.1 (α - centre i.val)
  let l (i : wideCentres X) (α : ℝ) := taperedLower X b E δ r i.val.1 i.val.2.1 (α - centre i.val)
  let d (i : wideCentres X) (α : ℝ) := taperedDiscarded X b E δ r i.val.1 i.val.2.1 (α - centre i.val)
  let t (i : wideCentres X) (α : ℝ) := taperedTop X b E δ r i.val.1 i.val.2.1 (α - centre i.val)
  let F := boxSum X b
  let D := taperedBox X b E δ
  let err (α : ℝ) := F α - D α
  have hδ : 0 < δ := Real.rpow_pos_of_pos hx _
  have hs (i : wideCentres X) : U i ⊆ Set.Icc (0 : ℝ) 1 := fun α hα =>
    Set.Ico_subset_Icc_self (hS (hUnion ▸ Set.mem_iUnion.mpr ⟨i, hα⟩))
  have hscale : x X ^ (r / 4) * x X ^ (1 - r) = x X ^ (1 - 3 * r / 4) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hcenter : Real.sqrt (x X) * b.short ≤ x X ^ (1 - r) := calc
    _ ≤ Real.sqrt (x X) * x X ^ (1 / 8 + a / 4 - σ) :=
      mul_le_mul_of_nonneg_left hshort (Real.sqrt_nonneg _)
    _ = x X ^ (1 / 2 + (1 / 8 + a / 4 - σ)) := by rw [Real.sqrt_eq_rpow, Real.rpow_add hx]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)
  have hp' : chartSquare U p ≤ 9 * Cp * x X ^ (1 - 3 * r / 4) := calc
    _ ≤ Cp * x X ^ (r / 4) * (8 * x X ^ (1 - r) + Real.sqrt (x X) * b.short) :=
      hp X (by omega) b E δ R _ U (by positivity) hδ.le hb hBox hU hc hs hHeight
    _ ≤ Cp * x X ^ (r / 4) * (9 * x X ^ (1 - r)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hcenter]) (by positivity)
    _ = _ := by rw [← hscale]; ring
  obtain ⟨hl, hd'⟩ := hd X (by omega) b E δ R U hb hBox hδ.le hc
  have hl' : chartSquare U l ≤ Cd * x X ^ (1 - 3 * r / 4) := by
    simpa only [chartSquare, l, mul_assoc, hscale] using hl
  have hd'' : chartSquare U d ≤ Cd * x X ^ (1 - 3 * r / 4) := by
    simpa only [chartSquare, d, mul_assoc, hscale] using hd'
  have hCt' := ht X (by omega) b E R U hb hBox hSide hc
  have hTc (i : wideCentres X) : Continuous (t i) :=
    (continuous_taperedTop X b E δ r _ _).comp (continuous_id.sub continuous_const)
  have ht' : chartSquare U t ≤ 2 * Real.sqrt Ct * x X ^ (1 - 3 * r / 4) :=
    (assigned_fourth_to_square (hS.trans Set.Ico_subset_Icc_self) hU hdis hUnion hTc).trans
      ((mul_le_mul (Real.sqrt_le_sqrt hVolume) (Real.sqrt_le_sqrt hCt')
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans
        (top_budget hx₁ hCt.le (zero_le_one.trans hBox.1) hr ha hσ hshort))
  have hD : Continuous D := continuous_cutWeightedBox X b _ _
  have hTap : (∫ α in S, ‖D α‖ ^ 2) ≤
      4 * (9 * Cp + 2 * Cd + 2 * Real.sqrt Ct) * x X ^ (1 - 3 * r / 4) := by
    have h := integrate_chart_split (p := p) (l := l) (d := d) (t := t) hU hdis hUnion hs hD
      (fun i => (continuous_taperedPrincipalMean X b E δ i.val.1).comp (continuous_id.sub continuous_const))
      (fun i => (continuous_taperedLower X b E δ r i.val.1 i.val.2.1).comp (continuous_id.sub continuous_const))
      (fun i => (continuous_taperedDiscarded X b E δ r i.val.1 i.val.2.1).comp (continuous_id.sub continuous_const))
      hTc (fun i α _ => tapered_box_on_chart hx hδ (zero_lt_one.trans_le hBox.2.1)
        (zero_lt_one.trans_le hBox.2.2.1) hE hhi i α)
    linarith only [h, hp', hl', hd'', ht']
  have hF : Continuous F := continuous_boxSum X b
  have hS₁ := hS.trans Set.Ico_subset_Icc_self
  have hFi : IntegrableOn (fun α => ‖F α‖ ^ (2 : ℕ)) S :=
    (hF.norm.pow _).integrableOn_Icc.mono_set hS₁
  have hDi : IntegrableOn (fun α => ‖D α‖ ^ (2 : ℕ)) S :=
    (hD.norm.pow _).integrableOn_Icc.mono_set hS₁
  have hEi : IntegrableOn (fun α => ‖err α‖ ^ (2 : ℕ)) (Set.Ico (0 : ℝ) 1) :=
    ((hF.sub hD).norm.pow _).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hErr : (∫ α in S, ‖err α‖ ^ 2) ≤ Ce * x X ^ (1 - 3 * r / 4) := calc
    _ ≤ ∫ α in Set.Ico (0 : ℝ) 1, ‖err α‖ ^ 2 :=
      setIntegral_mono_set hEi (ae_of_all _ fun _ => sq_nonneg _) hS.eventuallyLE
    _ ≤ Ce * x X ^ (r / 4) * x X ^ (1 - 10 * r) := he X (by omega) b E hb hBox hSide hE
    _ ≤ _ := by
      rw [mul_assoc, ← Real.rpow_add hx]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)) hCe.le
  have hMeas : MeasurableSet S := hUnion ▸ MeasurableSet.iUnion hU
  calc
    _ ≤ ∫ α in S, 2 * (‖err α‖ ^ (2 : ℕ) + ‖D α‖ ^ (2 : ℕ)) := by
      refine setIntegral_mono_on hFi (((hEi.mono_set hS).add hDi).const_mul _) hMeas fun α _ => ?_
      simpa only [err, sub_add_cancel] using norm_add_sq_le (err α) (D α)
    _ = 2 * ((∫ α in S, ‖err α‖ ^ (2 : ℕ)) + ∫ α in S, ‖D α‖ ^ (2 : ℕ)) := by
      rw [integral_const_mul, integral_add (hEi.mono_set hS) hDi]
    _ ≤ _ := by
      calc
        _ ≤ 2 * (Ce * x X ^ (1 - 3 * r / 4) +
          4 * (9 * Cp + 2 * Cd + 2 * Real.sqrt Ct) * x X ^ (1 - 3 * r / 4)) := by gcongr
        _ = _ := by ring

end

end Goldbach.DS6
