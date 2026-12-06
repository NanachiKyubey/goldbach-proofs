import Goldbach.DoubleSieve5TypeI2ShellTaperedDiscard
import Goldbach.DoubleSieve5TypeI2ShellTaperedPrincipal
import Goldbach.DoubleSieve5TypeI2ShellTaperedTop

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset MeasureTheory Function DS5Plan
open scoped Classical

noncomputable section

/-- Pointwise splitting on any one of the assigned reduced charts. -/
theorem tapered_box_on_chart {X : ℕ} {b : TwoSmoothBox} {E : BoxEndpoints} {δ r : ℝ}
    (hx : 0 < x X) (hδ : 0 < δ) (hleft : 0 < b.left) (hright : 0 < b.right)
    (he : E.Matches b) (hhi : E.productHi ≤ 2 * x X) (i : wideCentres X) (α : ℝ) :
    let q := i.val.1
    let a := i.val.2.1
    let β := α - centre i.val
    taperedBox X b E δ α =
      taperedPrincipalMean X b E δ q β + taperedLower X b E δ r q a β +
        taperedDiscarded X b E δ r q a β + taperedTop X b E δ r q a β := by
  dsimp only
  obtain ⟨hq, _, ha, hcop, _⟩ := wideCentre_bounds i
  let q := i.val.1
  let a := i.val.2.1
  let β := α - centre i.val
  let : NeZero q := ⟨by change 1 ≤ q at hq; omega⟩
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime a hcop
  have hu : (u : ZMod q).val = a := ZMod.val_cast_of_lt ha
  have hNum (T : ∀ (d : ℕ) [NeZero d], (ZMod d)ˣ → ℝ → ℂ) : onNumerator T q a β = T q u β := by
    simpa only [hu] using onNumerator_unit T u β
  have hchart : taperedBox X b E δ α = chart (taperedBox X b E δ) β u := by
    unfold chart
    rw [hu]
    have heq : α = (a : ℝ) / q + β + i.val.2.2 := by
      dsimp [β, centre, a, q]
      ring
    exact (congrArg (taperedBox X b E δ) heq).trans
      (taperedBox_add_int X b E δ ((a : ℝ) / q + β) i.val.2.2)
  have hmean : chart (taperedBox X b E δ) β u =
      taperedPrincipalMean X b E δ q β + project (chart (taperedBox X b E δ) β) u := by
    rw [taperedPrincipalMean_eq, project]
    ring
  change taperedBox X b E δ α =
    taperedPrincipalMean X b E δ q β + taperedLower X b E δ r q a β +
      taperedDiscarded X b E δ r q a β + taperedTop X b E δ r q a β
  rw [hchart, hmean]
  unfold taperedLower taperedDiscarded taperedTop
  rw [hNum (taperedLowerUnit X b E δ r), hNum (taperedDiscardedUnit X b E δ r),
    hNum (taperedTopUnit X b E δ r)]
  by_cases hh : x X ^ (1 / 2 - r) < (q : ℝ)
  · have hh' : ¬ (q : ℝ) ≤ x X ^ (1 / 2 - r) := not_le.mpr hh
    simp only [taperedLowerUnit, taperedDiscardedUnit, taperedTopUnit, if_pos hh, if_neg hh', add_zero]
    rw [taperedBox_proj_split hx hδ hleft hright he hhi u, add_assoc]
  · simp only [taperedLowerUnit, taperedDiscardedUnit, taperedTopUnit, if_neg hh,
      if_pos (le_of_not_gt hh), add_zero]

private theorem norm_add_four_sq_le (a b c d : ℂ) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  rw [add_assoc (a + b)]
  have h₁ := norm_add_sq_le (a + b) (c + d)
  have h₂ := norm_add_sq_le a b
  have h₃ := norm_add_sq_le c d
  linarith only [h₁, h₂, h₃]

private def chartSquare {X : ℕ} (U : wideCentres X → Set ℝ) (f : wideCentres X → ℝ → ℂ) : ℝ :=
  ∑ i : wideCentres X, ∫ α in U i, ‖f i α‖ ^ (2 : ℕ)

private theorem integrate_chart_split {X : ℕ} {S : Set ℝ} {U : wideCentres X → Set ℝ}
    {f : ℝ → ℂ} {p l d t : wideCentres X → ℝ → ℂ}
    (hU : ∀ i, MeasurableSet (U i)) (hdis : Pairwise (Disjoint on U)) (hUnion : (⋃ i, U i) = S)
    (hSub : ∀ i, U i ⊆ Set.Icc (0 : ℝ) 1)
    (hf : Continuous f) (hp : ∀ i, Continuous (p i)) (hl : ∀ i, Continuous (l i))
    (hd : ∀ i, Continuous (d i)) (ht : ∀ i, Continuous (t i))
    (he : ∀ i α, α ∈ U i → f α = p i α + l i α + d i α + t i α) :
    (∫ α in S, ‖f α‖ ^ 2) ≤
      4 * (chartSquare U p + chartSquare U l + chartSquare U d + chartSquare U t) := by
  have hi (g : ℝ → ℂ) (h : Continuous g) (i : wideCentres X) :
      IntegrableOn (fun α => ‖g α‖ ^ (2 : ℕ)) (U i) := (h.norm.pow _).integrableOn_Icc.mono_set (hSub i)
  have hj (i : wideCentres X) :
      (∫ α in U i, ‖f α‖ ^ (2 : ℕ)) ≤
        4 * ((∫ α in U i, ‖p i α‖ ^ (2 : ℕ)) + (∫ α in U i, ‖l i α‖ ^ (2 : ℕ)) +
          (∫ α in U i, ‖d i α‖ ^ (2 : ℕ)) + (∫ α in U i, ‖t i α‖ ^ (2 : ℕ))) := by
    have h₁ := hi _ (hp i) i
    have h₂ := hi _ (hl i) i
    have h₃ := hi _ (hd i) i
    have h₄ := hi _ (ht i) i
    let g (α : ℝ) := ‖p i α‖ ^ (2 : ℕ) + ‖l i α‖ ^ (2 : ℕ) + ‖d i α‖ ^ (2 : ℕ) + ‖t i α‖ ^ (2 : ℕ)
    have hg : IntegrableOn g (U i) := ((h₁.add h₂).add h₃).add h₄
    calc
      _ ≤ ∫ α in U i, 4 * g α := by
        refine setIntegral_mono_on (hi _ hf i) (hg.const_mul _) (hU i) ?_
        intro α hα
        rw [he i α hα]
        exact norm_add_four_sq_le _ _ _ _
      _ = _ := by
        rw [integral_const_mul]
        congr 1
        have h₁₂₃ : (∫ α in U i, ‖p i α‖ ^ (2 : ℕ) + ‖l i α‖ ^ (2 : ℕ) + ‖d i α‖ ^ (2 : ℕ)) =
            (∫ α in U i, ‖p i α‖ ^ (2 : ℕ)) + (∫ α in U i, ‖l i α‖ ^ (2 : ℕ)) +
              (∫ α in U i, ‖d i α‖ ^ (2 : ℕ)) :=
          (integral_add (h₁.add h₂) h₃).trans
            (congrArg (fun y => y + ∫ α in U i, ‖d i α‖ ^ (2 : ℕ)) (integral_add h₁ h₂))
        exact (integral_add ((h₁.add h₂).add h₃) h₄).trans
          (congrArg (fun y => y + ∫ α in U i, ‖t i α‖ ^ (2 : ℕ)) h₁₂₃)
  rw [← hUnion, integral_iUnion_fintype hU hdis (fun i => hi _ hf i)]
  refine (Finset.sum_le_sum fun i _ => hj i).trans_eq ?_
  unfold chartSquare
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib]

set_option maxHeartbeats 650000 in
/-- The four tapered contributions close the retained estimate on the original
measurable spectrum. The boundary error is added by the sharp transfer. -/
theorem ds5_tapered_retained : TaperedRetainedEstimate := by
  intro H ρ level r K ε family hρ hlevel hr hr' hK hε hfamily
  obtain ⟨Cp, hCp, Xp, _, hp⟩ := tapered_principal_energy H hK hε hlevel hfamily
  obtain ⟨Cd, hCd, Xd, _, hd⟩ := tapered_discard_energy (r := r) H hK hε hfamily
  obtain ⟨Xt, _, ht⟩ := tapered_top_energy hr hr' hK hε hlevel hfamily
  refine ⟨4 * (Cp + 2 * Cd + 1), by positivity, max 4 (max Xp (max Xd Xt)), by omega, ?_⟩
  intro X hX A b arc E hA hm hb hBox hSide hE _ hhi harc hs
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  let δ := x X ^ (-10 * r)
  let R := x X ^ ρ
  let S := DS5Plan.spectrum X A level R arc
  have hδ : 0 < δ := Real.rpow_pos_of_pos hx _
  have hR : 0 < R := Real.rpow_pos_of_pos hx _
  obtain ⟨U, hU, hdis, hUnion, hc⟩ := spectrum_disjoint_wideCells (show 4 ≤ X by omega) harc hs
  have hsubS (i : wideCentres X) : U i ⊆ S := by
    intro α hα
    change α ∈ DS5Plan.spectrum X A level R arc
    rw [← hUnion]
    exact Set.mem_iUnion.mpr ⟨i, hα⟩
  have hSub (i : wideCentres X) : U i ⊆ Set.Icc (0 : ℝ) 1 :=
    fun α hα => Set.Ico_subset_Icc_self (hsubS i hα).1
  let p (i : wideCentres X) (α : ℝ) := taperedPrincipalMean X b E δ i.val.1 (α - centre i.val)
  let l (i : wideCentres X) (α : ℝ) := taperedLower X b E δ r i.val.1 i.val.2.1 (α - centre i.val)
  let d (i : wideCentres X) (α : ℝ) := taperedDiscarded X b E δ r i.val.1 i.val.2.1 (α - centre i.val)
  let t (i : wideCentres X) (α : ℝ) := taperedTop X b E δ r i.val.1 i.val.2.1 (α - centre i.val)
  let G := x X * (1 / R + 1 / m A) + Real.sqrt (x X) * b.short
  let J := x X ^ (1 - r)
  let V := x X ^ (1 + 90 * r) / Real.sqrt (m A) * (1 + b.short ^ 2 / x X ^ (1 / 4 : ℝ))
  have hG : 0 ≤ G := by
    have hshort : 0 ≤ b.short := zero_le_one.trans hBox.1
    dsimp [G]
    positivity
  have hJ : 0 ≤ J := Real.rpow_nonneg hx.le _
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hp' : chartSquare U p ≤ Cp * x X ^ ε * G :=
    hp X (by omega) A b E δ R U hm hR hδ.le hA hb hBox hU hc hSub (fun i _ hα => (hsubS i hα).2.1)
  have ⟨hl, hd'⟩ := hd X (by omega) b E δ R U hb hBox hδ.le hc
  have hl' : chartSquare U l ≤ Cd * x X ^ ε * J := hl
  have hd'' : chartSquare U d ≤ Cd * x X ^ ε * J := hd'
  have ht' : chartSquare U t ≤ x X ^ ε * V :=
    ht X (by omega) A b E ρ arc U hm hb hBox hSide hU hdis hUnion hc
  have h := integrate_chart_split (p := p) (l := l) (d := d) (t := t) hU hdis hUnion hSub
    (continuous_cutWeightedBox X b _ _)
    (fun i => (continuous_taperedPrincipalMean X b E δ i.val.1).comp (continuous_id.sub continuous_const))
    (fun i => (continuous_taperedLower X b E δ r i.val.1 i.val.2.1).comp (continuous_id.sub continuous_const))
    (fun i => (continuous_taperedDiscarded X b E δ r i.val.1 i.val.2.1).comp (continuous_id.sub continuous_const))
    (fun i => (continuous_taperedTop X b E δ r i.val.1 i.val.2.1).comp (continuous_id.sub continuous_const))
    (fun i α _ => tapered_box_on_chart hx hδ (zero_lt_one.trans_le hBox.2.1)
      (zero_lt_one.trans_le hBox.2.2.1) hE hhi i α)
  refine h.trans ?_
  calc
    _ ≤ 4 * (Cp * x X ^ ε * G + Cd * x X ^ ε * J + Cd * x X ^ ε * J + x X ^ ε * V) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hp' hl') hd'') ht') (by norm_num)
    _ = 4 * x X ^ ε * (Cp * G + 2 * Cd * J + V) := by ring
    _ ≤ 4 * x X ^ ε * ((Cp + 2 * Cd + 1) * (G + J + V)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [mul_nonneg hCp.le hJ, mul_nonneg hCp.le hV, mul_nonneg hCd.le hG,
        mul_nonneg hCd.le hV, hG, hJ]
    _ = _ := by
      unfold taperedBudget G J V R
      ring

theorem ds5_retained_shell : RetainedShellEstimate :=
  ds5_retained_shell_of_tapered ds5_tapered_retained

end

end Goldbach.DoubleSieve5TypeI2Shell

namespace Goldbach

/-- Theorem 1B on the circle, under Dirichlet GRH. -/
theorem ds5_typeI2_circle : DS5Plan.typeI2Circle :=
  ds5_typeI2_circle_of_bounds DoubleSieve5TypeI2Shell.ds5_large_side DoubleSieve5TypeI2Shell.ds5_retained_shell

end Goldbach
