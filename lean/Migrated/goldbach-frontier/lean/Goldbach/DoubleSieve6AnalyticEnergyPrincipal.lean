import Goldbach.DoubleSieve5TypeI2ShellTaperedPrincipal
import Batteries.Tactic.OpenPrivate

/-! The principal chart estimate with the reciprocal-height budget supplied
by the chosen spectrum. -/

namespace Goldbach.DS6

open Finset MeasureTheory DS5Plan DoubleSieve5TypeI2Shell
open scoped Classical

noncomputable section

open private continuous_sharpPrincipalMean continuous_sharpCenteredMean
  from Goldbach.DoubleSieve5TypeI2ShellAssignedPrincipal

private theorem assigned_principal_of_height (H : DirichletLZerosOnLine)
    {K ε : ℝ} {family : ℕ → Set TwoSmoothBox}
    (hK : 1 ≤ K) (hε : 0 < ε) (hf : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ (b : TwoSmoothBox) (R heightBudget : ℝ) (U : wideCentres X → Set ℝ),
        0 ≤ heightBudget → b ∈ family X → FixedBox X b K →
        (∀ i, MeasurableSet (U i)) → (∀ i, U i ⊆ wideCell X R i.val) →
        (∑ i : wideCentres X, ∫ α in U i, (x X / chartHeight X i.val.1 (α - centre i.val)) ^ 2) ≤
          heightBudget →
        (∑ i : wideCentres X, ∫ α in U i, ‖sharpPrincipalMean X b i.val.1 (α - centre i.val)‖ ^ 2) ≤
          C * x X ^ ε * (heightBudget + Real.sqrt (x X) * b.short) := by
  obtain ⟨C₁, hC₁, X₁, _, h₁⟩ := sharp_principal_height hK (show 0 < ε / 4 by positivity) hf
  obtain ⟨C₂, hC₂, X₂, _, h₂⟩ := principal_centered_sum_le H K ε family hK hε hf
  refine ⟨2 * C₁ ^ 2 + 6 * C₂, by positivity, max 3 (max X₁ X₂), by omega, ?_⟩
  intro X hX b R heightBudget U hBudget hfamily hb hU hcell hheight
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  let G (q : ℕ) (β : ℝ) := ‖sharpCenteredMean X b q β‖ ^ (2 : ℕ)
  let M (i : wideCentres X) (α : ℝ) := sharpPrincipalMean X b i.val.1 (α - centre i.val)
  let V (i : wideCentres X) (α : ℝ) := (x X / chartHeight X i.val.1 (α - centre i.val)) ^ (2 : ℕ)
  let W := heightBudget
  let D := (C₁ * x X ^ (ε / 4)) ^ (2 : ℕ)
  have hD : 0 ≤ D := sq_nonneg _
  have hG : (∑ i : wideCentres X, ∫ α in U i, G i.val.1 (α - centre i.val)) ≤
      3 * (C₂ * Real.sqrt (x X) * b.short * x X ^ ε) := by
    have hp := assigned_unit_moment_le (U := U) (f := fun q _ => G q) hcell
      (fun _ _ => (continuous_sharpCenteredMean hb).norm.pow _) (fun _ _ _ => sq_nonneg _)
    have hN (q : ℕ) : ((reducedNumerators q).card : ℝ) ≤ q := by
      apply Nat.cast_le.mpr
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    refine hp.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine (Finset.sum_le_sum fun q hq => ?_).trans (h₂ X (by omega) b hfamily hb)
    simp_rw [Finset.sum_const, nsmul_eq_mul]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_right (hN q) (integral_nonneg fun _ => sq_nonneg _)
  have hi (i : wideCentres X) (f : ℝ → ℝ) (hf : Continuous f) :
      IntegrableOn (fun α => f (α - centre i.val)) (U i) := by
    have hsub : U i ⊆ Set.Icc (centre i.val - deltaQ X i.val.1) (centre i.val + deltaQ X i.val.1) := by
      intro α hα
      have ht := abs_le.mp (hcell i hα).1
      exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    exact ((hf.comp (continuous_id.sub continuous_const)).integrableOn_Icc).mono_set hsub
  have hVi (i : wideCentres X) : IntegrableOn (V i) (U i) := by
    have hq : 0 < (i.val.1 : ℝ) := Nat.cast_pos.mpr (wideCentre_bounds i).1
    refine hi i _ ((continuous_const.div ?_ (fun β => ?_)).pow _)
    · unfold chartHeight
      fun_prop
    · unfold chartHeight
      positivity
  have hGi (i : wideCentres X) : IntegrableOn (fun α => G i.val.1 (α - centre i.val)) (U i) :=
    hi i _ ((continuous_sharpCenteredMean hb).norm.pow _)
  have hMi (i : wideCentres X) : IntegrableOn (fun α => ‖M i α‖ ^ (2 : ℕ)) (U i) :=
    hi i _ ((continuous_sharpPrincipalMean X b _).norm.pow _)
  have hStep (i : wideCentres X) :
      (∫ α in U i, ‖M i α‖ ^ (2 : ℕ)) ≤
        (2 * D) * (∫ α in U i, V i α) + 2 * ∫ α in U i, G i.val.1 (α - centre i.val) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hVi i).const_mul _) ((hGi i).const_mul _)]
    refine setIntegral_mono_on (hMi i) ((hVi i).const_mul _ |>.add ((hGi i).const_mul _)) (hU i) ?_
    intro α _
    obtain ⟨hq, hqQ, _, _, _⟩ := wideCentre_bounds i
    let : NeZero i.val.1 := ⟨by omega⟩
    let β := α - centre i.val
    let f := sharpPrincipalMean X b i.val.1 β
    let p := sharpCenteredMean X b i.val.1 β
    have hd := h₁ X (by omega) b i.val.1 hfamily hb hqQ β
    have hs := pow_le_pow_left₀ (norm_nonneg _) hd 2
    have hsq : ‖f‖ ^ 2 ≤ 2 * (‖f - p‖ ^ 2 + ‖p‖ ^ 2) := by
      have ht : ‖f‖ ≤ ‖f - p‖ + ‖p‖ := by
        simpa using norm_add_le (f - p) p
      refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
      nlinarith only [sq_nonneg (‖f - p‖ - ‖p‖)]
    refine hsq.trans ?_
    change ‖f - p‖ ^ 2 ≤ (C₁ * x X ^ (ε / 4) * (x X / chartHeight X i.val.1 β)) ^ 2 at hs
    rw [mul_pow] at hs
    change 2 * (‖f - p‖ ^ 2 + ‖p‖ ^ 2) ≤ 2 * D * V i α + 2 * ‖p‖ ^ 2
    nlinarith only [hs]
  calc
    _ ≤ ∑ i : wideCentres X, ((2 * D) * (∫ α in U i, V i α) +
          2 * (∫ α in U i, G i.val.1 (α - centre i.val))) :=
      Finset.sum_le_sum fun i _ => hStep i
    _ = (2 * D) * (∑ i : wideCentres X, ∫ α in U i, V i α) +
          2 * (∑ i : wideCentres X, ∫ α in U i, G i.val.1 (α - centre i.val)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (2 * D) * W +
          2 * (3 * (C₂ * Real.sqrt (x X) * b.short * x X ^ ε)) :=
      add_le_add (mul_le_mul_of_nonneg_left hheight (by positivity)) (mul_le_mul_of_nonneg_left hG (by norm_num))
    _ ≤ _ := by
      have hx₁ : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
      have hW : 0 ≤ W := hBudget
      have hb' := zero_le_one.trans hb.1
      have hs : 0 ≤ Real.sqrt (x X) * b.short := by positivity
      have hD' : D ≤ C₁ ^ 2 * x X ^ ε := by
        dsimp only [D]
        rw [mul_pow, ← Real.rpow_mul_natCast hx.le]
        push_cast
        gcongr
        linarith
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hD' (show (0 : ℝ) ≤ 2 by norm_num)) hW
      have h2 := mul_nonneg (mul_nonneg (sq_nonneg C₁) (Real.rpow_nonneg hx.le ε)) hs
      have h3 := mul_nonneg (mul_nonneg hC₂.le (Real.rpow_nonneg hx.le ε)) hW
      nlinarith only [h1, h2, h3]

theorem tapered_principal_of_height (H : DirichletLZerosOnLine)
    {K ε : ℝ} {family : ℕ → Set TwoSmoothBox}
    (hK : 1 ≤ K) (hε : 0 < ε) (hf : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ (b : TwoSmoothBox) (E : BoxEndpoints) (δ R heightBudget : ℝ) (U : wideCentres X → Set ℝ),
        0 ≤ heightBudget → 0 ≤ δ → b ∈ family X → FixedBox X b K →
        (∀ i, MeasurableSet (U i)) → (∀ i, U i ⊆ wideCell X R i.val) →
        (∀ i, U i ⊆ Set.Icc (0 : ℝ) 1) →
        (∑ i : wideCentres X, ∫ α in U i, (x X / chartHeight X i.val.1 (α - centre i.val)) ^ 2) ≤
          heightBudget →
        (∑ i : wideCentres X, ∫ α in U i,
          ‖taperedPrincipalMean X b E δ i.val.1 (α - centre i.val)‖ ^ 2) ≤
          C * x X ^ ε * (heightBudget + Real.sqrt (x X) * b.short) := by
  obtain ⟨C, hC, X₀, hX₀, h⟩ := assigned_principal_of_height H hK hε (hasMaskedTwists_shortClosure hf)
  refine ⟨C, hC, X₀, hX₀, ?_⟩
  intro X hX b E δ R heightBudget U hBudget hδ hfamily hb hS hc hsub hheight
  let g := boxTaperFactors X b E δ
  let w := cutMixWeight X g
  let f (i : wideCentres X) (k : CutKeys X) (α : ℝ) :=
    sharpPrincipalMean X (clippedBox X b k) i.val.1 (α - centre i.val)
  let M := C * x X ^ ε * (heightBudget + Real.sqrt (x X) * b.short)
  have hl₀ : 0 ≤ b.left := zero_le_one.trans hb.2.1
  have hr₀ : 0 ≤ b.right := zero_le_one.trans hb.2.2.1
  have hshort : 0 ≤ b.short := zero_le_one.trans hb.1
  have hx : 0 ≤ x X := by unfold x; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hw (k : CutKeys X) : 0 ≤ w k :=
    cutMixWeight_nonneg (boxTaperFactors_monotone hδ hl₀ hr₀)
      (fun j => (boxTaperFactors_mem_Icc X b E δ j 0).1) k
  have hwsum : (∑ k : CutKeys X, w k) ≤ 1 :=
    sum_cutMixWeight_le (fun j => boxTaperFactors_mem_Icc X b E δ j (Y X))
  have hCont (i : wideCentres X) (k : CutKeys X) : Continuous (f i k) :=
    (continuous_sharpPrincipalMean X (clippedBox X b k) i.val.1).comp (continuous_id.sub continuous_const)
  calc
    _ ≤ ∑ i : wideCentres X, ∑ k : CutKeys X, w k * ∫ α in U i, ‖f i k α‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => integral_mix_sq_le univ w (f i) (fun k _ => hw k)
        hwsum (fun k _ => hCont i k) (hS i) (hsub i)
    _ = ∑ k : CutKeys X, w k * (∑ i : wideCentres X, ∫ α in U i, ‖f i k α‖ ^ 2) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
    _ ≤ ∑ k : CutKeys X, w k * M := by
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hw k)
      exact h X hX (clippedBox X b k) R heightBudget U hBudget ⟨b, hfamily, rfl, rfl⟩
        (fixedBox_clipped hb k) hS hc hheight
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left hM hwsum

end

end Goldbach.DS6
