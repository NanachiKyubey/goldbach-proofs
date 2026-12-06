import Goldbach.DoubleSieve5TypeI2ShellLarge
import Goldbach.DoubleSieve5TypeI2ShellUnitCharts
import Goldbach.DoubleSieve5LocalFourierContinuous
import Batteries.Tactic.OpenPrivate

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset MeasureTheory DS5Plan
open scoped Classical

noncomputable section

open private inactive_mask_zero from Goldbach.DoubleSieve5TypeI2ShellRefinement
open private continuous_principalError from Goldbach.DoubleSieve5TypeI2ShellPrincipal

theorem boxSum_eq_sum_active (X : ℕ) (b : TwoSmoothBox) (q : ℕ) [NeZero q] (α : ℝ) :
    boxSum X b α = ∑ d ∈ activeTriples b q, exactBox X b q d α := by
  rw [boxSum_eq_sum_exact X b q α]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro d hd hn
  exact congrFun (inactive_mask_zero X b q d (quotientMask q d) hd hn) α

def sharpPrincipalMean (X : ℕ) (b : TwoSmoothBox) (q : ℕ) (β : ℝ) : ℂ :=
  if hq : q ≠ 0 then @unitMean q ⟨hq⟩ (@chart q ⟨hq⟩ (boxSum X b) β) else 0

def sharpCenteredMean (X : ℕ) (b : TwoSmoothBox) (q : ℕ) (β : ℝ) : ℂ :=
  ∑ d ∈ activeTriples b q, principalError X q b d β

theorem sharpPrincipalMean_eq {X q : ℕ} [NeZero q] (b : TwoSmoothBox) (β : ℝ) :
    sharpPrincipalMean X b q β = ∑ d ∈ activeTriples b q, unitMean (chart (q := q) (exactBox X b q d) β) := by
  unfold sharpPrincipalMean
  rw [dif_pos (NeZero.ne q)]
  simp only [unitMean, chart]
  simp_rw [boxSum_eq_sum_active X b q]
  rw [Finset.sum_comm (s := (univ : Finset (ZMod q)ˣ)), Finset.sum_div]

private theorem continuous_sharpPrincipalMean (X : ℕ) (b : TwoSmoothBox) (q : ℕ) :
    Continuous (sharpPrincipalMean X b q) := by
  by_cases hq : q = 0
  · subst q
    have he : sharpPrincipalMean X b 0 = fun _ => 0 := by
      funext β
      rw [sharpPrincipalMean, dif_neg (by simp)]
    rw [he]
    exact continuous_const
  · have he : sharpPrincipalMean X b q = fun β =>
        @unitMean q ⟨hq⟩ (@chart q ⟨hq⟩ (boxSum X b) β) := by funext β; rw [sharpPrincipalMean, dif_pos hq]
    rw [he]
    exact (continuous_finsetSum _ (fun a _ => (continuous_boxSum X b).comp
      (continuous_const.add continuous_id))).div_const _

private theorem continuous_sharpCenteredMean {X q : ℕ} {b : TwoSmoothBox} {K : ℝ}
    (hBox : FixedBox X b K) : Continuous (sharpCenteredMean X b q) :=
  continuous_finsetSum _ (fun d _ => continuous_principalError d hBox)

/-- The noncentered principal contribution keeps its reciprocal height
through the sum over exact gcd strata. -/
theorem sharp_principal_height {K ε : ℝ} {family : ℕ → Set TwoSmoothBox}
    (hK : 1 ≤ K) (hε : 0 < ε) (hf : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ (b : TwoSmoothBox) (q : ℕ) [NeZero q],
      b ∈ family X → FixedBox X b K → q ≤ Q X → ∀ β : ℝ,
        ‖sharpPrincipalMean X b q β - sharpCenteredMean X b q β‖ ≤
          C * x X ^ ε * (x X / chartHeight X q β) := by
  obtain ⟨C, hC, X₁, _, h₁⟩ := ds5_principal_continuous_box K (ε / 2) family hK (by positivity) hf
  obtain ⟨X₂, _, h₂⟩ := sr_divisor_budget_of (ε / 6) (by positivity)
  refine ⟨C, hC, max 3 (max X₁ X₂), by omega, ?_⟩
  intro X hX b q _ hfam hb hq β
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hq₀ : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let T := activeTriples b q
  let M := C * x X ^ (1 + ε / 2) / chartHeight X q β
  have hB : 0 < chartHeight X q β := by unfold chartHeight; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hcard : (T.card : ℝ) ≤ x X ^ (ε / 2) := calc
    _ ≤ ((divisorTriples q).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    _ = (q.divisors.card : ℝ) ^ 3 := by rw [card_divisorTriples, Nat.cast_pow]
    _ ≤ (x X ^ (ε / 6)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (h₂ X (by omega) q (NeZero.pos q)
        ((q_le_X (by omega) hq).trans (by omega))) 3
    _ = _ := by rw [← Real.rpow_mul_natCast hx.le]; push_cast; congr 1; ring
  rw [sharpPrincipalMean_eq, sharpCenteredMean, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _d ∈ T, M := by
      refine norm_sum_le_of_le _ fun d hd => ?_
      exact h₁ X (by omega) b q d hfam hb hq (mem_divisorTriples.mp (Finset.mem_filter.mp hd).1) β
    _ = (T.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ x X ^ (ε / 2) * M := mul_le_mul_of_nonneg_right hcard hM
    _ = _ := by
      unfold M
      have he : x X ^ (1 + ε / 2) * x X ^ (ε / 2) = x X ^ ε * x X := calc
        _ = x X ^ (ε + 1) := by rw [← Real.rpow_add hx]; congr 1; ring
        _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]
      calc
        _ = C * (x X ^ (1 + ε / 2) * x X ^ (ε / 2)) / chartHeight X q β := by ring
        _ = _ := by rw [he]; ring

/-- Both principal contributions on the selected wide charts. -/
theorem assigned_sharp_principal_energy (H : DirichletLZerosOnLine)
    {K ε level : ℝ} {family : ℕ → Set TwoSmoothBox}
    (hK : 1 ≤ K) (hε : 0 < ε) (hl : 0 < level) (hf : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ (A : Finset ℕ) (b : TwoSmoothBox) (R : ℝ) (U : wideCentres X → Set ℝ),
        0 < m A → 0 < R → A ⊆ Icc X (Y X) → b ∈ family X → FixedBox X b K →
        (∀ i, MeasurableSet (U i)) → (∀ i, U i ⊆ wideCell X R i.val) →
        (∀ i α, α ∈ U i → level * srEta X * m A ≤ ‖srAhat A α‖) →
        (∑ i : wideCentres X, ∫ α in U i, ‖sharpPrincipalMean X b i.val.1 (α - centre i.val)‖ ^ 2) ≤
          C * x X ^ ε * (x X * (1 / R + 1 / m A) + Real.sqrt (x X) * b.short) := by
  obtain ⟨C₁, hC₁, X₁, _, h₁⟩ := sharp_principal_height hK (show 0 < ε / 4 by positivity) hf
  obtain ⟨C₂, hC₂, X₂, _, h₂⟩ := principal_centered_sum_le H K ε family hK hε hf
  obtain ⟨X₃, _, h₃⟩ := eventually_assigned_height_integral_le hl (show 0 < ε / 2 by positivity)
  refine ⟨2 * C₁ ^ 2 + 6 * C₂, by positivity, max 4 (max X₁ (max X₂ X₃)), by omega, ?_⟩
  intro X hX A b R U hm hR hA hfamily hb hU hcell hRich
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  let G (q : ℕ) (β : ℝ) := ‖sharpCenteredMean X b q β‖ ^ (2 : ℕ)
  let M (i : wideCentres X) (α : ℝ) := sharpPrincipalMean X b i.val.1 (α - centre i.val)
  let V (i : wideCentres X) (α : ℝ) := (x X / chartHeight X i.val.1 (α - centre i.val)) ^ (2 : ℕ)
  let W := x X * (1 / R + 1 / m A)
  let D := (C₁ * x X ^ (ε / 4)) ^ (2 : ℕ)
  have hD : 0 ≤ D := sq_nonneg _
  have hheight :=
    h₃ X (by omega) A R U hm hR hA hU hcell hRich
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
    _ ≤ (2 * D) * (x X ^ (ε / 2) * W) +
          2 * (3 * (C₂ * Real.sqrt (x X) * b.short * x X ^ ε)) :=
      add_le_add (mul_le_mul_of_nonneg_left hheight (by positivity)) (mul_le_mul_of_nonneg_left hG (by norm_num))
    _ = (2 * C₁ ^ 2 * W + 6 * C₂ * (Real.sqrt (x X) * b.short)) * x X ^ ε := by
      have he : D = C₁ ^ 2 * x X ^ (ε / 2) := by
        unfold D
        rw [mul_pow, ← Real.rpow_mul_natCast hx.le]
        push_cast
        congr 2
        ring
      rw [he, show x X ^ ε = x X ^ (ε / 2) * x X ^ (ε / 2) by
        rw [← Real.rpow_add hx]; congr 1; ring]
      ring
    _ ≤ _ := by
      have hW : 0 ≤ W := by unfold W; positivity
      have hb' := zero_le_one.trans hb.1
      have hs : 0 ≤ Real.sqrt (x X) * b.short := by positivity
      have h := add_nonneg (mul_nonneg (show 0 ≤ 2 * C₁ ^ 2 by positivity) hs)
        (mul_nonneg (show 0 ≤ 6 * C₂ by positivity) hW)
      rw [mul_comm (2 * C₁ ^ 2 + 6 * C₂)]
      have he : 2 * C₁ ^ 2 * W + 6 * C₂ * (Real.sqrt (x X) * b.short) ≤
          (2 * C₁ ^ 2 + 6 * C₂) * (W + Real.sqrt (x X) * b.short) := by nlinarith only [h]
      nlinarith only [mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hx.le ε)]

end

end Goldbach.DoubleSieve5TypeI2Shell
