import Goldbach.DoubleSieve6ChambersCover
import Goldbach.DoubleSieve5ProfilesAuxSimplex
import Mathlib.MeasureTheory.Group.Prod
import Batteries.Tactic.OpenPrivate

/-! The coordinate permutations of the unit-sum chart preserve its
Lebesgue measure. The tie sets are null in that same chart. -/

namespace Goldbach.DS6

open Finset MeasureTheory Set
open scoped Classical

noncomputable section

def chartPerm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => DS5Plan.closeSlice x (σ i.castSucc)

theorem closeSlice_chartPerm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (x : Fin n → ℝ) :
    DS5Plan.closeSlice (chartPerm σ x) = DS5Plan.closeSlice x ∘ σ := by
  change DS5Plan.closeSlice (fun i : Fin n => (DS5Plan.closeSlice x ∘ σ) i.castSucc) = _
  apply Finite.closeSlice_recover (u := DS5Plan.closeSlice x ∘ σ)
  exact (Equiv.sum_comp σ (DS5Plan.closeSlice x)).trans (DS5Profile.closeAt_sum 1 x)

private theorem chartPerm_mul {n : ℕ} (σ τ : Equiv.Perm (Fin (n + 1))) :
    chartPerm (σ * τ) = chartPerm τ ∘ chartPerm σ := by
  funext x i
  change DS5Plan.closeSlice x (σ (τ i.castSucc)) = DS5Plan.closeSlice (chartPerm σ x) (τ i.castSucc)
  rw [closeSlice_chartPerm]
  rfl

private theorem chartPerm_one {n : ℕ} : chartPerm (1 : Equiv.Perm (Fin (n + 1))) = id := by
  funext x i
  simp [chartPerm, DS5Plan.closeSlice]

private theorem chartPerm_measurable {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    Measurable (chartPerm σ) :=
  measurable_pi_iff.mpr fun i => DS5Profile.closeAt_measurable 1 (σ i.castSucc)

def chartEquiv {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun := chartPerm σ
  invFun := chartPerm σ⁻¹
  left_inv x := by
    change (chartPerm σ⁻¹ ∘ chartPerm σ) x = x
    rw [← chartPerm_mul, mul_inv_cancel, chartPerm_one]
    rfl
  right_inv x := by
    change (chartPerm σ ∘ chartPerm σ⁻¹) x = x
    rw [← chartPerm_mul, inv_mul_cancel, chartPerm_one]
    rfl
  measurable_toFun := chartPerm_measurable σ
  measurable_invFun := chartPerm_measurable σ⁻¹

private theorem chartPerm_swap_last {n : ℕ} (i : Fin n) :
    MeasurePreserving (chartPerm (Equiv.swap i.castSucc (Fin.last n))) volume volume := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    let E : (Fin (m + 1) → ℝ) ≃ᵐ (Fin m → ℝ) × ℝ :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).trans MeasurableEquiv.prodComm
    let F (p : (Fin m → ℝ) × ℝ) := (p.1, 1 - (∑ j, p.1 j) - p.2)
    have hE : MeasurePreserving E volume volume :=
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (Fin m → ℝ)))).comp
        (volume_preserving_piFinSuccAbove (fun _ => ℝ) i)
    have hF : MeasurePreserving F volume volume := by
      change MeasurePreserving F ((volume : Measure (Fin m → ℝ)).prod (volume : Measure ℝ))
        ((volume : Measure (Fin m → ℝ)).prod (volume : Measure ℝ))
      refine (MeasurePreserving.id (volume : Measure (Fin m → ℝ))).skew_product
        (g := fun y v => 1 - (∑ j, y j) - v) ?_ ?_
      · change Measurable fun p : (Fin m → ℝ) × ℝ => 1 - (∑ j, p.1 j) - p.2
        fun_prop
      · exact Filter.Eventually.of_forall fun y =>
          (volume.measurePreserving_sub_left (1 - ∑ j, y j)).map_eq
    have he : chartPerm (Equiv.swap i.castSucc (Fin.last (m + 1))) = E.symm ∘ (F ∘ E) := by
      funext x
      apply E.injective
      change E (chartPerm (Equiv.swap i.castSucc (Fin.last (m + 1))) x) = E (E.symm (F (E x)))
      rw [E.apply_symm_apply]
      apply Prod.ext
      · funext j
        change DS5Plan.closeSlice x (Equiv.swap i.castSucc (Fin.last (m + 1)) (i.succAbove j).castSucc) =
          x (i.succAbove j)
        rw [Equiv.swap_apply_of_ne_of_ne (fun h => i.succAbove_ne j (Fin.castSucc_injective _ h))
          (Fin.castSucc_ne_last _)]
        simp [DS5Plan.closeSlice]
      · change DS5Plan.closeSlice x (Equiv.swap i.castSucc (Fin.last (m + 1)) i.castSucc) =
          1 - (∑ j, x (i.succAbove j)) - x i
        rw [Equiv.swap_apply_left]
        simp only [DS5Plan.closeSlice, Fin.lastCases_last]
        rw [Fin.sum_univ_succAbove x i]
        ring
    rw [he]
    exact (hE.symm E).comp (hF.comp hE)

theorem chartPerm_measurePreserving {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    MeasurePreserving (chartPerm σ) volume volume := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => rw [chartPerm_one]; exact MeasurePreserving.id _
  | swap_mul σ i j hij ih =>
    rw [chartPerm_mul]
    apply ih.comp
    revert i j
    refine Fin.lastCases ?_ (fun a => ?_)
    · refine Fin.lastCases (by simp) (fun b _ => ?_)
      rw [Equiv.swap_comm]
      exact chartPerm_swap_last b
    · refine Fin.lastCases (fun _ => chartPerm_swap_last a) (fun b hab => ?_)
      have h1 := chartPerm_swap_last a
      have h2 := chartPerm_swap_last b
      rw [← Equiv.swap_mul_swap_mul_swap (y := Fin.last n) (Fin.castSucc_ne_last b) hab.symm,
        Equiv.swap_comm (Fin.last n) a.castSucc, chartPerm_mul, chartPerm_mul]
      exact h1.comp (h2.comp h1)

open private wallAffine wallAffine_apply from Goldbach.DoubleSieve6ChambersCover

theorem volume_chartTie {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) :
    volume {x : Fin n → ℝ | DS5Plan.closeSlice x i = DS5Plan.closeSlice x j} = 0 := by
  let F := wallAffine {i} - wallAffine {j}
  have hF (x : Fin n → ℝ) : F x = DS5Plan.closeSlice x i - DS5Plan.closeSlice x j := by
    simp [F, wallAffine_apply]
  have he : {x : Fin n → ℝ | DS5Plan.closeSlice x i = DS5Plan.closeSlice x j} = {x | F x = 0} := by
    ext x
    simp [hF, sub_eq_zero]
  rw [he]
  apply Finite.volume_affine_level
  let v (p q : Fin (n + 1)) : ℝ := if q = p then 1 else 0
  have hv (p : Fin (n + 1)) : ∑ q, v p q = 1 := by simp [v]
  refine ⟨fun q => v i q.castSucc, fun q => v j q.castSucc, ?_⟩
  rw [hF, hF, Finite.closeSlice_recover (hv i), Finite.closeSlice_recover (hv j)]
  norm_num [v, hij, hij.symm]

end

end Goldbach.DS6
