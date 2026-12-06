import Goldbach.DoubleSieve5TypeI2ShellTapered
import Goldbach.DoubleSieve5TypeI2ShellAssignedPrincipal
import Goldbach.DoubleSieve5TypeI2ShellMixEnergy
import Batteries.Tactic.OpenPrivate

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset MeasureTheory DS5Plan
open scoped Classical

noncomputable section

open private continuous_sharpPrincipalMean from Goldbach.DoubleSieve5TypeI2ShellAssignedPrincipal

def taperedPrincipalMean (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ : ℝ)
    (q : ℕ) (β : ℝ) : ℂ :=
  ∑ k : CutKeys X, (cutMixWeight X (boxTaperFactors X b E δ) k : ℂ) *
    sharpPrincipalMean X (clippedBox X b k) q β

theorem continuous_taperedPrincipalMean (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ : ℝ)
    (q : ℕ) : Continuous (taperedPrincipalMean X b E δ q) :=
  continuous_finsetSum _ (fun k _ => continuous_const.mul (continuous_sharpPrincipalMean X (clippedBox X b k) q))

theorem taperedPrincipalMean_eq {X q : ℕ} [NeZero q] (b : TwoSmoothBox) (E : BoxEndpoints) (δ β : ℝ) :
    taperedPrincipalMean X b E δ q β = unitMean (chart (q := q) (taperedBox X b E δ) β) := by
  unfold taperedPrincipalMean sharpPrincipalMean
  simp only [dif_pos (NeZero.ne q)]
  let w (k : CutKeys X) : ℂ := cutMixWeight X (boxTaperFactors X b E δ) k
  have he (a : (ZMod q)ˣ) : chart (taperedBox X b E δ) β a =
      ∑ k : CutKeys X, w k * chart (boxSum X (clippedBox X b k)) β a := by
    exact cutWeightedBox_eq_mix X b _ _ _
  symm
  simp only [unitMean]
  simp_rw [he]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]

/-- The finite smoothing mixture preserves both principal contributions
on the assigned rich spectrum. -/
theorem tapered_principal_energy (H : DirichletLZerosOnLine)
    {K ε level : ℝ} {family : ℕ → Set TwoSmoothBox}
    (hK : 1 ≤ K) (hε : 0 < ε) (hl : 0 < level) (hf : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ (A : Finset ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ R : ℝ) (U : wideCentres X → Set ℝ),
        0 < m A → 0 < R → 0 ≤ δ → A ⊆ Icc X (Y X) → b ∈ family X → FixedBox X b K →
        (∀ i, MeasurableSet (U i)) → (∀ i, U i ⊆ wideCell X R i.val) →
        (∀ i, U i ⊆ Set.Icc (0 : ℝ) 1) →
        (∀ i α, α ∈ U i → level * srEta X * m A ≤ ‖srAhat A α‖) →
        (∑ i : wideCentres X, ∫ α in U i,
          ‖taperedPrincipalMean X b E δ i.val.1 (α - centre i.val)‖ ^ 2) ≤
          C * x X ^ ε * (x X * (1 / R + 1 / m A) + Real.sqrt (x X) * b.short) := by
  obtain ⟨C, hC, X₀, hX₀, h⟩ := assigned_sharp_principal_energy H hK hε hl (hasMaskedTwists_shortClosure hf)
  refine ⟨C, hC, X₀, hX₀, ?_⟩
  intro X hX A b E δ R U hm hR hδ hA hfamily hb hS hc hsub hrich
  let g := boxTaperFactors X b E δ
  let w := cutMixWeight X g
  let f (i : wideCentres X) (k : CutKeys X) (α : ℝ) :=
    sharpPrincipalMean X (clippedBox X b k) i.val.1 (α - centre i.val)
  let M := C * x X ^ ε * (x X * (1 / R + 1 / m A) + Real.sqrt (x X) * b.short)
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
      exact h X hX A (clippedBox X b k) R U hm hR hA ⟨b, hfamily, rfl, rfl⟩
        (fixedBox_clipped hb k) hS hc hrich
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left hM hwsum

end

end Goldbach.DoubleSieve5TypeI2Shell
