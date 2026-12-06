import Goldbach.DoubleSieve7Majorant
import Goldbach.DoubleSieve7MajorantStrata

namespace Goldbach.DS7

open Finset MeasureTheory DS5Plan DoubleSieve5TypeI2Shell

noncomputable section

/-- The disjoint chart partition retains the rich-spectrum threshold when
its charts are translated to offset coordinates. -/
theorem assigned_spectrum_majorized {X : ℕ} {A : Finset ℕ} {level R : ℝ}
    {arc : ℝ → ArcData} {U : wideCentres X → Set ℝ} {T : ℕ → ℕ → ℝ → ℂ}
    (hη : 0 < (level * srEta X) * m A) (hU : ∀ i, MeasurableSet (U i))
    (hUnion : (⋃ i, U i) = DS5Plan.spectrum X A level R arc)
    (hc : ∀ i, U i ⊆ wideCell X R i.val) (hT : ∀ q a, Continuous (T q a)) :
    (∑ i : wideCentres X, ∫ α in U i,
      ‖T i.val.1 i.val.2.1 (α - centre i.val)‖ ^ 2) ≤
      3 * ∑ q ∈ Icc 1 (Q X), ∫ β in wideOffset X q, ∑ a ∈ reducedNumerators q,
        spectrumMajorant A (level * srEta X) ((a : ℝ) / q + β) * ‖T q a β‖ ^ 2 := by
  let F (q a : ℕ) (β : ℝ) :=
    spectrumMajorant A (level * srEta X) ((a : ℝ) / q + β) * ‖T q a β‖ ^ (2 : ℕ)
  have hA : Continuous (srAhat A) :=
    continuous_finsetSum A fun n _ => LinnikAssembly.continuous_e_mul n
  have hF (q a : ℕ) : Continuous (F q a) := by
    have hshift : Continuous (fun β : ℝ => (a : ℝ) / q + β) := continuous_const.add continuous_id
    have hB := ((hA.comp hshift).norm.pow 2).div_const
      ((level * srEta X * m A) ^ (2 : ℕ))
    exact hB.mul ((hT q a).norm.pow 2)
  have hpos : ∀ q a β, 0 ≤ F q a β := fun q a β =>
    mul_nonneg (spectrumMajorant_nonneg _ _ _) (sq_nonneg _)
  have hsub (i : wideCentres X) : U i ⊆ DS5Plan.spectrum X A level R arc := by
    rw [← hUnion]
    exact Set.subset_iUnion U i
  refine (sum_le_sum fun i _ => ?_).trans (assigned_unit_moment_le hc hF hpos)
  have hI : U i ⊆ Set.Icc (0 : ℝ) 1 := fun _ h => Set.Ico_subset_Icc_self (hsub i h).1
  have hCont : Continuous fun α : ℝ => α - centre i.val := continuous_id.sub continuous_const
  refine setIntegral_mono_on
    ((((hT i.val.1 i.val.2.1).comp hCont).norm.pow 2).integrableOn_Icc.mono_set hI)
    (((hF i.val.1 i.val.2.1).comp hCont).integrableOn_Icc.mono_set hI) (hU i) ?_
  intro α hα
  let β := α - centre i.val
  let θ := (i.val.2.1 : ℝ) / i.val.1 + β
  have he : θ + (i.val.2.2 : ℤ) = α := by
    dsimp [θ, β, centre]
    ring
  have hB : 1 ≤ spectrumMajorant A (level * srEta X) θ := by
    rw [← spectrumMajorant_add_int A (level * srEta X) θ i.val.2.2, he]
    exact one_le_spectrumMajorant hη (hsub i hα).2.1
  change ‖T i.val.1 i.val.2.1 β‖ ^ 2 ≤
    spectrumMajorant A (level * srEta X) θ * ‖T i.val.1 i.val.2.1 β‖ ^ 2
  exact le_mul_of_one_le_left (sq_nonneg _) hB

end

end Goldbach.DS7
