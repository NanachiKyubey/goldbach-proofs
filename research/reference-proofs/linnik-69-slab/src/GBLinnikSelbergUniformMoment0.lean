import GBLinnikSelbergFixedMoment
import GBLinnikSelbergMellinMoment0Shift

open Set MeasureTheory
noncomputable section
namespace GBLinnikSelbergUniformMoment0
open GBLinnikSelbergMellinIBP GBLinnikSelbergQuarterKernel

theorem uniform {δ : ℝ} (hδ₀ : 0≤δ) (hδ₁ : δ≤101/800) :
    moment δ (f δ) (-1/2) ≤ 61/100 := by
  apply GBLinnikSelbergMellinMoment0Shift.uniform_of_fixed _ hδ₀ hδ₁
  have hA : (GBLinnikSelbergFixedMoment.A : ℝ) = GBLinnikSelbergMellinMoment0Shift.A := by
    norm_num [GBLinnikSelbergFixedMoment.A, GBLinnikSelbergMellinMoment0Shift.A]
  have h := GBLinnikSelbergFixedMoment.fixed_cap
  rw [hA] at h
  exact h


#print axioms uniform
end GBLinnikSelbergUniformMoment0
