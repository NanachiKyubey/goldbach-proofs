import GBLinnikPolygonBatchDirections
namespace GBLinnikPolygon.Batch

theorem probabilityWeight_pos (i : Fin 28) : 0 < probabilityWeight i := by
  have h : ∀ j : Fin 28, 0 < probabilityWeightQ j := by decide +kernel
  exact (Rat.cast_pos (K:=ℝ)).mpr (h i)

theorem normal_Q_unit (r : Layer) (i : Fin 28) : (r.hs i).a^2 + (r.hs i).b^2 = 1 := by
  have h : ∀ j : Fin 28, ((default : Layer).hs j).a^2 + ((default : Layer).hs j).b^2 = 1 :=
    by decide +kernel
  exact h i

theorem normal_real_unit (r : Layer) (i : Fin 28) :
    (r.hs i).real.a^2 + (r.hs i).real.b^2 = 1 := by
  have h := congrArg (fun v : ℚ => (v:ℝ)) (normal_Q_unit r i)
  simpa [Rational.RH.real] using h

end GBLinnikPolygon.Batch
#print axioms GBLinnikPolygon.Batch.normal_real_unit
