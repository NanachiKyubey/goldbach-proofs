import GBLinnikPureDir9WideMoment
import GBLinnikPureDir9WideLink

open Set MeasureTheory GBLinnikPolygon.Batch GBLinnikSlabs
namespace GBLinnikPureDir7.Wide9
set_option maxHeartbeats 0
set_option maxRecDepth 200000

lemma coeffs_all : ∀ k : Fin 54,
    coeffs9 (82+k.val) = List.ofFn (fun i : Fin (86+k.val) => t*wfQ (86+k.val) (i.val+1)) := by decide +kernel

theorem actual_probability (k : Fin 54) (N : ℕ) (hL : slab N = 86+k.val) (r : Layer)
    (A : ℝ) (Mset : Set ℝ) (hM : MeasurableSet Mset) (ε : ℝ)
    (hcoeff : (M.getD k.val 0:ℝ) * Real.exp (-((10:ℝ)*(84+(k.val:ℝ))*(r.hs ⟨9,by decide⟩).real.c))
       ≤ ε * probabilityWeight ⟨9,by decide⟩) :
    (volume ((Ioc (-A) (1-A) \ Mset) ∩ directionBad N r ⟨9,by decide⟩)).toReal
    ≤ ε * probabilityWeight ⟨9,by decide⟩ := by
  apply direction_probability_of_moment _ _ _ _ _ ((10:ℝ)*(84+(k.val:ℝ))) (M.getD k.val 0:ℝ) _ (by positivity)
  · have he : 86+k.val-2 = 84+k.val := by omega
    have ht : ((t:ℝ)*((86+k.val-2:ℕ):ℝ)) = (10:ℝ)*(84+(k.val:ℝ)) := by
      rw [he]; push_cast; norm_num [t]
    simpa only [ht] using actual_direction9_minor_moment (coeffs_all k) N hL (by omega) r A Mset hM
      (allMoments k)
  · simpa only [neg_mul] using hcoeff

end GBLinnikPureDir7.Wide9
#print axioms GBLinnikPureDir7.Wide9.actual_probability
