import GBLinnikHighQ4ScalarData

open Set MeasureTheory
namespace GBLinnikHighQ4
open GBLinnikHighQ4Actual GBLinnikGateFree GBLinnikSlabs GBLinnikPolygon.Batch

theorem highTilt_pos (tilt : Fin 2) : 0<highTilt tilt := by fin_cases tilt <;> norm_num [highTilt]

theorem probability_of_scalar {N L : ℕ} {i : Fin 104} {j : ℕ} {A : ℕ}
    (hL : slab N=L) (h4 : 4≤L) (R : ℝ) (E : Set ℝ) (tilt : Fin 2)
    (hM : moment p q (highTilt tilt) (L-4) ≤ (highCap L tilt:ℝ))
    (hS : 0≤(certifiedAt i).eps[j]! ∧
      cmp (highCap L tilt) A (highTilt tilt*((L-2:ℕ):ℚ)*((certifiedAt i).layers[j]!.hs direction).c)
        (certifiedAt i).eps[j]!) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N (certifiedAt i).layers[j]! direction)).toReal ≤
      ((certifiedAt i).eps[j]!:ℝ)*probabilityWeight direction := by
  have hp : GBLinnikShortDirection.coeffs (highTilt tilt) (L-4) =
      List.ofFn (fun i : Fin L => highTilt tilt*GBLinnikShortDirection.wfQ L (i.val+1)) := by
    let z := L-4
    have h : z+4=L := by omega
    have ht := GBLinnikShortDirection.coeffs_eq_wfQ (highTilt tilt) z
    simpa only [h,Fin.val_cast,z] using ht
  exact high_probability _ R E h4 hL (highTilt_pos tilt) hS.1 hp hM hS.2

end GBLinnikHighQ4
