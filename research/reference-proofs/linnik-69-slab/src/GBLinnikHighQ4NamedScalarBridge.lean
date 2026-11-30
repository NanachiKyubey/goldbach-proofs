import GBLinnikHighQ4ScalarBridge
open Set MeasureTheory
namespace GBLinnikHighQ4
open GBLinnikHighQ4Actual GBLinnikGateFree GBLinnikSlabs GBLinnikPolygon.Batch
theorem probability_of_case {N L : ℕ} {i : Fin 104} {j : ℕ} {A : ℕ}
    (hL : slab N=L) (h4 : 4≤L) (R : ℝ) (E : Set ℝ) (tilt : Fin 2) (b : CertifiedCase i)
    (hM : moment p q (highTilt tilt) (L-4) ≤ (highCap L tilt:ℝ))
    (hS : 0≤b.eps[j]! ∧
      cmp (highCap L tilt) A (highTilt tilt*((L-2:ℕ):ℚ)*(b.layers[j]!.hs direction).c)
        b.eps[j]!) :
    (volume ((Ioc (-R) (1-R) \ E) ∩ directionBad N b.layers[j]! direction)).toReal ≤
      (b.eps[j]!:ℝ)*probabilityWeight direction := by
  have hp : GBLinnikShortDirection.coeffs (highTilt tilt) (L-4) =
      List.ofFn (fun i : Fin L => highTilt tilt*GBLinnikShortDirection.wfQ L (i.val+1)) := by
    let z := L-4
    have h : z+4=L := by omega
    have ht := GBLinnikShortDirection.coeffs_eq_wfQ (highTilt tilt) z
    simpa only [h,Fin.val_cast,z] using ht
  exact high_probability _ R E h4 hL (highTilt_pos tilt) hS.1 hp hM hS.2

end GBLinnikHighQ4
