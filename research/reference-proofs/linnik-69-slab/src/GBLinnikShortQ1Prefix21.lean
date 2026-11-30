import GBLinnikShortQ1Prefix21Bridge
namespace GBLinnikShortQ1Core.Prefix21
open GBLinnikShortQ1Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem check (j : Fin 3) : fastMoment (76+j.val) 40 37 GBLinnikShortQ1Weights.w2 ≤ momentCap (76+j.val) (2:Fin 4)*scale*scale := by
  have hNum : ∀ i : Fin 3, smallMomentD 76 (76+i.val) 40 37 GBLinnikShortQ1Weights.w2 c75 ≤ momentCap (76+i.val) (2:Fin 4)*scale*scale := fun k =>
    match k with
    | ⟨0,_⟩ => num76
    | ⟨1,_⟩ => num77
    | ⟨2,_⟩ => num78
    | ⟨u+3,hu⟩ => False.elim (by omega)
  exact (fastMoment_le_smallD (by decide : 50≤76) (by omega : 76≤76+j.val)
    (by decide +kernel) (by unfold Fast.shaped; decide +kernel)
    (by unfold Fast.shaped; decide +kernel) (by unfold Fast.shaped; decide +kernel)
    check1 check2 check3).trans (hNum j)
end GBLinnikShortQ1Core.Prefix21
