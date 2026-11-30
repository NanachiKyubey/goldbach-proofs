import GBLinnikShortQ1Prefix30Bridge
namespace GBLinnikShortQ1Core.Prefix30
open GBLinnikShortQ1Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem check (j : Fin 5) : fastMoment (71+j.val) 35 38 GBLinnikShortQ1Weights.w3 ≤ momentCap (71+j.val) (3:Fin 4)*scale*scale := by
  have hNum : ∀ i : Fin 5, smallMomentD 71 (71+i.val) 35 38 GBLinnikShortQ1Weights.w3 c70 ≤ momentCap (71+i.val) (3:Fin 4)*scale*scale := fun k =>
    match k with
    | ⟨0,_⟩ => num71
    | ⟨1,_⟩ => num72
    | ⟨2,_⟩ => num73
    | ⟨3,_⟩ => num74
    | ⟨4,_⟩ => num75
    | ⟨u+5,hu⟩ => False.elim (by omega)
  exact (fastMoment_le_smallD (by decide : 50≤71) (by omega : 71≤71+j.val)
    (by decide +kernel) (by unfold Fast.shaped; decide +kernel)
    (by unfold Fast.shaped; decide +kernel) (by unfold Fast.shaped; decide +kernel)
    check1 check2 check3).trans (hNum j)
end GBLinnikShortQ1Core.Prefix30
