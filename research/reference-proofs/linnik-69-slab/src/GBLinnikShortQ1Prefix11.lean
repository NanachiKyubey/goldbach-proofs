import GBLinnikShortQ1Prefix11Bridge
namespace GBLinnikShortQ1Core.Prefix11
open GBLinnikShortQ1Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem check (j : Fin 10) : fastMoment (76+j.val) 40 37 w1 ≤ momentCap (76+j.val) (1:Fin 4)*scale*scale := by
  have hNum : ∀ i : Fin 10, smallMomentD 76 (76+i.val) 40 37 w1 c75 ≤ momentCap (76+i.val) (1:Fin 4)*scale*scale := fun k =>
    match k with
    | ⟨0,_⟩ => num76
    | ⟨1,_⟩ => num77
    | ⟨2,_⟩ => num78
    | ⟨3,_⟩ => num79
    | ⟨4,_⟩ => num80
    | ⟨5,_⟩ => num81
    | ⟨6,_⟩ => num82
    | ⟨7,_⟩ => num83
    | ⟨8,_⟩ => num84
    | ⟨9,_⟩ => num85
    | ⟨u+10,hu⟩ => False.elim (by omega)
  exact (fastMoment_le_smallD (by decide : 50≤76) (by omega : 76≤76+j.val)
    (by decide +kernel) (by unfold Fast.shaped; decide +kernel)
    (by unfold Fast.shaped; decide +kernel) (by unfold Fast.shaped; decide +kernel)
    check1 check2 check3).trans (hNum j)
end GBLinnikShortQ1Core.Prefix11
