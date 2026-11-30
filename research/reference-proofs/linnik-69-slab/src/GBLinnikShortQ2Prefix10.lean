import GBLinnikShortQ2Prefix10Check1
import GBLinnikShortQ2Prefix10Check2
import GBLinnikShortQ2Prefix10Check3
import GBLinnikShortQ2Prefix10Num71
import GBLinnikShortQ2Prefix10Num72
import GBLinnikShortQ2Prefix10Num73
import GBLinnikShortQ2Prefix10Num74
import GBLinnikShortQ2Prefix10Num75
namespace GBLinnikShortQ2Core.Prefix10
open GBLinnikShortQ2Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem check (j : Fin 5) : fastMoment (71+j.val) 35 38 w1 ≤ momentCap (71+j.val) (1:Fin 3)*scale*scale := by
  have hNum : smallMoment 71 (71+j.val) 35 38 w1 c70 ≤ momentCap (71+j.val) (1:Fin 3)*scale*scale := by
    fin_cases j
    · exact num71
    · exact num72
    · exact num73
    · exact num74
    · exact num75
  exact (fastMoment_le_small (by decide : 50≤71) (by omega : 71≤71+j.val)
    (by decide) (by decide) (by decide) (by decide)
    (Fast.dom_of_check check1) (Fast.dom_of_check check2) (Fast.dom_of_check check3)).trans hNum
end GBLinnikShortQ2Core.Prefix10
