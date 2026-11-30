import GBLinnikShortQ2Prefix11Check1
import GBLinnikShortQ2Prefix11Check2
import GBLinnikShortQ2Prefix11Check3
import GBLinnikShortQ2Prefix11Num76
import GBLinnikShortQ2Prefix11Num77
import GBLinnikShortQ2Prefix11Num78
import GBLinnikShortQ2Prefix11Num79
import GBLinnikShortQ2Prefix11Num80
import GBLinnikShortQ2Prefix11Num81
import GBLinnikShortQ2Prefix11Num82
import GBLinnikShortQ2Prefix11Num83
import GBLinnikShortQ2Prefix11Num84
import GBLinnikShortQ2Prefix11Num85
namespace GBLinnikShortQ2Core.Prefix11
open GBLinnikShortQ2Weights GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem check (j : Fin 10) : fastMoment (76+j.val) 40 37 w1 ≤ momentCap (76+j.val) (1:Fin 3)*scale*scale := by
  have hNum : smallMoment 76 (76+j.val) 40 37 w1 c75 ≤ momentCap (76+j.val) (1:Fin 3)*scale*scale := by
    fin_cases j
    · exact num76
    · exact num77
    · exact num78
    · exact num79
    · exact num80
    · exact num81
    · exact num82
    · exact num83
    · exact num84
    · exact num85
  exact (fastMoment_le_small (by decide : 50≤76) (by omega : 76≤76+j.val)
    (by decide) (by decide) (by decide) (by decide)
    (Fast.dom_of_check check1) (Fast.dom_of_check check2) (Fast.dom_of_check check3)).trans hNum
end GBLinnikShortQ2Core.Prefix11
