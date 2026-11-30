import GBLinnikHighQ5BodySplit
import GBLinnikHighQ5Aux1_96_16Check
import GBLinnikHighQ5Aux1_96_24Check
import GBLinnikHighQ5S1_96
import GBLinnikHighQ5W1Data
import GBLinnikPairKernel
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikPairKernel
def win1_96_24Caps : List Nat := [16398664094290324308314,25035110564184178725089,38219989004098290271958,58348756104066464909557,89078448986898181260677,135992103479324413034374,207613091919377280962893,316953667548325510787757]
theorem win1_96_24 :
    check 11 W1 (w2 W1) (w3 W1) (body (w3 W1) v1_96 24) win1_96_24Caps=true := by
  have split16 : body (w3 W1) v1_96 16=a1_96_16 := aux1_96_16
  have split24 : body (w3 W1) v1_96 24=a1_96_24 := (body_add _ _ 16 8).trans ((congrArg (fun u => body (w3 W1) u 8) split16).trans aux1_96_24)
  rw [split24]
  decide +kernel

end GBLinnikHighQ5
