import GBLinnikShortListChunks
import GBLinnikShortGateFreeDir11W1Slice0
import GBLinnikShortGateFreeDir11W1Slice1
import GBLinnikShortGateFreeDir11W1Slice2
import GBLinnikShortGateFreeDir11W1Slice3
import GBLinnikShortGateFreeDir11W1Slice4
import GBLinnikShortGateFreeDir11W1Slice5
import GBLinnikShortGateFreeDir11W1Slice6
import GBLinnikShortGateFreeDir11W1Slice7
namespace GBLinnikTransfer
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem d11W1_computed :
    (List.range (2^(9+1))).map (GBLinnikPureDir7.FP.fixedGridTransferWeight (-12/37) (35/37) ((15/2:ℚ)/3) (2^(9+1))) = d11W1 := by
  apply GBLinnikShortListChunks.equal1024 _ _ (by decide)
  intro k
  fin_cases k
  · exact d11W1_slice0
  · exact d11W1_slice1
  · exact d11W1_slice2
  · exact d11W1_slice3
  · exact d11W1_slice4
  · exact d11W1_slice5
  · exact d11W1_slice6
  · exact d11W1_slice7
end GBLinnikTransfer
