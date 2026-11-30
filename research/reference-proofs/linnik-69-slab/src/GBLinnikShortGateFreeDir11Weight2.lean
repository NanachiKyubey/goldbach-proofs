import GBLinnikShortListChunks
import GBLinnikShortGateFreeDir11W2Slice0
import GBLinnikShortGateFreeDir11W2Slice1
import GBLinnikShortGateFreeDir11W2Slice2
import GBLinnikShortGateFreeDir11W2Slice3
import GBLinnikShortGateFreeDir11W2Slice4
import GBLinnikShortGateFreeDir11W2Slice5
import GBLinnikShortGateFreeDir11W2Slice6
import GBLinnikShortGateFreeDir11W2Slice7
namespace GBLinnikTransfer
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem d11W2_computed :
    (List.range (2^(9+1))).map (GBLinnikPureDir7.FP.fixedGridTransferWeight (-12/37) (35/37) (2*(15/2:ℚ)/3) (2^(9+1))) = d11W2 := by
  apply GBLinnikShortListChunks.equal1024 _ _ (by decide)
  intro k
  fin_cases k
  · exact d11W2_slice0
  · exact d11W2_slice1
  · exact d11W2_slice2
  · exact d11W2_slice3
  · exact d11W2_slice4
  · exact d11W2_slice5
  · exact d11W2_slice6
  · exact d11W2_slice7
end GBLinnikTransfer
