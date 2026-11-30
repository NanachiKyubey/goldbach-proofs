import GBLinnikShortListChunks
import GBLinnikShortGateFreeDir11W3Slice0
import GBLinnikShortGateFreeDir11W3Slice1
import GBLinnikShortGateFreeDir11W3Slice2
import GBLinnikShortGateFreeDir11W3Slice3
import GBLinnikShortGateFreeDir11W3Slice4
import GBLinnikShortGateFreeDir11W3Slice5
import GBLinnikShortGateFreeDir11W3Slice6
import GBLinnikShortGateFreeDir11W3Slice7
namespace GBLinnikTransfer
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem d11W3_computed :
    (List.range (2^(9+1))).map (GBLinnikPureDir7.FP.fixedGridTransferWeight (-12/37) (35/37) (15/2) (2^(9+1))) = d11W3 := by
  apply GBLinnikShortListChunks.equal1024 _ _ (by decide)
  intro k
  fin_cases k
  · exact d11W3_slice0
  · exact d11W3_slice1
  · exact d11W3_slice2
  · exact d11W3_slice3
  · exact d11W3_slice4
  · exact d11W3_slice5
  · exact d11W3_slice6
  · exact d11W3_slice7
end GBLinnikTransfer
