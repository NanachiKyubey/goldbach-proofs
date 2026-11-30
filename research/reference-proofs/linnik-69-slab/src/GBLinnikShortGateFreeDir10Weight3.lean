import GBLinnikShortListChunks
import GBLinnikShortGateFreeDir10W3Slice0
import GBLinnikShortGateFreeDir10W3Slice1
import GBLinnikShortGateFreeDir10W3Slice2
import GBLinnikShortGateFreeDir10W3Slice3
import GBLinnikShortGateFreeDir10W3Slice4
import GBLinnikShortGateFreeDir10W3Slice5
import GBLinnikShortGateFreeDir10W3Slice6
import GBLinnikShortGateFreeDir10W3Slice7
namespace GBLinnikTransfer
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem d10W3_computed :
    (List.range (2^(9+1))).map (GBLinnikPureDir7.FP.fixedGridTransferWeight (-7/25) (24/25) (37/5) (2^(9+1))) = d10W3 := by
  apply GBLinnikShortListChunks.equal1024 _ _ (by decide)
  intro k
  fin_cases k
  · exact d10W3_slice0
  · exact d10W3_slice1
  · exact d10W3_slice2
  · exact d10W3_slice3
  · exact d10W3_slice4
  · exact d10W3_slice5
  · exact d10W3_slice6
  · exact d10W3_slice7
end GBLinnikTransfer
