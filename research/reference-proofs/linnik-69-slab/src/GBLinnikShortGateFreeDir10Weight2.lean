import GBLinnikShortGateFreeDir10Cache
namespace GBLinnikTransfer
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem d10W2_computed :
    (List.range (2^(9+1))).map (GBLinnikPureDir7.FP.fixedGridTransferWeight (-7/25) (24/25) (2*(37/5:ℚ)/3) (2^(9+1))) = d10W2 := by decide +kernel

end GBLinnikTransfer
