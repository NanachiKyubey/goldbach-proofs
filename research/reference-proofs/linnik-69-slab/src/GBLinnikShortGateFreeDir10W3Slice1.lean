import GBLinnikShortGateFreeDir10Cache
namespace GBLinnikTransfer
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d10W3_slice1 :
    (List.range' (1*128) 128).map (GBLinnikPureDir7.FP.fixedGridTransferWeight (-7/25) (24/25) (37/5) (2^(9+1))) = (d10W3.drop (1*128)).take 128 := by decide +kernel
end GBLinnikTransfer
