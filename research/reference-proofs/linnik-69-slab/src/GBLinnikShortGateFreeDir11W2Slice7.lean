import GBLinnikShortGateFreeDir11Cache
namespace GBLinnikTransfer
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11W2_slice7 :
    (List.range' (7*128) 128).map (GBLinnikPureDir7.FP.fixedGridTransferWeight (-12/37) (35/37) (2*(15/2:ℚ)/3) (2^(9+1))) = (d11W2.drop (7*128)).take 128 := by decide +kernel
end GBLinnikTransfer
