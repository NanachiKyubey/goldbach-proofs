import GBLinnikShortGateFreeDir11Cache
namespace GBLinnikTransfer
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem d11W3_slice4 :
    (List.range' (4*128) 128).map (GBLinnikPureDir7.FP.fixedGridTransferWeight (-12/37) (35/37) (15/2) (2^(9+1))) = (d11W3.drop (4*128)).take 128 := by decide +kernel
end GBLinnikTransfer
