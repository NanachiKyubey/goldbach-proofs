import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve7Data150GeometryD4Part0065

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Page005 : List (List (ChamberPacket 3) × ℕ) := [
  (w150D4Packet0065, 12029040)]

theorem w150D4Page005_checked : (w150D4Page005.flatMap Prod.fst).all (·.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simp only [w150D4Page005, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.all_append,
    Bool.and_self, w150D4Packet0065_checked]

theorem w150D4Page005_volume : w150D4Page005.all (fun b => volumeSumCheck (packetsToGeometry b.1) 1679616000000 b.2) = true := by
  simp only [w150D4Page005, List.all_cons, List.all_nil, Bool.and_self,
    w150D4Packet0065_volume]

theorem w150D4Page005_signatures : (w150D4Page005.flatMap Prod.fst).map ChamberPacket.signature =
    [1427245012982239565939713238843640682283860224, 1427245012982239565939713238843640690871697664, 1427245012982239565939708516477157821226483968, 1427244991714591950293718774173043831264575744, 1427244991714591950293709329440078091974148352, 1427244991714591633381059272382727717798347008, 1427244981080767667101732289152271235555590400] := rfl

end Goldbach.DS7.Finite
