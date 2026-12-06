import Goldbach.DoubleSieve6ChambersLedger
import Goldbach.DoubleSieve7Data150GeometryD2Part0001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D2Page001 : List (List (ChamberPacket 1) × ℕ) := [
  (w150D2Packet0001, 1344)]

theorem w150D2Page001_checked : (w150D2Page001.flatMap Prod.fst).all (·.check witness150Geometry [1, 2, 3, 4]) = true := by
  simp only [w150D2Page001, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.all_append,
    Bool.and_self, w150D2Packet0001_checked]

theorem w150D2Page001_volume : w150D2Page001.all (fun b => volumeSumCheck (packetsToGeometry b.1) 3600 b.2) = true := by
  simp only [w150D2Page001, List.all_cons, List.all_nil, Bool.and_self,
    w150D2Packet0001_volume]

theorem w150D2Page001_signatures : (w150D2Page001.flatMap Prod.fst).map ChamberPacket.signature =
    [72057585447993584, 36028788429029616, 18014389919547632, 9007190664806640, 4503591037436144, 2251791223750896, 1125891316908272, 562941363486960, 281466386776176, 140728898420848, 70360154243184, 35175782154352, 17583596109936, 8787503087921, 4389456577329, 2190433322801, 1090921697073, 541165887281] := rfl

end Goldbach.DS7.Finite
