import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD7Part010
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D7Packet0084 : List (ChamberPacket 6) := [
  ⟨⟨⟨![7044, 7299, 7350, 7418, 7520, 7724, 9645], 15⟩, [⟨![2280, 2484, 2484, 2484, 2484, 2484, 3300], 5⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![456, 456, 507, 507, 507, 507, 660], 1⟩, ⟨![456, 456, 456, 524, 524, 524, 660], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2484, 3096], 5⟩, ⟨![456, 507, 507, 507, 507, 507, 609], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0055 w150MassD7Chunk0055_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217196626905205697677904924657424876171651473512951028746305519739916481069885532667904⟩,
  ⟨⟨⟨![7078, 7282, 7333, 7401, 7503, 7707, 9696], 15⟩, [⟨![490, 490, 490, 490, 490, 490, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2484, 2484, 3300], 5⟩, ⟨![456, 456, 507, 507, 507, 507, 660], 1⟩, ⟨![456, 456, 456, 524, 524, 524, 660], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2484, 3096], 5⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0056 w150MassD7Chunk0056_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217196626904979541253613291463238214091556379942925110807505440513276915476120077336576⟩]

theorem w150D7Packet0084_fast : w150D7Packet0084.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0084_checked : w150D7Packet0084.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0084_fast

theorem w150D7Packet0084_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0084) 431982454579200000000000000000 13795489635984000 = true := by decide +kernel


end Goldbach.DS7.Finite
