import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD7Part011
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D7Packet0088 : List (ChamberPacket 6) := [
  ⟨⟨⟨![5485, 5563, 5602, 5628, 5667, 5745, 9510], 12⟩, [⟨![456, 456, 456, 456, 456, 456, 864], 1⟩, ⟨![456, 456, 456, 456, 456, 534, 786], 1⟩, ⟨![469, 469, 469, 469, 469, 469, 786], 1⟩, ⟨![2280, 2358, 2358, 2358, 2358, 2358, 3930], 5⟩, ⟨![912, 912, 951, 951, 951, 951, 1572], 2⟩, ⟨![456, 456, 456, 482, 482, 482, 786], 1⟩, ⟨![456, 456, 456, 456, 495, 495, 786], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0065 w150MassD7Chunk0065_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146009043076566847762986508974460073621944031229272146450743875740191422542213337263777625962813926018164600435408067528460697791527522441884522473778653173907456⟩]

theorem w150D7Packet0088_fast : w150D7Packet0088.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0088_checked : w150D7Packet0088.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0088_fast

theorem w150D7Packet0088_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0088) 431982454579200000000000000000 86209222144500 = true := by decide +kernel


end Goldbach.DS7.Finite
