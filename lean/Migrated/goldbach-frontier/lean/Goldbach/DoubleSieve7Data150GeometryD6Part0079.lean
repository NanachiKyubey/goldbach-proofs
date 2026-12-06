import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part017
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0079 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5511, 5604, 5790, 7140, 7211, 8344], 11⟩, [⟨![498, 498, 498, 660, 660, 786], 1⟩, ⟨![524, 524, 524, 660, 660, 708], 1⟩, ⟨![524, 524, 524, 638, 638, 752], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![480, 546, 546, 660, 660, 708], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![1014, 1014, 1014, 1293, 1293, 1572], 2⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![480, 507, 507, 660, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 2, 4, 5]], [
      ⟨⟨![⟨0, 16⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 28116⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 22⟩, ⟨0, 56⟩], ⟨0, 84348⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 30954⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨22, 0⟩, ⟨22, 0⟩], ⟨61908, 0⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0101 w150MassD6Chunk0101_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0102 w150MassD6Chunk0102_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0102 w150MassD6Chunk0102_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0102 w150MassD6Chunk0102_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0102 w150MassD6Chunk0102_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722242144119921664057652568520958663277785242546714342018404013030199371858702237696⟩]

theorem w150D6Packet0079_fast : w150D6Packet0079.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0079_checked : w150D6Packet0079.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0079_fast

theorem w150D6Packet0079_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0079) 32651735040000000000000 162673004700 = true := by decide +kernel


end Goldbach.DS7.Finite
