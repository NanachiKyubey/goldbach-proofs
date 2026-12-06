import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part117
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0401 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7231, 7707, 8013, 9186, 10719, 11144], 15⟩, [⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩, ⟨![456, 524, 524, 592, 752, 752], 1⟩, ⟨![2484, 2688, 2688, 2892, 3624, 3624], 5⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![456, 507, 507, 660, 684, 786], 1⟩, ⟨![524, 524, 524, 592, 718, 718], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 3, 6, 7], ![0, 1, 2, 3, 8, 7], ![0, 1, 3, 4, 9, 5], ![0, 10, 1, 2, 8, 7]], [
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨3396, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1698⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4512, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5628, 0⟩⟩, [1], [3]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6744, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1, 2], [3, 4, 1, 2], [5, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0699 w150MassD6Chunk0699_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0699 w150MassD6Chunk0699_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0699 w150MassD6Chunk0699_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0700 w150MassD6Chunk0700_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0700 w150MassD6Chunk0700_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0700 w150MassD6Chunk0700_checked ⟨2, by decide⟩],
    161390602950985728260060282036102158317286351912078858486723826487054754448965650499842894247027493003143120009738321920⟩]

theorem w150D6Packet0401_fast : w150D6Packet0401.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0401_checked : w150D6Packet0401.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0401_fast

theorem w150D6Packet0401_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0401) 32651735040000000000000 5561807046120 = true := by decide +kernel


end Goldbach.DS7.Finite
