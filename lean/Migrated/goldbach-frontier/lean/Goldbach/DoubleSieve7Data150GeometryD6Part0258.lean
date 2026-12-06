import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part068
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0258 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4592, 5290, 6142, 6584, 6616, 6776], 10⟩, [⟨![456, 574, 574, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![456, 570, 570, 660, 668, 676], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 4, 7, 8], ![0, 1, 6, 4, 5, 8], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨45, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨131580, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨81864, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨4, 0⟩, ⟨45, 0⟩], ⟨85824, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 45⟩], ⟨0, 111564⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨0, by decide⟩],
    161390602950985728260060282036149901347981691429725552710329758906444025191957535639897202082329208600014617955880927232⟩]

theorem w150D6Packet0258_fast : w150D6Packet0258.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0258_checked : w150D6Packet0258.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0258_fast

theorem w150D6Packet0258_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0258) 32651735040000000000000 785203200 = true := by decide +kernel


end Goldbach.DS7.Finite
