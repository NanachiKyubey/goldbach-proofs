import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part153
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0523 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4576, 4592, 6066, 6616, 6776, 7374], 10⟩, [⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![456, 456, 558, 668, 676, 786], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 3], ![0, 1, 8, 2, 6, 7], ![0, 9, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 51⟩, ⟨43, 0⟩, ⟨0, 4⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨56880, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩], ⟨23220, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 43⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 78312⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨56880, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1, 2], [3, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0913 w150MassD6Chunk0913_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0913 w150MassD6Chunk0913_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0913 w150MassD6Chunk0913_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0913 w150MassD6Chunk0913_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0913 w150MassD6Chunk0913_checked ⟨6, by decide⟩],
    161390602950985728260058146049066237407203956890372688881953077948253804447994914953149894360908853598601107531204919296⟩,
  ⟨⟨⟨![4592, 5090, 6054, 6616, 6776, 6872], 10⟩, [⟨![456, 558, 558, 660, 676, 692], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![464, 558, 558, 660, 676, 684], 1⟩, ⟨![456, 558, 558, 668, 676, 684], 1⟩, ⟨![464, 554, 554, 660, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 3, 7, 8, 9], ![0, 6, 3, 4, 8, 9], ![0, 6, 3, 4, 5, 9], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨91800, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 49⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 73884⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 49⟩, ⟨0, 45⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 107544⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0913 w150MassD6Chunk0913_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0913 w150MassD6Chunk0913_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0913 w150MassD6Chunk0913_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0913 w150MassD6Chunk0913_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0913 w150MassD6Chunk0913_checked ⟨11, by decide⟩],
    161390602950985728260058146049066237407203956890372682141966411160593855781196541707845167240640876983371493525713584128⟩]

theorem w150D6Packet0523_fast : w150D6Packet0523.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0523_checked : w150D6Packet0523.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0523_fast

theorem w150D6Packet0523_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0523) 32651735040000000000000 1784217600 = true := by decide +kernel


end Goldbach.DS7.Finite
