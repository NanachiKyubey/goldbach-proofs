import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part088
import Goldbach.DoubleSieve7Data150MassD6Part089
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0323 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7636, 8252, 8804, 10036, 10788, 12084], 16⟩, [⟨![456, 513, 513, 660, 672, 786], 1⟩, ⟨![456, 558, 558, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 660, 672, 696], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![456, 511, 511, 660, 676, 786], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 6, 7, 8], ![0, 1, 3, 7, 5, 8], ![0, 1, 3, 7, 4, 5], ![0, 9, 6, 10, 7, 8], ![0, 9, 6, 10, 11, 8], ![0, 9, 1, 6, 7, 8], ![0, 3, 6, 10, 7, 8], ![0, 3, 6, 10, 11, 8], ![0, 3, 12, 10, 7, 8], ![0, 3, 12, 10, 11, 8], ![0, 3, 12, 7, 5, 8], ![0, 3, 12, 7, 4, 5], ![0, 3, 12, 13, 11, 8], ![0, 3, 12, 13, 5, 8]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨26412, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨27276, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0, 1, 2, 3], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 25044⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 25044⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5628⟩⟩, [4, 7, 9, 11, 12], [5, 8, 10, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 49⟩], ⟨0, 37620⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 49⟩], ⟨0, 35388⟩⟩, [7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨0, 41⟩], ⟨0, 14700⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 49⟩], ⟨0, 37212⟩⟩, [9, 10], [13, 14]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨9, 0⟩, ⟨3, 0⟩, ⟨6, 0⟩, ⟨0, 41⟩], ⟨0, 14700⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 25956⟩⟩, [13], [14]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [5, 6, 7, 7, 7, 7, 7, 7, 7, 7], [6, 7, 7, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7, 7, 7], [5, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8], [5, 9, 9, 10, 10], [9, 9, 10, 10], [11, 5, 5], [5, 5], [12], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0528 w150MassD6Chunk0528_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0528 w150MassD6Chunk0528_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0529 w150MassD6Chunk0529_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0529 w150MassD6Chunk0529_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0529 w150MassD6Chunk0529_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0529 w150MassD6Chunk0529_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0529 w150MassD6Chunk0529_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0530 w150MassD6Chunk0530_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0530 w150MassD6Chunk0530_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0530 w150MassD6Chunk0530_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0530 w150MassD6Chunk0530_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0530 w150MassD6Chunk0530_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0531 w150MassD6Chunk0531_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0531 w150MassD6Chunk0531_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0531 w150MassD6Chunk0531_checked ⟨2, by decide⟩],
    161390602950985728260060282036118072660851465084627830718664524753937969046504789473153968876360892063243593458858852352⟩]

theorem w150D6Packet0323_fast : w150D6Packet0323.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0323_checked : w150D6Packet0323.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0323_fast

theorem w150D6Packet0323_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0323) 32651735040000000000000 699143359200 = true := by decide +kernel


end Goldbach.DS7.Finite
