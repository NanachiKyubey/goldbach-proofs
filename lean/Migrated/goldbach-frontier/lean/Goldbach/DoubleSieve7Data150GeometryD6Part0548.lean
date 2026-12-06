import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part157
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0548 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5968, 6120, 8608, 8636, 8700, 8768], 13⟩, [⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![456, 464, 668, 668, 668, 676], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![456, 460, 668, 668, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 6], ![0, 1, 2, 3, 7, 6], ![0, 1, 3, 7, 6, 8], ![0, 9, 1, 2, 4, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 4, 6], ![0, 10, 2, 3, 7, 6], ![0, 10, 9, 2, 4, 5], ![0, 10, 11, 2, 4, 6], ![0, 10, 11, 2, 7, 6], ![0, 10, 11, 12, 4, 6], ![0, 10, 11, 9, 2, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2916⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2916⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3372⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 3, 5, 6, 7], [4, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 5400⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 7656⟩⟩, [4], [5, 6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 8316⟩⟩, [5, 8], [6, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 8316⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 6060⟩⟩, [5, 6, 7], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 5⟩, ⟨0, 7⟩, ⟨0, 8⟩], ⟨0, 18888⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 7428⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨9444, 0⟩⟩, [9, 10], [12]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [11], [12]⟩]⟩,
    [[0, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 4, 4, 4, 4, 4, 4, 4, 4], [3, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 3, 8, 8, 8, 8], [7, 3, 8, 8, 8, 8], [3, 8, 8, 8, 8], [6, 6, 6, 6], [9, 10, 11], [10, 11], [12], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨26, by decide⟩],
    161390602950985656588226396359379242600220602615315079528840808720041890805533740772992586708605541046905522948073848832⟩]

theorem w150D6Packet0548_fast : w150D6Packet0548.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0548_checked : w150D6Packet0548.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0548_fast

theorem w150D6Packet0548_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0548) 32651735040000000000000 157593600 = true := by decide +kernel


end Goldbach.DS7.Finite
