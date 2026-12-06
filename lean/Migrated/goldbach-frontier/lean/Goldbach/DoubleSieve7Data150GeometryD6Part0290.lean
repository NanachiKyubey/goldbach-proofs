import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part080
import Goldbach.DoubleSieve7Data150MassD6Part081
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0290 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6438, 7788, 7878, 7914, 9324, 11058], 14⟩, [⟨![456, 566, 566, 566, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 558, 564, 564, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![456, 558, 570, 570, 660, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![456, 562, 562, 562, 672, 786], 1⟩, ⟨![468, 558, 558, 558, 672, 786], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![480, 558, 558, 558, 660, 786], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 7, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 2, 4, 5], ![0, 9, 10, 11, 2, 5], ![0, 12, 1, 2, 4, 5], ![0, 12, 1, 7, 8, 5], ![0, 12, 1, 7, 4, 5], ![0, 12, 13, 1, 2, 5], ![0, 12, 13, 1, 8, 5], ![0, 12, 13, 11, 2, 5], ![0, 12, 10, 2, 4, 5], ![0, 12, 10, 11, 2, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 5376⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6288, 0⟩⟩, [2, 8], [3, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 6036⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5628⟩⟩, [5, 7, 8, 9, 13], [6, 10, 11, 12, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [7, 10], [8, 9, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [7, 8, 9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨6948, 0⟩⟩, [10, 11, 12], [13, 14]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 5, 5, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 6, 6, 6, 8, 8], [4, 6, 6, 6, 8, 8], [6, 6, 6, 8, 8], [7, 8, 9, 9], [8, 9, 9], [9, 9], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨1, by decide⟩],
    161390602950985728260060282036149901347744549230967529194758443917628299402042630601490142383655606553713152883511263232⟩]

theorem w150D6Packet0290_fast : w150D6Packet0290.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0290_checked : w150D6Packet0290.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0290_fast

theorem w150D6Packet0290_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0290) 32651735040000000000000 1880236800 = true := by decide +kernel


end Goldbach.DS7.Finite
