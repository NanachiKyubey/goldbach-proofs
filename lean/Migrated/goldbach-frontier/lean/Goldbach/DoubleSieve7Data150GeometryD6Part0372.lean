import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part110
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0372 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7326, 8920, 8970, 8990, 10788, 12606], 16⟩, [⟨![456, 562, 562, 562, 672, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 558, 562, 562, 676, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![456, 558, 564, 564, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![1368, 1682, 1682, 1682, 2028, 2358], 3⟩, ⟨![464, 558, 558, 558, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![468, 558, 558, 558, 672, 786], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 7, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 2, 4, 5], ![0, 9, 10, 11, 2, 5], ![0, 12, 1, 2, 4, 5], ![0, 12, 1, 7, 8, 5], ![0, 12, 1, 7, 4, 5], ![0, 12, 13, 1, 2, 5], ![0, 12, 13, 1, 8, 5], ![0, 12, 13, 11, 2, 5], ![0, 12, 10, 2, 4, 5], ![0, 12, 10, 11, 2, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1686, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1124⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3030⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3486, 0⟩⟩, [2, 8], [3, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2468⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5628⟩⟩, [5, 7, 8, 9, 13], [6, 10, 11, 12, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [7, 10], [8, 9, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨1344, 0⟩⟩, [7, 8, 9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ⟨8316, 0⟩⟩, [10, 11, 12], [13, 14]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 5, 5, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 6, 6, 6, 8, 8], [4, 6, 6, 6, 8, 8], [6, 6, 6, 8, 8], [7, 8, 9, 9], [8, 9, 9], [9, 9], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨25, by decide⟩],
    161390602950985728260060282036118072660614322885869584730877047383861870208391600347573952689134444345904350747477147648⟩]

theorem w150D6Packet0372_fast : w150D6Packet0372.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0372_checked : w150D6Packet0372.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0372_fast

theorem w150D6Packet0372_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0372) 32651735040000000000000 52665600 = true := by decide +kernel


end Goldbach.DS7.Finite
