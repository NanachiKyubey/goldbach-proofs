import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part110
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0369 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4590, 5520, 5620, 5660, 6740, 7870], 10⟩, [⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 3828⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 4944⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 8088⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2460⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0659 w150MassD6Chunk0659_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0659 w150MassD6Chunk0659_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0659 w150MassD6Chunk0659_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0659 w150MassD6Chunk0659_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0659 w150MassD6Chunk0659_checked ⟨14, by decide⟩],
    161390602950985728260060282036118072660614322885869800410450384588980227544512122280048127302903848276138760823076028416⟩]

theorem w150D6Packet0369_fast : w150D6Packet0369.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0369_checked : w150D6Packet0369.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0369_fast

theorem w150D6Packet0369_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0369) 32651735040000000000000 24307200 = true := by decide +kernel

def w150D6Packet0370 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6474, 7752, 7812, 7892, 9436, 11034], 14⟩, [⟨![468, 558, 558, 558, 672, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![464, 558, 558, 558, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 2, 4, 5], ![0, 9, 10, 11, 2, 5], ![0, 12, 1, 2, 4, 5], ![0, 12, 1, 7, 4, 5], ![0, 12, 1, 7, 8, 5], ![0, 12, 13, 1, 2, 5], ![0, 12, 13, 1, 8, 5], ![0, 12, 13, 11, 2, 5], ![0, 12, 10, 2, 4, 5], ![0, 12, 10, 11, 2, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [0, 7, 10], [1, 2, 3, 8, 9, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 7, 8, 9, 10, 11], [4, 5, 6, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3372⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 8088⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2460⟩⟩, [2, 8], [3, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 3600⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [5, 7, 8, 9, 13], [6, 10, 11, 12, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨786, 0⟩⟩, [10, 11, 12], [13, 14]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 5, 5, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 6, 6, 6, 1, 1], [4, 6, 6, 6, 1, 1], [6, 6, 6, 1, 1], [0, 1, 7, 7], [1, 7, 7], [7, 7], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0659 w150MassD6Chunk0659_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0659 w150MassD6Chunk0659_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0659 w150MassD6Chunk0659_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0659 w150MassD6Chunk0659_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0659 w150MassD6Chunk0659_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0659 w150MassD6Chunk0659_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0659 w150MassD6Chunk0659_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0659 w150MassD6Chunk0659_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0659 w150MassD6Chunk0659_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨5, by decide⟩],
    161390602950985728260060282036118072660614322885869800410450384588980227544512296504619341786289824670484199576359141376⟩]

theorem w150D6Packet0370_fast : w150D6Packet0370.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0370_checked : w150D6Packet0370.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0370_fast

theorem w150D6Packet0370_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0370) 32651735040000000000000 170150400 = true := by decide +kernel

def w150D6Packet0371 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4570, 5540, 5630, 5650, 6740, 7870], 10⟩, [⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 558, 562, 562, 676, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 558, 564, 564, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 3828⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 1914⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3030⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3486⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨10, by decide⟩],
    161390602950985728260060282036118072660614322885869584730877047383861870208391426123002738205748467951558911994194034688⟩]

theorem w150D6Packet0371_fast : w150D6Packet0371.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0371_checked : w150D6Packet0371.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0371_fast

theorem w150D6Packet0371_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0371) 32651735040000000000000 12153600 = true := by decide +kernel


end Goldbach.DS7.Finite
