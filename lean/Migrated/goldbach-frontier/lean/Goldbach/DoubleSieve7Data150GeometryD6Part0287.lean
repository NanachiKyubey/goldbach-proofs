import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part080
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0287 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4614, 5472, 5652, 5724, 6660, 7878], 10⟩, [⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 4260⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 7404⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1776⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨10, by decide⟩],
    161390602950985728260060282036149901347744549230967744874331781122746656738163152533964316997425010483947562959110144000⟩]

theorem w150D6Packet0287_fast : w150D6Packet0287.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0287_checked : w150D6Packet0287.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0287_fast

theorem w150D6Packet0287_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0287) 32651735040000000000000 867801600 = true := by decide +kernel

def w150D6Packet0288 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6546, 7704, 7812, 7956, 9324, 11058], 14⟩, [⟨![480, 558, 558, 558, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![468, 558, 558, 558, 672, 786], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 2, 4, 5], ![0, 9, 10, 11, 2, 5], ![0, 12, 1, 2, 4, 5], ![0, 12, 1, 7, 4, 5], ![0, 12, 1, 7, 8, 5], ![0, 12, 13, 1, 2, 5], ![0, 12, 13, 1, 8, 5], ![0, 12, 13, 11, 2, 5], ![0, 12, 10, 2, 4, 5], ![0, 12, 10, 11, 2, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [0, 7, 10], [1, 2, 3, 8, 9, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 7, 8, 9, 10, 11], [4, 5, 6, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3372⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 7404⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1776⟩⟩, [2, 8], [3, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2916⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [5, 7, 8, 9, 13], [6, 10, 11, 12, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨102, 0⟩⟩, [10, 11, 12], [13, 14]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 5, 5, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 6, 6, 6, 1, 1], [4, 6, 6, 6, 1, 1], [6, 6, 6, 1, 1], [0, 1, 7, 7], [1, 7, 7], [7, 7], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨25, by decide⟩],
    161390602950985728260060282036149901347744549230967744874331781122746656738163326758535531480810986878293001712393256960⟩]

theorem w150D6Packet0288_fast : w150D6Packet0288.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0288_checked : w150D6Packet0288.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0288_fast

theorem w150D6Packet0288_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0288) 32651735040000000000000 6074611200 = true := by decide +kernel

def w150D6Packet0289 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4578, 5508, 5670, 5706, 6660, 7878], 10⟩, [⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 558, 564, 564, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 558, 570, 570, 660, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 5376⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6288⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨30, by decide⟩],
    161390602950985728260060282036149901347744549230967529194758443917628299402042456376918927900269630159367714130228150272⟩]

theorem w150D6Packet0289_fast : w150D6Packet0289.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0289_checked : w150D6Packet0289.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0289_fast

theorem w150D6Packet0289_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0289) 32651735040000000000000 433900800 = true := by decide +kernel


end Goldbach.DS7.Finite
