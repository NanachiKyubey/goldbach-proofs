import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part02

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk033 : List (ChamberPacket 6) := [
  ⟨⟨⟨![18556, 18600, 18996, 19348, 19810, 20514, 20976], 38⟩, [⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![486, 486, 508, 508, 530, 530, 552], 1⟩, ⟨![4352, 4352, 4528, 4528, 4704, 4880, 5056], 9⟩, ⟨![1480, 1480, 1480, 1480, 1568, 1656, 1656], 3⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![486, 486, 508, 508, 508, 552, 552], 1⟩, ⟨![3424, 3424, 3424, 3600, 3600, 3776, 3952], 7⟩, ⟨![2496, 2496, 2496, 2496, 2672, 2672, 2672], 5⟩, ⟨![3424, 3424, 3600, 3600, 3600, 3776, 3776], 7⟩, ⟨![1480, 1480, 1480, 1568, 1568, 1568, 1656], 3⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 3, 7, 4, 8, 9], ![0, 1, 3, 4, 5, 6, 9], ![0, 1, 3, 4, 5, 8, 9]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4528, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4064⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3048, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk massD7Chunk013 massD7Chunk013_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk013 massD7Chunk013_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk013 massD7Chunk013_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk013 massD7Chunk013_checked ⟨13, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915165628472356884823986764675191381093857078282237038367878886321322824783905470243407405580904562688⟩]

theorem geometryD7Chunk033_checked :
    geometryD7Chunk033.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD7Chunk034 : List (ChamberPacket 6) := [
  ⟨⟨⟨![14116, 14160, 14600, 14688, 15194, 15722, 15920], 29⟩, [⟨![464, 464, 508, 508, 552, 552, 552], 1⟩, ⟨![1480, 1480, 1480, 1480, 1568, 1656, 1656], 3⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![486, 486, 508, 508, 508, 552, 552], 1⟩, ⟨![486, 486, 508, 508, 530, 530, 552], 1⟩, ⟨![4352, 4352, 4528, 4528, 4704, 4880, 5056], 9⟩, ⟨![3424, 3424, 3600, 3600, 3600, 3776, 3776], 7⟩, ⟨![2496, 2496, 2496, 2496, 2672, 2672, 2672], 5⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 5], ![0, 1, 8, 2, 3, 7, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3048, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4064, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk massD7Chunk013 massD7Chunk013_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk013 massD7Chunk013_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk013 massD7Chunk013_checked ⟨16, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915165628471847625829903143153624269671780444750682315113871073652141248273207230166367096089723535360⟩]

theorem geometryD7Chunk034_checked :
    geometryD7Chunk034.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
