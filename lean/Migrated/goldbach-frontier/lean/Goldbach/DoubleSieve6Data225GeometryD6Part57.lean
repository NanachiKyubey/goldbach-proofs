import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part25
import Goldbach.DoubleSieve6Data225MassD6Part26

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk281 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5728, 6854, 6961, 7294, 7678, 8685], 12⟩, [⟨![464, 566, 566, 640, 640, 724], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![464, 566, 566, 566, 668, 770], 1⟩, ⟨![464, 580, 580, 580, 640, 756], 1⟩, ⟨![464, 566, 594, 594, 640, 742], 1⟩, ⟨![464, 566, 594, 640, 640, 696], 1⟩, ⟨![464, 580, 580, 640, 640, 696], 1⟩, ⟨![464, 566, 566, 640, 668, 696], 1⟩, ⟨![504, 600, 600, 600, 600, 696], 1⟩, ⟨![487, 566, 617, 617, 617, 696], 1⟩, ⟨![487, 566, 566, 617, 617, 747], 1⟩, ⟨![464, 566, 566, 594, 640, 770], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 5, 6], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 5, 6], ![0, 1, 8, 9, 4, 5], ![0, 10, 1, 2, 3, 4], ![0, 10, 1, 8, 3, 4], ![0, 10, 1, 8, 9, 4], ![0, 10, 11, 2, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨60, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩], ⟨66600, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩], ⟨32640, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩], ⟨0, 17184⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 14⟩, ⟨0, 37⟩], ⟨0, 66600⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 60⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩], ⟨0, 51144⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨37, 0⟩, ⟨23, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨49416, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 14⟩, ⟨0, 37⟩], ⟨0, 90264⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 23⟩, ⟨23, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨15456, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 6], [7, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk200 massD6Chunk200_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk200 massD6Chunk200_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk200 massD6Chunk200_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk200 massD6Chunk200_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk200 massD6Chunk200_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk200 massD6Chunk200_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk200 massD6Chunk200_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk200 massD6Chunk200_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk200 massD6Chunk200_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk200 massD6Chunk200_checked ⟨21, by decide⟩],
    95049197057519463176873084685741854662478456838068703741324173556051856466963960503992320⟩,
  ⟨⟨⟨![4840, 5708, 5835, 5914, 6330, 7373], 10⟩, [⟨![504, 566, 600, 600, 600, 730], 1⟩, ⟨![464, 566, 580, 580, 640, 770], 1⟩, ⟨![464, 566, 566, 566, 668, 770], 1⟩, ⟨![464, 566, 566, 594, 640, 770], 1⟩, ⟨![464, 580, 580, 580, 640, 756], 1⟩, ⟨![464, 566, 594, 594, 640, 742], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![504, 600, 600, 600, 600, 696], 1⟩, ⟨![487, 566, 566, 617, 617, 747], 1⟩, ⟨![487, 566, 617, 617, 617, 696], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 3, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨17, 0⟩, ⟨20, 0⟩, ⟨0, 0⟩, ⟨20, 0⟩, ⟨20, 0⟩], ⟨43888, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨60, 0⟩, ⟨0, 0⟩, ⟨60, 0⟩, ⟨23, 0⟩], ⟨90816, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨60, 0⟩, ⟨23, 0⟩], ⟨56856, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨23, 0⟩], ⟨56856, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk200 massD6Chunk200_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk201 massD6Chunk201_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk201 massD6Chunk201_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk201 massD6Chunk201_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk201 massD6Chunk201_checked ⟨3, by decide⟩],
    95049197057519463176873084685741854662478456882670194138382884537922836553457690109542400⟩]

theorem geometryD6Chunk281_checked :
    geometryD6Chunk281.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk282 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4891, 5708, 5756, 5835, 6279, 7531], 10⟩, [⟨![538, 566, 566, 566, 566, 798], 1⟩, ⟨![464, 566, 566, 566, 640, 798], 1⟩, ⟨![464, 566, 566, 566, 668, 770], 1⟩, ⟨![464, 566, 580, 580, 640, 770], 1⟩, ⟨![464, 566, 566, 594, 640, 770], 1⟩, ⟨![464, 580, 580, 580, 640, 756], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![504, 600, 600, 600, 600, 696], 1⟩, ⟨![504, 566, 600, 600, 600, 730], 1⟩, ⟨![487, 566, 566, 617, 617, 747], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 3, 4], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨90264, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨49416, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 60⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨15456, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨15456, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk201 massD6Chunk201_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk201 massD6Chunk201_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk201 massD6Chunk201_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk201 massD6Chunk201_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk201 massD6Chunk201_checked ⟨8, by decide⟩],
    95049197057519463176873084685741854662478456882844418709597367923899230898896443392655360⟩]

theorem geometryD6Chunk282_checked :
    geometryD6Chunk282.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
