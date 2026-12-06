import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part07

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk098 : List (ChamberPacket 6) := [
  ⟨⟨⟨![3276, 3304, 3346, 3710, 3794, 3822, 3948], 7⟩, [⟨![478, 478, 478, 524, 538, 538, 566], 1⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 464, 464, 538, 552, 552, 566], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![478, 478, 492, 510, 538, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨20, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915201940254004576271721966130464709168208274465318998618017952902397360011280317103737296080200531968⟩]

theorem geometryD7Chunk098_checked :
    geometryD7Chunk098.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD7Chunk099 : List (ChamberPacket 6) := [
  ⟨⟨⟨![5596, 5652, 5895, 6213, 6512, 6568, 6764], 12⟩, [⟨![464, 464, 515, 515, 538, 538, 566], 1⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 464, 464, 538, 552, 552, 566], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![478, 478, 492, 510, 538, 538, 566], 1⟩, ⟨![464, 464, 501, 501, 552, 552, 566], 1⟩, ⟨![464, 464, 508, 508, 552, 552, 552], 1⟩, ⟨![464, 464, 501, 501, 538, 566, 566], 1⟩, ⟨![464, 492, 501, 501, 538, 538, 566], 1⟩, ⟨![478, 478, 501, 501, 538, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 2, 3, 4, 5, 6], ![0, 7, 8, 3, 4, 5, 6], ![0, 7, 8, 9, 4, 5, 6], ![0, 7, 8, 9, 10, 5, 6], ![0, 7, 8, 9, 10, 11, 6]], [
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨28, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨90640, 0⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨97, 0⟩, ⟨97, 0⟩, ⟨102, 0⟩, ⟨74, 0⟩, ⟨51, 0⟩, ⟨125, 0⟩], ⟨275344, 0⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨37, 0⟩], ⟨8352, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨8352, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨4176, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 0, 0, 0], [1, 1, 1, 1], [2, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨26, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915201940253495317277638344608897597746131640933764275364010140233215783500582077026696986589019504640⟩]

theorem geometryD7Chunk099_checked :
    geometryD7Chunk099.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
