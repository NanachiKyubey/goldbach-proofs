import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part06

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk080 : List (ChamberPacket 6) := [
  ⟨⟨⟨![10137, 10339, 10372, 10746, 10784, 11360, 11862], 21⟩, [⟨![492, 492, 492, 510, 510, 538, 566], 1⟩, ⟨![464, 501, 501, 515, 515, 538, 566], 1⟩, ⟨![974, 979, 979, 1030, 1030, 1076, 1132], 2⟩, ⟨![487, 487, 492, 515, 515, 538, 566], 1⟩, ⟨![1466, 1466, 1466, 1540, 1540, 1624, 1698], 3⟩, ⟨![3424, 3424, 3424, 3600, 3600, 3776, 3952], 7⟩, ⟨![482, 492, 492, 510, 520, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 501, 566, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![492, 501, 501, 501, 501, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 7, 3, 4, 5, 6], ![0, 1, 7, 8, 3, 5, 6], ![0, 1, 7, 8, 9, 3, 6], ![0, 1, 7, 8, 9, 10, 6], ![0, 11, 1, 7, 8, 9, 10]], [
      ⟨⟨![⟨23, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨14, 0⟩, ⟨23, 0⟩, ⟨37, 0⟩], ⟨75184, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 24272⟩⟩, [0, 1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨83, 0⟩, ⟨65, 0⟩, ⟨111, 0⟩, ⟨65, 0⟩, ⟨83, 0⟩, ⟨74, 0⟩], ⟨242720, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 23⟩, ⟨0, 5⟩, ⟨0, 14⟩], ⟨0, 24272⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 5⟩, ⟨0, 14⟩], ⟨0, 24272⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0, 1], [2, 2, 2, 1], [3, 3, 1], [4, 1], [1], []],
    [VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨19, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915199804266976620304097696597949307723269477136367094018742036814844210198971015934010818668867354624⟩]

theorem geometryD7Chunk080_checked :
    geometryD7Chunk080.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
