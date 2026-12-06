import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk021 : List (ChamberPacket 6) := [
  ⟨⟨⟨![11361, 11962, 12046, 12152, 12793, 12846, 13240], 24⟩, [⟨![464, 492, 501, 501, 538, 538, 566], 1⟩, ⟨![2338, 2496, 2496, 2496, 2672, 2672, 2830], 5⟩, ⟨![2496, 2496, 2496, 2496, 2672, 2672, 2672], 5⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![1392, 1568, 1568, 1568, 1568, 1568, 1568], 3⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![486, 486, 508, 508, 530, 530, 552], 1⟩, ⟨![928, 1002, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![937, 993, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![464, 464, 508, 508, 552, 552, 552], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 7, 3, 4, 5, 6], ![0, 1, 7, 8, 3, 5, 6], ![0, 1, 7, 8, 9, 3, 6], ![0, 1, 7, 8, 9, 10, 6], ![0, 11, 2, 3, 4, 5, 6]], [
      ⟨⟨![⟨0, 88⟩, ⟨0, 79⟩, ⟨0, 37⟩, ⟨0, 9⟩, ⟨0, 107⟩, ⟨0, 116⟩], ⟨0, 222720⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨9, 0⟩, ⟨28, 0⟩, ⟨37, 0⟩], ⟨62192, 0⟩⟩, [0, 1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 44⟩, ⟨0, 72⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 86⟩, ⟨0, 58⟩], ⟨0, 177400⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 44⟩, ⟨0, 72⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 72⟩, ⟨0, 72⟩], ⟨0, 177400⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 18⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 18⟩, ⟨0, 18⟩], ⟨0, 44350⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0, 1], [2, 2, 2, 1], [3, 3, 1], [4, 1], [1], []],
    [VerifiedMassRow.fromChunk massD7Chunk006 massD7Chunk006_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk006 massD7Chunk006_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk006 massD7Chunk006_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk006 massD7Chunk006_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk006 massD7Chunk006_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk006 massD7Chunk006_checked ⟨7, by decide⟩],
    2826771855454566280902307880099489218585653330240509648173280689021435987525224322216777416383761652517058946139729252651951202256892997709764723487171847923839648399360⟩]

theorem geometryD7Chunk021_checked :
    geometryD7Chunk021.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
