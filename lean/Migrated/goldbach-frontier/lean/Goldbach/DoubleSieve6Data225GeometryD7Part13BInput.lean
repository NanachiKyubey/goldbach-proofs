import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part05

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk063Packet : ChamberPacket 6 :=
  ⟨⟨⟨![18212, 18302, 18370, 18454, 18622, 20480, 20760], 37⟩, [⟨![2468, 2468, 2468, 2468, 2468, 2830, 2830], 5⟩, ⟨![498, 498, 498, 498, 504, 538, 566], 1⟩, ⟨![492, 501, 501, 501, 501, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 501, 566, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![486, 486, 508, 508, 508, 552, 552], 1⟩, ⟨![1480, 1480, 1480, 1524, 1524, 1656, 1656], 3⟩, ⟨![965, 965, 1002, 1002, 1002, 1132, 1132], 2⟩, ⟨![1466, 1466, 1466, 1503, 1503, 1698, 1698], 3⟩, ⟨![993, 993, 1002, 1002, 1002, 1076, 1132], 2⟩, ⟨![498, 498, 498, 501, 501, 538, 566], 1⟩, ⟨![1466, 1466, 1466, 1466, 1540, 1698, 1698], 3⟩, ⟨![1480, 1480, 1480, 1480, 1568, 1656, 1656], 3⟩, ⟨![2496, 2496, 2496, 2496, 2496, 2760, 2760], 5⟩, ⟨![2496, 2496, 2496, 2496, 2496, 2690, 2830], 5⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 7, 5, 6], ![0, 1, 2, 3, 7, 8, 6], ![0, 1, 2, 9, 7, 5, 6], ![0, 1, 2, 9, 7, 8, 6], ![0, 1, 2, 9, 8, 6, 10], ![0, 1, 11, 3, 4, 5, 6], ![0, 1, 11, 3, 7, 5, 6], ![0, 1, 11, 3, 7, 8, 6], ![0, 1, 11, 12, 4, 5, 6], ![0, 13, 14, 1, 2, 9, 10], ![0, 13, 1, 2, 4, 5, 6], ![0, 13, 1, 2, 9, 5, 6], ![0, 13, 1, 2, 9, 6, 10], ![0, 13, 1, 12, 4, 5, 6]], [
      ⟨⟨![⟨0, 22⟩, ⟨0, 36⟩, ⟨0, 29⟩, ⟨0, 1⟩, ⟨0, 22⟩, ⟨0, 22⟩], ⟨0, 66748⟩⟩, [0, 6], [1, 2, 7, 8]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 37⟩, ⟨0, 9⟩, ⟨33, 0⟩, ⟨0, 51⟩, ⟨0, 18⟩], ⟨0, 32400⟩⟩, [0, 1, 2, 11], [3, 4, 5, 12, 13]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 11⟩, ⟨17, 0⟩, ⟨6, 0⟩], ⟨10800, 0⟩⟩, [0, 1, 2, 3, 4, 5, 11, 12, 13], [6, 7, 8, 9, 14]⟩,
      ⟨⟨![⟨107, 0⟩, ⟨107, 0⟩, ⟨107, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨70, 0⟩], ⟨234592, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 22⟩, ⟨0, 22⟩, ⟨0, 43⟩, ⟨0, 1⟩, ⟨0, 22⟩, ⟨0, 22⟩], ⟨0, 66748⟩⟩, [1, 3, 7], [2, 4, 8]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨0, 65⟩, ⟨33, 0⟩, ⟨0, 51⟩, ⟨0, 18⟩], ⟨0, 32400⟩⟩, [3, 4, 12], [5, 13]⟩,
      ⟨⟨![⟨29, 0⟩, ⟨29, 0⟩, ⟨29, 0⟩, ⟨1, 0⟩, ⟨22, 0⟩, ⟨22, 0⟩], ⟨66748, 0⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨18, 0⟩], ⟨32400, 0⟩⟩, [10], [11, 12, 13, 14]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3], [4, 5, 2, 2, 2, 2, 3, 3, 3, 3, 3], [5, 2, 2, 2, 2, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3], [0, 0, 6, 3, 3, 3, 3, 3], [4, 6, 3, 3, 3, 3, 3], [6, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3], [7, 7, 7, 7], [1, 1, 2], [5, 2], [2], []],
    [VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk037 massD7Chunk037_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨0, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286884842531762628055346942191948499147901978484048069085545390228417460352044933274756011594480029468054257664⟩

end Goldbach.DS6.Finite
