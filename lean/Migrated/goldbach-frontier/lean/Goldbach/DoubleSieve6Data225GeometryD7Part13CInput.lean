import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part05

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk064Packet : ChamberPacket 6 :=
  ⟨⟨⟨![16134, 16224, 16292, 16644, 16812, 18138, 18556], 33⟩, [⟨![492, 492, 492, 510, 510, 538, 566], 1⟩, ⟨![1466, 1466, 1466, 1540, 1540, 1624, 1698], 3⟩, ⟨![1466, 1466, 1466, 1466, 1540, 1698, 1698], 3⟩, ⟨![464, 501, 501, 501, 501, 566, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![486, 486, 508, 508, 508, 552, 552], 1⟩, ⟨![1480, 1480, 1480, 1524, 1524, 1656, 1656], 3⟩, ⟨![965, 965, 1002, 1002, 1002, 1132, 1132], 2⟩, ⟨![1466, 1466, 1466, 1503, 1503, 1698, 1698], 3⟩, ⟨![1480, 1480, 1480, 1480, 1568, 1656, 1656], 3⟩, ⟨![3424, 3424, 3424, 3600, 3600, 3776, 3952], 7⟩, ⟨![498, 498, 498, 498, 504, 538, 566], 1⟩, ⟨![492, 501, 501, 501, 501, 538, 566], 1⟩, ⟨![993, 993, 1002, 1002, 1002, 1076, 1132], 2⟩, ⟨![498, 498, 498, 501, 501, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 7, 5, 6], ![0, 1, 2, 3, 7, 8, 6], ![0, 1, 2, 9, 4, 5, 6], ![0, 1, 10, 9, 4, 5, 6], ![0, 11, 12, 3, 4, 5, 6], ![0, 11, 12, 3, 7, 5, 6], ![0, 11, 12, 3, 7, 8, 6], ![0, 11, 12, 13, 7, 5, 6], ![0, 11, 12, 13, 7, 8, 6], ![0, 11, 12, 13, 8, 6, 14], ![0, 11, 2, 3, 4, 5, 6], ![0, 11, 2, 3, 7, 5, 6], ![0, 11, 2, 3, 7, 8, 6], ![0, 11, 2, 9, 4, 5, 6]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 15⟩, ⟨0, 8⟩, ⟨0, 1⟩, ⟨0, 22⟩, ⟨0, 1⟩], ⟨0, 24076⟩⟩, [0, 5, 11], [1, 2, 6, 7, 12, 13]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨1, 0⟩, ⟨22, 0⟩, ⟨1, 0⟩], ⟨24076, 0⟩⟩, [0, 1, 2, 11, 12, 13], [3, 14]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨2, 0⟩], ⟨48152, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 4⟩], ⟨0, 3952⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 22⟩, ⟨0, 1⟩, ⟨0, 22⟩, ⟨0, 1⟩], ⟨0, 24076⟩⟩, [1, 6, 8, 12], [2, 7, 9, 13]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨0, 23⟩, ⟨5, 0⟩, ⟨33, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 3952⟩⟩, [5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 33⟩, ⟨51, 0⟩, ⟨4, 0⟩], ⟨3952, 0⟩⟩, [5, 6, 7, 8, 9, 10], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨33, 0⟩, ⟨0, 51⟩, ⟨33, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 3952⟩⟩, [8, 9], [10]⟩]⟩,
    [[0, 0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [0, 0, 5, 5, 5, 6, 6, 6, 6], [4, 5, 5, 5, 6, 6, 6, 6], [5, 5, 5, 6, 6, 6, 6], [4, 7, 6, 6, 6, 6], [7, 6, 6, 6, 6], [6, 6, 6, 6], [0, 0, 1], [4, 1], [1], []],
    [VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk038 massD7Chunk038_checked ⟨15, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415906416625573224844897172324669637177625295361155826324602791343999468597299025453587926384817351950336⟩

end Goldbach.DS6.Finite
