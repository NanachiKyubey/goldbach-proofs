import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part07
import Goldbach.DoubleSieve6Data225MassD7Part08

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk104Packet : ChamberPacket 6 :=
  ⟨⟨⟨![12647, 12929, 13070, 13352, 14904, 15100, 15198], 27⟩, [⟨![951, 951, 951, 951, 1132, 1132, 1132], 2⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![486, 486, 486, 486, 552, 552, 552], 1⟩, ⟨![965, 965, 965, 965, 1076, 1132, 1132], 2⟩, ⟨![965, 965, 965, 965, 1104, 1104, 1132], 2⟩, ⟨![1392, 1466, 1466, 1466, 1656, 1656, 1698], 3⟩, ⟨![464, 464, 501, 501, 552, 552, 566], 1⟩, ⟨![1392, 1466, 1466, 1466, 1614, 1698, 1698], 3⟩, ⟨![464, 464, 501, 501, 538, 566, 566], 1⟩, ⟨![1392, 1480, 1480, 1480, 1656, 1656, 1656], 3⟩, ⟨![464, 464, 508, 508, 552, 552, 552], 1⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![464, 464, 464, 538, 552, 552, 566], 1⟩, ⟨![1392, 1438, 1438, 1438, 1698, 1698, 1698], 3⟩, ⟨![464, 464, 487, 487, 566, 566, 566], 1⟩, ⟨![464, 464, 464, 510, 566, 566, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 7, 5, 6], ![0, 1, 2, 3, 7, 8, 6], ![0, 1, 2, 9, 7, 5, 6], ![0, 1, 2, 9, 7, 8, 6], ![0, 1, 2, 9, 10, 8, 6], ![0, 1, 11, 3, 4, 5, 6], ![0, 1, 11, 3, 7, 5, 6], ![0, 1, 11, 3, 7, 8, 6], ![0, 1, 11, 12, 4, 5, 6], ![0, 13, 1, 9, 7, 5, 6], ![0, 13, 1, 9, 7, 8, 6], ![0, 13, 1, 9, 10, 8, 6], ![0, 13, 1, 11, 7, 5, 6], ![0, 13, 1, 11, 7, 8, 6], ![0, 13, 1, 11, 12, 5, 6], ![0, 13, 14, 1, 10, 8, 6], ![0, 13, 14, 1, 11, 8, 6], ![0, 13, 14, 1, 11, 12, 6], ![0, 13, 14, 15, 1, 11, 12]], [
      ⟨⟨![⟨16, 0⟩, ⟨44, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨74, 0⟩], ⟨133200, 0⟩⟩, [0, 6], [1, 2, 7, 8]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨88, 0⟩, ⟨102, 0⟩, ⟨74, 0⟩, ⟨111, 0⟩, ⟨111, 0⟩], ⟨266400, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 44⟩, ⟨0, 44⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 44⟩, ⟨0, 44⟩], ⟨0, 133496⟩⟩, [0, 1, 2, 3, 4, 5, 10, 11, 12, 16], [6, 7, 8, 9, 13, 14, 15, 17, 18]⟩,
      ⟨⟨![⟨0, 56⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩], ⟨0, 592⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨23, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨74, 0⟩], ⟨133200, 0⟩⟩, [1, 3, 7, 10, 13], [2, 4, 8, 11, 14]⟩,
      ⟨⟨![⟨74, 0⟩, ⟨46, 0⟩, ⟨102, 0⟩, ⟨74, 0⟩, ⟨111, 0⟩, ⟨111, 0⟩], ⟨266400, 0⟩⟩, [3, 4, 10, 11], [5, 12]⟩,
      ⟨⟨![⟨0, 88⟩, ⟨0, 88⟩, ⟨0, 102⟩, ⟨0, 74⟩, ⟨0, 51⟩, ⟨0, 125⟩], ⟨0, 266992⟩⟩, [6, 7, 8, 13, 14, 17], [9, 15, 18]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 42⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩], ⟨0, 592⟩⟩, [10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 28⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩], ⟨0, 592⟩⟩, [16, 17, 18], [19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 5, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [0, 0, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 5, 2, 2, 2, 7, 7, 7, 7], [5, 2, 2, 2, 7, 7, 7, 7], [2, 2, 2, 7, 7, 7, 7], [4, 6, 7, 7, 7, 7], [6, 7, 7, 7, 7], [7, 7, 7, 7], [2, 2, 8], [6, 8], [8], []],
    [VerifiedMassRow.fromChunk massD7Chunk056 massD7Chunk056_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk056 massD7Chunk056_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk056 massD7Chunk056_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk056 massD7Chunk056_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk056 massD7Chunk056_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk056 massD7Chunk056_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk056 massD7Chunk056_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk056 massD7Chunk056_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk056 massD7Chunk056_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk056 massD7Chunk056_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk056 massD7Chunk056_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk056 massD7Chunk056_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk056 massD7Chunk056_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk056 massD7Chunk056_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk057 massD7Chunk057_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk057 massD7Chunk057_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk057 massD7Chunk057_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk057 massD7Chunk057_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk057 massD7Chunk057_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk057 massD7Chunk057_checked ⟨5, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915201871285568266520942921818131925269821776677105408551081655502198148890033573491423812397662470144⟩

end Goldbach.DS6.Finite
