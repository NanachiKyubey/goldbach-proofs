import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part06

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk072Packet : ChamberPacket 6 :=
  ⟨⟨⟨![10754, 10858, 11684, 11892, 11996, 12696, 12920], 23⟩, [⟨![1392, 1392, 1540, 1540, 1540, 1698, 1698], 3⟩, ⟨![464, 464, 515, 515, 538, 538, 566], 1⟩, ⟨![464, 464, 501, 501, 538, 566, 566], 1⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![464, 501, 501, 501, 501, 566, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![486, 486, 508, 508, 508, 552, 552], 1⟩, ⟨![965, 965, 1002, 1002, 1002, 1132, 1132], 2⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 464, 508, 508, 552, 552, 552], 1⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![951, 951, 1030, 1030, 1030, 1076, 1132], 2⟩, ⟨![1392, 1392, 1568, 1568, 1568, 1656, 1656], 3⟩, ⟨![1392, 1392, 1568, 1568, 1568, 1614, 1698], 3⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 2, 3, 8, 5, 6], ![0, 1, 2, 9, 8, 5, 6], ![0, 1, 10, 3, 4, 5, 6], ![0, 1, 10, 3, 4, 7, 6], ![0, 1, 10, 3, 8, 5, 6], ![0, 1, 10, 11, 4, 5, 6], ![0, 1, 10, 11, 4, 7, 6], ![0, 1, 10, 11, 7, 6, 12], ![0, 13, 1, 9, 8, 5, 6], ![0, 13, 1, 10, 8, 5, 6], ![0, 13, 1, 10, 11, 5, 6], ![0, 13, 1, 10, 11, 6, 12], ![0, 13, 14, 1, 10, 11, 12]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 30126⟩⟩, [0, 4, 7], [1, 5, 8]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨22, 0⟩, ⟨22, 0⟩, ⟨22, 0⟩, ⟨22, 0⟩], ⟨60252, 0⟩⟩, [0, 1, 4, 5], [2, 6]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨44, 0⟩, ⟨44, 0⟩], ⟨120504, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨5, 0⟩, ⟨0, 51⟩, ⟨0, 46⟩], ⟨0, 82800⟩⟩, [0, 1, 2, 3, 10], [4, 5, 6, 7, 8, 9, 11, 12, 13]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨79, 0⟩, ⟨79, 0⟩, ⟨37, 0⟩, ⟨42, 0⟩], ⟨158208, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 51⟩, ⟨0, 46⟩], ⟨0, 82800⟩⟩, [4, 5, 6, 11], [7, 8, 9, 12, 13]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 51⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 51⟩, ⟨0, 46⟩], ⟨0, 82800⟩⟩, [7, 8, 12], [9, 13]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 51⟩, ⟨0, 46⟩], ⟨0, 108784⟩⟩, [10, 11, 12, 13], [14]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [0, 1, 5, 5, 5, 4, 4, 4, 4, 4], [1, 5, 5, 5, 4, 4, 4, 4, 4], [5, 5, 5, 4, 4, 4, 4, 4], [0, 6, 4, 4, 4, 4, 4], [6, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4], [3, 3, 3, 7], [5, 5, 7], [6, 7], [7], []],
    [VerifiedMassRow.fromChunk massD7Chunk041 massD7Chunk041_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk041 massD7Chunk041_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk041 massD7Chunk041_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk041 massD7Chunk041_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk041 massD7Chunk041_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk041 massD7Chunk041_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk041 massD7Chunk041_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk041 massD7Chunk041_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk041 massD7Chunk041_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk041 massD7Chunk041_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk041 massD7Chunk041_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk041 massD7Chunk041_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk042 massD7Chunk042_checked ⟨2, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415912978377749101649881865127012775093994830225728669521420715578815717209399747625642949842664995946496⟩

end Goldbach.DS6.Finite
