import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part06

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk081Packet : ChamberPacket 6 :=
  ⟨⟨⟨![11473, 11708, 11769, 12411, 12477, 13016, 13546], 24⟩, [⟨![464, 478, 478, 538, 538, 538, 566], 1⟩, ⟨![464, 501, 501, 515, 515, 538, 566], 1⟩, ⟨![974, 979, 979, 1030, 1030, 1076, 1132], 2⟩, ⟨![487, 487, 492, 515, 515, 538, 566], 1⟩, ⟨![1466, 1466, 1466, 1540, 1540, 1624, 1698], 3⟩, ⟨![3424, 3424, 3424, 3600, 3600, 3776, 3952], 7⟩, ⟨![482, 492, 492, 510, 520, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 501, 566, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 7, 8, 3, 5, 6], ![0, 1, 7, 8, 9, 3, 6], ![0, 1, 7, 8, 9, 10, 6], ![0, 1, 7, 3, 4, 5, 6], ![0, 11, 7, 8, 3, 5, 6], ![0, 11, 7, 8, 9, 3, 6], ![0, 11, 7, 8, 9, 10, 6], ![0, 11, 7, 3, 4, 5, 6], ![0, 11, 12, 7, 8, 5, 6], ![0, 11, 12, 7, 8, 10, 6], ![0, 11, 12, 7, 4, 5, 6], ![0, 11, 12, 13, 8, 5, 6], ![0, 11, 12, 13, 8, 10, 6], ![0, 11, 12, 13, 14, 10, 6]], [
      ⟨⟨![⟨23, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨21, 0⟩, ⟨30, 0⟩, ⟨44, 0⟩], ⟨86160, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨7, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩], ⟨57712, 0⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 9⟩, ⟨9, 0⟩, ⟨0, 0⟩], ⟨0, 2320⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 83⟩, ⟨0, 65⟩, ⟨0, 111⟩, ⟨0, 79⟩, ⟨0, 97⟩, ⟨0, 88⟩], ⟨0, 264672⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨9, 0⟩, ⟨0, 0⟩], ⟨0, 2320⟩⟩, [2, 6, 9, 12], [3, 7, 10, 13]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 60⟩], ⟨0, 117744⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 37⟩, ⟨0, 28⟩], ⟨0, 149248⟩⟩, [5, 6, 7], [8]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨14, 0⟩, ⟨60, 0⟩, ⟨60, 0⟩], ⟨115424, 0⟩⟩, [5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 83⟩, ⟨0, 88⟩, ⟨0, 88⟩, ⟨0, 79⟩, ⟨0, 97⟩, ⟨0, 88⟩], ⟨0, 264672⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨83, 0⟩, ⟨60, 0⟩, ⟨60, 0⟩, ⟨51, 0⟩, ⟨97, 0⟩, ⟨60, 0⟩], ⟨207776, 0⟩⟩, [9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨9, 0⟩, ⟨0, 28⟩], ⟨0, 59216⟩⟩, [12, 13], [14]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [5, 5, 6, 7, 7, 7, 7, 7, 7], [4, 6, 7, 7, 7, 7, 7, 7], [6, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7], [4, 8, 9, 9, 9], [8, 9, 9, 9], [9, 9, 9], [4, 10], [10], []],
    [VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk046 massD7Chunk046_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk047 massD7Chunk047_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk047 massD7Chunk047_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk047 massD7Chunk047_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk047 massD7Chunk047_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk047 massD7Chunk047_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk047 massD7Chunk047_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk047 massD7Chunk047_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk047 massD7Chunk047_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk047 massD7Chunk047_checked ⟨8, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915199804266976612533422127695033025730418516539206454615803123545013042294042903387179457917009002496⟩

end Goldbach.DS6.Finite
