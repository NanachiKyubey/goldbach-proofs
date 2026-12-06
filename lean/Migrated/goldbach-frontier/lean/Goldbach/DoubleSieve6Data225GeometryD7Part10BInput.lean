import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part03

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk047Packet : ChamberPacket 6 :=
  ⟨⟨⟨![13905, 14173, 14318, 15040, 15134, 15496, 16334], 29⟩, [⟨![464, 478, 478, 538, 538, 538, 566], 1⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![487, 487, 492, 515, 515, 538, 566], 1⟩, ⟨![1438, 1438, 1522, 1568, 1568, 1568, 1698], 3⟩, ⟨![1480, 1480, 1480, 1568, 1568, 1568, 1656], 3⟩, ⟨![470, 498, 498, 504, 532, 532, 566], 1⟩, ⟨![3424, 3424, 3424, 3600, 3600, 3776, 3952], 7⟩, ⟨![482, 492, 492, 510, 520, 538, 566], 1⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![464, 501, 501, 515, 515, 538, 566], 1⟩, ⟨![1438, 1480, 1480, 1568, 1568, 1568, 1698], 3⟩, ⟨![974, 979, 979, 1030, 1030, 1076, 1132], 2⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 7, 5, 6], ![0, 1, 2, 3, 7, 8, 6], ![0, 1, 2, 9, 3, 4, 6], ![0, 1, 2, 9, 3, 8, 6], ![0, 1, 2, 9, 10, 8, 6], ![0, 1, 11, 2, 7, 5, 6], ![0, 1, 11, 2, 7, 8, 6], ![0, 1, 11, 2, 10, 8, 6], ![0, 1, 11, 12, 10, 8, 6], ![0, 13, 14, 3, 4, 5, 6], ![0, 13, 14, 3, 7, 5, 6], ![0, 13, 14, 3, 7, 8, 6], ![0, 13, 14, 15, 3, 7, 8], ![0, 13, 2, 3, 4, 5, 6], ![0, 13, 2, 3, 7, 5, 6], ![0, 13, 2, 3, 7, 8, 6], ![0, 13, 2, 9, 3, 4, 6], ![0, 13, 2, 9, 3, 8, 6], ![0, 13, 2, 9, 10, 8, 6]], [
      ⟨⟨![⟨46, 0⟩, ⟨18, 0⟩, ⟨18, 0⟩, ⟨9, 0⟩, ⟨55, 0⟩, ⟨60, 0⟩], ⟨105264, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 22⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 22⟩, ⟨0, 15⟩], ⟨0, 52524⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨14, 0⟩, ⟨60, 0⟩, ⟨60, 0⟩], ⟨115424, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 7⟩, ⟨0, 30⟩, ⟨0, 30⟩], ⟨0, 57712⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 17⟩, ⟨0, 11⟩, ⟨0, 0⟩], ⟨0, 34944⟩⟩, [1, 3, 6, 15, 17], [2, 4, 7, 16, 18]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 46⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 94672⟩⟩, [3, 4, 6, 7, 17, 18], [5, 8, 19]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 74⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 151568⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨18, 0⟩, ⟨0, 28⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 10160⟩⟩, [10, 14], [11, 12, 15, 16]⟩,
      ⟨⟨![⟨0, 44⟩, ⟨0, 35⟩, ⟨0, 58⟩, ⟨0, 42⟩, ⟨0, 51⟩, ⟨0, 44⟩], ⟨0, 138576⟩⟩, [10, 11, 12], [13]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨21, 0⟩, ⟨30, 0⟩, ⟨44, 0⟩], ⟨86160, 0⟩⟩, [10, 11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 88⟩, ⟨0, 70⟩, ⟨0, 116⟩, ⟨0, 93⟩, ⟨0, 93⟩, ⟨0, 88⟩], ⟨0, 277152⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 30⟩, ⟨0, 7⟩, ⟨0, 23⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 47336⟩⟩, [14, 15, 16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 5, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 5, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [7, 7, 8, 9, 9, 9, 9, 9, 9], [10, 8, 9, 9, 9, 9, 9, 9], [8, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9], [7, 7, 11, 11, 11], [4, 11, 11, 11], [11, 11, 11], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk massD7Chunk023 massD7Chunk023_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk023 massD7Chunk023_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk023 massD7Chunk023_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk023 massD7Chunk023_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk023 massD7Chunk023_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk023 massD7Chunk023_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk023 massD7Chunk023_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk023 massD7Chunk023_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk024 massD7Chunk024_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk024 massD7Chunk024_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk024 massD7Chunk024_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk024 massD7Chunk024_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk024 massD7Chunk024_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk024 massD7Chunk024_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk024 massD7Chunk024_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk024 massD7Chunk024_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk024 massD7Chunk024_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk024 massD7Chunk024_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk024 massD7Chunk024_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk024 massD7Chunk024_checked ⟨11, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915199804266976612533422127695033025730418516539206454615803123555646866260322230370409914399251759104⟩

end Goldbach.DS6.Finite
