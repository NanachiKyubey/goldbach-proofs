import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part08

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk128Packet : ChamberPacket 6 :=
  ⟨⟨⟨![12244, 12621, 13123, 13280, 13712, 13840, 14780], 26⟩, [⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![2320, 2496, 2496, 2496, 2672, 2672, 2848], 5⟩, ⟨![937, 993, 1002, 1002, 1067, 1067, 1132], 2⟩, ⟨![470, 498, 498, 504, 532, 532, 566], 1⟩, ⟨![482, 492, 492, 510, 520, 538, 566], 1⟩, ⟨![473, 492, 501, 501, 529, 538, 566], 1⟩, ⟨![1392, 1392, 1568, 1568, 1568, 1568, 1744], 3⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![951, 951, 1030, 1030, 1053, 1053, 1132], 2⟩, ⟨![1438, 1438, 1522, 1568, 1568, 1568, 1698], 3⟩, ⟨![487, 487, 492, 515, 515, 538, 566], 1⟩, ⟨![1438, 1438, 1522, 1522, 1568, 1614, 1698], 3⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 8, 2, 3, 4, 5, 6], ![0, 8, 2, 3, 4, 7, 6], ![0, 8, 9, 2, 4, 5, 6], ![0, 8, 9, 2, 4, 7, 6], ![0, 8, 9, 10, 4, 5, 6], ![0, 8, 9, 10, 4, 7, 6], ![0, 8, 9, 10, 11, 5, 6], ![0, 8, 9, 10, 11, 12, 6], ![0, 8, 9, 10, 13, 7, 6], ![0, 8, 9, 10, 13, 12, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 464⟩⟩, [0, 2, 4, 6, 8, 9], [1, 3, 5, 7, 10, 11]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 68688⟩⟩, [0, 1], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨65, 0⟩, ⟨88, 0⟩, ⟨74, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨198304, 0⟩⟩, [2, 3], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨37, 0⟩, ⟨60, 0⟩, ⟨46, 0⟩, ⟨51, 0⟩, ⟨23, 0⟩], ⟨141408, 0⟩⟩, [4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨37, 0⟩, ⟨4, 0⟩, ⟨46, 0⟩, ⟨0, 5⟩, ⟨0, 33⟩], ⟨27616, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 19⟩, ⟨4, 0⟩, ⟨0, 10⟩, ⟨0, 5⟩, ⟨23, 0⟩], ⟨1632, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 5⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 5⟩, ⟨9, 0⟩], ⟨8128, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨9, 0⟩, ⟨0, 5⟩, ⟨4, 0⟩], ⟨10448, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [0, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2], [0, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [0, 4, 4, 5, 5], [4, 4, 5, 5], [6, 0, 0], [0, 0], [7], []],
    [VerifiedMassRow.fromChunk massD7Chunk061 massD7Chunk061_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk061 massD7Chunk061_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk062 massD7Chunk062_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk062 massD7Chunk062_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk062 massD7Chunk062_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk062 massD7Chunk062_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk062 massD7Chunk062_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk062 massD7Chunk062_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk062 massD7Chunk062_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk062 massD7Chunk062_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk062 massD7Chunk062_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk062 massD7Chunk062_checked ⟨9, by decide⟩],
    2826771855454557901022351665976301984820029451586680012971649015170054122578364642552842843604248257368179739357320779783448178781392941573164917209077874772697963036672⟩

end Goldbach.DS6.Finite
