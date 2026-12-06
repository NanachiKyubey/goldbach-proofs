import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part10

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk157 : List (ChamberPacket 6) := [
  ⟨⟨⟨![9340, 9400, 10197, 10317, 10377, 10966, 11403], 20⟩, [⟨![1392, 1392, 1540, 1540, 1540, 1698, 1698], 3⟩, ⟨![1392, 1392, 1568, 1568, 1568, 1614, 1698], 3⟩, ⟨![464, 464, 515, 515, 538, 538, 566], 1⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![1392, 1392, 1568, 1568, 1568, 1568, 1744], 3⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![951, 951, 1030, 1030, 1030, 1076, 1132], 2⟩, ⟨![464, 464, 501, 501, 501, 566, 603], 1⟩, ⟨![464, 464, 501, 501, 538, 566, 566], 1⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![464, 501, 501, 501, 501, 566, 566], 1⟩, ⟨![965, 965, 1002, 1002, 1002, 1132, 1132], 2⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 2, 7, 8, 9, 10, 11], ![0, 2, 3, 7, 9, 10, 11], ![0, 2, 3, 7, 5, 10, 11], ![0, 2, 3, 7, 5, 11, 6], ![0, 2, 3, 7, 4, 5, 6]], [
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 79⟩, ⟨0, 79⟩, ⟨0, 37⟩, ⟨0, 42⟩], ⟨0, 158208⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 28⟩, ⟨0, 23⟩], ⟨0, 13018⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 28⟩, ⟨0, 23⟩], ⟨0, 13018⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 28⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 28⟩, ⟨0, 23⟩], ⟨0, 13018⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 28⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 28⟩, ⟨0, 23⟩], ⟨0, 39002⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 0, 0, 0], [1, 1, 1, 1], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk massD7Chunk079 massD7Chunk079_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk079 massD7Chunk079_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk079 massD7Chunk079_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk079 massD7Chunk079_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk079 massD7Chunk079_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk079 massD7Chunk079_checked ⟨21, by decide⟩],
    2826771855454557901022351665976301984820029451586680012971649015170051901151846775547363069160152273922558475911086363251509349025033933613222990159036733321634367143936⟩]

theorem geometryD7Chunk157_checked :
    geometryD7Chunk157.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
