import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part07

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk096 : List (ChamberPacket 6) := [
  ⟨⟨⟨![11603, 11641, 11660, 11988, 12955, 12993, 13560], 24⟩, [⟨![478, 478, 478, 524, 538, 538, 566], 1⟩, ⟨![1466, 1466, 1466, 1466, 1619, 1619, 1698], 3⟩, ⟨![3424, 3424, 3424, 3424, 3776, 3776, 3952], 7⟩, ⟨![1466, 1466, 1466, 1466, 1614, 1624, 1698], 3⟩, ⟨![482, 492, 492, 492, 538, 538, 566], 1⟩, ⟨![487, 487, 492, 492, 538, 538, 566], 1⟩, ⟨![1466, 1466, 1466, 1476, 1614, 1614, 1698], 3⟩, ⟨![464, 464, 464, 538, 552, 552, 566], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 464, 464, 538, 538, 566, 566], 1⟩, ⟨![464, 492, 492, 510, 538, 538, 566], 1⟩, ⟨![478, 478, 492, 510, 538, 538, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 1, 2, 3, 4, 5], ![0, 7, 8, 2, 3, 4, 5], ![0, 7, 8, 9, 3, 4, 5], ![0, 7, 8, 9, 10, 4, 5], ![0, 7, 8, 9, 10, 11, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨16, 0⟩, ⟨7, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩], ⟨36064, 0⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨53, 0⟩, ⟨44, 0⟩, ⟨23, 0⟩, ⟨60, 0⟩], ⟨128416, 0⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨16, 0⟩], ⟨0, 5080⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨18, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 10160⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 23⟩, ⟨18, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 10160⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 0, 0, 0], [1, 1, 1, 1], [2, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk massD7Chunk053 massD7Chunk053_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk054 massD7Chunk054_checked ⟨4, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415915201940251967540295387480044196263479805324056444566185454184500130584212336024615949090545358340096⟩]

theorem geometryD7Chunk096_checked :
    geometryD7Chunk096.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
