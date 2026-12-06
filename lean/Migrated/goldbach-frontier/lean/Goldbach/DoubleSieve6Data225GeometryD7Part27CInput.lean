import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part08
import Goldbach.DoubleSieve6Data225MassD7Part09

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk133Packet : ChamberPacket 6 :=
  ⟨⟨⟨![12854, 13368, 13600, 13716, 13948, 14274, 15440], 27⟩, [⟨![464, 508, 508, 508, 508, 538, 566], 1⟩, ⟨![501, 501, 501, 501, 501, 529, 566], 1⟩, ⟨![1392, 1392, 1568, 1568, 1568, 1568, 1744], 3⟩, ⟨![487, 487, 515, 515, 515, 515, 566], 1⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![464, 501, 501, 501, 529, 538, 566], 1⟩, ⟨![464, 501, 501, 515, 515, 538, 566], 1⟩, ⟨![473, 501, 501, 501, 529, 529, 566], 1⟩, ⟨![487, 501, 501, 515, 515, 515, 566], 1⟩, ⟨![2320, 2496, 2496, 2496, 2672, 2672, 2848], 5⟩, ⟨![1392, 1480, 1480, 1568, 1568, 1568, 1744], 3⟩, ⟨![2496, 2496, 2496, 2496, 2496, 2672, 2848], 5⟩, ⟨![492, 501, 501, 501, 501, 538, 566], 1⟩, ⟨![464, 508, 508, 508, 508, 508, 596], 1⟩, ⟨![494, 508, 508, 508, 508, 508, 566], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 5, 7, 8], ![0, 1, 2, 3, 5, 6, 8], ![0, 1, 2, 5, 9, 10, 8], ![0, 1, 2, 5, 9, 7, 8], ![0, 1, 2, 5, 6, 10, 8], ![0, 1, 11, 2, 4, 5, 6], ![0, 1, 11, 2, 5, 9, 10], ![0, 1, 11, 2, 5, 6, 10], ![0, 1, 11, 12, 4, 5, 6], ![0, 13, 1, 2, 3, 7, 8], ![0, 13, 1, 2, 9, 10, 8], ![0, 13, 1, 2, 9, 7, 8], ![0, 13, 1, 11, 2, 9, 10], ![0, 13, 14, 1, 3, 7, 8]], [
      ⟨⟨![⟨0, 60⟩, ⟨0, 28⟩, ⟨0, 74⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 88⟩], ⟨0, 178816⟩⟩, [0, 6], [1, 2, 7, 8]⟩,
      ⟨⟨![⟨0, 88⟩, ⟨0, 65⟩, ⟨0, 111⟩, ⟨0, 88⟩, ⟨0, 88⟩, ⟨0, 88⟩], ⟨0, 266992⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 88176⟩⟩, [0, 1, 2, 3, 4, 5, 10, 11, 12], [6, 7, 8, 9, 13]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 22⟩, ⟨0, 15⟩, ⟨0, 22⟩], ⟨0, 44704⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨60, 0⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨97, 0⟩, ⟨51, 0⟩, ⟨88, 0⟩], ⟨178816, 0⟩⟩, [1, 3, 4, 7], [2, 5, 8]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨37, 0⟩, ⟨83, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨88176, 0⟩⟩, [3, 11], [4, 12]⟩,
      ⟨⟨![⟨60, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨88, 0⟩], ⟨178816, 0⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 83⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 88176⟩⟩, [10], [11, 12]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨22044, 0⟩⟩, [10, 11, 12, 13], [14]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3], [5, 4, 2, 2, 2, 2, 3, 3, 3, 3, 3], [4, 2, 2, 2, 2, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3], [0, 0, 6, 3, 3, 3, 3, 3], [4, 6, 3, 3, 3, 3, 3], [6, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3], [7, 7, 2, 8], [5, 2, 8], [2, 8], [8], []],
    [VerifiedMassRow.fromChunk massD7Chunk064 massD7Chunk064_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk064 massD7Chunk064_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk064 massD7Chunk064_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk064 massD7Chunk064_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk064 massD7Chunk064_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk064 massD7Chunk064_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk064 massD7Chunk064_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk064 massD7Chunk064_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk064 massD7Chunk064_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk065 massD7Chunk065_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk065 massD7Chunk065_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk065 massD7Chunk065_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk065 massD7Chunk065_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk065 massD7Chunk065_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk065 massD7Chunk065_checked ⟨5, by decide⟩],
    2826771855454557901022351665976301984820029451586680012971649015170054122578364650517906718535501556095379594863067971577104465562405930463518153461757416347531365842944⟩

end Goldbach.DS6.Finite
