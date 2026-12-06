import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD7Part02

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk038 : List (ChamberPacket 6) := [
  ⟨⟨⟨![12795, 12862, 13874, 14008, 14075, 14588, 14998], 27⟩, [⟨![1392, 1392, 1568, 1568, 1568, 1656, 1656], 3⟩, ⟨![464, 464, 515, 515, 538, 538, 566], 1⟩, ⟨![464, 464, 508, 508, 552, 552, 552], 1⟩, ⟨![464, 464, 464, 552, 552, 552, 552], 1⟩, ⟨![464, 508, 508, 508, 508, 552, 552], 1⟩, ⟨![486, 486, 508, 508, 508, 552, 552], 1⟩, ⟨![3424, 3424, 3600, 3600, 3600, 3776, 3776], 7⟩, ⟨![464, 464, 492, 538, 538, 538, 566], 1⟩, ⟨![464, 487, 515, 515, 515, 538, 566], 1⟩, ⟨![2366, 2366, 2598, 2598, 2598, 2644, 2830], 5⟩, ⟨![951, 951, 1030, 1030, 1030, 1076, 1132], 2⟩, ⟨![1392, 1392, 1568, 1568, 1568, 1614, 1698], 3⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 7, 3, 4, 5, 6], ![0, 1, 7, 8, 4, 5, 6], ![0, 1, 7, 8, 5, 6, 9], ![0, 1, 7, 8, 5, 10, 9], ![0, 11, 1, 7, 8, 10, 9]], [
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨5, 0⟩, ⟨0, 51⟩, ⟨0, 46⟩], ⟨0, 82800⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 44⟩, ⟨0, 44⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 44⟩, ⟨0, 23⟩], ⟨0, 100568⟩⟩, [0, 1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 51⟩, ⟨0, 46⟩], ⟨0, 82800⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 51⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 51⟩, ⟨0, 46⟩], ⟨0, 82800⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 44⟩, ⟨0, 72⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 72⟩, ⟨0, 23⟩], ⟨0, 157464⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0, 1], [2, 2, 2, 1], [3, 3, 1], [4, 1], [1], []],
    [VerifiedMassRow.fromChunk massD7Chunk016 massD7Chunk016_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk016 massD7Chunk016_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk016 massD7Chunk016_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk016 massD7Chunk016_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk016 massD7Chunk016_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD7Chunk016 massD7Chunk016_checked ⟨9, by decide⟩],
    2826771855454566280902307880099489218585653330240509687575286885415912978377749101649881865127012775093994830225728669521420715578826351033366026952626180299147238703104⟩]

theorem geometryD7Chunk038_checked :
    geometryD7Chunk038.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
