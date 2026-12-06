import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part122
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0414 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7227, 7259, 7291, 8413, 9480, 10730], 14⟩, [⟨![511, 511, 511, 605, 676, 786], 1⟩, ⟨![524, 524, 524, 592, 676, 760], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 5], ![0, 6, 7, 8, 2, 3], ![0, 6, 7, 8, 9, 3]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨31, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩], ⟨57624, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 8⟩, ⟨31, 0⟩, ⟨0, 12⟩, ⟨39, 0⟩], ⟨708, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 8⟩, ⟨31, 0⟩, ⟨0, 12⟩, ⟨0, 12⟩], ⟨0, 33768⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨35, 0⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 12⟩], ⟨0, 33768⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨13, by decide⟩],
    161390602950985728260060282036102158317286351912078858434067680652776161100765036219328931064020610633496569246574968832⟩]

theorem w150D6Packet0414_fast : w150D6Packet0414.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0414_checked : w150D6Packet0414.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0414_fast

theorem w150D6Packet0414_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0414) 32651735040000000000000 141926400 = true := by decide +kernel

def w150D6Packet0415 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7950, 8378, 9138, 9954, 10848, 11332], 16⟩, [⟨![456, 558, 558, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![464, 554, 554, 660, 676, 692], 1⟩, ⟨![464, 558, 558, 660, 676, 684], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 4, 5, 7], ![0, 1, 2, 4, 8, 7], ![0, 1, 4, 5, 7, 9], ![0, 1, 4, 8, 10, 9], ![0, 1, 4, 8, 7, 9], ![0, 11, 2, 3, 4, 5], ![0, 11, 2, 3, 5, 6], ![0, 11, 2, 4, 5, 7], ![0, 11, 2, 4, 8, 7], ![0, 11, 12, 2, 5, 6], ![0, 11, 12, 2, 5, 7], ![0, 11, 12, 13, 2, 7], ![0, 11, 13, 2, 8, 7]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 21204⟩⟩, [0, 7], [1, 8]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨107544, 0⟩⟩, [2, 4], [3, 5, 6]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 49⟩, ⟨0, 45⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 107544⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [7, 8, 11], [9, 10, 12]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 98088⟩⟩, [7, 8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 51⟩], ⟨0, 89160⟩⟩, [7, 8, 9, 10], [14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨15744, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 51⟩], ⟨0, 84696⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨2232, 0⟩⟩, [11, 12, 13], [14]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3, 3, 3, 3, 3], [5, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3], [0, 6, 6, 7, 7, 7, 8], [6, 6, 7, 7, 7, 8], [9, 7, 7, 7, 8], [7, 7, 7, 8], [6, 10, 11], [10, 11], [11], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0728 w150MassD6Chunk0728_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0729 w150MassD6Chunk0729_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0729 w150MassD6Chunk0729_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0729 w150MassD6Chunk0729_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0729 w150MassD6Chunk0729_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0729 w150MassD6Chunk0729_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0729 w150MassD6Chunk0729_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0729 w150MassD6Chunk0729_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0730 w150MassD6Chunk0730_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0730 w150MassD6Chunk0730_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0730 w150MassD6Chunk0730_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0730 w150MassD6Chunk0730_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0730 w150MassD6Chunk0730_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0731 w150MassD6Chunk0731_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0731 w150MassD6Chunk0731_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158317286351912078851694081013865116212433966488749452989460366657623921516487800520704⟩]

theorem w150D6Packet0415_fast : w150D6Packet0415.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0415_checked : w150D6Packet0415.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0415_fast

theorem w150D6Packet0415_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0415) 32651735040000000000000 187499827200 = true := by decide +kernel


end Goldbach.DS7.Finite
