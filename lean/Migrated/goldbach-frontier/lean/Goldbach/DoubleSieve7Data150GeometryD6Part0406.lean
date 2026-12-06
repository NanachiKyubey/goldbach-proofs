import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part118
import Goldbach.DoubleSieve7Data150MassD6Part119
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0406 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9160, 9748, 9796, 10380, 12192, 13524], 18⟩, [⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![464, 558, 558, 558, 676, 786], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![524, 524, 524, 592, 676, 760], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 8], ![0, 1, 2, 3, 7, 5], ![0, 1, 2, 3, 7, 8], ![0, 1, 2, 9, 6, 7], ![0, 1, 2, 9, 10, 7], ![0, 1, 2, 10, 4, 5], ![0, 1, 2, 10, 7, 5], ![0, 11, 12, 2, 3, 5], ![0, 11, 2, 3, 4, 5], ![0, 13, 12, 2, 3, 5], ![0, 13, 2, 6, 7, 8], ![0, 13, 2, 3, 7, 5], ![0, 13, 2, 3, 7, 8]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨61380, 0⟩⟩, [0], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 95856⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 98088⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 56916⟩⟩, [1, 4, 5, 11], [2, 3, 6, 7, 12, 13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨63612, 0⟩⟩, [1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨43, 0⟩, ⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 6696⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 43⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨6696, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 43⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨8928, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨558, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨69630, 0⟩⟩, [8, 9], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨43, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨91392, 0⟩⟩, [10], [11, 12, 13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨91392, 0⟩⟩, [12], [13]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 2, 2, 3, 3, 3, 3], [6, 5, 5, 5, 5, 2, 2, 3, 3, 3, 3], [5, 5, 5, 5, 2, 2, 3, 3, 3, 3], [7, 4, 4, 2, 2, 3, 3, 3, 3], [4, 4, 2, 2, 3, 3, 3, 3], [8, 2, 2, 3, 3, 3, 3], [2, 2, 3, 3, 3, 3], [9, 10, 10, 10, 10], [10, 10, 10, 10], [11, 11, 11], [4, 4], [12], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0708 w150MassD6Chunk0708_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0708 w150MassD6Chunk0708_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0708 w150MassD6Chunk0708_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0708 w150MassD6Chunk0708_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0708 w150MassD6Chunk0708_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0709 w150MassD6Chunk0709_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0709 w150MassD6Chunk0709_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0709 w150MassD6Chunk0709_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0709 w150MassD6Chunk0709_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0709 w150MassD6Chunk0709_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0709 w150MassD6Chunk0709_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0709 w150MassD6Chunk0709_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0709 w150MassD6Chunk0709_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0709 w150MassD6Chunk0709_checked ⟨8, by decide⟩],
    161390602950985728260060282036102158317286351912078851746737159699394805782970278306256478814182052698628004597844672512⟩]

theorem w150D6Packet0406_fast : w150D6Packet0406.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0406_checked : w150D6Packet0406.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0406_fast

theorem w150D6Packet0406_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0406) 32651735040000000000000 7503052800 = true := by decide +kernel

def w150D6Packet0407 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7134, 8234, 8822, 9116, 10231, 10463], 15⟩, [⟨![1368, 1792, 1792, 1792, 2028, 2028], 3⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![456, 562, 562, 562, 676, 782], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 562, 562, 660, 676, 684], 1⟩, ⟨![456, 566, 566, 660, 676, 676], 1⟩, ⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![550, 566, 566, 566, 676, 676], 1⟩, ⟨![456, 558, 558, 558, 735, 735], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 4, 5, 7], ![0, 1, 4, 5, 7, 8], ![0, 9, 1, 2, 3, 5], ![0, 9, 1, 2, 5, 7], ![0, 9, 1, 5, 7, 8], ![0, 9, 10, 2, 3, 5], ![0, 9, 10, 2, 5, 7], ![0, 9, 10, 11, 3, 5], ![0, 12, 1, 2, 3, 6]], [
      ⟨⟨![⟨0, 4⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 4⟩, ⟨51, 0⟩], ⟨32652, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩], ⟨143748, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨59, 0⟩], ⟨47052, 0⟩⟩, [0, 1, 2, 3], [10]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 98⟩], ⟨0, 178224⟩⟩, [4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 49⟩, ⟨0, 98⟩], ⟨0, 178224⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨47, 0⟩, ⟨51, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩], ⟨143748, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 59⟩, ⟨0, 0⟩], ⟨0, 118296⟩⟩, [4, 5, 6, 7, 8, 9], [10]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩], ⟨143748, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3, 4], [1, 2, 3, 3, 3, 3, 3, 3, 4], [2, 3, 3, 3, 3, 3, 3, 4], [3, 3, 3, 3, 3, 3, 4], [5, 6, 7, 7, 7, 8], [6, 7, 7, 7, 8], [7, 7, 7, 8], [5, 9, 8], [9, 8], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0709 w150MassD6Chunk0709_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0710 w150MassD6Chunk0710_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0710 w150MassD6Chunk0710_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0710 w150MassD6Chunk0710_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0710 w150MassD6Chunk0710_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0710 w150MassD6Chunk0710_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0711 w150MassD6Chunk0711_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0711 w150MassD6Chunk0711_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0711 w150MassD6Chunk0711_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0711 w150MassD6Chunk0711_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0711 w150MassD6Chunk0711_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317286351912078636067163822494276445523801531772436980115327845193277852107799527424⟩]

theorem w150D6Packet0407_fast : w150D6Packet0407.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0407_checked : w150D6Packet0407.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0407_fast

theorem w150D6Packet0407_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0407) 32651735040000000000000 3037940635200 = true := by decide +kernel

def w150D6Packet0408 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5766, 6418, 7006, 7332, 8144, 8534], 12⟩, [⟨![456, 558, 558, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![456, 562, 562, 562, 676, 782], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 562, 562, 660, 676, 684], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 4, 5, 7], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 5, 7], ![0, 1, 8, 9, 2, 7], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 4], ![0, 10, 2, 4, 5, 7], ![0, 10, 4, 5, 7, 11]], [
      ⟨⟨![⟨0, 4⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨32652, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [0, 1, 3], [2, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 87336⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩], ⟨91800, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 89160⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 59148⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [1, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 6, 7], [6, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0712 w150MassD6Chunk0712_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0712 w150MassD6Chunk0712_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0712 w150MassD6Chunk0712_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0712 w150MassD6Chunk0712_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0712 w150MassD6Chunk0712_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0713 w150MassD6Chunk0713_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0713 w150MassD6Chunk0713_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0713 w150MassD6Chunk0713_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0713 w150MassD6Chunk0713_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0713 w150MassD6Chunk0713_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317286351912078636067163822494276448446804806434242816522658824999616223286074015744⟩]

theorem w150D6Packet0408_fast : w150D6Packet0408.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0408_checked : w150D6Packet0408.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0408_fast

theorem w150D6Packet0408_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0408) 32651735040000000000000 271289088000 = true := by decide +kernel


end Goldbach.DS7.Finite
