import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part118
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0403 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8044, 8444, 8484, 9452, 10840, 12336], 16⟩, [⟨![511, 511, 511, 605, 676, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![524, 524, 524, 592, 676, 760], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 5, 6], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 5, 6], ![0, 1, 8, 4, 5, 9], ![0, 10, 1, 7, 5, 6], ![0, 10, 1, 8, 5, 6], ![0, 10, 1, 8, 5, 9], ![0, 10, 11, 1, 8, 9]], [
      ⟨⟨![⟨12, 0⟩, ⟨55, 0⟩, ⟨0, 31⟩, ⟨12, 0⟩, ⟨12, 0⟩], ⟨33768, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨55, 0⟩, ⟨0, 31⟩, ⟨12, 0⟩, ⟨0, 39⟩], ⟨0, 708⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 56916⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7, 8]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 31⟩, ⟨0, 39⟩, ⟨0, 39⟩], ⟨0, 57624⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91392⟩⟩, [3, 4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91392⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [2, 2, 5], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0704 w150MassD6Chunk0704_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0704 w150MassD6Chunk0704_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0704 w150MassD6Chunk0704_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0704 w150MassD6Chunk0704_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0704 w150MassD6Chunk0704_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0704 w150MassD6Chunk0704_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0704 w150MassD6Chunk0704_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0704 w150MassD6Chunk0704_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0704 w150MassD6Chunk0704_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0704 w150MassD6Chunk0704_checked ⟨10, by decide⟩],
    161390602950985728260060282036102158317286351912078858486723826487054754449724050061164147223468158333771124873730457600⟩,
  ⟨⟨⟨![4866, 5376, 5580, 5886, 7095, 7197], 10⟩, [⟨![456, 558, 558, 558, 735, 735], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![2484, 2688, 2688, 2892, 3624, 3624], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0704 w150MassD6Chunk0704_checked ⟨11, by decide⟩],
    161390602950985728260060282036102158317286351912078851746737159699394802859922227929482369212483225517857700936681521152⟩]

theorem w150D6Packet0403_fast : w150D6Packet0403.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0403_checked : w150D6Packet0403.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0403_fast

theorem w150D6Packet0403_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0403) 32651735040000000000000 996789266880 = true := by decide +kernel

def w150D6Packet0404 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8408, 9060, 9452, 10164, 11776, 12340], 17⟩, [⟨![456, 558, 558, 660, 676, 692], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![2484, 2688, 2688, 2892, 3624, 3624], 5⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 7, 1, 6, 3, 4], ![0, 7, 8, 1, 3, 4], ![0, 7, 8, 9, 10, 3], ![0, 7, 8, 9, 1, 3]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 51⟩], ⟨0, 96264⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩], ⟨96264, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 51⟩], ⟨0, 39348⟩⟩, [1], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [2], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34884⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 41172⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [5], [6]⟩]⟩,
    [[0, 1, 2, 2, 2, 2], [3, 4, 4, 4, 4], [5, 5, 5, 5], [6, 6, 6], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0704 w150MassD6Chunk0704_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0704 w150MassD6Chunk0704_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0705 w150MassD6Chunk0705_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0705 w150MassD6Chunk0705_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0705 w150MassD6Chunk0705_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0705 w150MassD6Chunk0705_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0705 w150MassD6Chunk0705_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317286351912078851746737159699394805782925502591288205619814205324196072114956009472⟩,
  ⟨⟨⟨![5002, 5308, 5512, 5954, 7078, 7146], 10⟩, [⟨![524, 524, 524, 592, 718, 718], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![2484, 2688, 2688, 2892, 3624, 3624], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0706 w150MassD6Chunk0706_checked ⟨0, by decide⟩],
    161390602950985728260060282036102158317286351912078851746737159699394805782211878744935225837741387367999999733852536832⟩]

theorem w150D6Packet0404_fast : w150D6Packet0404.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0404_checked : w150D6Packet0404.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0404_fast

theorem w150D6Packet0404_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0404) 32651735040000000000000 2877059627520 = true := by decide +kernel

def w150D6Packet0405 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8966, 9484, 10144, 10652, 12200, 13354], 18⟩, [⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 3, 7, 6], ![0, 1, 3, 7, 6, 8], ![0, 9, 10, 11, 3, 4], ![0, 12, 2, 3, 4, 5], ![0, 12, 2, 3, 6, 5], ![0, 12, 2, 3, 7, 6], ![0, 12, 13, 3, 4, 5], ![0, 12, 13, 3, 6, 5], ![0, 12, 13, 11, 3, 4], ![0, 12, 10, 11, 3, 4]], [
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨56916, 0⟩⟩, [0, 5, 8], [1, 6, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨53, 0⟩, ⟨6, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨63612, 0⟩⟩, [0, 1, 5, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨49, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 95856⟩⟩, [0, 1, 2, 3, 5, 6, 7], [4, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨98, 0⟩, ⟨98, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨191172, 0⟩⟩, [4], [5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 53⟩, ⟨0, 6⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 98088⟩⟩, [5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91392⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨43, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 43404⟩⟩, [8, 9, 10], [11]⟩]⟩,
    [[0, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 4, 4, 4, 4, 4, 4, 4], [2, 3, 4, 4, 4, 4, 4, 4, 4], [3, 4, 4, 4, 4, 4, 4, 4], [5, 5, 5, 5, 5, 5, 5], [0, 1, 6, 6, 6, 3], [1, 6, 6, 6, 3], [6, 6, 6, 3], [0, 7, 8], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0706 w150MassD6Chunk0706_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0706 w150MassD6Chunk0706_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0706 w150MassD6Chunk0706_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0706 w150MassD6Chunk0706_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0707 w150MassD6Chunk0707_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0707 w150MassD6Chunk0707_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0707 w150MassD6Chunk0707_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0707 w150MassD6Chunk0707_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0707 w150MassD6Chunk0707_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0708 w150MassD6Chunk0708_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0708 w150MassD6Chunk0708_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0708 w150MassD6Chunk0708_checked ⟨2, by decide⟩],
    161390602950985728260060282036102158317286351912078851746737159699394805782970104081685264330796076304282565844561559552⟩]

theorem w150D6Packet0405_fast : w150D6Packet0405.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0405_checked : w150D6Packet0405.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0405_fast

theorem w150D6Packet0405_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0405) 32651735040000000000000 180855705600 = true := by decide +kernel


end Goldbach.DS7.Finite
