import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part008
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0067 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6309, 7200, 7470, 9936, 12285], 12⟩, [⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![546, 570, 570, 900, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![558, 564, 564, 900, 1014], 1⟩, ⟨![552, 564, 564, 900, 1020], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![558, 621, 621, 786, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![495, 621, 621, 786, 1077], 1⟩, ⟨![456, 660, 660, 786, 1038], 1⟩, ⟨![456, 660, 660, 810, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 7, 8], ![0, 5, 6, 8, 9], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 4, 9], ![0, 10, 1, 2, 4], ![0, 10, 5, 8, 9], ![0, 10, 5, 4, 9], ![0, 10, 5, 2, 4], ![0, 10, 11, 1, 2], ![0, 10, 11, 5, 2]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 32⟩], ⟨0, 50232⟩⟩, [0, 6], [1, 2, 3, 4, 5, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 24804⟩⟩, [0], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 20256⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩], ⟨18642, 0⟩⟩, [1, 2, 7], [3, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨17, 0⟩], ⟨13362, 0⟩⟩, [1, 2, 7], [4, 5, 8]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨0, 6396⟩⟩, [1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 64⟩, ⟨0, 259⟩, ⟨0, 272⟩], ⟨0, 426972⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 323⟩, ⟨0, 327⟩, ⟨0, 319⟩, ⟨0, 340⟩], ⟨0, 848640⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨15, 0⟩], ⟨24330, 0⟩⟩, [6], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨27222, 0⟩⟩, [7, 8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨64, 0⟩, ⟨259, 0⟩, ⟨272, 0⟩], ⟨426972, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 3, 4, 4, 5, 5, 5, 5, 5, 5], [3, 4, 4, 5, 5, 5, 5, 5, 5], [6, 6, 5, 5, 5, 5, 5, 5], [7, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 0, 0, 8, 8], [4, 3, 9, 9], [10, 9, 9], [9, 9], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨24, by decide⟩],
    14134775254479536951368254117147488979582858318871502252261853054449483776⟩,
  ⟨⟨⟨![9435, 9762, 10248, 13980, 17775], 17⟩, [⟨![600, 600, 600, 786, 1014], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![558, 564, 564, 900, 1014], 1⟩, ⟨![552, 564, 564, 900, 1020], 1⟩, ⟨![558, 621, 621, 786, 1014], 1⟩, ⟨![495, 621, 621, 786, 1077], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![562, 562, 562, 900, 1014], 1⟩, ⟨![558, 558, 558, 900, 1026], 1⟩, ⟨![566, 566, 566, 786, 1116], 1⟩, ⟨![534, 582, 582, 786, 1116], 1⟩, ⟨![558, 558, 582, 786, 1116], 1⟩, ⟨![558, 558, 558, 810, 1116], 1⟩, ⟨![558, 558, 660, 786, 1038], 1⟩, ⟨![570, 570, 660, 786, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 4, 6], ![0, 1, 5, 7, 6], ![0, 1, 5, 8, 7], ![0, 9, 2, 3, 4], ![0, 9, 10, 2, 4], ![0, 11, 12, 13, 14], ![0, 15, 1, 2, 4], ![0, 15, 1, 4, 6], ![0, 15, 1, 7, 6], ![0, 15, 10, 2, 4], ![0, 15, 10, 4, 6], ![0, 15, 10, 12, 6], ![0, 15, 10, 12, 14], ![0, 15, 12, 13, 14], ![0, 16, 1, 8, 7], ![0, 16, 15, 1, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨214, 0⟩, ⟨109, 0⟩, ⟨102, 0⟩], ⟨273972, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 3⟩], ⟨2442, 0⟩⟩, [0], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 12⟩], ⟨0, 32232⟩⟩, [0, 1, 2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 24⟩, ⟨0, 24⟩, ⟨0, 24⟩], ⟨0, 51864⟩⟩, [0, 1, 2, 3, 4], [7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0, 1, 2, 3, 4, 5, 16], [6, 8, 9, 10, 11, 12, 13, 14, 15, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 10⟩, ⟨0, 3⟩, ⟨0, 10⟩], ⟨0, 15660⟩⟩, [0, 1, 2, 3, 4], [16, 17]⟩,
      ⟨⟨![⟨0, 323⟩, ⟨0, 327⟩, ⟨0, 319⟩, ⟨0, 340⟩], ⟨0, 848640⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 17⟩], ⟨0, 13362⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨9, 0⟩, ⟨17, 0⟩, ⟨0, 4⟩], ⟨20256, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 36⟩], ⟨0, 62496⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 14⟩], ⟨0, 33804⟩⟩, [5, 6], [8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨0, 10⟩], ⟨3540, 0⟩⟩, [5, 6], [16, 17]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨14, 0⟩, ⟨14, 0⟩], ⟨15804, 0⟩⟩, [7], [8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨10, 0⟩, ⟨27, 0⟩, ⟨10, 0⟩], ⟨36060, 0⟩⟩, [7], [16, 17]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨61, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨10200, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨17, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨20400, 0⟩⟩, [8], [10]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 323⟩, ⟨0, 266⟩, ⟨0, 210⟩], ⟨0, 552660⟩⟩, [8, 9, 10], [11]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 43⟩, ⟨0, 42⟩, ⟨0, 34⟩], ⟨0, 87924⟩⟩, [8, 9, 10], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 79⟩, ⟨0, 261⟩, ⟨0, 238⟩, ⟨0, 238⟩], ⟨0, 533868⟩⟩, [8, 9, 10], [15]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨10200, 0⟩⟩, [8, 9, 10, 11, 12, 13, 14, 15], [16, 17]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨43, 0⟩, ⟨42, 0⟩, ⟨0, 0⟩], ⟨61200, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 323⟩, ⟨0, 57⟩, ⟨0, 266⟩, ⟨0, 238⟩], ⟨0, 574668⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 95⟩, ⟨0, 95⟩, ⟨0, 133⟩, ⟨0, 224⟩], ⟨0, 369864⟩⟩, [11], [15]⟩,
      ⟨⟨![⟨0, 323⟩, ⟨0, 817⟩, ⟨0, 798⟩, ⟨0, 714⟩], ⟨0, 1724004⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 99⟩, ⟨0, 281⟩, ⟨0, 266⟩, ⟨0, 238⟩], ⟨0, 574668⟩⟩, [12], [14]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 131⟩, ⟨0, 56⟩, ⟨0, 238⟩], ⟨0, 268668⟩⟩, [12, 13, 14], [15]⟩,
      ⟨⟨![⟨969, 0⟩, ⟨0, 2489⟩, ⟨0, 1064⟩, ⟨0, 952⟩], ⟨0, 2298672⟩⟩, [13], [14]⟩]⟩,
    [[0, 0, 1, 1, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5], [6, 7, 7, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5], [7, 7, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5], [8, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5], [2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5], [4, 9, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11], [9, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11], [12, 12, 12, 12, 12, 12, 12, 12, 13, 13], [14, 15, 16, 17, 17, 17, 18, 19, 19], [20, 16, 17, 17, 17, 18, 19, 19], [16, 17, 17, 17, 18, 19, 19], [21, 21, 21, 22, 19, 19], [23, 24, 25, 19, 19], [26, 25, 19, 19], [25, 19, 19], [19, 19], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨8, by decide⟩],
    14134775254479536951368254117147488979582858318871502270690582729649553408⟩]

theorem w150D5Packet0067_fast : w150D5Packet0067.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0067_checked : w150D5Packet0067.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0067_fast

theorem w150D5Packet0067_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0067) 96745881600000000 3887771904 = true := by decide +kernel

def w150D5Packet0068 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4016, 4208, 4592, 7008, 8976], 8⟩, [⟨![528, 528, 528, 900, 1116], 1⟩, ⟨![456, 558, 558, 900, 1128], 1⟩, ⟨![558, 558, 558, 810, 1116], 1⟩, ⟨![468, 468, 648, 900, 1116], 1⟩, ⟨![468, 558, 558, 900, 1116], 1⟩, ⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![558, 558, 558, 798, 1128], 1⟩, ⟨![524, 524, 524, 900, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 6], ![0, 1, 5, 2, 3], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 42228⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 5⟩], ⟨0, 13476⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨18, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨42228, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨12, by decide⟩],
    14134775254479536951368254117147445423442499362207548311928548681156919296⟩,
  ⟨⟨⟨![6780, 7728, 8472, 11724, 15696], 14⟩, [⟨![456, 621, 621, 786, 1116], 1⟩, ⟨![456, 558, 558, 900, 1128], 1⟩, ⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![558, 558, 558, 810, 1116], 1⟩, ⟨![558, 558, 558, 798, 1128], 1⟩, ⟨![468, 468, 648, 900, 1116], 1⟩, ⟨![468, 558, 558, 900, 1116], 1⟩, ⟨![456, 615, 615, 786, 1128], 1⟩, ⟨![456, 570, 660, 786, 1128], 1⟩, ⟨![546, 570, 570, 786, 1128], 1⟩, ⟨![456, 564, 564, 900, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![534, 582, 582, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 3, 5], ![0, 1, 3, 5, 6], ![0, 7, 1, 2, 4], ![0, 7, 8, 9, 4], ![0, 7, 8, 2, 4], ![0, 10, 1, 2, 5], ![0, 10, 1, 5, 6], ![0, 10, 11, 2, 5], ![0, 12, 13, 3, 4], ![0, 12, 13, 9, 4], ![0, 12, 2, 3, 4], ![0, 12, 2, 3, 5], ![0, 12, 11, 2, 5], ![0, 12, 8, 9, 4], ![0, 12, 8, 2, 4]], [
      ⟨⟨![⟨315, 0⟩, ⟨323, 0⟩, ⟨323, 0⟩, ⟨357, 0⟩], ⟨825408, 0⟩⟩, [0, 11], [1, 12]⟩,
      ⟨⟨![⟨315, 0⟩, ⟨344, 0⟩, ⟨302, 0⟩, ⟨357, 0⟩], ⟨825408, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 21⟩], ⟨0, 49680⟩⟩, [0, 1, 2, 11, 12], [3, 4, 5, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨21, 0⟩], ⟨40104, 0⟩⟩, [0, 1, 2, 11, 12], [6, 7, 8, 13]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨13, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩], ⟨61380, 0⟩⟩, [0, 1, 2], [9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 19⟩, ⟨19, 0⟩, ⟨0, 34⟩], ⟨0, 24900⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨21, 0⟩], ⟨48768, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩], ⟨36600, 0⟩⟩, [3, 4, 5], [9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨12450, 0⟩⟩, [4, 14], [5, 15]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨6840, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨35388, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨0, 0⟩, ⟨38, 0⟩, ⟨0, 13⟩], ⟨30708, 0⟩⟩, [6, 7, 8], [9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3270⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 30690⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨13, 0⟩], ⟨0, 30708⟩⟩, [9, 10], [13]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 13⟩], ⟨0, 36600⟩⟩, [9, 10], [14, 15]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 21⟩], ⟨0, 48768⟩⟩, [13], [14, 15]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [8, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [9, 10, 11, 11, 11, 11, 11, 11, 11], [10, 11, 11, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11, 11, 11], [12, 13, 13, 14, 15, 15], [13, 13, 14, 15, 15], [0, 3, 2, 2], [3, 2, 2], [16, 16], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0047 w150MassD5Chunk0047_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨6, by decide⟩],
    14134775254479536951368254117147445423442498728382248197813847932805316608⟩]

theorem w150D5Packet0068_fast : w150D5Packet0068.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0068_checked : w150D5Packet0068.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0068_fast

theorem w150D5Packet0068_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0068) 96745881600000000 2767841280 = true := by decide +kernel

def w150D5Packet0069 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7098, 7422, 8688, 11496, 15696], 14⟩, [⟨![519, 519, 660, 786, 1116], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![468, 468, 648, 900, 1116], 1⟩, ⟨![534, 582, 582, 786, 1116], 1⟩, ⟨![546, 570, 570, 786, 1128], 1⟩, ⟨![558, 558, 558, 798, 1128], 1⟩, ⟨![558, 558, 558, 810, 1116], 1⟩, ⟨![456, 570, 660, 786, 1128], 1⟩, ⟨![462, 462, 660, 900, 1116], 1⟩, ⟨![513, 513, 660, 786, 1128], 1⟩, ⟨![558, 558, 570, 786, 1128], 1⟩, ⟨![558, 558, 582, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 6, 7], ![0, 1, 5, 8, 7], ![0, 1, 3, 6, 7], ![0, 1, 3, 9, 6], ![0, 1, 3, 8, 7], ![0, 1, 3, 8, 4], ![0, 10, 2, 3, 4], ![0, 11, 3, 6, 7], ![0, 11, 3, 9, 6], ![0, 11, 12, 6, 7], ![0, 13, 5, 6, 7], ![0, 13, 5, 8, 7], ![0, 13, 12, 6, 7]], [
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨9504, 0⟩⟩, [0, 7], [1, 2, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 21⟩], ⟨0, 48768⟩⟩, [0, 7], [3, 4, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 38⟩, ⟨0, 21⟩], ⟨0, 61308⟩⟩, [0], [5, 6]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨0, 0⟩, ⟨38, 0⟩, ⟨21, 0⟩], ⟨61308, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 21⟩], ⟨0, 47448⟩⟩, [0, 1, 2, 3, 4, 5, 6], [8, 9, 10]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨21, 0⟩, ⟨26, 0⟩, ⟨0, 0⟩], ⟨52452, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [11, 12, 13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3270, 0⟩⟩, [1, 11], [2, 12]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 34368⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 26226⟩⟩, [1, 2], [5, 6]⟩,
      ⟨⟨![⟨0, 285⟩, ⟨0, 285⟩, ⟨0, 247⟩, ⟨0, 315⟩], ⟨0, 706440⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨21, 0⟩], ⟨47448, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨323, 0⟩, ⟨323, 0⟩, ⟨331, 0⟩, ⟨357, 0⟩], ⟨834336, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 34⟩], ⟨0, 29364⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨34368, 0⟩⟩, [8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 6540⟩⟩, [11, 12], [13]⟩]⟩,
    [[0, 0, 1, 1, 2, 2, 3, 4, 4, 4, 5, 5, 5], [6, 7, 7, 8, 8, 3, 4, 4, 4, 5, 5, 5], [7, 7, 8, 8, 3, 4, 4, 4, 5, 5, 5], [9, 10, 10, 3, 4, 4, 4, 5, 5, 5], [10, 10, 3, 4, 4, 4, 5, 5, 5], [11, 3, 4, 4, 4, 5, 5, 5], [3, 4, 4, 4, 5, 5, 5], [1, 1, 1, 0, 0, 0], [12, 13, 14, 14, 14], [13, 14, 14, 14], [14, 14, 14], [6, 15], [15], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨20, by decide⟩],
    14134775254479536951368254117147445423442488587177446371978635959179673600⟩,
  ⟨⟨⟨![4440, 4512, 4548, 6324, 8976], 8⟩, [⟨![566, 566, 566, 786, 1116], 1⟩, ⟨![562, 562, 562, 786, 1128], 1⟩, ⟨![546, 570, 570, 786, 1128], 1⟩, ⟨![558, 558, 570, 786, 1128], 1⟩, ⟨![558, 558, 558, 798, 1128], 1⟩, ⟨![534, 582, 582, 786, 1116], 1⟩, ⟨![558, 558, 582, 786, 1116], 1⟩, ⟨![558, 558, 558, 810, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨6540, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3270, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3270, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨24, by decide⟩],
    14134775254479536951368254117147445423439892438748178958164370711015063552⟩]

theorem w150D5Packet0069_fast : w150D5Packet0069.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0069_checked : w150D5Packet0069.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0069_fast

theorem w150D5Packet0069_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0069) 96745881600000000 987614208 = true := by decide +kernel


end Goldbach.DS7.Finite
