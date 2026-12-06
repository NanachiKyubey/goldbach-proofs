import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0007 : List (ChamberPacket 3) := [
  ⟨⟨⟨![5959, 6780, 8006, 18855], 11⟩, [⟨![619, 619, 676, 1686], 1⟩, ⟨![456, 660, 786, 1698], 1⟩, ⟨![456, 660, 741, 1743], 1⟩, ⟨![558, 558, 741, 1743], 1⟩, ⟨![558, 558, 786, 1698], 1⟩, ⟨![578, 660, 676, 1686], 1⟩, ⟨![468, 660, 786, 1686], 1⟩, ⟨![521, 660, 676, 1743], 1⟩, ⟨![564, 564, 786, 1686], 1⟩, ⟨![1181, 1181, 1352, 3486], 2⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2], ![0, 5, 6, 1], ![0, 5, 7, 2], ![0, 8, 1, 4], ![0, 8, 6, 1], ![0, 9, 2, 3], ![0, 9, 7, 2]], [
      ⟨⟨![⟨3125, 0⟩, ⟨1295, 0⟩, ⟨4148, 0⟩], ⟨5540028, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨163, 0⟩, ⟨0, 0⟩], ⟨126276, 0⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨61, 0⟩], ⟨109326, 0⟩⟩, [0, 1, 2], [3, 5, 6]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 122⟩], ⟨0, 162942⟩⟩, [0, 1, 2], [4, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 110⟩, ⟨41, 0⟩], ⟨0, 40374⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 98⟩, ⟨0, 41⟩], ⟨0, 113757⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨0, 110⟩, ⟨0, 167⟩], ⟨0, 249072⟩⟩, [3, 5, 6], [4, 7, 8]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨32538, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨65, 0⟩, ⟨0, 204⟩], ⟨0, 137904⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [2, 3, 4, 4, 5, 5], [6, 4, 4, 5, 5], [4, 4, 5, 5], [7, 6, 6], [6, 6], [8], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨55, by decide⟩],
    22835961041601077976962162747528758285695975424⟩,
  ⟨⟨⟨![4530, 5223, 6828, 15819], 9⟩, [⟨![456, 615, 786, 1743], 1⟩, ⟨![456, 660, 741, 1743], 1⟩, ⟨![558, 558, 741, 1743], 1⟩, ⟨![558, 558, 708, 1776], 1⟩, ⟨![456, 660, 708, 1776], 1⟩, ⟨![1071, 1071, 1572, 3486], 2⟩, ⟨![519, 519, 786, 1776], 1⟩, ⟨![456, 582, 786, 1776], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 45⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 68154⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 29574⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 15⟩], ⟨0, 39636⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨15, 0⟩], ⟨39636, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 64⟩, ⟨0, 42⟩, ⟨0, 53⟩], ⟨0, 96672⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 19290⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨61, by decide⟩],
    22835961041601077976962162738305526986329554944⟩,
  ⟨⟨⟨![4792, 5511, 6278, 15819], 9⟩, [⟨![1181, 1181, 1352, 3486], 2⟩, ⟨![456, 660, 741, 1743], 1⟩, ⟨![558, 558, 741, 1743], 1⟩, ⟨![558, 558, 708, 1776], 1⟩, ⟨![456, 660, 708, 1776], 1⟩, ⟨![521, 660, 676, 1743], 1⟩, ⟨![488, 660, 676, 1776], 1⟩, ⟨![574, 574, 676, 1776], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 4], ![0, 5, 1, 4], ![0, 7, 4, 3], ![0, 7, 6, 4]], [
      ⟨⟨![⟨0, 2891⟩, ⟨0, 1461⟩, ⟨0, 4420⟩], ⟨0, 5557776⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨139, 0⟩, ⟨269, 0⟩, ⟨0, 0⟩], ⟨240924, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 65⟩], ⟨0, 81732⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨32, 0⟩, ⟨65, 0⟩], ⟨81732, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 139⟩, ⟨0, 205⟩, ⟨0, 139⟩], ⟨0, 297096⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨8, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨67, by decide⟩],
    22835961041601077976962162738305386248841199616⟩,
  ⟨⟨⟨![3966, 4602, 5928, 14304], 8⟩, [⟨![456, 582, 786, 1776], 1⟩, ⟨![456, 660, 708, 1776], 1⟩, ⟨![558, 558, 708, 1776], 1⟩, ⟨![558, 558, 684, 1800], 1⟩, ⟨![456, 660, 684, 1800], 1⟩, ⟨![519, 519, 786, 1776], 1⟩, ⟨![507, 507, 786, 1800], 1⟩, ⟨![456, 558, 786, 1800], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 32832⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 11718⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 13⟩], ⟨0, 27864⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩], ⟨27864, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 17⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1242⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨73, by decide⟩],
    22835961041601077976962162733693840967902167040⟩,
  ⟨⟨⟨![4116, 4892, 5488, 14304], 8⟩, [⟨![574, 574, 676, 1776], 1⟩, ⟨![456, 660, 708, 1776], 1⟩, ⟨![558, 558, 708, 1776], 1⟩, ⟨![558, 558, 684, 1800], 1⟩, ⟨![456, 660, 684, 1800], 1⟩, ⟨![488, 660, 676, 1776], 1⟩, ⟨![464, 660, 676, 1800], 1⟩, ⟨![562, 562, 676, 1800], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 4], ![0, 5, 1, 4], ![0, 7, 4, 3], ![0, 7, 6, 4]], [
      ⟨⟨![⟨0, 25⟩, ⟨0, 9⟩, ⟨0, 68⟩], ⟨0, 65484⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨59, 0⟩, ⟨0, 0⟩], ⟨58548, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 3852⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨3852, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 55⟩, ⟨0, 43⟩], ⟨0, 85320⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨79, by decide⟩],
    22835961041601077976962162733693700230413811712⟩,
  ⟨⟨⟨![4948, 5724, 7216, 18112], 10⟩, [⟨![456, 558, 786, 1800], 1⟩, ⟨![456, 660, 676, 1808], 1⟩, ⟨![456, 660, 684, 1800], 1⟩, ⟨![558, 558, 684, 1800], 1⟩, ⟨![558, 558, 676, 1808], 1⟩, ⟨![507, 507, 786, 1800], 1⟩, ⟨![550, 550, 676, 1824], 1⟩, ⟨![495, 495, 786, 1824], 1⟩, ⟨![456, 644, 676, 1824], 1⟩, ⟨![456, 534, 786, 1824], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 5, 6, 7], ![0, 8, 1, 4], ![0, 8, 6, 4], ![0, 8, 6, 7], ![0, 8, 9, 7]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 55⟩, ⟨0, 51⟩], ⟨0, 94032⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩], ⟨0, 95856⟩⟩, [0, 1, 2], [3, 5, 6]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 17⟩], ⟨0, 34656⟩⟩, [0, 1, 2], [4, 7, 8]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 30192⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 43⟩], ⟨0, 89568⟩⟩, [3, 5, 6], [4, 7, 8]⟩,
      ⟨⟨![⟨0, 2365⟩, ⟨0, 2805⟩, ⟨0, 2193⟩], ⟨0, 4367328⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 1155⟩, ⟨0, 715⟩, ⟨0, 559⟩], ⟨0, 1365024⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [2, 3, 4, 4, 5, 5], [6, 4, 4, 5, 5], [4, 4, 5, 5], [7, 6, 6], [6, 6], [8], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨88, by decide⟩],
    22835961041601077976962162731387997959191789568⟩]

theorem w150D4Packet0007_checked : w150D4Packet0007.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0007_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0007) 1679616000000 40749267 = true := by decide +kernel

def w150D4Packet0008 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3054, 3658, 4072, 10816], 6⟩, [⟨![562, 562, 676, 1800], 1⟩, ⟨![456, 660, 676, 1808], 1⟩, ⟨![558, 558, 684, 1800], 1⟩, ⟨![558, 558, 676, 1808], 1⟩, ⟨![456, 660, 684, 1800], 1⟩, ⟨![464, 660, 676, 1800], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 4]], [
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩], ⟨91800, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨2, by decide⟩],
    22835961041601077976962162731387857221703434240⟩,
  ⟨⟨⟨![4893, 5359, 7310, 18438], 10⟩, [⟨![456, 644, 676, 1824], 1⟩, ⟨![456, 611, 676, 1857], 1⟩, ⟨![1067, 1067, 1352, 3714], 2⟩, ⟨![957, 957, 1572, 3714], 2⟩, ⟨![456, 501, 786, 1857], 1⟩, ⟨![550, 550, 676, 1824], 1⟩, ⟨![495, 495, 786, 1824], 1⟩, ⟨![456, 534, 786, 1824], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 44⟩, ⟨0, 0⟩, ⟨9, 0⟩], ⟨0, 13980⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨221, 0⟩, ⟨155, 0⟩, ⟨188, 0⟩], ⟨327684, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨10, 0⟩, ⟨13, 0⟩], ⟨19788, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 10⟩, ⟨0, 13⟩], ⟨0, 19788⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨94, 0⟩], ⟨73884, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 36672⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨8, by decide⟩],
    22835961041601077976962162730235076454584942592⟩,
  ⟨⟨⟨![4809, 5107, 7298, 18786], 10⟩, [⟨![456, 456, 786, 1902], 1⟩, ⟨![456, 456, 774, 1914], 1⟩, ⟨![456, 554, 676, 1914], 1⟩, ⟨![505, 505, 676, 1914], 1⟩, ⟨![456, 611, 676, 1857], 1⟩, ⟨![1067, 1067, 1352, 3714], 2⟩, ⟨![456, 501, 786, 1857], 1⟩, ⟨![957, 957, 1572, 3714], 2⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3], ![0, 4, 6, 7], ![0, 4, 5, 7]], [
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨49, 0⟩], ⟨88674, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1698, 0⟩⟩, [0], [3, 4]⟩,
      ⟨⟨![⟨2332, 0⟩, ⟨1078, 0⟩, ⟨1519, 0⟩], ⟨2748894, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨22, 0⟩, ⟨31, 0⟩], ⟨44430, 0⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨0, 22⟩, ⟨0, 31⟩], ⟨0, 24366⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 1, 1], [2, 3, 3], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨13, by decide⟩],
    22835961041601077976962162729658615702281519104⟩,
  ⟨⟨⟨![3282, 3421, 4871, 13626], 7⟩, [⟨![456, 456, 774, 1914], 1⟩, ⟨![456, 456, 717, 1971], 1⟩, ⟨![456, 497, 676, 1971], 1⟩, ⟨![953, 953, 1352, 3942], 2⟩, ⟨![456, 554, 676, 1914], 1⟩, ⟨![505, 505, 676, 1914], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨98, 0⟩, ⟨98, 0⟩, ⟨41, 0⟩], ⟨121110, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨155, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩], ⟨121110, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨16, by decide⟩],
    22835961041601077976962162729370385326129807360⟩,
  ⟨⟨⟨![2321, 2362, 3421, 9896], 5⟩, [⟨![456, 456, 676, 2012], 1⟩, ⟨![456, 456, 717, 1971], 1⟩, ⟨![456, 497, 676, 1971], 1⟩, ⟨![953, 953, 1352, 3942], 2⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨17, by decide⟩],
    22835961041601077976962162729226270138053951488⟩,
  ⟨⟨⟨![3555, 3825, 5058, 9162], 6⟩, [⟨![660, 660, 786, 1494], 1⟩, ⟨![660, 660, 900, 1380], 1⟩, ⟨![564, 564, 900, 1572], 1⟩, ⟨![468, 660, 900, 1572], 1⟩, ⟨![621, 621, 786, 1572], 1⟩, ⟨![582, 660, 786, 1572], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 32⟩], ⟨0, 50232⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 19⟩, ⟨32, 0⟩], ⟨25152, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨20, by decide⟩],
    22835961041601076709311562648426565304758304768⟩,
  ⟨⟨⟨![3555, 4122, 6210, 11313], 7⟩, [⟨![456, 615, 900, 1629], 1⟩, ⟨![1071, 1071, 1800, 3258], 2⟩, ⟨![558, 558, 900, 1584], 1⟩, ⟨![558, 558, 855, 1629], 1⟩, ⟨![456, 660, 900, 1584], 1⟩, ⟨![456, 660, 855, 1629], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨19, 0⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨29574, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨37440, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨23, by decide⟩],
    22835961041601076709311562574639729747609780224⟩,
  ⟨⟨⟨![5973, 6786, 9240, 17601], 11⟩, [⟨![621, 621, 786, 1572], 1⟩, ⟨![456, 660, 900, 1584], 1⟩, ⟨![456, 660, 855, 1629], 1⟩, ⟨![558, 558, 855, 1629], 1⟩, ⟨![558, 558, 900, 1584], 1⟩, ⟨![582, 660, 786, 1572], 1⟩, ⟨![468, 660, 900, 1572], 1⟩, ⟨![525, 660, 786, 1629], 1⟩, ⟨![564, 564, 900, 1572], 1⟩, ⟨![1185, 1185, 1572, 3258], 2⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2], ![0, 5, 6, 1], ![0, 5, 7, 2], ![0, 8, 1, 4], ![0, 8, 6, 1], ![0, 9, 2, 3], ![0, 9, 7, 2]], [
      ⟨⟨![⟨1097, 0⟩, ⟨467, 0⟩, ⟨1428, 0⟩], ⟨2093652, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩], ⟨42228, 0⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨21, 0⟩], ⟨40104, 0⟩⟩, [0, 1, 2], [3, 5, 6]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 42⟩], ⟨0, 61578⟩⟩, [0, 1, 2], [4, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 38⟩, ⟨13, 0⟩], ⟨0, 13380⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 32⟩, ⟨0, 13⟩], ⟨0, 38163⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 4842⟩⟩, [3, 5, 6], [4, 7, 8]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨34476, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 68⟩], ⟨0, 53448⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [2, 3, 4, 4, 5, 5], [6, 4, 4, 5, 5], [4, 4, 5, 5], [7, 6, 6], [6, 6], [8], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨32, by decide⟩],
    22835961041601076709311562574639589010121424896⟩]

theorem w150D4Packet0008_checked : w150D4Packet0008.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0008_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0008) 1679616000000 57013200 = true := by decide +kernel


end Goldbach.DS7.Finite
