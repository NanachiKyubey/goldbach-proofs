import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part003

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0057 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4171, 4367, 4556, 8506], 6⟩, [⟨![676, 676, 676, 1572], 1⟩, ⟨![676, 676, 786, 1462], 1⟩, ⟨![676, 770, 786, 1368], 1⟩, ⟨![723, 723, 786, 1368], 1⟩, ⟨![676, 778, 778, 1368], 1⟩, ⟨![744, 744, 744, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 47⟩], ⟨42588, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨0, 47⟩, ⟨47, 0⟩], ⟨0, 42588⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨104, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨105, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨106, by decide⟩],
    2854492748223497530503848243457471886508687360⟩,
  ⟨⟨⟨![3036, 3108, 3528, 4728], 4⟩, [⟨![786, 786, 900, 1128], 1⟩, ⟨![786, 786, 828, 1200], 1⟩, ⟨![750, 750, 900, 1200], 1⟩, ⟨![714, 786, 900, 1200], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨107, by decide⟩],
    2854492748223496262853249048245738225483710464⟩,
  ⟨⟨⟨![4170, 4500, 5046, 7884], 6⟩, [⟨![676, 786, 788, 1350], 1⟩, ⟨![678, 786, 786, 1350], 1⟩, ⟨![786, 786, 786, 1242], 1⟩, ⟨![678, 678, 894, 1350], 1⟩, ⟨![676, 786, 896, 1242], 1⟩, ⟨![676, 678, 896, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨54, 0⟩, ⟨55, 0⟩], ⟨86460, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 54⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 37290⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨108, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨109, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨110, by decide⟩],
    2854492748223496262853248457949928141655900160⟩,
  ⟨⟨⟨![2874, 2982, 3252, 5292], 4⟩, [⟨![732, 732, 786, 1350], 1⟩, ⟨![678, 786, 786, 1350], 1⟩, ⟨![786, 786, 786, 1242], 1⟩, ⟨![678, 678, 894, 1350], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨111, by decide⟩],
    2854492748223496262853248457949928158834720768⟩,
  ⟨⟨⟨![7094, 7388, 8798, 12720], 10⟩, [⟨![676, 676, 900, 1348], 1⟩, ⟨![676, 676, 898, 1350], 1⟩, ⟨![676, 678, 896, 1350], 1⟩, ⟨![678, 678, 894, 1350], 1⟩, ⟨![786, 786, 828, 1200], 1⟩, ⟨![750, 750, 900, 1200], 1⟩, ⟨![714, 786, 900, 1200], 1⟩, ⟨![676, 786, 900, 1238], 1⟩, ⟨![786, 786, 786, 1242], 1⟩, ⟨![676, 786, 896, 1242], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 6], ![0, 7, 8, 9], ![0, 7, 4, 8], ![0, 7, 4, 6], ![0, 8, 2, 3], ![0, 8, 9, 2]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2252, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨56, 0⟩, ⟨55, 0⟩], ⟨124536, 0⟩⟩, [0], [2, 3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2928, 0⟩⟩, [0], [5, 6]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨19, 0⟩, ⟨0, 55⟩], ⟨0, 73836⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 1⟩, ⟨0, 38⟩], ⟨0, 60564⟩⟩, [1], [5, 6]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩], ⟨88032, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1576, 0⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 2⟩, ⟨0, 55⟩], ⟨0, 88032⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩], ⟨73836, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨110, 0⟩, ⟨55, 0⟩], ⟨88032, 0⟩⟩, [5], [6]⟩]⟩,
    [[0, 1, 1, 1, 2, 2], [3, 3, 3, 4, 4], [5, 6, 7, 7], [8, 7, 7], [7, 7], [9], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨112, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨113, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨114, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨115, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨116, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨117, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨118, by decide⟩],
    2854492748223496262853248457949927866778058752⟩,
  ⟨⟨⟨![4060, 4390, 5046, 8104], 6⟩, [⟨![676, 786, 788, 1350], 1⟩, ⟨![676, 678, 896, 1350], 1⟩, ⟨![678, 678, 894, 1350], 1⟩, ⟨![676, 676, 896, 1352], 1⟩, ⟨![676, 786, 786, 1352], 1⟩, ⟨![678, 786, 786, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 54⟩, ⟨0, 55⟩], ⟨0, 86460⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨54, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨37290, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨119, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨120, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨121, by decide⟩],
    2854492748223496262853248162802022962303074304⟩,
  ⟨⟨⟨![5515, 5827, 6600, 10858], 8⟩, [⟨![732, 732, 786, 1350], 1⟩, ⟨![676, 786, 786, 1352], 1⟩, ⟨![678, 678, 894, 1350], 1⟩, ⟨![676, 676, 896, 1352], 1⟩, ⟨![678, 786, 786, 1350], 1⟩, ⟨![676, 770, 786, 1368], 1⟩, ⟨![676, 676, 880, 1368], 1⟩, ⟨![723, 723, 786, 1368], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 6, 3], ![0, 5, 1, 3], ![0, 5, 7, 6]], [
      ⟨⟨![⟨54, 0⟩, ⟨56, 0⟩, ⟨55, 0⟩], ⟨123750, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 27⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 62268⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 8268⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨1045, 0⟩, ⟨1540, 0⟩, ⟨1316, 0⟩], ⟨2926596, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 56412⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 1, 1, 2], [1, 1, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨122, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨123, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨124, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨125, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨126, by decide⟩],
    2854492748223496262853248162802022979481894912⟩,
  ⟨⟨⟨![2706, 2708, 3584, 5402], 4⟩, [⟨![676, 676, 898, 1350], 1⟩, ⟨![676, 678, 896, 1350], 1⟩, ⟨![678, 678, 894, 1350], 1⟩, ⟨![676, 676, 896, 1352], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨127, by decide⟩],
    2854492748223496262853248162802022687425232896⟩,
  ⟨⟨⟨![2751, 2845, 3238, 5566], 4⟩, [⟨![676, 676, 786, 1462], 1⟩, ⟨![676, 770, 786, 1368], 1⟩, ⟨![723, 723, 786, 1368], 1⟩, ⟨![676, 676, 880, 1368], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨128, by decide⟩],
    2854492748223496262853248015228070389805481984⟩,
  ⟨⟨⟨![3126, 3138, 3636, 4500], 4⟩, [⟨![786, 786, 912, 1116], 1⟩, ⟨![786, 786, 900, 1128], 1⟩, ⟨![780, 780, 912, 1128], 1⟩, ⟨![774, 786, 912, 1128], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨129, by decide⟩],
    2854492748223495629027950114722658194543411200⟩]

theorem w150D4Packet0057_checked : w150D4Packet0057.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0057_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0057) 1679616000000 30832296 = true := by decide +kernel

def w150D4Packet0058 : List (ChamberPacket 3) := [
  ⟨⟨⟨![5250, 5418, 6348, 8184], 7⟩, [⟨![786, 786, 900, 1128], 1⟩, ⟨![750, 750, 900, 1200], 1⟩, ⟨![744, 744, 912, 1200], 1⟩, ⟨![702, 786, 912, 1200], 1⟩, ⟨![714, 786, 900, 1200], 1⟩, ⟨![780, 780, 912, 1128], 1⟩, ⟨![774, 786, 912, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 2, 3], ![0, 5, 6, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 7⟩], ⟨0, 6300⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩], ⟨7872, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨13, 0⟩, ⟨7, 0⟩], ⟨17304, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 1, 1], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨130, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨131, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨132, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨133, by decide⟩],
    2854492748223495629027948934131037477132107776⟩,
  ⟨⟨⟨![5614, 5990, 7248, 9948], 8⟩, [⟨![676, 676, 900, 1348], 1⟩, ⟨![750, 750, 900, 1200], 1⟩, ⟨![714, 786, 900, 1200], 1⟩, ⟨![702, 786, 912, 1200], 1⟩, ⟨![744, 744, 912, 1200], 1⟩, ⟨![676, 786, 900, 1238], 1⟩, ⟨![676, 786, 912, 1226], 1⟩, ⟨![676, 676, 912, 1336], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨7, 0⟩], ⟨6300, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨19, 0⟩, ⟨0, 55⟩], ⟨0, 73836⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨34, 0⟩], ⟨26544, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 7644⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨55, 0⟩], ⟨45444, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨28392, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨134, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨135, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨136, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨137, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨138, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨139, by decide⟩],
    2854492748223495629027948343835227118426456064⟩,
  ⟨⟨⟨![2991, 3093, 3954, 4362], 4⟩, [⟨![786, 786, 1014, 1014], 1⟩, ⟨![786, 786, 912, 1116], 1⟩, ⟨![735, 735, 1014, 1116], 1⟩, ⟨![684, 786, 1014, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨140, by decide⟩],
    2854492748223495312115302418848549255324434432⟩,
  ⟨⟨⟨![6516, 6956, 8816, 10112], 9⟩, [⟨![676, 786, 1014, 1124], 1⟩, ⟨![780, 780, 912, 1128], 1⟩, ⟨![676, 786, 1010, 1128], 1⟩, ⟨![676, 782, 1014, 1128], 1⟩, ⟨![774, 786, 912, 1128], 1⟩, ⟨![729, 729, 1014, 1128], 1⟩, ⟨![786, 786, 912, 1116], 1⟩, ⟨![735, 735, 1014, 1116], 1⟩, ⟨![684, 786, 1014, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 1, 3, 5], ![0, 6, 1, 4], ![0, 6, 7, 8], ![0, 6, 1, 5], ![0, 6, 7, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨52, 0⟩, ⟨0, 0⟩], ⟨42900, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨52, 0⟩], ⟨87204, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨49, 0⟩], ⟨124248, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2476, 0⟩⟩, [0, 1, 2], [4]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨53, 0⟩, ⟨55, 0⟩], ⟨135960, 0⟩⟩, [0, 1, 2], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨1, 0⟩], ⟨0, 12348⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨55, 0⟩], ⟨130332, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 51⟩, ⟨55, 0⟩], ⟨50160, 0⟩⟩, [3], [5, 6]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 59⟩, ⟨0, 55⟩], ⟨0, 136620⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨969, 0⟩, ⟨901, 0⟩, ⟨1045, 0⟩], ⟨2422860, 0⟩⟩, [5], [6]⟩]⟩,
    [[0, 1, 2, 3, 4, 4], [5, 2, 3, 4, 4], [2, 3, 4, 4], [6, 7, 7], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨141, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨142, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨143, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨144, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨145, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨146, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨147, by decide⟩],
    2854492748223495312115300057665307820367609856⟩,
  ⟨⟨⟨![7126, 7582, 9652, 11640], 10⟩, [⟨![780, 780, 912, 1128], 1⟩, ⟨![744, 744, 912, 1200], 1⟩, ⟨![676, 786, 938, 1200], 1⟩, ⟨![702, 786, 912, 1200], 1⟩, ⟨![676, 710, 1014, 1200], 1⟩, ⟨![693, 693, 1014, 1200], 1⟩, ⟨![676, 782, 1014, 1128], 1⟩, ⟨![729, 729, 1014, 1128], 1⟩, ⟨![676, 786, 1010, 1128], 1⟩, ⟨![774, 786, 912, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 5], ![0, 1, 2, 4], ![0, 6, 4, 5], ![0, 6, 7, 5], ![0, 8, 2, 4], ![0, 8, 6, 4], ![0, 8, 2, 3], ![0, 8, 9, 3]], [
      ⟨⟨![⟨17, 0⟩, ⟨0, 17⟩, ⟨31, 0⟩], ⟨28272, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨55, 0⟩], ⟨50160, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨29, 0⟩], ⟨52968, 0⟩⟩, [0, 1, 2], [3, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨25116, 0⟩⟩, [0, 1, 2], [5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨13, 0⟩, ⟨1, 0⟩], ⟨11832, 0⟩⟩, [0, 1, 2], [7, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 1⟩], ⟨0, 912⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨1513, 0⟩, ⟨289, 0⟩, ⟨1537, 0⟩], ⟨2807304, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 52⟩], ⟨0, 87204⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 1⟩], ⟨12348, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨467, 0⟩, ⟨26, 0⟩, ⟨494, 0⟩], ⟨835068, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨52, 0⟩, ⟨0, 0⟩], ⟨42900, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨637, 0⟩, ⟨13, 0⟩], ⟨546936, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 3, 3, 4, 4], [5, 2, 2, 3, 3, 4, 4], [2, 2, 3, 3, 4, 4], [6, 7, 7, 8, 8], [7, 7, 8, 8], [9, 10, 10], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨148, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨149, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨150, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨151, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨152, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨153, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨154, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨155, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨156, by decide⟩],
    2854492748223495312115298877073687102956306432⟩,
  ⟨⟨⟨![5519, 5857, 7628, 9796], 8⟩, [⟨![676, 676, 912, 1336], 1⟩, ⟨![744, 744, 912, 1200], 1⟩, ⟨![676, 710, 1014, 1200], 1⟩, ⟨![693, 693, 1014, 1200], 1⟩, ⟨![676, 786, 938, 1200], 1⟩, ⟨![702, 786, 912, 1200], 1⟩, ⟨![676, 786, 912, 1226], 1⟩, ⟨![676, 676, 1014, 1234], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 5], ![0, 1, 4, 2], ![0, 6, 4, 5], ![0, 7, 2, 3]], [
      ⟨⟨![⟨0, 17⟩, ⟨17, 0⟩, ⟨0, 31⟩], ⟨0, 28272⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 1⟩], ⟨0, 912⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨13, 0⟩, ⟨0, 55⟩], ⟨0, 78552⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 3144⟩⟩, [0, 1, 2], [4]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨55, 0⟩], ⟨50160, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨55, 0⟩], ⟨15684, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 3], [4, 2, 3], [2, 3], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨157, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨158, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨159, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨160, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨161, by decide⟩],
    2854492748223495312115298286777876744250654720⟩,
  ⟨⟨⟨![4182, 4520, 6351, 6547], 6⟩, [⟨![676, 786, 1069, 1069], 1⟩, ⟨![786, 786, 1014, 1014], 1⟩, ⟨![684, 684, 1116, 1116], 1⟩, ⟨![684, 786, 1014, 1116], 1⟩, ⟨![676, 692, 1116, 1116], 1⟩, ⟨![676, 786, 1022, 1116], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 55⟩, ⟨0, 8⟩, ⟨0, 8⟩], ⟨0, 52020⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 4⟩, ⟨0, 8⟩], ⟨0, 48876⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨162, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨163, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨164, by decide⟩],
    2854492748223495153658977390319874059648696320⟩]

theorem w150D4Packet0058_checked : w150D4Packet0058.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0058_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0058) 1679616000000 28699512 = true := by decide +kernel


end Goldbach.DS7.Finite
