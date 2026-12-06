import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part003

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0045 : List (ChamberPacket 3) := [
  ⟨⟨⟨![6660, 7084, 10636, 11620], 10⟩, [⟨![660, 676, 1116, 1148], 1⟩, ⟨![660, 786, 1014, 1140], 1⟩, ⟨![672, 786, 1014, 1128], 1⟩, ⟨![672, 684, 1116, 1128], 1⟩, ⟨![660, 684, 1116, 1140], 1⟩, ⟨![672, 676, 1116, 1136], 1⟩, ⟨![672, 676, 1052, 1200], 1⟩, ⟨![672, 714, 1014, 1200], 1⟩, ⟨![660, 726, 1014, 1200], 1⟩, ⟨![660, 676, 1064, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 2, 3], ![0, 5, 6, 7], ![0, 5, 7, 2], ![0, 8, 1, 2], ![0, 8, 7, 2], ![0, 8, 6, 7], ![0, 8, 9, 6]], [
      ⟨⟨![⟨0, 34⟩, ⟨51, 0⟩, ⟨55, 0⟩], ⟨73416, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 4056⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 55⟩], ⟨0, 95856⟩⟩, [0, 1, 2], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 28200⟩⟩, [0, 1], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 1792⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 13452⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 15936⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨19, 0⟩], ⟨55680, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨255, 0⟩, ⟨0, 51⟩, ⟨0, 25⟩], ⟨105924, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 25⟩], ⟨0, 96036⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 400⟩, ⟨0, 153⟩, ⟨0, 75⟩], ⟨0, 451128⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [4, 2, 5, 5, 6, 6], [7, 5, 5, 6, 6], [5, 5, 6, 6], [8, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨16, by decide⟩],
    11417978904459254440008689665241982734164885504⟩,
  ⟨⟨⟨![3996, 4144, 6172, 7288], 6⟩, [⟨![660, 676, 1014, 1250], 1⟩, ⟨![672, 676, 1014, 1238], 1⟩, ⟨![672, 676, 1052, 1200], 1⟩, ⟨![672, 714, 1014, 1200], 1⟩, ⟨![660, 726, 1014, 1200], 1⟩, ⟨![660, 676, 1064, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 19⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨0, 2400⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 0⟩, ⟨6, 0⟩], ⟨0, 6456⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨19, by decide⟩],
    11417978904459254440008689074946172375459233792⟩,
  ⟨⟨⟨![5336, 5496, 8970, 8998], 8⟩, [⟨![672, 676, 1126, 1126], 1⟩, ⟨![668, 676, 1128, 1128], 1⟩, ⟨![672, 676, 1124, 1128], 1⟩, ⟨![672, 684, 1116, 1128], 1⟩, ⟨![660, 684, 1128, 1128], 1⟩, ⟨![660, 696, 1116, 1128], 1⟩, ⟨![660, 708, 1116, 1116], 1⟩, ⟨![672, 696, 1116, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 5], ![0, 1, 5, 3], ![0, 6, 4, 5], ![0, 6, 5, 3], ![0, 6, 7, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4276, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨9228, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨14172, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨11244, 0⟩⟩, [0, 1, 2], [4, 5]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 8⟩, ⟨0, 10⟩], ⟨0, 20028⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩], ⟨0, 3396⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨14604, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 2, 3, 3], [4, 2, 3, 3], [2, 3, 3], [5, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨25, by decide⟩],
    11417978904459254360780528331569257053351378944⟩,
  ⟨⟨⟨![5312, 5452, 8980, 9056], 8⟩, [⟨![660, 676, 1128, 1136], 1⟩, ⟨![660, 696, 1116, 1128], 1⟩, ⟨![672, 684, 1116, 1128], 1⟩, ⟨![660, 684, 1116, 1140], 1⟩, ⟨![672, 676, 1124, 1128], 1⟩, ⟨![660, 676, 1124, 1140], 1⟩, ⟨![668, 676, 1128, 1128], 1⟩, ⟨![660, 684, 1128, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3], ![0, 6, 1, 2], ![0, 6, 4, 2], ![0, 6, 7, 1]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 4284⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩], ⟨9648, 0⟩⟩, [0], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 9⟩, ⟨0, 6⟩], ⟨0, 14172⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨6072, 0⟩⟩, [1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩], ⟨7668, 0⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1804, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 3, 3, 3], [3, 3, 3], [0, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨31, by decide⟩],
    11417978904459254360780527150977636335940075520⟩,
  ⟨⟨⟨![3996, 4072, 6712, 6820], 6⟩, [⟨![660, 676, 1116, 1148], 1⟩, ⟨![672, 676, 1124, 1128], 1⟩, ⟨![672, 684, 1116, 1128], 1⟩, ⟨![660, 684, 1116, 1140], 1⟩, ⟨![660, 676, 1124, 1140], 1⟩, ⟨![672, 676, 1116, 1136], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 4056⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨34, by decide⟩],
    11417978904459254360780527150977636344527912960⟩,
  ⟨⟨⟨![2648, 2712, 4516, 4524], 4⟩, [⟨![660, 676, 1132, 1132], 1⟩, ⟨![668, 676, 1128, 1128], 1⟩, ⟨![660, 684, 1128, 1128], 1⟩, ⟨![660, 676, 1128, 1136], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨35, by decide⟩],
    11417978904459254321166445893845467539168100352⟩,
  ⟨⟨⟨![3996, 5202, 5334, 7068], 6⟩, [⟨![660, 900, 900, 1140], 1⟩, ⟨![672, 900, 900, 1128], 1⟩, ⟨![672, 864, 864, 1200], 1⟩, ⟨![672, 828, 900, 1200], 1⟩, ⟨![660, 870, 870, 1200], 1⟩, ⟨![660, 840, 900, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 5760⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 3960⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨38, by decide⟩],
    11417978861923959684085656932020883389687005184⟩]

theorem w150D4Packet0045_checked : w150D4Packet0045.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0045_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0045) 1679616000000 3145824 = true := by decide +kernel

def w150D4Packet0046 : List (ChamberPacket 3) := [
  ⟨⟨⟨![6660, 8130, 8514, 12696], 10⟩, [⟨![660, 786, 900, 1254], 1⟩, ⟨![660, 786, 804, 1350], 1⟩, ⟨![672, 786, 792, 1350], 1⟩, ⟨![672, 789, 789, 1350], 1⟩, ⟨![660, 795, 795, 1350], 1⟩, ⟨![672, 786, 900, 1242], 1⟩, ⟨![672, 864, 864, 1200], 1⟩, ⟨![672, 828, 900, 1200], 1⟩, ⟨![660, 870, 870, 1200], 1⟩, ⟨![660, 840, 900, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 2, 3], ![0, 5, 6, 3], ![0, 5, 6, 7], ![0, 8, 4, 3], ![0, 8, 6, 3], ![0, 8, 6, 7], ![0, 8, 9, 7]], [
      ⟨⟨![⟨0, 1⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨2484, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨7626, 0⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨35, 0⟩, ⟨3, 0⟩], ⟨42750, 0⟩⟩, [0, 1], [5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2346, 0⟩⟩, [0, 1], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨37, 0⟩, ⟨1, 0⟩], ⟨29982, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1686, 0⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨0, 12768⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 1248⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨13, 0⟩], ⟨16416, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨513, 0⟩, ⟨20, 0⟩, ⟨56, 0⟩], ⟨404700, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨10, 0⟩, ⟨28, 0⟩], ⟨45600, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨10, 0⟩, ⟨28, 0⟩], ⟨9960, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [4, 5, 6, 6, 7, 7], [8, 6, 6, 7, 7], [6, 6, 7, 7], [9, 10, 10], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨47, by decide⟩],
    11417978861923959684085656341725073030981353472⟩,
  ⟨⟨⟨![3996, 4728, 4752, 8124], 6⟩, [⟨![660, 786, 786, 1368], 1⟩, ⟨![672, 786, 786, 1356], 1⟩, ⟨![672, 786, 792, 1350], 1⟩, ⟨![672, 789, 789, 1350], 1⟩, ⟨![660, 786, 804, 1350], 1⟩, ⟨![660, 795, 795, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨2484, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 2484⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨50, by decide⟩],
    11417978861923959684085656046577167851628527616⟩,
  ⟨⟨⟨![2676, 3588, 3636, 4500], 4⟩, [⟨![672, 900, 912, 1116], 1⟩, ⟨![672, 900, 900, 1128], 1⟩, ⟨![660, 900, 912, 1128], 1⟩, ⟨![672, 888, 912, 1128], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨51, by decide⟩],
    11417978861923959050260357998497803075281027072⟩,
  ⟨⟨⟨![2652, 3588, 3624, 4536], 4⟩, [⟨![660, 900, 912, 1128], 1⟩, ⟨![660, 900, 900, 1140], 1⟩, ⟨![672, 900, 900, 1128], 1⟩, ⟨![660, 888, 912, 1140], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨52, by decide⟩],
    11417978861923959050260356817906182632747565056⟩,
  ⟨⟨⟨![3984, 5184, 5424, 7008], 6⟩, [⟨![660, 840, 900, 1200], 1⟩, ⟨![660, 900, 900, 1140], 1⟩, ⟨![672, 900, 900, 1128], 1⟩, ⟨![660, 888, 912, 1140], 1⟩, ⟨![672, 828, 900, 1200], 1⟩, ⟨![660, 828, 912, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨5, 0⟩, ⟨0, 1⟩, ⟨4, 0⟩], ⟨6060, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨4, 0⟩], ⟨2100, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨55, by decide⟩],
    11417978861923959050260356817906182641335402496⟩,
  ⟨⟨⟨![2664, 3576, 3636, 4524], 4⟩, [⟨![660, 900, 912, 1128], 1⟩, ⟨![672, 888, 912, 1128], 1⟩, ⟨![672, 900, 900, 1128], 1⟩, ⟨![660, 888, 912, 1140], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨56, by decide⟩],
    11417978861923959050260356817906182357869723648⟩,
  ⟨⟨⟨![4008, 5148, 5448, 6996], 6⟩, [⟨![672, 816, 912, 1200], 1⟩, ⟨![672, 888, 912, 1128], 1⟩, ⟨![672, 900, 900, 1128], 1⟩, ⟨![660, 888, 912, 1140], 1⟩, ⟨![672, 828, 900, 1200], 1⟩, ⟨![660, 828, 912, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 7⟩], ⟨0, 11232⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 5760⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨59, by decide⟩],
    11417978861923959050260356817906182366457561088⟩,
  ⟨⟨⟨![3984, 4854, 5424, 7338], 6⟩, [⟨![660, 786, 900, 1254], 1⟩, ⟨![660, 840, 900, 1200], 1⟩, ⟨![672, 828, 900, 1200], 1⟩, ⟨![660, 828, 912, 1200], 1⟩, ⟨![672, 786, 900, 1242], 1⟩, ⟨![660, 786, 912, 1242], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨7, 0⟩, ⟨0, 2⟩, ⟨7, 0⟩], ⟨9348, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 7⟩], ⟨0, 4728⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨62, by decide⟩],
    11417978861923959050260356227610372282629750784⟩,
  ⟨⟨⟨![4008, 4830, 5448, 7314], 6⟩, [⟨![672, 786, 912, 1230], 1⟩, ⟨![672, 816, 912, 1200], 1⟩, ⟨![672, 828, 900, 1200], 1⟩, ⟨![660, 828, 912, 1200], 1⟩, ⟨![672, 786, 900, 1242], 1⟩, ⟨![660, 786, 912, 1242], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 7⟩, ⟨0, 2⟩, ⟨0, 7⟩], ⟨0, 12660⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨6276, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨65, by decide⟩],
    11417978861923959050260356227610372007751909376⟩]

theorem w150D4Packet0046_checked : w150D4Packet0046.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0046_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0046) 1679616000000 2926368 = true := by decide +kernel


end Goldbach.DS7.Finite
