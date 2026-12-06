import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part002

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0027 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4346, 5848, 6964, 11642], 8⟩, [⟨![456, 676, 900, 1568], 1⟩, ⟨![660, 786, 786, 1368], 1⟩, ⟨![456, 786, 786, 1572], 1⟩, ⟨![456, 676, 896, 1572], 1⟩, ⟨![660, 676, 896, 1368], 1⟩, ⟨![456, 786, 900, 1458], 1⟩, ⟨![546, 786, 900, 1368], 1⟩, ⟨![656, 676, 900, 1368], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2], ![0, 5, 6, 1], ![0, 7, 1, 4], ![0, 7, 6, 1]], [
      ⟨⟨![⟨55, 0⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 43872⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨57, 0⟩, ⟨55, 0⟩], ⟨88032, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨80832, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨39264, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 9⟩, ⟨11, 0⟩], ⟨8832, 0⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨24, by decide⟩],
    22835960446106934597669251587521002281985114112⟩,
  ⟨⟨⟨![3458, 4276, 4936, 8930], 6⟩, [⟨![660, 676, 786, 1478], 1⟩, ⟨![566, 676, 786, 1572], 1⟩, ⟨![456, 786, 786, 1572], 1⟩, ⟨![456, 676, 896, 1572], 1⟩, ⟨![660, 786, 786, 1368], 1⟩, ⟨![660, 676, 896, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨55, 0⟩, ⟨102, 0⟩, ⟨102, 0⟩], ⟨185424, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 116472⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨27, by decide⟩],
    22835960446106934597669251587521002299163934720⟩,
  ⟨⟨⟨![2899, 4219, 4879, 9603], 6⟩, [⟨![456, 786, 786, 1572], 1⟩, ⟨![456, 729, 786, 1629], 1⟩, ⟨![509, 676, 786, 1629], 1⟩, ⟨![456, 676, 839, 1629], 1⟩, ⟨![566, 676, 786, 1572], 1⟩, ⟨![456, 676, 896, 1572], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨110, 0⟩, ⟨53, 0⟩, ⟨110, 0⟩], ⟨178278, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨53, 0⟩, ⟨110, 0⟩], ⟨152286, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨30, by decide⟩],
    22835960446106934597669251513734026004527054848⟩,
  ⟨⟨⟨![1877, 2757, 3197, 6569], 4⟩, [⟨![456, 676, 786, 1682], 1⟩, ⟨![456, 729, 786, 1629], 1⟩, ⟨![509, 676, 786, 1629], 1⟩, ⟨![456, 676, 839, 1629], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨31, by decide⟩],
    22835960446106934597669251476840537857107951616⟩,
  ⟨⟨⟨![3756, 4512, 5436, 7896], 6⟩, [⟨![660, 786, 900, 1254], 1⟩, ⟨![660, 786, 912, 1242], 1⟩, ⟨![660, 678, 912, 1350], 1⟩, ⟨![552, 786, 912, 1350], 1⟩, ⟨![660, 690, 900, 1350], 1⟩, ⟨![564, 786, 900, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 9⟩], ⟨0, 9546⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩], ⟨8760, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨34, by decide⟩],
    22835960446106933963843951916128159302662750208⟩,
  ⟨⟨⟨![6136, 7216, 9060, 13588], 10⟩, [⟨![660, 676, 900, 1364], 1⟩, ⟨![656, 676, 900, 1368], 1⟩, ⟨![546, 786, 900, 1368], 1⟩, ⟨![534, 786, 912, 1368], 1⟩, ⟨![644, 676, 912, 1368], 1⟩, ⟨![660, 676, 912, 1352], 1⟩, ⟨![552, 786, 912, 1350], 1⟩, ⟨![660, 678, 912, 1350], 1⟩, ⟨![660, 690, 900, 1350], 1⟩, ⟨![564, 786, 900, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 4, 3], ![0, 5, 6, 3], ![0, 5, 7, 6], ![0, 8, 9, 6], ![0, 8, 7, 6], ![0, 9, 2, 3], ![0, 9, 6, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨55, 0⟩], ⟨45444, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨7608, 0⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2236, 0⟩⟩, [0, 1], [5, 6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨57, 0⟩, ⟨55, 0⟩], ⟨124332, 0⟩⟩, [0, 1], [7, 8]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨63, 0⟩, ⟨0, 0⟩], ⟨78888, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1336, 0⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 1⟩], ⟨7116, 0⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 55⟩], ⟨0, 45444⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨54, 0⟩, ⟨0, 0⟩], ⟨72804, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩], ⟨8760, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 48⟩, ⟨0, 55⟩], ⟨0, 118248⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨96, 0⟩, ⟨275, 0⟩], ⟨384996, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [4, 5, 6, 6, 7, 7], [8, 6, 6, 7, 7], [6, 6, 7, 7], [9, 10, 10], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨43, by decide⟩],
    22835960446106933963843951620980254123309924352⟩,
  ⟨⟨⟨![4204, 5848, 7248, 11500], 8⟩, [⟨![456, 676, 900, 1568], 1⟩, ⟨![656, 676, 900, 1368], 1⟩, ⟨![546, 786, 900, 1368], 1⟩, ⟨![534, 786, 912, 1368], 1⟩, ⟨![644, 676, 912, 1368], 1⟩, ⟨![456, 786, 900, 1458], 1⟩, ⟨![456, 786, 912, 1446], 1⟩, ⟨![456, 676, 912, 1556], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨55, 0⟩], ⟨45444, 0⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨9, 0⟩, ⟨0, 11⟩], ⟨0, 8832⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨47, 0⟩], ⟨38904, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 10788⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 1284⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 0, 0], [0, 0], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨49, by decide⟩],
    22835960446106933963843951473406301533633511424⟩,
  ⟨⟨⟨![2580, 3084, 3996, 4740], 4⟩, [⟨![660, 786, 1014, 1140], 1⟩, ⟨![660, 786, 954, 1200], 1⟩, ⟨![660, 726, 1014, 1200], 1⟩, ⟨![600, 786, 1014, 1200], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨50, by decide⟩],
    22835960446106933646931302449366619012314759168⟩]

theorem w150D4Packet0027_checked : w150D4Packet0027.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0027_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0027) 1679616000000 94194960 = true := by decide +kernel

def w150D4Packet0028 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4356, 6066, 7800, 10578], 8⟩, [⟨![456, 786, 1014, 1344], 1⟩, ⟨![660, 786, 912, 1242], 1⟩, ⟨![558, 786, 1014, 1242], 1⟩, ⟨![558, 678, 1014, 1350], 1⟩, ⟨![660, 678, 912, 1350], 1⟩, ⟨![552, 786, 912, 1350], 1⟩, ⟨![456, 780, 1014, 1350], 1⟩, ⟨![456, 786, 1008, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 4], ![0, 5, 6, 3], ![0, 5, 7, 6], ![0, 5, 4, 3]], [
      ⟨⟨![⟨0, 18⟩, ⟨0, 17⟩, ⟨0, 36⟩], ⟨0, 58074⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2484⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 17⟩, ⟨0, 18⟩], ⟨0, 39822⟩⟩, [0, 1], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 16⟩], ⟨0, 37338⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 16⟩], ⟨0, 23976⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨306, 0⟩, ⟨289, 0⟩, ⟨288, 0⟩], ⟨658722, 0⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨153, 0⟩, ⟨136, 0⟩, ⟨144, 0⟩], ⟨322680, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [3, 3, 3], [4, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨56, by decide⟩],
    22835960446106933646931301859070808928486948864⟩,
  ⟨⟨⟨![6236, 7254, 9776, 12734], 10⟩, [⟨![660, 676, 1014, 1250], 1⟩, ⟨![660, 786, 912, 1242], 1⟩, ⟨![558, 786, 1014, 1242], 1⟩, ⟨![558, 678, 1014, 1350], 1⟩, ⟨![660, 678, 912, 1350], 1⟩, ⟨![660, 786, 954, 1200], 1⟩, ⟨![600, 786, 1014, 1200], 1⟩, ⟨![660, 726, 1014, 1200], 1⟩, ⟨![660, 676, 914, 1350], 1⟩, ⟨![560, 676, 1014, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2], ![0, 5, 6, 2], ![0, 5, 7, 6], ![0, 8, 4, 3], ![0, 8, 9, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 55⟩], ⟨0, 90906⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨51, 0⟩, ⟨55, 0⟩], ⟨126546, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨76, 0⟩, ⟨51, 0⟩, ⟨76, 0⟩], ⟨161700, 0⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 1⟩], ⟨0, 36150⟩⟩, [0, 1], [5, 6]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨102, 0⟩, ⟨187, 0⟩], ⟨331170, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨6, 0⟩, ⟨11, 0⟩], ⟨22470, 0⟩⟩, [2, 3], [4]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 21⟩, ⟨0, 11⟩], ⟨0, 32610⟩⟩, [2, 3], [5, 6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2350⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 35136⟩⟩, [5], [6]⟩]⟩,
    [[0, 1, 1, 2, 3, 3], [1, 1, 2, 3, 3], [4, 5, 6, 6], [5, 6, 6], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨63, by decide⟩],
    22835960446106933646931301859070808653609107456⟩,
  ⟨⟨⟨![6532, 8746, 11628, 16294], 12⟩, [⟨![552, 786, 912, 1350], 1⟩, ⟨![660, 676, 912, 1352], 1⟩, ⟨![558, 678, 1014, 1350], 1⟩, ⟨![558, 676, 1014, 1352], 1⟩, ⟨![660, 678, 912, 1350], 1⟩, ⟨![456, 780, 1014, 1350], 1⟩, ⟨![542, 676, 1014, 1368], 1⟩, ⟨![456, 762, 1014, 1368], 1⟩, ⟨![456, 786, 1008, 1350], 1⟩, ⟨![456, 786, 990, 1368], 1⟩, ⟨![644, 676, 912, 1368], 1⟩, ⟨![534, 786, 912, 1368], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 2, 3], ![0, 5, 6, 3], ![0, 5, 6, 7], ![0, 8, 9, 7], ![0, 8, 5, 7], ![0, 10, 1, 3], ![0, 10, 6, 3], ![0, 10, 6, 7], ![0, 10, 11, 9], ![0, 10, 9, 7]], [
      ⟨⟨![⟨935, 0⟩, ⟨918, 0⟩, ⟨917, 0⟩], ⟨2073972, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 8472⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 16680⟩⟩, [0, 1], [5, 6]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 54⟩, ⟨0, 55⟩], ⟨0, 122964⟩⟩, [0, 1], [7, 8]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 6⟩, ⟨0, 7⟩], ⟨0, 14964⟩⟩, [0, 1], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 884⟩, ⟨0, 867⟩, ⟨0, 883⟩], ⟨0, 1974726⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 340⟩, ⟨0, 289⟩, ⟨0, 337⟩], ⟨0, 722178⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 16⟩], ⟨0, 23976⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 55⟩], ⟨0, 90246⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 20⟩], ⟨0, 40986⟩⟩, [2, 3, 4], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 884⟩, ⟨0, 731⟩, ⟨0, 875⟩], ⟨0, 1860534⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨6642, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 48⟩, ⟨0, 0⟩], ⟨0, 7368⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 16⟩, ⟨0, 16⟩], ⟨0, 34344⟩⟩, [5, 6], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 2805⟩, ⟨0, 2346⟩, ⟨0, 2365⟩], ⟨0, 5549196⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 46⟩, ⟨0, 55⟩], ⟨0, 116676⟩⟩, [7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 935⟩, ⟨0, 782⟩, ⟨0, 1100⟩], ⟨0, 2133972⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 935⟩, ⟨0, 782⟩, ⟨0, 1064⟩], ⟨0, 2101140⟩⟩, [9], [11]⟩,
      ⟨⟨![⟨715, 0⟩, ⟨598, 0⟩, ⟨880, 0⟩], ⟨1667268, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3, 4, 4, 4], [1, 1, 1, 2, 2, 3, 3, 4, 4, 4], [5, 6, 7, 7, 8, 8, 9, 9, 9], [10, 7, 7, 8, 8, 9, 9, 9], [7, 7, 8, 8, 9, 9, 9], [11, 12, 12, 13, 13, 13], [12, 12, 13, 13, 13], [14, 15, 15, 15], [15, 15, 15], [16, 17], [18], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨75, by decide⟩],
    22835960446106933646931301563922903749134123008⟩,
  ⟨⟨⟨![3656, 4060, 5780, 8104], 6⟩, [⟨![660, 676, 914, 1350], 1⟩, ⟨![560, 676, 1014, 1350], 1⟩, ⟨![558, 678, 1014, 1350], 1⟩, ⟨![558, 676, 1014, 1352], 1⟩, ⟨![660, 676, 912, 1352], 1⟩, ⟨![660, 678, 912, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 50⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 79614⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨35136, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨78, by decide⟩],
    22835960446106933646931301563922903474256281600⟩,
  ⟨⟨⟨![4000, 5824, 7680, 11296], 8⟩, [⟨![456, 676, 912, 1556], 1⟩, ⟨![644, 676, 912, 1368], 1⟩, ⟨![542, 676, 1014, 1368], 1⟩, ⟨![456, 762, 1014, 1368], 1⟩, ⟨![534, 786, 912, 1368], 1⟩, ⟨![456, 786, 990, 1368], 1⟩, ⟨![456, 786, 912, 1446], 1⟩, ⟨![456, 676, 1014, 1454], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 5], ![0, 1, 5, 3], ![0, 6, 4, 5], ![0, 7, 2, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 55⟩], ⟨0, 15684⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 43⟩], ⟨0, 4740⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨39, 0⟩, ⟨0, 55⟩], ⟨0, 48876⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨43, 0⟩], ⟨0, 18516⟩⟩, [0, 1, 2], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 39⟩, ⟨55, 0⟩], ⟨23796, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨55, 0⟩], ⟨15684, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 3], [4, 2, 3], [2, 3], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨83, by decide⟩],
    22835960446106933646931301416348951159457710080⟩,
  ⟨⟨⟨![2562, 3066, 4347, 4425], 4⟩, [⟨![660, 786, 1077, 1077], 1⟩, ⟨![660, 708, 1116, 1116], 1⟩, ⟨![582, 786, 1116, 1116], 1⟩, ⟨![660, 786, 1038, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨84, by decide⟩],
    22835960446106933488474980962612805969007149056⟩,
  ⟨⟨⟨![3792, 4548, 6528, 6732], 6⟩, [⟨![660, 708, 1116, 1116], 1⟩, ⟨![660, 786, 1026, 1128], 1⟩, ⟨![660, 696, 1116, 1128], 1⟩, ⟨![570, 786, 1116, 1128], 1⟩, ⟨![582, 786, 1116, 1116], 1⟩, ⟨![660, 786, 1038, 1116], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3], ![0, 4, 5, 1]], [
      ⟨⟨![⟨13, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩], ⟨33708, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩], ⟨35028, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0010 w150MassD4Chunk0010_checked ⟨1, by decide⟩],
    22835960446106933488474978601429564534050324480⟩]

theorem w150D4Packet0028_checked : w150D4Packet0028.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0028_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0028) 1679616000000 84054024 = true := by decide +kernel


end Goldbach.DS7.Finite
