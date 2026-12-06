import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part003

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0043 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3996, 4066, 4086, 9452], 6⟩, [⟨![660, 676, 676, 1588], 1⟩, ⟨![672, 676, 676, 1576], 1⟩, ⟨![672, 676, 680, 1572], 1⟩, ⟨![672, 678, 678, 1572], 1⟩, ⟨![660, 676, 692, 1572], 1⟩, ⟨![660, 684, 684, 1572], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨3396, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨0, 3396⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨161, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨162, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨163, by decide⟩],
    11417978904459256816853563986367466410168287232⟩,
  ⟨⟨⟨![3996, 4512, 5196, 7896], 6⟩, [⟨![660, 786, 900, 1254], 1⟩, ⟨![672, 786, 900, 1242], 1⟩, ⟨![672, 786, 792, 1350], 1⟩, ⟨![672, 678, 900, 1350], 1⟩, ⟨![660, 786, 804, 1350], 1⟩, ⟨![660, 690, 900, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 9⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 7626⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 6726⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨164, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨165, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨166, by decide⟩],
    11417978904459255549202964274646898959952379904⟩,
  ⟨⟨⟨![6660, 7216, 8560, 13564], 10⟩, [⟨![660, 676, 900, 1364], 1⟩, ⟨![672, 786, 786, 1356], 1⟩, ⟨![660, 786, 786, 1368], 1⟩, ⟨![660, 676, 896, 1368], 1⟩, ⟨![672, 676, 896, 1356], 1⟩, ⟨![672, 676, 900, 1352], 1⟩, ⟨![672, 786, 792, 1350], 1⟩, ⟨![672, 678, 900, 1350], 1⟩, ⟨![660, 786, 804, 1350], 1⟩, ⟨![660, 690, 900, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 1, 4], ![0, 5, 6, 7], ![0, 5, 6, 1], ![0, 8, 1, 2], ![0, 8, 6, 1], ![0, 8, 6, 7], ![0, 8, 9, 7]], [
      ⟨⟨![⟨55, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨32244, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5388, 0⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨57, 0⟩, ⟨55, 0⟩], ⟨88032, 0⟩⟩, [0, 1, 2], [4, 5, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩], ⟨15504, 0⟩⟩, [0, 1], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1576, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨0, 32244⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨8796, 0⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 54⟩, ⟨0, 55⟩], ⟨0, 86004⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨96, 0⟩, ⟨110, 0⟩], ⟨272796, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨48, 0⟩, ⟨55, 0⟩], ⟨118248, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨48, 0⟩, ⟨55, 0⟩], ⟨76668, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [4, 2, 5, 5, 6, 6], [7, 5, 5, 6, 6], [5, 5, 6, 6], [8, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨167, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨168, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨169, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨170, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨171, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨172, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨173, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨174, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨175, by decide⟩],
    11417978904459255549202963979498993780599554048⟩,
  ⟨⟨⟨![4008, 4374, 5034, 8184], 6⟩, [⟨![672, 774, 786, 1368], 1⟩, ⟨![672, 676, 884, 1368], 1⟩, ⟨![660, 676, 896, 1368], 1⟩, ⟨![672, 676, 896, 1356], 1⟩, ⟨![672, 786, 786, 1356], 1⟩, ⟨![660, 786, 786, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨49, 0⟩], ⟨81084, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 6⟩], ⟨0, 41676⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨176, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨177, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨178, by decide⟩],
    11417978904459255549202963979498993797778374656⟩,
  ⟨⟨⟨![3996, 4264, 4924, 8416], 6⟩, [⟨![660, 676, 786, 1478], 1⟩, ⟨![672, 676, 786, 1466], 1⟩, ⟨![672, 774, 786, 1368], 1⟩, ⟨![672, 676, 884, 1368], 1⟩, ⟨![660, 786, 786, 1368], 1⟩, ⟨![660, 676, 896, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 49⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨0, 23568⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩], ⟨27624, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨179, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨180, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨181, by decide⟩],
    11417978904459255549202963831925041208101961728⟩,
  ⟨⟨⟨![3984, 4404, 5424, 7788], 6⟩, [⟨![660, 786, 900, 1254], 1⟩, ⟨![660, 690, 900, 1350], 1⟩, ⟨![672, 678, 900, 1350], 1⟩, ⟨![660, 678, 912, 1350], 1⟩, ⟨![672, 786, 900, 1242], 1⟩, ⟨![660, 786, 912, 1242], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨9, 0⟩, ⟨1, 0⟩, ⟨9, 0⟩], ⟨14826, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 9⟩], ⟨0, 8886⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨182, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨183, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨184, by decide⟩],
    11417978904459254915377664160532198211600777216⟩,
  ⟨⟨⟨![5342, 5742, 7262, 10454], 8⟩, [⟨![672, 676, 912, 1340], 1⟩, ⟨![672, 786, 900, 1242], 1⟩, ⟨![660, 786, 912, 1242], 1⟩, ⟨![660, 678, 912, 1350], 1⟩, ⟨![672, 678, 900, 1350], 1⟩, ⟨![672, 786, 912, 1230], 1⟩, ⟨![672, 676, 902, 1350], 1⟩, ⟨![662, 676, 912, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2], ![0, 6, 7, 3], ![0, 6, 4, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 6⟩, ⟨0, 55⟩], ⟨0, 54888⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨6, 0⟩, ⟨55, 0⟩], ⟨91176, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 6⟩, ⟨0, 1⟩], ⟨0, 5640⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 12⟩, ⟨0, 11⟩], ⟨0, 25536⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨4728, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 2], [1, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨185, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨186, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨187, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨188, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨189, by decide⟩],
    11417978904459254915377664160532197936722935808⟩,
  ⟨⟨⟨![3984, 4074, 5424, 8118], 6⟩, [⟨![660, 676, 900, 1364], 1⟩, ⟨![660, 690, 900, 1350], 1⟩, ⟨![672, 678, 900, 1350], 1⟩, ⟨![660, 678, 912, 1350], 1⟩, ⟨![672, 676, 900, 1352], 1⟩, ⟨![660, 676, 912, 1352], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 6⟩, ⟨1, 0⟩], ⟨0, 2496⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 1⟩], ⟨3156, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨190, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨191, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨192, by decide⟩],
    11417978904459254915377663865384293032247951360⟩]

theorem w150D4Packet0043_checked : w150D4Packet0043.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0043_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0043) 1679616000000 5998800 = true := by decide +kernel

def w150D4Packet0044 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3998, 4060, 5438, 8104], 6⟩, [⟨![672, 676, 902, 1350], 1⟩, ⟨![662, 676, 912, 1350], 1⟩, ⟨![660, 676, 912, 1352], 1⟩, ⟨![660, 678, 912, 1350], 1⟩, ⟨![672, 676, 900, 1352], 1⟩, ⟨![672, 678, 900, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 6⟩], ⟨0, 8772⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨4728, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨193, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨194, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨195, by decide⟩],
    11417978904459254915377663865384292757370109952⟩,
  ⟨⟨⟨![3996, 4584, 5952, 7068], 6⟩, [⟨![660, 786, 1014, 1140], 1⟩, ⟨![672, 786, 1014, 1128], 1⟩, ⟨![672, 786, 942, 1200], 1⟩, ⟨![672, 714, 1014, 1200], 1⟩, ⟨![660, 786, 954, 1200], 1⟩, ⟨![660, 726, 1014, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 5760⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 4746⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨196, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨197, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨198, by decide⟩],
    11417978904459254598465014693770657921252786176⟩,
  ⟨⟨⟨![7982, 8642, 11426, 15150], 12⟩, [⟨![672, 676, 912, 1340], 1⟩, ⟨![660, 786, 954, 1200], 1⟩, ⟨![672, 786, 942, 1200], 1⟩, ⟨![672, 714, 1014, 1200], 1⟩, ⟨![660, 726, 1014, 1200], 1⟩, ⟨![662, 676, 912, 1350], 1⟩, ⟨![660, 678, 912, 1350], 1⟩, ⟨![660, 676, 914, 1350], 1⟩, ⟨![660, 786, 912, 1242], 1⟩, ⟨![672, 786, 912, 1230], 1⟩, ⟨![660, 676, 1014, 1250], 1⟩, ⟨![672, 676, 1014, 1238], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 7], ![0, 8, 1, 2], ![0, 8, 9, 2], ![0, 8, 1, 4], ![0, 8, 6, 7], ![0, 8, 10, 4], ![0, 8, 10, 7], ![0, 10, 4, 3], ![0, 10, 11, 3]], [
      ⟨⟨![⟨0, 401⟩, ⟨0, 51⟩, ⟨19, 0⟩], ⟨0, 286620⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2260⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨3, 0⟩, ⟨0, 11⟩], ⟨0, 15396⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 30300⟩⟩, [0, 1], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨19, 0⟩], ⟨0, 51420⟩⟩, [0, 1], [9, 10]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨12, 0⟩, ⟨11, 0⟩], ⟨25536, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨10200, 0⟩⟩, [2], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨56, 0⟩], ⟨119820, 0⟩⟩, [2], [9, 10]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨6, 0⟩, ⟨0, 22⟩], ⟨20952, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨0, 41016⟩⟩, [3, 4], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨55, 0⟩], ⟨15684, 0⟩⟩, [3, 4], [9, 10]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨0, 46488⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 935⟩, ⟨0, 102⟩, ⟨0, 60⟩], ⟨0, 751992⟩⟩, [5], [7]⟩,
      ⟨⟨![⟨0, 2090⟩, ⟨0, 228⟩, ⟨0, 165⟩], ⟨0, 1709088⟩⟩, [5], [8]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨13248, 0⟩⟩, [5, 6, 7, 8], [9, 10]⟩,
      ⟨⟨![⟨935, 0⟩, ⟨102, 0⟩, ⟨210, 0⟩], ⟨888792, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨6, 0⟩, ⟨330, 0⟩], ⟨341976, 0⟩⟩, [6], [8]⟩,
      ⟨⟨![⟨0, 935⟩, ⟨0, 102⟩, ⟨0, 110⟩], ⟨0, 797592⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨323, 0⟩, ⟨0, 102⟩, ⟨38, 0⟩], ⟨182760, 0⟩⟩, [9], [10]⟩]⟩,
    [[0, 1, 2, 2, 3, 3, 3, 3, 4, 4], [1, 2, 2, 3, 3, 3, 3, 4, 4], [5, 5, 6, 6, 6, 6, 7, 7], [8, 9, 9, 9, 9, 10, 10], [9, 9, 9, 9, 10, 10], [11, 12, 13, 14, 14], [15, 16, 14, 14], [17, 14, 14], [14, 14], [18], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨199, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨200, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨201, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨202, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨203, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨204, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨205, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨206, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨207, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨208, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨209, by decide⟩],
    11417978904459254598465014103474847562547134464⟩,
  ⟨⟨⟨![2642, 2706, 3650, 5402], 4⟩, [⟨![660, 676, 912, 1352], 1⟩, ⟨![662, 676, 912, 1350], 1⟩, ⟨![660, 678, 912, 1350], 1⟩, ⟨![660, 676, 914, 1350], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨210, by decide⟩],
    11417978904459254598465013808326942383194308608⟩,
  ⟨⟨⟨![3996, 4548, 6444, 6612], 6⟩, [⟨![660, 786, 1077, 1077], 1⟩, ⟨![672, 786, 1071, 1071], 1⟩, ⟨![672, 696, 1116, 1116], 1⟩, ⟨![672, 786, 1026, 1116], 1⟩, ⟨![660, 708, 1116, 1116], 1⟩, ⟨![660, 786, 1038, 1116], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 18672⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 17100⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨211, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨212, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨213, by decide⟩],
    11417978904459254440008693207016844877945176064⟩,
  ⟨⟨⟨![5328, 5928, 8568, 8976], 8⟩, [⟨![660, 708, 1116, 1116], 1⟩, ⟨![672, 786, 1014, 1128], 1⟩, ⟨![660, 696, 1116, 1128], 1⟩, ⟨![672, 684, 1116, 1128], 1⟩, ⟨![660, 786, 1026, 1128], 1⟩, ⟨![672, 696, 1116, 1116], 1⟩, ⟨![672, 786, 1026, 1116], 1⟩, ⟨![660, 786, 1038, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 3], ![0, 5, 6, 1], ![0, 7, 1, 4], ![0, 7, 6, 1]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 13452⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3144, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩], ⟨33708, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨39996, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 7164⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨214, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨4, by decide⟩],
    11417978904459254440008690845833603442988351488⟩,
  ⟨⟨⟨![3984, 4422, 6402, 6792], 6⟩, [⟨![660, 786, 1026, 1128], 1⟩, ⟨![660, 696, 1116, 1128], 1⟩, ⟨![672, 684, 1116, 1128], 1⟩, ⟨![660, 684, 1116, 1140], 1⟩, ⟨![660, 786, 1014, 1140], 1⟩, ⟨![672, 786, 1014, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 29232⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨12792, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨7, by decide⟩],
    11417978904459254440008689665241982725577048064⟩]

theorem w150D4Packet0044_checked : w150D4Packet0044.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0044_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0044) 1679616000000 6331776 = true := by decide +kernel


end Goldbach.DS7.Finite
