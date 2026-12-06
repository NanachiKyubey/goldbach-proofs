import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part003

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0051 : List (ChamberPacket 3) := [
  ⟨⟨⟨![5398, 5742, 7190, 10470], 8⟩, [⟨![676, 676, 900, 1348], 1⟩, ⟨![672, 786, 900, 1242], 1⟩, ⟨![676, 786, 896, 1242], 1⟩, ⟨![676, 678, 896, 1350], 1⟩, ⟨![672, 678, 900, 1350], 1⟩, ⟨![676, 786, 900, 1238], 1⟩, ⟨![676, 676, 898, 1350], 1⟩, ⟨![674, 676, 900, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2], ![0, 6, 4, 3], ![0, 6, 7, 4]], [
      ⟨⟨![⟨0, 55⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 39432⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨2, 0⟩, ⟨55, 0⟩], ⟨88032, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2928⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 56⟩, ⟨0, 55⟩], ⟨0, 124536⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 2], [1, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨175, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨176, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨177, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨178, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨179, by decide⟩],
    5708988133635416024969820396848918139543552000⟩,
  ⟨⟨⟨![6064, 6528, 7640, 12168], 9⟩, [⟨![672, 786, 792, 1350], 1⟩, ⟨![672, 786, 786, 1356], 1⟩, ⟨![676, 676, 896, 1352], 1⟩, ⟨![672, 676, 896, 1356], 1⟩, ⟨![676, 786, 786, 1352], 1⟩, ⟨![672, 676, 900, 1352], 1⟩, ⟨![676, 678, 896, 1350], 1⟩, ⟨![672, 678, 900, 1350], 1⟩, ⟨![676, 786, 788, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 6, 2], ![0, 5, 7, 6], ![0, 8, 4, 2], ![0, 8, 6, 2], ![0, 5, 2, 3]], [
      ⟨⟨![⟨55, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨38532, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨18, 0⟩, ⟨19, 0⟩], ⟨29868, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨52, 0⟩, ⟨55, 0⟩], ⟨84432, 0⟩⟩, [0, 1], [6]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨54, 0⟩, ⟨55, 0⟩], ⟨104820, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨16680, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 54⟩, ⟨0, 55⟩], ⟨0, 122964⟩⟩, [2, 3], [6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨54, 0⟩, ⟨55, 0⟩], ⟨122964, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 38532⟩⟩, [4, 5], [6]⟩]⟩,
    [[0, 1, 1, 2, 2, 3], [1, 1, 2, 2, 3], [4, 5, 5, 6], [5, 5, 6], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨180, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨181, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨182, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨183, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨184, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨185, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨186, by decide⟩],
    5708988133635416024969820101701013235068567552⟩,
  ⟨⟨⟨![5392, 5820, 6700, 10888], 8⟩, [⟨![676, 770, 786, 1368], 1⟩, ⟨![672, 786, 786, 1356], 1⟩, ⟨![676, 786, 786, 1352], 1⟩, ⟨![676, 676, 896, 1352], 1⟩, ⟨![672, 676, 896, 1356], 1⟩, ⟨![676, 676, 880, 1368], 1⟩, ⟨![672, 676, 884, 1368], 1⟩, ⟨![672, 774, 786, 1368], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 6, 4], ![0, 7, 1, 4]], [
      ⟨⟨![⟨0, 220⟩, ⟨0, 55⟩, ⟨0, 47⟩], ⟨0, 228012⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 47⟩], ⟨0, 79292⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4260⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 30232⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨49, 0⟩], ⟨118044, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [2, 3, 3], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨187, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨188, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨189, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨190, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨191, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨192, by decide⟩],
    5708988133635416024969820101701013252247388160⟩,
  ⟨⟨⟨![4046, 4060, 5390, 8104], 6⟩, [⟨![676, 676, 898, 1350], 1⟩, ⟨![672, 676, 900, 1352], 1⟩, ⟨![676, 678, 896, 1350], 1⟩, ⟨![676, 676, 896, 1352], 1⟩, ⟨![672, 678, 900, 1350], 1⟩, ⟨![674, 676, 900, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3824, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2472, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨193, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨194, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨195, by decide⟩],
    5708988133635416024969820101701012960190726144⟩,
  ⟨⟨⟨![4044, 4248, 4908, 8400], 6⟩, [⟨![676, 676, 786, 1462], 1⟩, ⟨![672, 676, 786, 1466], 1⟩, ⟨![672, 774, 786, 1368], 1⟩, ⟨![672, 676, 884, 1368], 1⟩, ⟨![676, 770, 786, 1368], 1⟩, ⟨![676, 676, 880, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨49, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨36048, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 34696⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨196, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨197, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨198, by decide⟩],
    5708988133635416024969819954127060662570975232⟩,
  ⟨⟨⟨![6738, 7202, 9050, 13010], 10⟩, [⟨![676, 676, 900, 1348], 1⟩, ⟨![674, 676, 900, 1350], 1⟩, ⟨![672, 678, 900, 1350], 1⟩, ⟨![672, 676, 902, 1350], 1⟩, ⟨![672, 786, 900, 1242], 1⟩, ⟨![672, 676, 912, 1340], 1⟩, ⟨![672, 786, 912, 1230], 1⟩, ⟨![676, 676, 912, 1336], 1⟩, ⟨![676, 786, 912, 1226], 1⟩, ⟨![676, 786, 900, 1238], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3], ![0, 4, 5, 6], ![0, 7, 6, 8], ![0, 7, 5, 6], ![0, 4, 6, 8], ![0, 4, 9, 8]], [
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3828, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨7, 0⟩], ⟨14412, 0⟩⟩, [0], [4, 5]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨56, 0⟩, ⟨55, 0⟩], ⟨124536, 0⟩⟩, [0], [6, 7]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨2, 0⟩, ⟨110, 0⟩], ⟨137532, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨2, 0⟩, ⟨20, 0⟩], ⟨56532, 0⟩⟩, [1], [3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2928, 0⟩⟩, [1, 2, 3], [4, 5]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨38532, 0⟩⟩, [1, 2, 3], [6, 7]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨6, 0⟩, ⟨55, 0⟩], ⟨165096, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 38532⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 55⟩], ⟨0, 45444⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨6, 0⟩, ⟨0, 55⟩], ⟨66096, 0⟩⟩, [6], [7]⟩]⟩,
    [[0, 0, 0, 1, 1, 2, 2], [3, 4, 5, 5, 6, 6], [7, 5, 5, 6, 6], [5, 5, 6, 6], [8, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨199, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨200, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨201, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨202, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨203, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨204, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨205, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨206, by decide⟩],
    5708988133635415391144520282734217391191949312⟩,
  ⟨⟨⟨![2690, 2706, 3602, 5402], 4⟩, [⟨![672, 676, 900, 1352], 1⟩, ⟨![674, 676, 900, 1350], 1⟩, ⟨![672, 678, 900, 1350], 1⟩, ⟨![672, 676, 902, 1350], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨207, by decide⟩],
    5708988133635415391144519987586312211839123456⟩,
  ⟨⟨⟨![2700, 3140, 4052, 4508], 4⟩, [⟨![676, 786, 1014, 1124], 1⟩, ⟨![672, 786, 1014, 1128], 1⟩, ⟨![676, 786, 1010, 1128], 1⟩, ⟨![676, 782, 1014, 1128], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨208, by decide⟩],
    5708988133635415074231871996564298093133103104⟩]

theorem w150D4Packet0051_checked : w150D4Packet0051.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0051_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0051) 1679616000000 1156416 = true := by decide +kernel

def w150D4Packet0052 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4720, 5350, 6946, 8184], 7⟩, [⟨![672, 786, 1014, 1128], 1⟩, ⟨![672, 786, 942, 1200], 1⟩, ⟨![676, 710, 1014, 1200], 1⟩, ⟨![672, 714, 1014, 1200], 1⟩, ⟨![676, 786, 938, 1200], 1⟩, ⟨![676, 786, 1010, 1128], 1⟩, ⟨![676, 782, 1014, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 4, 2], ![0, 5, 6, 2]], [
      ⟨⟨![⟨19, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨13554, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨14568, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨1, 0⟩, ⟨19, 0⟩], ⟨32820, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 1, 1], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨209, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨210, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨211, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨212, by decide⟩],
    5708988133635415074231870815972677375721799680⟩,
  ⟨⟨⟨![6740, 7272, 9584, 12404], 10⟩, [⟨![676, 676, 912, 1336], 1⟩, ⟨![672, 786, 942, 1200], 1⟩, ⟨![676, 710, 1014, 1200], 1⟩, ⟨![672, 714, 1014, 1200], 1⟩, ⟨![676, 786, 938, 1200], 1⟩, ⟨![676, 676, 1014, 1234], 1⟩, ⟨![672, 676, 1014, 1238], 1⟩, ⟨![672, 786, 912, 1230], 1⟩, ⟨![676, 786, 912, 1226], 1⟩, ⟨![672, 676, 912, 1340], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 2, 3], ![0, 5, 6, 3], ![0, 7, 1, 4], ![0, 7, 8, 4], ![0, 9, 1, 3], ![0, 9, 6, 3], ![0, 9, 7, 1]], [
      ⟨⟨![⟨75, 0⟩, ⟨3, 0⟩, ⟨0, 1⟩], ⟨51816, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 3144⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨13, 0⟩, ⟨0, 55⟩], ⟨0, 78552⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 25248⟩⟩, [0, 1], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 14196⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 55⟩], ⟨0, 15684⟩⟩, [2, 3, 7], [4, 5, 8]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 36300⟩⟩, [2, 3], [6, 7, 8]⟩,
      ⟨⟨![⟨715, 0⟩, ⟨26, 0⟩, ⟨0, 110⟩], ⟨400596, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 38532⟩⟩, [4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨19, 0⟩], ⟨0, 17148⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 11⟩], ⟨0, 8004⟩⟩, [6], [8]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3], [1, 1, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 6], [5, 5, 6, 6, 6], [7, 8, 8, 8], [8, 8, 8], [9, 10], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨213, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨214, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨215, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨216, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨217, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨218, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨219, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨220, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨221, by decide⟩],
    5708988133635415074231870225676867017016147968⟩,
  ⟨⟨⟨![4044, 4532, 6420, 6604], 6⟩, [⟨![672, 786, 1071, 1071], 1⟩, ⟨![676, 692, 1116, 1116], 1⟩, ⟨![672, 786, 1026, 1116], 1⟩, ⟨![676, 786, 1022, 1116], 1⟩, ⟨![672, 696, 1116, 1116], 1⟩, ⟨![676, 786, 1069, 1069], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 3]], [
      ⟨⟨![⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 33156⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨40356, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨222, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨223, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨224, by decide⟩],
    5708988133635414915775549329218864332414189568⟩,
  ⟨⟨⟨![5392, 5900, 8540, 8968], 8⟩, [⟨![676, 692, 1116, 1116], 1⟩, ⟨![676, 786, 1014, 1124], 1⟩, ⟨![672, 786, 1014, 1128], 1⟩, ⟨![672, 684, 1116, 1128], 1⟩, ⟨![676, 684, 1116, 1124], 1⟩, ⟨![672, 786, 1026, 1116], 1⟩, ⟨![676, 786, 1022, 1116], 1⟩, ⟨![672, 696, 1116, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 1, 2], ![0, 5, 6, 1], ![0, 7, 2, 3], ![0, 7, 5, 2]], [
      ⟨⟨![⟨102, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩], ⟨0, 18792⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩], ⟨87744, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨456, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨141, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩], ⟨183060, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 33156⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨39996, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨225, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨226, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨227, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨228, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨229, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨230, by decide⟩],
    5708988133635414915775546968035622897457364992⟩,
  ⟨⟨⟨![4048, 4402, 6390, 6760], 6⟩, [⟨![676, 782, 1014, 1128], 1⟩, ⟨![676, 680, 1116, 1128], 1⟩, ⟨![672, 684, 1116, 1128], 1⟩, ⟨![676, 684, 1116, 1124], 1⟩, ⟨![676, 786, 1014, 1124], 1⟩, ⟨![672, 786, 1014, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨49, 0⟩], ⟨89568, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 36504⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨231, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨232, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨233, by decide⟩],
    5708988133635414915775546968035622906045202432⟩,
  ⟨⟨⟨![6740, 7060, 10620, 11580], 10⟩, [⟨![676, 676, 1116, 1132], 1⟩, ⟨![676, 676, 1048, 1200], 1⟩, ⟨![672, 676, 1052, 1200], 1⟩, ⟨![672, 714, 1014, 1200], 1⟩, ⟨![676, 710, 1014, 1200], 1⟩, ⟨![672, 786, 1014, 1128], 1⟩, ⟨![676, 782, 1014, 1128], 1⟩, ⟨![672, 676, 1116, 1136], 1⟩, ⟨![672, 684, 1116, 1128], 1⟩, ⟨![676, 680, 1116, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 4, 3], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3], ![0, 7, 5, 8], ![0, 5, 9, 8], ![0, 5, 6, 9]], [
      ⟨⟨![⟨19, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨14196, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨5172, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨0, 9024⟩⟩, [0, 1], [4, 5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2468, 0⟩⟩, [0, 1], [7, 8]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨41676, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 32244⟩⟩, [2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨53, 0⟩], ⟨128100, 0⟩⟩, [2, 3], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨19, 0⟩], ⟨55680, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1792, 0⟩⟩, [4], [6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3144, 0⟩⟩, [4, 5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨55, 0⟩], ⟨95856, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨32244, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 3, 3], [1, 1, 2, 2, 2, 3, 3], [4, 5, 5, 5, 6, 6], [5, 5, 5, 6, 6], [7, 8, 9, 9], [10, 9, 9], [9, 9], [11], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨234, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨235, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨236, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨237, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨238, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨239, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨240, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨241, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨242, by decide⟩],
    5708988133635414915775545787444002188633899008⟩,
  ⟨⟨⟨![4044, 4128, 6156, 7272], 6⟩, [⟨![676, 676, 1014, 1234], 1⟩, ⟨![672, 676, 1014, 1238], 1⟩, ⟨![672, 676, 1052, 1200], 1⟩, ⟨![672, 714, 1014, 1200], 1⟩, ⟨![676, 676, 1048, 1200], 1⟩, ⟨![676, 710, 1014, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨19, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨16224, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 14196⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨243, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨244, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨245, by decide⟩],
    5708988133635414915775545197148191829928247296⟩]

theorem w150D4Packet0052_checked : w150D4Packet0052.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0052_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0052) 1679616000000 2926224 = true := by decide +kernel


end Goldbach.DS7.Finite
