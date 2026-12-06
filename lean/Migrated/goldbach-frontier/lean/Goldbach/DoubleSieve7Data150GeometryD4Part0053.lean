import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part003

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0053 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4716, 4784, 7838, 7862], 7⟩, [⟨![672, 676, 1126, 1126], 1⟩, ⟨![676, 676, 1124, 1124], 1⟩, ⟨![672, 684, 1116, 1128], 1⟩, ⟨![676, 684, 1116, 1124], 1⟩, ⟨![672, 676, 1124, 1128], 1⟩, ⟨![676, 692, 1116, 1116], 1⟩, ⟨![672, 696, 1116, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 3], ![0, 5, 2, 3], ![0, 5, 6, 2]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 5⟩, ⟨0, 4⟩], ⟨0, 9228⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4276, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨7884, 0⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 5612⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨1164, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 2], [1, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨246, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨247, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨248, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨249, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨250, by decide⟩],
    5708988133635414836547384453771276507820392448⟩,
  ⟨⟨⟨![4048, 4076, 6716, 6760], 6⟩, [⟨![676, 676, 1120, 1128], 1⟩, ⟨![676, 680, 1116, 1128], 1⟩, ⟨![672, 684, 1116, 1128], 1⟩, ⟨![676, 684, 1116, 1124], 1⟩, ⟨![676, 676, 1124, 1124], 1⟩, ⟨![672, 676, 1124, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2916, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨251, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨252, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨253, by decide⟩],
    5708988133635414836547384453771276516408229888⟩,
  ⟨⟨⟨![4044, 4068, 6708, 6780], 6⟩, [⟨![676, 676, 1116, 1132], 1⟩, ⟨![672, 676, 1116, 1136], 1⟩, ⟨![672, 676, 1124, 1128], 1⟩, ⟨![672, 684, 1116, 1128], 1⟩, ⟨![676, 676, 1120, 1128], 1⟩, ⟨![676, 680, 1116, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3144, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨254, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨255, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨256, by decide⟩],
    5708988133635414836547383273179655798996926464⟩,
  ⟨⟨⟨![2700, 3594, 3598, 4508], 4⟩, [⟨![676, 900, 900, 1124], 1⟩, ⟨![672, 900, 900, 1128], 1⟩, ⟨![676, 898, 898, 1128], 1⟩, ⟨![676, 896, 900, 1128], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨257, by decide⟩],
    5708988091100120159852514234814452917945303296⟩,
  ⟨⟨⟨![4044, 5178, 5318, 7060], 6⟩, [⟨![672, 864, 864, 1200], 1⟩, ⟨![676, 862, 862, 1200], 1⟩, ⟨![676, 896, 896, 1132], 1⟩, ⟨![676, 828, 896, 1200], 1⟩, ⟨![672, 828, 900, 1200], 1⟩, ⟨![672, 900, 900, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 4512⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨0, 9024⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨258, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨259, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨260, by decide⟩],
    5708988091100120159852513054222902844156018688⟩,
  ⟨⟨⟨![4048, 5172, 5392, 6988], 6⟩, [⟨![676, 824, 900, 1200], 1⟩, ⟨![676, 896, 900, 1128], 1⟩, ⟨![672, 900, 900, 1128], 1⟩, ⟨![676, 896, 896, 1132], 1⟩, ⟨![672, 828, 900, 1200], 1⟩, ⟨![676, 828, 896, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 3, 5], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 19⟩, ⟨0, 1⟩, ⟨0, 18⟩], ⟨0, 29868⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨18, 0⟩], ⟨17700, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨261, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨262, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨263, by decide⟩],
    5708988091100120159852513054222902569278177280⟩,
  ⟨⟨⟨![2700, 3590, 3594, 4516], 4⟩, [⟨![676, 898, 898, 1128], 1⟩, ⟨![672, 900, 900, 1128], 1⟩, ⟨![676, 896, 900, 1128], 1⟩, ⟨![676, 896, 896, 1132], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨264, by decide⟩],
    5708988091100120159852513054222832200533999872⟩,
  ⟨⟨⟨![6740, 8102, 8474, 12684], 10⟩, [⟨![672, 864, 864, 1200], 1⟩, ⟨![672, 786, 900, 1242], 1⟩, ⟨![672, 828, 900, 1200], 1⟩, ⟨![676, 828, 896, 1200], 1⟩, ⟨![676, 786, 896, 1242], 1⟩, ⟨![676, 862, 862, 1200], 1⟩, ⟨![676, 786, 788, 1350], 1⟩, ⟨![676, 787, 787, 1350], 1⟩, ⟨![672, 786, 792, 1350], 1⟩, ⟨![672, 789, 789, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 4, 3], ![0, 5, 6, 4], ![0, 5, 6, 7], ![0, 8, 1, 4], ![0, 8, 6, 4], ![0, 8, 9, 7], ![0, 8, 6, 7]], [
      ⟨⟨![⟨50, 0⟩, ⟨0, 6⟩, ⟨0, 13⟩], ⟨17184, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨4512, 0⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 6⟩, ⟨0, 13⟩], ⟨0, 25152⟩⟩, [0, 1], [5, 6]⟩,
      ⟨⟨![⟨0, 31⟩, ⟨0, 6⟩, ⟨0, 31⟩], ⟨0, 52800⟩⟩, [0, 1], [7, 8]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 34⟩, ⟨0, 76⟩], ⟨0, 132000⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 109⟩, ⟨0, 34⟩, ⟨0, 184⟩], ⟨0, 261600⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 27936⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 77⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 55200⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨74, 0⟩, ⟨0, 76⟩], ⟨0, 2400⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨338, 0⟩, ⟨12, 0⟩, ⟨0, 13⟩], ⟨226272, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨12, 0⟩, ⟨0, 13⟩], ⟨0, 9600⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨77, 0⟩, ⟨0, 48⟩, ⟨52, 0⟩], ⟨55200, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [4, 5, 6, 6, 7, 7], [8, 6, 6, 7, 7], [6, 6, 7, 7], [9, 10, 10], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨265, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨266, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨6, by decide⟩],
    5708988091100120159852512463927092485450366976⟩,
  ⟨⟨⟨![4048, 4838, 5392, 7322], 6⟩, [⟨![676, 786, 900, 1238], 1⟩, ⟨![676, 824, 900, 1200], 1⟩, ⟨![672, 828, 900, 1200], 1⟩, ⟨![676, 828, 896, 1200], 1⟩, ⟨![672, 786, 900, 1242], 1⟩, ⟨![676, 786, 896, 1242], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 21⟩, ⟨0, 2⟩, ⟨0, 21⟩], ⟨0, 34668⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 21⟩], ⟨0, 20472⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨9, by decide⟩],
    5708988091100120159852512463927092210572525568⟩]

theorem w150D4Packet0053_checked : w150D4Packet0053.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0053_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0053) 1679616000000 946800 = true := by decide +kernel

def w150D4Packet0054 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4044, 4720, 4728, 8108], 6⟩, [⟨![672, 786, 786, 1356], 1⟩, ⟨![676, 786, 786, 1352], 1⟩, ⟨![676, 786, 788, 1350], 1⟩, ⟨![676, 787, 787, 1350], 1⟩, ⟨![672, 786, 792, 1350], 1⟩, ⟨![672, 789, 789, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨2472, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 2472⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨12, by decide⟩],
    5708988091100120159852512168779187306097541120⟩,
  ⟨⟨⟨![2700, 3596, 3644, 4460], 4⟩, [⟨![676, 900, 912, 1112], 1⟩, ⟨![672, 900, 912, 1116], 1⟩, ⟨![676, 900, 908, 1116], 1⟩, ⟨![676, 896, 912, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨13, by decide⟩],
    5708988091100119526027216481882993595962687744⟩,
  ⟨⟨⟨![4044, 5368, 5452, 6736], 6⟩, [⟨![672, 900, 912, 1116], 1⟩, ⟨![676, 896, 912, 1116], 1⟩, ⟨![676, 888, 912, 1124], 1⟩, ⟨![676, 896, 904, 1124], 1⟩, ⟨![672, 888, 912, 1128], 1⟩, ⟨![672, 900, 900, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3828⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2256, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨16, by decide⟩],
    5708988091100119526027214120699822529750040576⟩,
  ⟨⟨⟨![4048, 5352, 5440, 6760], 6⟩, [⟨![676, 884, 912, 1128], 1⟩, ⟨![676, 896, 900, 1128], 1⟩, ⟨![672, 900, 900, 1128], 1⟩, ⟨![676, 896, 904, 1124], 1⟩, ⟨![672, 888, 912, 1128], 1⟩, ⟨![676, 888, 912, 1124], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨3828, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨5856, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨19, by decide⟩],
    5708988091100119526027214120699822538337878016⟩,
  ⟨⟨⟨![4048, 5392, 5436, 6724], 6⟩, [⟨![676, 900, 908, 1116], 1⟩, ⟨![676, 900, 900, 1124], 1⟩, ⟨![672, 900, 900, 1128], 1⟩, ⟨![676, 896, 904, 1124], 1⟩, ⟨![672, 900, 912, 1116], 1⟩, ⟨![676, 896, 912, 1116], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 1344⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨684, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨22, by decide⟩],
    5708988091100119526027214120699752161005863168⟩,
  ⟨⟨⟨![2700, 3592, 3604, 4504], 4⟩, [⟨![676, 896, 900, 1128], 1⟩, ⟨![676, 900, 900, 1124], 1⟩, ⟨![672, 900, 900, 1128], 1⟩, ⟨![676, 896, 904, 1124], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨23, by decide⟩],
    5708988091100119526027214120699752169593700608⟩,
  ⟨⟨⟨![5392, 6848, 7248, 9312], 8⟩, [⟨![672, 900, 900, 1128], 1⟩, ⟨![672, 828, 900, 1200], 1⟩, ⟨![676, 824, 900, 1200], 1⟩, ⟨![676, 812, 912, 1200], 1⟩, ⟨![672, 816, 912, 1200], 1⟩, ⟨![676, 896, 900, 1128], 1⟩, ⟨![676, 884, 912, 1128], 1⟩, ⟨![672, 888, 912, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 1116⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨14568, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩], ⟨7872, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 7⟩], ⟨0, 7872⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 14568⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 0, 0], [0, 0], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨29, by decide⟩],
    5708988091100119526027212940108201820926574592⟩,
  ⟨⟨⟨![5392, 6424, 7248, 9736], 8⟩, [⟨![672, 786, 900, 1242], 1⟩, ⟨![672, 828, 900, 1200], 1⟩, ⟨![676, 824, 900, 1200], 1⟩, ⟨![676, 812, 912, 1200], 1⟩, ⟨![672, 816, 912, 1200], 1⟩, ⟨![676, 786, 900, 1238], 1⟩, ⟨![676, 786, 912, 1226], 1⟩, ⟨![672, 786, 912, 1230], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 1116⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨9396, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨5, 0⟩], ⟨1584, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 13⟩], ⟨0, 6984⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 7164⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 0, 0], [0, 0], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨35, by decide⟩],
    5708988091100119526027212349812391462220922880⟩,
  ⟨⟨⟨![2700, 3596, 4050, 4054], 4⟩, [⟨![676, 900, 1012, 1012], 1⟩, ⟨![672, 900, 1014, 1014], 1⟩, ⟨![676, 896, 1014, 1014], 1⟩, ⟨![676, 900, 1010, 1014], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨36, by decide⟩],
    5708988091100119209114571147192126091432100096⟩]

theorem w150D4Packet0054_checked : w150D4Packet0054.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0054_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0054) 1679616000000 197808 = true := by decide +kernel


end Goldbach.DS7.Finite
