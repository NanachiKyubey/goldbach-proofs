import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part003

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0039 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3984, 4008, 4116, 9492], 6⟩, [⟨![660, 660, 676, 1604], 1⟩, ⟨![660, 660, 708, 1572], 1⟩, ⟨![672, 672, 684, 1572], 1⟩, ⟨![660, 672, 696, 1572], 1⟩, ⟨![672, 672, 676, 1580], 1⟩, ⟨![660, 672, 676, 1592], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨0, 708⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨0, 2028⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨44, by decide⟩],
    11417979159671032007557411583898421983994445824⟩,
  ⟨⟨⟨![2670, 2682, 3588, 5460], 4⟩, [⟨![672, 672, 900, 1356], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![672, 672, 888, 1368], 1⟩, ⟨![666, 666, 900, 1368], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨45, by decide⟩],
    11417979159671030739906811577029949371604533248⟩,
  ⟨⟨⟨![4650, 4674, 5946, 9930], 7⟩, [⟨![660, 660, 786, 1494], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![672, 672, 888, 1368], 1⟩, ⟨![666, 666, 900, 1368], 1⟩, ⟨![660, 660, 900, 1380], 1⟩, ⟨![672, 672, 786, 1470], 1⟩, ⟨![660, 672, 786, 1482], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3], ![0, 5, 1, 2], ![0, 5, 6, 1]], [
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨2, 0⟩], ⟨0, 23508⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨19, 0⟩, ⟨0, 2⟩], ⟨9648, 0⟩⟩, [0], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨19, 0⟩, ⟨0, 2⟩], ⟨10968, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨19, 0⟩, ⟨0, 2⟩], ⟨0, 1572⟩⟩, [2], [3]⟩]⟩,
    [[0, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨49, by decide⟩],
    11417979159671030739906811429455996781928120320⟩,
  ⟨⟨⟨![2679, 2685, 3642, 5394], 4⟩, [⟨![672, 672, 912, 1344], 1⟩, ⟨![672, 672, 906, 1350], 1⟩, ⟨![669, 669, 912, 1350], 1⟩, ⟨![666, 672, 912, 1350], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨50, by decide⟩],
    11417979159671030106081511758063153510549094400⟩,
  ⟨⟨⟨![2652, 2676, 3624, 5448], 4⟩, [⟨![660, 672, 912, 1356], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![672, 672, 900, 1356], 1⟩, ⟨![660, 660, 912, 1368], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨51, by decide⟩],
    11417979159671030106081511462915248606074109952⟩,
  ⟨⟨⟨![2658, 2670, 3612, 5460], 4⟩, [⟨![666, 666, 900, 1368], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![672, 672, 900, 1356], 1⟩, ⟨![660, 660, 912, 1368], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨52, by decide⟩],
    11417979159671030106081511462915248623252930560⟩,
  ⟨⟨⟨![3999, 4017, 5454, 8130], 6⟩, [⟨![672, 672, 906, 1350], 1⟩, ⟨![672, 672, 900, 1356], 1⟩, ⟨![660, 672, 912, 1356], 1⟩, ⟨![660, 660, 912, 1368], 1⟩, ⟨![669, 669, 912, 1350], 1⟩, ⟨![666, 672, 912, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2484, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4500, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨55, by decide⟩],
    11417979159671030106081511462915248331196268544⟩,
  ⟨⟨⟨![2646, 2658, 3612, 5484], 4⟩, [⟨![660, 660, 900, 1380], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![660, 660, 912, 1368], 1⟩, ⟨![666, 666, 900, 1368], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨56, by decide⟩],
    11417979159671030106081511315341296033576517632⟩,
  ⟨⟨⟨![5319, 5349, 7626, 10506], 8⟩, [⟨![672, 672, 912, 1344], 1⟩, ⟨![669, 669, 912, 1350], 1⟩, ⟨![660, 660, 930, 1350], 1⟩, ⟨![660, 672, 918, 1350], 1⟩, ⟨![666, 672, 912, 1350], 1⟩, ⟨![660, 660, 1014, 1266], 1⟩, ⟨![660, 672, 1014, 1254], 1⟩, ⟨![672, 672, 1014, 1242], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 5, 7, 6]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1824⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3840, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨18, 0⟩], ⟨39264, 0⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 16⟩, ⟨0, 2⟩], ⟨0, 13248⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨13248, 0⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 1, 1, 2], [1, 1, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨61, by decide⟩],
    11417979159671029789168861701005803136373293056⟩,
  ⟨⟨⟨![3975, 4005, 5496, 8124], 6⟩, [⟨![660, 660, 912, 1368], 1⟩, ⟨![660, 672, 912, 1356], 1⟩, ⟨![666, 672, 912, 1350], 1⟩, ⟨![660, 672, 918, 1350], 1⟩, ⟨![669, 669, 912, 1350], 1⟩, ⟨![660, 660, 930, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨2484, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1824⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨64, by decide⟩],
    11417979159671029789168861405857897957020467200⟩]

theorem w150D4Packet0039_checked : w150D4Packet0039.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0039_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0039) 1679616000000 642816 = true := by decide +kernel

def w150D4Packet0040 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3984, 4008, 6552, 7056], 6⟩, [⟨![660, 660, 1116, 1164], 1⟩, ⟨![660, 660, 1080, 1200], 1⟩, ⟨![672, 672, 1056, 1200], 1⟩, ⟨![660, 672, 1068, 1200], 1⟩, ⟨![672, 672, 1116, 1140], 1⟩, ⟨![660, 672, 1116, 1152], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨4416, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨1116, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨67, by decide⟩],
    11417979159671029630712537262772938307991044096⟩,
  ⟨⟨⟨![3984, 4008, 6246, 7362], 6⟩, [⟨![660, 660, 1014, 1266], 1⟩, ⟨![660, 660, 1080, 1200], 1⟩, ⟨![672, 672, 1056, 1200], 1⟩, ⟨![660, 672, 1068, 1200], 1⟩, ⟨![672, 672, 1014, 1242], 1⟩, ⟨![660, 672, 1014, 1254], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨9, 0⟩, ⟨0, 2⟩], ⟨2592, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨9, 0⟩, ⟨0, 2⟩], ⟨0, 2028⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨70, by decide⟩],
    11417979159671029630712536672477127949285392384⟩,
  ⟨⟨⟨![3984, 4008, 6732, 6876], 6⟩, [⟨![660, 660, 1116, 1164], 1⟩, ⟨![672, 672, 1128, 1128], 1⟩, ⟨![660, 660, 1128, 1152], 1⟩, ⟨![660, 672, 1128, 1140], 1⟩, ⟨![672, 672, 1116, 1140], 1⟩, ⟨![660, 672, 1116, 1152], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 456⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 1116⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨73, by decide⟩],
    11417979159671029551484374748508591918354071552⟩,
  ⟨⟨⟨![2652, 2676, 4530, 4542], 4⟩, [⟨![660, 672, 1134, 1134], 1⟩, ⟨![660, 660, 1140, 1140], 1⟩, ⟨![672, 672, 1128, 1128], 1⟩, ⟨![660, 672, 1128, 1140], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨74, by decide⟩],
    11417979159671029511870293491376423112994258944⟩,
  ⟨⟨⟨![2652, 2664, 4524, 4560], 4⟩, [⟨![660, 660, 1128, 1152], 1⟩, ⟨![660, 660, 1140, 1140], 1⟩, ⟨![672, 672, 1128, 1128], 1⟩, ⟨![660, 672, 1128, 1140], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨75, by decide⟩],
    11417979159671029511870293491376423121582096384⟩,
  ⟨⟨⟨![3996, 4040, 4048, 9516], 6⟩, [⟨![672, 672, 672, 1584], 1⟩, ⟨![660, 676, 676, 1588], 1⟩, ⟨![672, 672, 676, 1580], 1⟩, ⟨![660, 672, 676, 1592], 1⟩, ⟨![672, 676, 676, 1576], 1⟩, ⟨![660, 672, 672, 1596], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨78, by decide⟩],
    11417978989529851082389380308669921261516750848⟩,
  ⟨⟨⟨![5328, 5392, 5896, 12184], 8⟩, [⟨![672, 672, 786, 1470], 1⟩, ⟨![660, 676, 692, 1572], 1⟩, ⟨![672, 672, 684, 1572], 1⟩, ⟨![660, 672, 696, 1572], 1⟩, ⟨![672, 676, 680, 1572], 1⟩, ⟨![660, 676, 786, 1478], 1⟩, ⟨![672, 676, 786, 1466], 1⟩, ⟨![660, 672, 786, 1482], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 6, 4], ![0, 5, 1, 4], ![0, 7, 1, 3], ![0, 7, 5, 1]], [
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨38532, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 7164⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 159⟩, ⟨0, 6⟩], ⟨0, 147180⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨47, 0⟩, ⟨2, 0⟩], ⟨33156, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨84, by decide⟩],
    11417978989529848547088179925998094562747219968⟩,
  ⟨⟨⟨![5328, 5392, 5456, 12624], 8⟩, [⟨![660, 676, 676, 1588], 1⟩, ⟨![660, 676, 692, 1572], 1⟩, ⟨![672, 676, 680, 1572], 1⟩, ⟨![672, 672, 684, 1572], 1⟩, ⟨![660, 672, 696, 1572], 1⟩, ⟨![672, 672, 676, 1580], 1⟩, ⟨![660, 672, 676, 1592], 1⟩, ⟨![672, 676, 676, 1576], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 4716⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 3396⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 15⟩, ⟨0, 3⟩], ⟨0, 15468⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2028⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨88, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨89, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨90, by decide⟩],
    11417978989529848547088179852211118268110340096⟩,
  ⟨⟨⟨![3996, 4048, 5392, 8164], 6⟩, [⟨![660, 676, 900, 1364], 1⟩, ⟨![672, 672, 900, 1356], 1⟩, ⟨![660, 676, 896, 1368], 1⟩, ⟨![672, 676, 896, 1356], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![672, 676, 900, 1352], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5388, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨91, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨92, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨93, by decide⟩],
    11417978989529847279437579845342645638541606912⟩]

theorem w150D4Packet0040_checked : w150D4Packet0040.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0040_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0040) 1679616000000 508032 = true := by decide +kernel


end Goldbach.DS7.Finite
