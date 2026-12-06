import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part003

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0049 : List (ChamberPacket 3) := [
  ⟨⟨⟨![2692, 2696, 2700, 6312], 4⟩, [⟨![672, 672, 672, 1584], 1⟩, ⟨![676, 676, 676, 1572], 1⟩, ⟨![672, 676, 676, 1576], 1⟩, ⟨![672, 672, 676, 1580], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨121, by decide⟩],
    5708988218706011558156236430871940715985764352⟩,
  ⟨⟨⟨![4040, 4048, 4398, 9114], 6⟩, [⟨![672, 672, 786, 1470], 1⟩, ⟨![676, 676, 676, 1572], 1⟩, ⟨![672, 676, 680, 1572], 1⟩, ⟨![672, 672, 684, 1572], 1⟩, ⟨![676, 676, 786, 1462], 1⟩, ⟨![672, 676, 786, 1466], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 2], ![0, 4, 5, 2]], [
      ⟨⟨![⟨2, 0⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨38532, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨122, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨123, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨124, by decide⟩],
    5708988218706009022855036048200114017216233472⟩,
  ⟨⟨⟨![3364, 3372, 3392, 7872], 5⟩, [⟨![672, 676, 676, 1576], 1⟩, ⟨![676, 676, 676, 1572], 1⟩, ⟨![672, 676, 680, 1572], 1⟩, ⟨![672, 672, 684, 1572], 1⟩, ⟨![672, 672, 676, 1580], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2028⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨125, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨126, by decide⟩],
    5708988218706009022855035974413137722579353600⟩,
  ⟨⟨⟨![2701, 2703, 3598, 5398], 4⟩, [⟨![676, 676, 900, 1348], 1⟩, ⟨![676, 676, 898, 1350], 1⟩, ⟨![675, 675, 900, 1350], 1⟩, ⟨![674, 676, 900, 1350], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨127, by decide⟩],
    5708988218706007755204436262692569997485604864⟩,
  ⟨⟨⟨![2692, 2700, 3592, 5416], 4⟩, [⟨![672, 676, 900, 1352], 1⟩, ⟨![672, 672, 900, 1356], 1⟩, ⟨![676, 676, 896, 1352], 1⟩, ⟨![672, 676, 896, 1356], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨128, by decide⟩],
    5708988218706007755204435967544665093010620416⟩,
  ⟨⟨⟨![4040, 4048, 5344, 8168], 6⟩, [⟨![672, 672, 888, 1368], 1⟩, ⟨![672, 672, 900, 1356], 1⟩, ⟨![676, 676, 896, 1352], 1⟩, ⟨![672, 676, 896, 1356], 1⟩, ⟨![676, 676, 880, 1368], 1⟩, ⟨![672, 676, 884, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨0, 2232⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨129, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨130, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨131, by decide⟩],
    5708988218706007755204435967544665110189441024⟩,
  ⟨⟨⟨![4045, 4051, 5394, 8110], 6⟩, [⟨![676, 676, 898, 1350], 1⟩, ⟨![672, 672, 900, 1356], 1⟩, ⟨![672, 676, 900, 1352], 1⟩, ⟨![676, 676, 896, 1352], 1⟩, ⟨![675, 675, 900, 1350], 1⟩, ⟨![674, 676, 900, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 2], ![0, 4, 5, 2]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2472, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4500, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨132, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨133, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨134, by decide⟩],
    5708988218706007755204435967544664818132779008⟩,
  ⟨⟨⟨![4040, 4048, 5010, 8502], 6⟩, [⟨![672, 672, 786, 1470], 1⟩, ⟨![672, 672, 888, 1368], 1⟩, ⟨![676, 676, 880, 1368], 1⟩, ⟨![672, 676, 884, 1368], 1⟩, ⟨![676, 676, 786, 1462], 1⟩, ⟨![672, 676, 786, 1466], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨30012, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨0, 1572⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨135, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨136, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨137, by decide⟩],
    5708988218706007755204435819970712520513028096⟩,
  ⟨⟨⟨![5389, 5399, 7244, 10768], 8⟩, [⟨![676, 676, 900, 1348], 1⟩, ⟨![675, 675, 900, 1350], 1⟩, ⟨![672, 672, 906, 1350], 1⟩, ⟨![672, 676, 902, 1350], 1⟩, ⟨![674, 676, 900, 1350], 1⟩, ⟨![672, 672, 912, 1344], 1⟩, ⟨![672, 676, 912, 1340], 1⟩, ⟨![676, 676, 912, 1336], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 5, 7, 6]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1800⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3828, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨7, 0⟩], ⟨14412, 0⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 2⟩], ⟨0, 5856⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2928, 0⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 1, 1, 2], [1, 1, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨138, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨139, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨140, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨141, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨142, by decide⟩],
    5708988218706007121379136148577869249134002176⟩,
  ⟨⟨⟨![4037, 4047, 5408, 8108], 6⟩, [⟨![672, 672, 900, 1356], 1⟩, ⟨![672, 676, 900, 1352], 1⟩, ⟨![674, 676, 900, 1350], 1⟩, ⟨![672, 676, 902, 1350], 1⟩, ⟨![675, 675, 900, 1350], 1⟩, ⟨![672, 672, 906, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨2472, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1800⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨143, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨144, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨145, by decide⟩],
    5708988218706007121379135853429964069781176320⟩]

theorem w150D4Packet0049_checked : w150D4Packet0049.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0049_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0049) 1679616000000 68352 = true := by decide +kernel

def w150D4Packet0050 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4040, 4048, 5778, 7734], 6⟩, [⟨![672, 672, 912, 1344], 1⟩, ⟨![672, 672, 1014, 1242], 1⟩, ⟨![676, 676, 1014, 1234], 1⟩, ⟨![672, 676, 1014, 1238], 1⟩, ⟨![676, 676, 912, 1336], 1⟩, ⟨![672, 676, 912, 1340], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 2⟩], ⟨32448, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨51, 0⟩, ⟨0, 2⟩], ⟨0, 1824⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨146, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨147, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨148, by decide⟩],
    5708988218706006804466486091520518874958200832⟩,
  ⟨⟨⟨![4040, 4048, 6504, 7008], 6⟩, [⟨![672, 672, 1116, 1140], 1⟩, ⟨![672, 672, 1056, 1200], 1⟩, ⟨![676, 676, 1048, 1200], 1⟩, ⟨![672, 676, 1052, 1200], 1⟩, ⟨![676, 676, 1116, 1132], 1⟩, ⟨![672, 676, 1116, 1136], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨16, 0⟩, ⟨1, 0⟩], ⟨12540, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨16, 0⟩, ⟨1, 0⟩], ⟨1116, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨149, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨150, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨151, by decide⟩],
    5708988218706006646010161653287654046575951872⟩,
  ⟨⟨⟨![4040, 4048, 6198, 7314], 6⟩, [⟨![672, 672, 1014, 1242], 1⟩, ⟨![672, 672, 1056, 1200], 1⟩, ⟨![676, 676, 1048, 1200], 1⟩, ⟨![672, 676, 1052, 1200], 1⟩, ⟨![676, 676, 1014, 1234], 1⟩, ⟨![672, 676, 1014, 1238], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨19, 0⟩, ⟨0, 2⟩], ⟨9396, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨19, 0⟩, ⟨0, 2⟩], ⟨0, 2028⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨152, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨153, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨154, by decide⟩],
    5708988218706006646010161062991843687870300160⟩,
  ⟨⟨⟨![2692, 2700, 4502, 4506], 4⟩, [⟨![672, 676, 1126, 1126], 1⟩, ⟨![676, 676, 1124, 1124], 1⟩, ⟨![672, 672, 1128, 1128], 1⟩, ⟨![672, 676, 1124, 1128], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨155, by decide⟩],
    5708988218706006566782000319614928365762445312⟩,
  ⟨⟨⟨![2696, 2700, 4496, 4508], 4⟩, [⟨![676, 676, 1120, 1128], 1⟩, ⟨![676, 676, 1124, 1124], 1⟩, ⟨![672, 672, 1128, 1128], 1⟩, ⟨![672, 676, 1124, 1128], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨156, by decide⟩],
    5708988218706006566782000319614928374350282752⟩,
  ⟨⟨⟨![4040, 4048, 6720, 6792], 6⟩, [⟨![672, 672, 1116, 1140], 1⟩, ⟨![672, 672, 1128, 1128], 1⟩, ⟨![676, 676, 1120, 1128], 1⟩, ⟨![672, 676, 1124, 1128], 1⟩, ⟨![676, 676, 1116, 1132], 1⟩, ⟨![672, 676, 1116, 1136], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨0, 444⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨0, 1116⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨157, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨158, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨159, by decide⟩],
    5708988218706006566781999139023307656938979328⟩,
  ⟨⟨⟨![4044, 4674, 4702, 8180], 6⟩, [⟨![672, 786, 786, 1356], 1⟩, ⟨![676, 778, 778, 1368], 1⟩, ⟨![672, 780, 780, 1368], 1⟩, ⟨![672, 774, 786, 1368], 1⟩, ⟨![676, 770, 786, 1368], 1⟩, ⟨![676, 786, 786, 1352], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2130, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4260, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨160, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨161, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨162, by decide⟩],
    5708988133635417292620420329930414748950593536⟩,
  ⟨⟨⟨![6064, 6484, 6736, 13116], 9⟩, [⟨![676, 676, 786, 1462], 1⟩, ⟨![676, 676, 676, 1572], 1⟩, ⟨![672, 676, 680, 1572], 1⟩, ⟨![672, 678, 678, 1572], 1⟩, ⟨![672, 676, 786, 1466], 1⟩, ⟨![672, 780, 780, 1368], 1⟩, ⟨![672, 774, 786, 1368], 1⟩, ⟨![676, 778, 778, 1368], 1⟩, ⟨![676, 770, 786, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3], ![0, 4, 5, 6], ![0, 7, 1, 3], ![0, 7, 5, 3], ![0, 7, 5, 6], ![0, 7, 8, 6]], [
      ⟨⟨![⟨0, 53⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 32904⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨2028, 0⟩⟩, [0], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2138, 0⟩⟩, [0], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨54, 0⟩, ⟨1, 0⟩], ⟨37290, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1462, 0⟩⟩, [1], [3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨36960, 0⟩⟩, [1, 2, 3], [4, 5]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨36048, 0⟩⟩, [1, 2, 3], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨52, 0⟩], ⟨42900, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1375⟩, ⟨4, 0⟩, ⟨51, 0⟩], ⟨0, 886710⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨8, 0⟩, ⟨102, 0⟩], ⟨122760, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨98, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩], ⟨109038, 0⟩⟩, [6], [7]⟩]⟩,
    [[0, 0, 0, 1, 1, 2, 2], [3, 4, 5, 5, 6, 6], [7, 5, 5, 6, 6], [5, 5, 6, 6], [8, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨163, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨164, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨165, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨166, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨167, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨168, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨169, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨170, by decide⟩],
    5708988133635417292620420182356462159274180608⟩,
  ⟨⟨⟨![2692, 2706, 2710, 6292], 4⟩, [⟨![672, 676, 676, 1576], 1⟩, ⟨![676, 676, 676, 1572], 1⟩, ⟨![672, 676, 680, 1572], 1⟩, ⟨![672, 678, 678, 1572], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨171, by decide⟩],
    5708988133635417292620420108569485864637300736⟩,
  ⟨⟨⟨![4044, 4500, 5172, 7884], 6⟩, [⟨![672, 786, 792, 1350], 1⟩, ⟨![676, 786, 788, 1350], 1⟩, ⟨![676, 786, 896, 1242], 1⟩, ⟨![676, 678, 896, 1350], 1⟩, ⟨![672, 786, 900, 1242], 1⟩, ⟨![672, 678, 900, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 26⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 16680⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨27, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨18930, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨172, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨173, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0014 w150MassD4Chunk0014_checked ⟨174, by decide⟩],
    5708988133635416024969820396848918414421393408⟩]

theorem w150D4Packet0050_checked : w150D4Packet0050.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0050_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0050) 1679616000000 1772640 = true := by decide +kernel


end Goldbach.DS7.Finite
