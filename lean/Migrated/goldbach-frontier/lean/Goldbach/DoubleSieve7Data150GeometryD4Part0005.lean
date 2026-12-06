import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0005 : List (ChamberPacket 3) := [
  ⟨⟨⟨![5812, 6246, 6740, 17202], 10⟩, [⟨![621, 621, 672, 1686], 1⟩, ⟨![1185, 1185, 1344, 3486], 2⟩, ⟨![525, 660, 672, 1743], 1⟩, ⟨![521, 660, 676, 1743], 1⟩, ⟨![1181, 1181, 1352, 3486], 2⟩, ⟨![582, 660, 672, 1686], 1⟩, ⟨![578, 660, 676, 1686], 1⟩, ⟨![619, 619, 676, 1686], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨139, 0⟩], ⟨93408, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨32, 0⟩, ⟨13, 0⟩], ⟨36681, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨61, 0⟩], ⟨45960, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 61⟩], ⟨0, 45960⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨39, 0⟩], ⟨23724, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 82⟩, ⟨0, 196⟩, ⟨0, 139⟩], ⟨0, 266046⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨122, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨123, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨124, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨125, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨126, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨127, by decide⟩],
    22835961041601080512263363203987561279102386176⟩,
  ⟨⟨⟨![5542, 6156, 6740, 17562], 10⟩, [⟨![1185, 1185, 1344, 3486], 2⟩, ⟨![576, 576, 672, 1776], 1⟩, ⟨![492, 660, 672, 1776], 1⟩, ⟨![488, 660, 676, 1776], 1⟩, ⟨![574, 574, 676, 1776], 1⟩, ⟨![525, 660, 672, 1743], 1⟩, ⟨![521, 660, 676, 1743], 1⟩, ⟨![1181, 1181, 1352, 3486], 2⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨43, 0⟩], ⟨28896, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨67, 0⟩, ⟨45, 0⟩], ⟨96600, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨37, 0⟩], ⟨29604, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 37⟩], ⟨0, 29604⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨135, 0⟩], ⟨85980, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 139⟩, ⟨0, 205⟩, ⟨0, 172⟩], ⟨0, 319404⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨128, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨129, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨130, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨131, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨132, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨133, by decide⟩],
    22835961041601080512263363194764189242247610368⟩,
  ⟨⟨⟨![4188, 4916, 5392, 14304], 8⟩, [⟨![576, 576, 672, 1776], 1⟩, ⟨![564, 564, 672, 1800], 1⟩, ⟨![468, 660, 672, 1800], 1⟩, ⟨![464, 660, 676, 1800], 1⟩, ⟨![562, 562, 676, 1800], 1⟩, ⟨![492, 660, 672, 1776], 1⟩, ⟨![488, 660, 676, 1776], 1⟩, ⟨![574, 574, 676, 1776], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨49, 0⟩], ⟨32928, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨9, 0⟩, ⟨7, 0⟩], ⟨13920, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩], ⟨5856, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 7⟩], ⟨0, 5856⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨21, 0⟩], ⟨13536, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 55⟩, ⟨0, 49⟩], ⟨0, 89376⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨134, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨135, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨136, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨137, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨138, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨139, by decide⟩],
    22835961041601080512263363190152503223820222464⟩,
  ⟨⟨⟨![4042, 4830, 5392, 14536], 8⟩, [⟨![456, 648, 672, 1824], 1⟩, ⟨![456, 660, 672, 1812], 1⟩, ⟨![558, 558, 672, 1812], 1⟩, ⟨![558, 558, 676, 1808], 1⟩, ⟨![456, 660, 676, 1808], 1⟩, ⟨![552, 552, 672, 1824], 1⟩, ⟨![550, 550, 676, 1824], 1⟩, ⟨![456, 644, 676, 1824], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨33360, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨3, 0⟩], ⟨912, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩], ⟨0, 912⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨48, 0⟩], ⟨32448, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨86928, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨140, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨4, by decide⟩],
    22835961041601080512263363187846800952598200320⟩,
  ⟨⟨⟨![4086, 4882, 5392, 14440], 8⟩, [⟨![564, 564, 672, 1800], 1⟩, ⟨![456, 660, 672, 1812], 1⟩, ⟨![558, 558, 672, 1812], 1⟩, ⟨![558, 558, 676, 1808], 1⟩, ⟨![456, 660, 676, 1808], 1⟩, ⟨![468, 660, 672, 1800], 1⟩, ⟨![464, 660, 676, 1800], 1⟩, ⟨![562, 562, 676, 1800], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 4], ![0, 5, 1, 4], ![0, 7, 4, 3], ![0, 7, 6, 4]], [
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨51, 0⟩], ⟨53448, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩], ⟨9588, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3144, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨24, 0⟩], ⟨15564, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩], ⟨91800, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨10, by decide⟩],
    22835961041601080512263363187846660215109844992⟩,
  ⟨⟨⟨![5064, 5758, 6740, 18438], 10⟩, [⟨![456, 648, 672, 1824], 1⟩, ⟨![456, 615, 672, 1857], 1⟩, ⟨![1071, 1071, 1344, 3714], 2⟩, ⟨![1067, 1067, 1352, 3714], 2⟩, ⟨![456, 611, 676, 1857], 1⟩, ⟨![552, 552, 672, 1824], 1⟩, ⟨![550, 550, 676, 1824], 1⟩, ⟨![456, 644, 676, 1824], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨155, 0⟩], ⟨100512, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨75, 0⟩, ⟨53, 0⟩, ⟨64, 0⟩], ⟨111552, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨37, 0⟩], ⟨29280, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 37⟩], ⟨0, 29280⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨48, 0⟩], ⟨32448, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 221⟩, ⟨0, 155⟩, ⟨0, 155⟩], ⟨0, 305376⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨16, by decide⟩],
    22835961041601080512263363186693879447991353344⟩]

theorem w150D4Packet0005_checked : w150D4Packet0005.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0005_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0005) 1679616000000 1878492 = true := by decide +kernel

def w150D4Packet0006 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4974, 5488, 6740, 18798], 10⟩, [⟨![456, 615, 672, 1857], 1⟩, ⟨![456, 558, 672, 1914], 1⟩, ⟨![507, 507, 672, 1914], 1⟩, ⟨![505, 505, 676, 1914], 1⟩, ⟨![456, 554, 676, 1914], 1⟩, ⟨![1071, 1071, 1344, 3714], 2⟩, ⟨![1067, 1067, 1352, 3714], 2⟩, ⟨![456, 611, 676, 1857], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨49, 0⟩], ⟨31104, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨72, 0⟩, ⟨34, 0⟩, ⟨53, 0⟩], ⟨89358, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨61, 0⟩], ⟨45276, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 61⟩], ⟨0, 45276⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨159, 0⟩], ⟨107484, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 106⟩, ⟨0, 49⟩, ⟨0, 49⟩], ⟨0, 111399⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨22, by decide⟩],
    22835961041601080512263363186117418695687929856⟩,
  ⟨⟨⟨![4746, 5032, 6740, 19482], 10⟩, [⟨![456, 558, 672, 1914], 1⟩, ⟨![456, 501, 672, 1971], 1⟩, ⟨![957, 957, 1344, 3942], 2⟩, ⟨![953, 953, 1352, 3942], 2⟩, ⟨![456, 497, 676, 1971], 1⟩, ⟨![507, 507, 672, 1914], 1⟩, ⟨![505, 505, 676, 1914], 1⟩, ⟨![456, 554, 676, 1914], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨41, 0⟩], ⟨23904, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨15, 0⟩, ⟨34, 0⟩], ⟨55386, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨61, 0⟩], ⟨45048, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 61⟩], ⟨0, 45048⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 155⟩, ⟨0, 41⟩, ⟨0, 41⟩], ⟨0, 121110⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨28, by decide⟩],
    22835961041601080512263363185829188319536218112⟩,
  ⟨⟨⟨![3734, 3820, 5392, 15854], 8⟩, [⟨![456, 456, 672, 2016], 1⟩, ⟨![456, 456, 676, 2012], 1⟩, ⟨![456, 497, 676, 1971], 1⟩, ⟨![953, 953, 1352, 3942], 2⟩, ⟨![456, 501, 672, 1971], 1⟩, ⟨![957, 957, 1344, 3942], 2⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 41⟩], ⟨0, 23904⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨41, 0⟩], ⟨23904, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨31, by decide⟩],
    22835961041601080512263363185685073131460362240⟩,
  ⟨⟨⟨![2523, 2601, 3066, 6210], 4⟩, [⟨![660, 660, 786, 1494], 1⟩, ⟨![660, 660, 708, 1572], 1⟩, ⟨![621, 621, 786, 1572], 1⟩, ⟨![582, 660, 786, 1572], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨32, by decide⟩],
    22835961041601077976962162876655966801461510144⟩,
  ⟨⟨⟨![6163, 6401, 7342, 16094], 10⟩, [⟨![660, 660, 676, 1604], 1⟩, ⟨![1295, 1295, 1352, 3258], 2⟩, ⟨![635, 660, 676, 1629], 1⟩, ⟨![525, 660, 786, 1629], 1⟩, ⟨![1185, 1185, 1572, 3258], 2⟩, ⟨![621, 621, 786, 1572], 1⟩, ⟨![582, 660, 786, 1572], 1⟩, ⟨![660, 660, 708, 1572], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 4, 3], ![0, 7, 5, 6]], [
      ⟨⟨![⟨22, 0⟩, ⟨0, 22⟩, ⟨27, 0⟩], ⟨18252, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨22, 0⟩, ⟨27, 0⟩], ⟨47292, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1996, 0⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨0, 286⟩, ⟨0, 704⟩, ⟨0, 351⟩], ⟨0, 890676⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨39, 0⟩], ⟨98964, 0⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 1, 1, 2], [1, 1, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨37, by decide⟩],
    22835961041601077976962162802868990506824630272⟩,
  ⟨⟨⟨![5869, 6303, 7310, 16518], 10⟩, [⟨![1295, 1295, 1352, 3258], 2⟩, ⟨![619, 619, 676, 1686], 1⟩, ⟨![578, 660, 676, 1686], 1⟩, ⟨![468, 660, 786, 1686], 1⟩, ⟨![564, 564, 786, 1686], 1⟩, ⟨![635, 660, 676, 1629], 1⟩, ⟨![525, 660, 786, 1629], 1⟩, ⟨![1185, 1185, 1572, 3258], 2⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨55, 0⟩, ⟨0, 55⟩, ⟨96, 0⟩], ⟨64896, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨139, 0⟩, ⟨25, 0⟩], ⟨123090, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨110, 0⟩, ⟨167, 0⟩], ⟨255342, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨0, 110⟩, ⟨0, 167⟩], ⟨0, 255342⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 44⟩, ⟨5, 0⟩], ⟨0, 25110⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 83⟩, ⟨0, 64⟩], ⟨0, 126144⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨43, by decide⟩],
    22835961041601077976962162765975502359405527040⟩,
  ⟨⟨⟨![3555, 4122, 5412, 12111], 7⟩, [⟨![456, 615, 786, 1743], 1⟩, ⟨![1071, 1071, 1572, 3486], 2⟩, ⟨![558, 558, 786, 1698], 1⟩, ⟨![558, 558, 741, 1743], 1⟩, ⟨![456, 660, 786, 1698], 1⟩, ⟨![456, 660, 741, 1743], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨19, 0⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨29574, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨33564, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0002 w150MassD4Chunk0002_checked ⟨46, by decide⟩],
    22835961041601077976962162747528899023184330752⟩]

theorem w150D4Packet0006_checked : w150D4Packet0006.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0006_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0006) 1679616000000 23911497 = true := by decide +kernel


end Goldbach.DS7.Finite
