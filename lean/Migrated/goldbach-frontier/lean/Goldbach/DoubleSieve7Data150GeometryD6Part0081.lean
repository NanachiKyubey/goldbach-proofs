import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part018
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0081Packet : ChamberPacket 5 :=
  ⟨⟨⟨![12103, 12588, 12777, 14891, 15377, 18664], 24⟩, [⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![1014, 1014, 1014, 1293, 1293, 1572], 2⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![524, 524, 524, 638, 638, 752], 1⟩, ⟨![507, 507, 558, 621, 621, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![524, 524, 524, 621, 621, 786], 1⟩, ⟨![990, 1077, 1077, 1242, 1242, 1572], 2⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 6, 8, 9, 10], ![0, 1, 6, 7, 11, 5], ![0, 1, 6, 8, 4, 5], ![0, 1, 6, 8, 11, 5], ![0, 1, 6, 8, 9, 4], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 8, 4, 5], ![0, 1, 12, 8, 11, 5], ![0, 1, 12, 8, 9, 4], ![0, 1, 12, 13, 3, 4], ![0, 1, 12, 13, 9, 4], ![0, 14, 2, 3, 4, 5], ![0, 14, 2, 6, 7, 5], ![0, 14, 2, 6, 4, 5], ![0, 14, 15, 3, 4, 5], ![0, 14, 6, 8, 9, 10], ![0, 14, 6, 7, 11, 5], ![0, 14, 6, 8, 4, 5], ![0, 14, 6, 8, 11, 5], ![0, 14, 6, 8, 9, 4], ![0, 14, 16, 8, 9, 10], ![0, 14, 16, 8, 4, 5], ![0, 14, 16, 8, 11, 5], ![0, 14, 16, 8, 9, 4], ![0, 14, 16, 15, 4, 5], ![0, 14, 16, 17, 11, 5], ![0, 14, 16, 17, 15, 5]], [
      ⟨⟨![⟨59, 0⟩, ⟨25, 0⟩, ⟨54, 0⟩, ⟨46, 0⟩, ⟨46, 0⟩], ⟨129444, 0⟩⟩, [0, 14], [1, 2, 15, 16]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨48, 0⟩, ⟨22, 0⟩, ⟨56, 0⟩], ⟨84348, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 0⟩, ⟨21, 0⟩, ⟨4, 0⟩, ⟨29, 0⟩], ⟨27756, 0⟩⟩, [0, 1, 2], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 13⟩, ⟨0, 29⟩], ⟨0, 37800⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [14, 15, 16, 17]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨21, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [1, 15, 28], [2, 16, 29]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 28⟩], ⟨0, 42174⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 275⟩, ⟨0, 88⟩, ⟨0, 33⟩, ⟨0, 132⟩, ⟨0, 336⟩], ⟨0, 506088⟩⟩, [3], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 8⟩, ⟨0, 3⟩, ⟨0, 12⟩, ⟨5, 0⟩], ⟨0, 22548⟩⟩, [3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨15, 0⟩, ⟨20, 0⟩, ⟨11, 0⟩, ⟨28, 0⟩], ⟨42174, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨961, 0⟩, ⟨0, 1929⟩, ⟨0, 88⟩, ⟨0, 352⟩, ⟨0, 896⟩], ⟨0, 1349568⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨103, 0⟩, ⟨11, 0⟩, ⟨44, 0⟩, ⟨112, 0⟩], ⟨168696, 0⟩⟩, [5], [7]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨129, 0⟩, ⟨11, 0⟩, ⟨44, 0⟩, ⟨112, 0⟩], ⟨168696, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨22, 0⟩], ⟨79140, 0⟩⟩, [8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨29, 0⟩], ⟨27756, 0⟩⟩, [8], [12, 13]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 5280⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨15180, 0⟩⟩, [9], [11]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨1, 0⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨5, 0⟩], ⟨0, 22548⟩⟩, [9, 10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨11220, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6288, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 714⟩, ⟨0, 0⟩, ⟨0, 609⟩, ⟨0, 1091⟩, ⟨0, 841⟩], ⟨0, 1893024⟩⟩, [14, 15, 16], [17]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 5⟩, ⟨5, 0⟩], ⟨33012, 0⟩⟩, [14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 422⟩, ⟨0, 422⟩, ⟨0, 227⟩, ⟨85, 0⟩, ⟨0, 85⟩], ⟨0, 561204⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 191⟩, ⟨0, 136⟩, ⟨0, 51⟩, ⟨30, 0⟩, ⟨0, 30⟩], ⟨0, 198072⟩⟩, [18], [20, 21, 22]⟩,
      ⟨⟨![⟨312, 0⟩, ⟨312, 0⟩, ⟨117, 0⟩, ⟨0, 195⟩, ⟨0, 25⟩], ⟨251664, 0⟩⟩, [18, 19, 20, 21, 22], [23]⟩,
      ⟨⟨![⟨62, 0⟩, ⟨232, 0⟩, ⟨87, 0⟩, ⟨0, 315⟩, ⟨0, 145⟩], ⟨0, 86016⟩⟩, [18, 19, 20, 21, 22], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨292, 0⟩, ⟨462, 0⟩, ⟨317, 0⟩, ⟨0, 85⟩, ⟨85, 0⟩], ⟨561204, 0⟩⟩, [19], [20, 21, 22]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 861⟩, ⟨0, 136⟩, ⟨80, 0⟩, ⟨0, 80⟩], ⟨0, 528192⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨67, 0⟩, ⟨17, 0⟩, ⟨0, 10⟩, ⟨10, 0⟩], ⟨66024, 0⟩⟩, [20], [22]⟩,
      ⟨⟨![⟨584, 0⟩, ⟨1269, 0⟩, ⟨289, 0⟩, ⟨0, 170⟩, ⟨170, 0⟩], ⟨1122408, 0⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 39⟩, ⟨0, 29⟩], ⟨0, 62664⟩⟩, [23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨0, 377⟩, ⟨0, 0⟩, ⟨0, 312⟩, ⟨0, 232⟩], ⟨0, 501312⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨520, 0⟩, ⟨377, 0⟩, ⟨0, 0⟩, ⟨897, 0⟩, ⟨667, 0⟩], ⟨1441272, 0⟩⟩, [24], [26]⟩,
      ⟨⟨![⟨0, 520⟩, ⟨58, 0⟩, ⟨0, 435⟩, ⟨0, 897⟩, ⟨0, 667⟩], ⟨0, 1441272⟩⟩, [24, 25, 26], [27]⟩,
      ⟨⟨![⟨0, 286⟩, ⟨0, 116⟩, ⟨0, 261⟩, ⟨0, 663⟩, ⟨0, 493⟩], ⟨0, 1065288⟩⟩, [24, 25, 26], [28, 29]⟩,
      ⟨⟨![⟨286, 0⟩, ⟨377, 0⟩, ⟨0, 0⟩, ⟨663, 0⟩, ⟨493, 0⟩], ⟨1065288, 0⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 39⟩, ⟨0, 29⟩], ⟨0, 62664⟩⟩, [27], [28, 29]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [9, 9, 9, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [10, 11, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [12, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [13, 13, 13, 14, 14, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [15, 16, 17, 17, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [18, 17, 17, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [17, 17, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [19, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 0, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [5, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [22, 23, 23, 23, 24, 25, 25, 25, 25, 25, 25], [26, 26, 26, 24, 25, 25, 25, 25, 25, 25], [27, 28, 24, 25, 25, 25, 25, 25, 25], [29, 24, 25, 25, 25, 25, 25, 25], [24, 25, 25, 25, 25, 25, 25], [30, 30, 30, 30, 30, 30], [31, 32, 33, 34, 34], [35, 33, 34, 34], [33, 34, 34], [36, 36], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨15, by decide⟩],
    161390602950985728260060282036213558722242144119921664057652568520958663278543642108035594994844678360827376722694373376⟩

theorem w150D6Packet0081_misc : w150D6Packet0081Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0081_vertices01 : sliceAll w150D6Packet0081Packet.geometry.vertices (fastVertexTest w150D6Packet0081Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0081_vertices02 : sliceAll w150D6Packet0081Packet.geometry.vertices (fastVertexTest w150D6Packet0081Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0081_vertices03 : sliceAll w150D6Packet0081Packet.geometry.vertices (fastVertexTest w150D6Packet0081Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0081_vertices04 : sliceAll w150D6Packet0081Packet.geometry.vertices (fastVertexTest w150D6Packet0081Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0081_vertices05 : sliceAll w150D6Packet0081Packet.geometry.vertices (fastVertexTest w150D6Packet0081Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0081_vertices_all : sliceLedger w150D6Packet0081Packet.geometry.vertices (fastVertexTest w150D6Packet0081Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0081_vertices01, w150D6Packet0081_vertices02, w150D6Packet0081_vertices03, w150D6Packet0081_vertices04, w150D6Packet0081_vertices05] <;> decide

theorem w150D6Packet0081_vertices_all_standard : sliceLedger w150D6Packet0081Packet.geometry.vertices (w150D6Packet0081Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0081_vertices_all

theorem w150D6Packet0081_planes01 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0081_planes02 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0081_planes03 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0081_planes04 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0081_planes05 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0081_planes06 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0081_planes07 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0081_planes08 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0081_planes09 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0081_planes10 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0081_planes11 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0081_planes12 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0081_planes13 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 36 1 = true := by
  decide +kernel

theorem w150D6Packet0081_planes_all : sliceLedger w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0081_planes01, w150D6Packet0081_planes02, w150D6Packet0081_planes03, w150D6Packet0081_planes04, w150D6Packet0081_planes05, w150D6Packet0081_planes06, w150D6Packet0081_planes07, w150D6Packet0081_planes08, w150D6Packet0081_planes09, w150D6Packet0081_planes10, w150D6Packet0081_planes11, w150D6Packet0081_planes12, w150D6Packet0081_planes13] <;> decide

theorem w150D6Packet0081_pairs01 : sliceAll (List.range w150D6Packet0081Packet.geometry.faces.length) w150D6Packet0081Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0081_pairs02 : sliceAll (List.range w150D6Packet0081Packet.geometry.faces.length) w150D6Packet0081Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0081_pairs03 : sliceAll (List.range w150D6Packet0081Packet.geometry.faces.length) w150D6Packet0081Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0081_pairs04 : sliceAll (List.range w150D6Packet0081Packet.geometry.faces.length) w150D6Packet0081Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0081_pairs05 : sliceAll (List.range w150D6Packet0081Packet.geometry.faces.length) w150D6Packet0081Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0081_pairs06 : sliceAll (List.range w150D6Packet0081Packet.geometry.faces.length) w150D6Packet0081Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0081_pairs07 : sliceAll (List.range w150D6Packet0081Packet.geometry.faces.length) w150D6Packet0081Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0081_pairs08 : sliceAll (List.range w150D6Packet0081Packet.geometry.faces.length) w150D6Packet0081Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0081_pairs_all : sliceLedger (List.range w150D6Packet0081Packet.geometry.faces.length) w150D6Packet0081Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0081_pairs01, w150D6Packet0081_pairs02, w150D6Packet0081_pairs03, w150D6Packet0081_pairs04, w150D6Packet0081_pairs05, w150D6Packet0081_pairs06, w150D6Packet0081_pairs07, w150D6Packet0081_pairs08] <;> decide

theorem w150D6Packet0081_volumes01 : sliceAll (List.finRange w150D6Packet0081Packet.masses.length) (w150D6Packet0081Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0081_volumes02 : sliceAll (List.finRange w150D6Packet0081Packet.masses.length) (w150D6Packet0081Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0081_volumes03 : sliceAll (List.finRange w150D6Packet0081Packet.masses.length) (w150D6Packet0081Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0081_volumes04 : sliceAll (List.finRange w150D6Packet0081Packet.masses.length) (w150D6Packet0081Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0081_volumes05 : sliceAll (List.finRange w150D6Packet0081Packet.masses.length) (w150D6Packet0081Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0081_volumes06 : sliceAll (List.finRange w150D6Packet0081Packet.masses.length) (w150D6Packet0081Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0081_volumes07 : sliceAll (List.finRange w150D6Packet0081Packet.masses.length) (w150D6Packet0081Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0081_volumes08 : sliceAll (List.finRange w150D6Packet0081Packet.masses.length) (w150D6Packet0081Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0081_volumes09 : sliceAll (List.finRange w150D6Packet0081Packet.masses.length) (w150D6Packet0081Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0081_volumes10 : sliceAll (List.finRange w150D6Packet0081Packet.masses.length) (w150D6Packet0081Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0081_volumes_all : sliceLedger (List.finRange w150D6Packet0081Packet.masses.length) (w150D6Packet0081Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0081_volumes01, w150D6Packet0081_volumes02, w150D6Packet0081_volumes03, w150D6Packet0081_volumes04, w150D6Packet0081_volumes05, w150D6Packet0081_volumes06, w150D6Packet0081_volumes07, w150D6Packet0081_volumes08, w150D6Packet0081_volumes09, w150D6Packet0081_volumes10] <;> decide

def w150D6Packet0081 : List (ChamberPacket 5) := [w150D6Packet0081Packet]

theorem w150D6Packet0081_checked : w150D6Packet0081.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0081_misc w150D6Packet0081_vertices_all_standard w150D6Packet0081_planes_all w150D6Packet0081_pairs_all w150D6Packet0081_volumes_all, rfl⟩

theorem w150D6Packet0081_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0081) 32651735040000000000000 111991137840 = true := by decide +kernel


end Goldbach.DS7.Finite
