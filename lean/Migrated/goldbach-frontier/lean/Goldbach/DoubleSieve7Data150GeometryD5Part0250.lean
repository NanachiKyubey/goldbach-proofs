import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part030
import Goldbach.DoubleSieve7Data150MassD5Part031
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0250 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4788, 6736, 7420, 8414, 8642], 10⟩, [⟨![456, 672, 676, 898, 898], 1⟩, ⟨![456, 676, 786, 841, 841], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![456, 676, 676, 896, 896], 1⟩, ⟨![456, 676, 786, 786, 896], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![460, 672, 676, 896, 896], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩, ⟨![456, 672, 786, 843, 843], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 3, 6, 7], ![0, 5, 3, 8, 6], ![0, 5, 3, 4, 8], ![0, 5, 2, 3, 4], ![0, 9, 5, 4, 8], ![0, 9, 5, 2, 4], ![0, 9, 1, 2, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 3820⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 35608⟩⟩, [0], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨57, 0⟩, ⟨0, 0⟩], ⟨13452, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨112, 0⟩, ⟨110, 0⟩], ⟨211452, 0⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨56, 0⟩, ⟨55, 0⟩], ⟨87246, 0⟩⟩, [1, 2, 3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨57, 0⟩, ⟨114, 0⟩, ⟨114, 0⟩], ⟨218652, 0⟩⟩, [2, 3], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨57, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨44160, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨57, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨43248, 0⟩⟩, [5, 6], [7]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1], [2, 2, 3, 4, 4, 4], [3, 5, 4, 4, 4], [5, 4, 4, 4], [4, 4, 4], [6, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨25, by decide⟩],
    14134774938542650960768657096702679001941593060592974739893273843090849792⟩,
  ⟨⟨⟨![4430, 6072, 6410, 7400, 8088], 9⟩, [⟨![456, 676, 676, 892, 900], 1⟩, ⟨![456, 676, 676, 896, 896], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![456, 676, 786, 786, 896], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![456, 676, 782, 786, 900], 1⟩, ⟨![562, 676, 676, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 4], ![0, 1, 5, 4, 6], ![0, 7, 5, 2, 4], ![0, 7, 5, 4, 6], ![0, 7, 8, 4, 6]], [
      ⟨⟨![⟨2, 0⟩, ⟨55, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨39444, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 53⟩, ⟨0, 55⟩], ⟨0, 109056⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨38092, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 110408⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨31, by decide⟩],
    14134774938542650960768657096702679001941593060592993924505967008931643392⟩,
  ⟨⟨⟨![5880, 8088, 8520, 9840, 10872], 12⟩, [⟨![456, 672, 786, 786, 900], 1⟩, ⟨![456, 676, 676, 880, 912], 1⟩, ⟨![456, 676, 770, 786, 912], 1⟩, ⟨![456, 672, 774, 786, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩, ⟨![550, 676, 676, 786, 912], 1⟩, ⟨![456, 672, 676, 884, 912], 1⟩, ⟨![456, 676, 676, 892, 900], 1⟩, ⟨![562, 676, 676, 786, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![456, 676, 782, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 6, 4], ![0, 7, 1, 5, 4], ![0, 7, 1, 6, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 6, 4], ![0, 7, 10, 9, 4], ![0, 7, 1, 2, 5], ![0, 7, 11, 2, 5], ![0, 7, 11, 8, 5]], [
      ⟨⟨![⟨55, 0⟩, ⟨196, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨233820, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 30012⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨49, 0⟩, ⟨55, 0⟩], ⟨143784, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4716, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨0, 2695⟩, ⟨0, 98⟩, ⟨0, 0⟩], ⟨0, 1938228⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨2915, 0⟩, ⟨2915, 0⟩, ⟨2597, 0⟩, ⟨2585, 0⟩], ⟨7361172, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 110⟩, ⟨49, 0⟩, ⟨55, 0⟩], ⟨32904, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨38532, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 34044⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨135036, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨212, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩], ⟨245232, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨129636, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [6, 8, 8, 7, 7, 7], [8, 8, 7, 7, 7], [9, 7, 7, 7], [7, 7, 7], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨11, by decide⟩],
    14134774938542650960768657096702330552797866019606407428907956878283112448⟩]

theorem w150D5Packet0250_fast : w150D5Packet0250.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0250_checked : w150D5Packet0250.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0250_fast

theorem w150D5Packet0250_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0250) 96745881600000000 441047040 = true := by decide +kernel

def w150D5Packet0251 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3840, 5392, 5600, 6480, 7488], 8⟩, [⟨![456, 676, 676, 786, 1006], 1⟩, ⟨![456, 672, 676, 786, 1010], 1⟩, ⟨![456, 672, 774, 786, 912], 1⟩, ⟨![456, 672, 676, 884, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩, ⟨![456, 676, 676, 880, 912], 1⟩, ⟨![456, 676, 770, 786, 912], 1⟩, ⟨![550, 676, 676, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨49, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨36960, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨49, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨35388, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨34036, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨15, by decide⟩],
    14134774938542650960768657096702156328226002499113114181108951812958846976⟩,
  ⟨⟨⟨![4784, 6744, 8008, 8120, 8344], 10⟩, [⟨![456, 672, 824, 824, 824], 1⟩, ⟨![1368, 2028, 2468, 2468, 2468], 3⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![456, 676, 786, 841, 841], 1⟩, ⟨![456, 676, 786, 786, 896], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![456, 672, 786, 843, 843], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 14416⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 57⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨0, 44160⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 57⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 44160⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨19, by decide⟩],
    14134774938542650176130940173367583522467915159634672727098843285086535680⟩,
  ⟨⟨⟨![6302, 6979, 7404, 7600, 7715], 10⟩, [⟨![660, 735, 735, 735, 735], 1⟩, ⟨![1980, 2028, 2264, 2264, 2264], 3⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![660, 676, 739, 739, 786], 1⟩, ⟨![456, 786, 786, 786, 786], 1⟩, ⟨![660, 684, 684, 786, 786], 1⟩, ⟨![660, 718, 718, 718, 786], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 59⟩, ⟨0, 8⟩, ⟨0, 59⟩, ⟨0, 59⟩], ⟨0, 131550⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨0, 16⟩, ⟨0, 118⟩, ⟨0, 118⟩], ⟨0, 226800⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨0, 16⟩, ⟨0, 110⟩, ⟨0, 126⟩], ⟨0, 226800⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨23, by decide⟩],
    14134774885886505126490087131770559352840522237124106665803724242741624832⟩,
  ⟨⟨⟨![4982, 5576, 5781, 5977, 6484], 8⟩, [⟨![660, 718, 718, 718, 786], 1⟩, ⟨![660, 676, 739, 739, 786], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![660, 676, 692, 692, 880], 1⟩, ⟨![660, 684, 684, 786, 786], 1⟩, ⟨![456, 786, 786, 786, 786], 1⟩, ⟨![660, 684, 684, 684, 888], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 3, 6, 7], ![0, 5, 3, 7, 4], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨0, 21⟩, ⟨13, 0⟩, ⟨0, 21⟩, ⟨0, 0⟩], ⟨0, 19604⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 47⟩, ⟨47, 0⟩, ⟨0, 0⟩], ⟨36300, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨0, 39⟩, ⟨55, 0⟩, ⟨8, 0⟩], ⟨58812, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0180 w150MassD5Chunk0180_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨2, by decide⟩],
    14134774885886505126490087131769862454553068155150933674607703981444562944⟩]

theorem w150D5Packet0251_fast : w150D5Packet0251.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0251_checked : w150D5Packet0251.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0251_fast

theorem w150D5Packet0251_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0251) 96745881600000000 4376306176 = true := by decide +kernel


end Goldbach.DS7.Finite
