import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part005
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0043 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6168, 6888, 7584, 9096, 13464], 12⟩, [⟨![519, 519, 660, 786, 1116], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![534, 582, 582, 786, 1116], 1⟩, ⟨![546, 570, 570, 786, 1128], 1⟩, ⟨![456, 660, 660, 696, 1128], 1⟩, ⟨![456, 570, 660, 786, 1128], 1⟩, ⟨![513, 513, 660, 786, 1128], 1⟩, ⟨![558, 558, 660, 696, 1128], 1⟩, ⟨![558, 558, 570, 786, 1128], 1⟩, ⟨![558, 558, 660, 708, 1116], 1⟩, ⟨![558, 558, 582, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 6, 5, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 11, 3, 4], ![0, 10, 11, 9, 4], ![0, 10, 8, 5, 4], ![0, 10, 8, 9, 4]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 15⟩], ⟨0, 35940⟩⟩, [0, 6, 8, 9], [1, 7, 10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 34368⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 21⟩], ⟨0, 47448⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨21, 0⟩, ⟨26, 0⟩, ⟨0, 0⟩], ⟨52452, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 34⟩], ⟨0, 29364⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨34368, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 2640⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨21, 0⟩, ⟨26, 0⟩, ⟨34, 0⟩], ⟨79176, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 40908⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4968⟩⟩, [8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 7, 7, 8, 8], [7, 7, 8, 8], [9, 0, 0], [0, 0], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0027 w150MassD5Chunk0027_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨8, by decide⟩],
    14134775254479536951368277501173642717889179846134769832506950454100361216⟩,
  ⟨⟨⟨![6170, 6702, 6968, 7460, 12300], 11⟩, [⟨![1808, 1808, 1808, 2028, 3348], 3⟩, ⟨![600, 600, 600, 684, 1116], 1⟩, ⟨![480, 660, 660, 676, 1124], 1⟩, ⟨![480, 660, 660, 684, 1116], 1⟩, ⟨![570, 570, 660, 684, 1116], 1⟩, ⟨![570, 570, 660, 676, 1124], 1⟩, ⟨![600, 600, 600, 676, 1124], 1⟩, ⟨![488, 660, 660, 676, 1116], 1⟩, ⟨![574, 574, 660, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 5], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 111780⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 49⟩, ⟨0, 45⟩], ⟨0, 111780⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨81360, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 45⟩], ⟨0, 30420⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨41, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨81360, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨14, by decide⟩],
    14134775254479536951368277501173642717886583687801982104409643006776311808⟩]

theorem w150D5Packet0043_fast : w150D5Packet0043.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0043_checked : w150D5Packet0043.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0043_fast

theorem w150D5Packet0043_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0043) 96745881600000000 1510445056 = true := by decide +kernel

def w150D5Packet0044 : List (ChamberPacket 4) := [
  ⟨⟨⟨![11492, 12516, 13028, 14984, 23580], 21⟩, [⟨![566, 566, 566, 786, 1116], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![534, 582, 582, 786, 1116], 1⟩, ⟨![558, 558, 582, 786, 1116], 1⟩, ⟨![558, 558, 570, 786, 1128], 1⟩, ⟨![546, 570, 570, 786, 1128], 1⟩, ⟨![456, 660, 660, 696, 1128], 1⟩, ⟨![558, 558, 660, 696, 1128], 1⟩, ⟨![558, 558, 660, 708, 1116], 1⟩, ⟨![600, 600, 600, 684, 1116], 1⟩, ⟨![480, 660, 660, 676, 1124], 1⟩, ⟨![480, 660, 660, 684, 1116], 1⟩, ⟨![570, 570, 660, 684, 1116], 1⟩, ⟨![570, 570, 660, 676, 1124], 1⟩, ⟨![600, 600, 600, 676, 1124], 1⟩, ⟨![476, 660, 660, 676, 1128], 1⟩, ⟨![568, 568, 660, 676, 1128], 1⟩, ⟨![1796, 1796, 1796, 2028, 3384], 3⟩, ⟨![562, 562, 562, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 3, 4], ![0, 1, 8, 7, 4], ![0, 9, 10, 11, 12], ![0, 9, 10, 13, 12], ![0, 9, 14, 10, 13], ![0, 15, 1, 11, 12], ![0, 15, 1, 8, 12], ![0, 15, 10, 11, 12], ![0, 15, 10, 13, 12], ![0, 15, 1, 8, 7], ![0, 15, 1, 6, 7], ![0, 15, 16, 8, 12], ![0, 15, 16, 13, 12], ![0, 15, 16, 8, 7], ![0, 17, 14, 10, 13], ![0, 17, 15, 10, 13], ![0, 17, 15, 16, 13], ![0, 17, 6, 5, 4], ![0, 17, 6, 7, 4], ![0, 17, 18, 5, 4], ![0, 17, 15, 6, 7], ![0, 17, 15, 16, 7]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2484⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 52⟩, ⟨0, 60⟩], ⟨0, 91308⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 34⟩], ⟨0, 26724⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨59, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨71316, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨57732, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨55972, 0⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 6540⟩⟩, [0, 1, 2, 3, 4, 5], [21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 13⟩, ⟨68, 0⟩, ⟨0, 0⟩], ⟨57732, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨13, 0⟩, ⟨68, 0⟩, ⟨68, 0⟩], ⟨111180, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 111780⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 49⟩, ⟨0, 45⟩], ⟨0, 111780⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨0, 50940⟩⟩, [6, 7, 8], [9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩], ⟨0, 133476⟩⟩, [6, 7, 8], [18, 19, 20]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 17⟩], ⟨0, 45624⟩⟩, [6, 7, 8], [21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 1880⟩, ⟨0, 2068⟩, ⟨0, 1107⟩, ⟨0, 1175⟩], ⟨0, 3784680⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨0, 59⟩, ⟨0, 47⟩], ⟨36072, 0⟩⟩, [9, 10, 15], [11, 12, 16]⟩,
      ⟨⟨![⟨0, 376⟩, ⟨0, 376⟩, ⟨0, 259⟩, ⟨0, 235⟩], ⟨0, 756936⟩⟩, [9, 10, 15], [13, 14, 17]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 49⟩, ⟨0, 46⟩, ⟨0, 46⟩], ⟨0, 114264⟩⟩, [9, 10], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 47⟩], ⟨0, 68072⟩⟩, [9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 53⟩, ⟨0, 47⟩], ⟨0, 120144⟩⟩, [9, 10, 11, 12, 13, 14, 15, 16, 17], [21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 188⟩, ⟨0, 2287⟩, ⟨0, 2115⟩], ⟨0, 3063240⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 52072⟩⟩, [11, 12, 16], [13, 14, 17]⟩,
      ⟨⟨![⟨0, 2115⟩, ⟨0, 2209⟩, ⟨184, 0⟩, ⟨0, 0⟩], ⟨0, 2343240⟩⟩, [11, 12], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 6392⟩, ⟨0, 5922⟩, ⟨0, 4873⟩, ⟨0, 3995⟩], ⟨0, 12867912⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨2397, 0⟩, ⟨1927, 0⟩, ⟨368, 0⟩, ⟨0, 0⟩], ⟨2655672, 0⟩⟩, [13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 506⟩, ⟨0, 506⟩, ⟨0, 473⟩, ⟨0, 441⟩], ⟨0, 1187136⟩⟩, [18], [19, 20]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 49⟩], ⟨0, 131904⟩⟩, [18, 19, 20], [21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 495⟩, ⟨0, 517⟩, ⟨0, 473⟩, ⟨0, 441⟩], ⟨0, 1187136⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨925, 0⟩, ⟨10, 0⟩, ⟨1870, 0⟩, ⟨833, 0⟩], ⟨2242368, 0⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 220⟩, ⟨0, 98⟩], ⟨0, 263808⟩⟩, [21, 22], [23]⟩,
      ⟨⟨![⟨925, 0⟩, ⟨925, 0⟩, ⟨955, 0⟩, ⟨833, 0⟩], ⟨2242368, 0⟩⟩, [21, 22], [24, 25]⟩,
      ⟨⟨![⟨2585, 0⟩, ⟨2585, 0⟩, ⟨2915, 0⟩, ⟨2401, 0⟩], ⟨6463296, 0⟩⟩, [23], [24, 25]⟩,
      ⟨⟨![⟨935, 0⟩, ⟨915, 0⟩, ⟨955, 0⟩, ⟨833, 0⟩], ⟨2242368, 0⟩⟩, [24], [25]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6], [7, 8, 8, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6], [8, 8, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6], [1, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6], [9, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13], [10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13], [11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13], [14, 15, 15, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19], [15, 15, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19], [20, 21, 21, 22, 22, 22, 18, 18, 18, 19, 19, 19, 19, 19], [21, 21, 22, 22, 22, 18, 18, 18, 19, 19, 19, 19, 19], [23, 24, 24, 24, 18, 18, 18, 19, 19, 19, 19, 19], [24, 24, 24, 18, 18, 18, 19, 19, 19, 19, 19], [15, 16, 18, 18, 18, 19, 19, 19, 19, 19], [21, 18, 18, 18, 19, 19, 19, 19, 19], [18, 18, 18, 19, 19, 19, 19, 19], [25, 25, 26, 26, 26, 26, 26], [27, 26, 26, 26, 26, 26], [26, 26, 26, 26, 26], [28, 29, 30, 30], [29, 30, 30], [31, 31], [32], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0028 w150MassD5Chunk0028_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨10, by decide⟩],
    14134775254479536951368277501173642717886583697705502418692685205935751168⟩,
  ⟨⟨⟨![4180, 4258, 4621, 6210, 9531], 8⟩, [⟨![538, 538, 538, 786, 1200], 1⟩, ⟨![507, 507, 600, 786, 1200], 1⟩, ⟨![507, 507, 609, 786, 1191], 1⟩, ⟨![516, 516, 600, 768, 1200], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩, ⟨![558, 558, 558, 786, 1140], 1⟩, ⟨![558, 558, 558, 726, 1200], 1⟩, ⟨![498, 558, 558, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨20, 0⟩, ⟨51, 0⟩, ⟨31, 0⟩, ⟨20, 0⟩], ⟨70596, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨17, 0⟩, ⟨0, 3⟩, ⟨0, 14⟩], ⟨0, 11004⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨17, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨14, by decide⟩],
    14134775254479536951368277501173620939817707681103210116481987542912073728⟩]

theorem w150D5Packet0044_fast : w150D5Packet0044.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0044_checked : w150D5Packet0044.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0044_fast

theorem w150D5Packet0044_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0044) 96745881600000000 1514405792 = true := by decide +kernel

def w150D5Packet0045 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2526, 2544, 3027, 3912, 5991], 5⟩, [⟨![498, 498, 618, 786, 1200], 1⟩, ⟨![507, 507, 600, 786, 1200], 1⟩, ⟨![507, 507, 609, 786, 1191], 1⟩, ⟨![516, 516, 600, 768, 1200], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨15, by decide⟩],
    14134775254479536951368277501173620939817707681103361232209437172535656448⟩,
  ⟨⟨⟨![7845, 9183, 9687, 12162, 18723], 16⟩, [⟨![456, 615, 615, 786, 1128], 1⟩, ⟨![558, 558, 558, 786, 1140], 1⟩, ⟨![558, 558, 558, 726, 1200], 1⟩, ⟨![516, 516, 600, 768, 1200], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩, ⟨![498, 558, 558, 786, 1200], 1⟩, ⟨![507, 507, 609, 786, 1191], 1⟩, ⟨![456, 579, 579, 786, 1200], 1⟩, ⟨![456, 600, 600, 744, 1200], 1⟩, ⟨![456, 558, 600, 786, 1200], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![456, 558, 660, 786, 1140], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![456, 570, 660, 786, 1128], 1⟩, ⟨![456, 660, 660, 696, 1128], 1⟩, ⟨![546, 570, 570, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 8, 10, 3], ![0, 7, 2, 10, 3], ![0, 8, 6, 3, 4], ![0, 8, 9, 6, 4], ![0, 8, 9, 11, 6], ![0, 8, 12, 6, 3], ![0, 8, 12, 10, 3], ![0, 8, 12, 11, 6], ![0, 13, 1, 2, 3], ![0, 13, 1, 6, 3], ![0, 13, 12, 6, 3], ![0, 13, 12, 10, 3], ![0, 13, 12, 11, 6], ![0, 13, 2, 10, 3], ![0, 13, 14, 1, 2], ![0, 13, 14, 12, 10], ![0, 13, 14, 15, 1], ![0, 13, 14, 2, 10]], [
      ⟨⟨![⟨0, 133⟩, ⟨0, 24⟩, ⟨0, 214⟩, ⟨0, 0⟩], ⟨0, 207018⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨133, 0⟩, ⟨24, 0⟩, ⟨214, 0⟩, ⟨133, 0⟩], ⟨311556, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 19⟩], ⟨0, 32208⟩⟩, [0, 1, 2, 15, 16], [3, 4, 5, 6, 7, 8, 20]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 2484⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨15, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩], ⟨59148, 0⟩⟩, [0, 1, 2], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨5, 0⟩, ⟨0, 5⟩, ⟨17, 0⟩], ⟨17922, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 20⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨0, 34⟩], ⟨0, 35844⟩⟩, [3, 4], [8]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨19, 0⟩, ⟨0, 5⟩], ⟨2400, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨5, 0⟩, ⟨13, 0⟩, ⟨5, 0⟩], ⟨20928, 0⟩⟩, [3, 4, 5, 6, 7, 8], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 912⟩⟩, [5, 9, 12], [6, 10, 11, 14]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨5, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨3192, 0⟩⟩, [5, 12], [7, 13]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨10, 0⟩, ⟨0, 10⟩, ⟨10, 0⟩], ⟨15612, 0⟩⟩, [5, 6, 7], [8]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨10, 0⟩, ⟨0, 10⟩, ⟨0, 0⟩], ⟨7752, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨10, 0⟩, ⟨228, 0⟩, ⟨0, 85⟩], ⟨101448, 0⟩⟩, [9], [12, 13, 14]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨15, 0⟩, ⟨19, 0⟩, ⟨15, 0⟩], ⟨48204, 0⟩⟩, [9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨0, 142⟩, ⟨0, 85⟩, ⟨323, 0⟩, ⟨0, 85⟩], ⟨14808, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨238, 0⟩, ⟨105, 0⟩, ⟨133, 0⟩, ⟨0, 85⟩], ⟨188088, 0⟩⟩, [10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 10⟩, ⟨10, 0⟩, ⟨0, 0⟩], ⟨0, 7752⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨133, 0⟩], ⟨15816, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 53172⟩⟩, [15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨29574, 0⟩⟩, [15, 16], [21, 22, 23, 24]⟩,
      ⟨⟨![⟨184, 0⟩, ⟨85, 0⟩, ⟨85, 0⟩, ⟨75, 0⟩], ⟨247404, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩], ⟨0, 50028⟩⟩, [17], [19]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨15096, 0⟩⟩, [17, 18, 19, 22], [20, 24]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨48204, 0⟩⟩, [17, 18, 19], [21, 22, 23, 24]⟩,
      ⟨⟨![⟨0, 187⟩, ⟨0, 85⟩, ⟨0, 85⟩, ⟨0, 75⟩], ⟨0, 248772⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨5, 0⟩], ⟨20928, 0⟩⟩, [20], [21, 22, 23, 24]⟩,
      ⟨⟨![⟨0, 36⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 50688⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨42936, 0⟩⟩, [21], [23]⟩,
      ⟨⟨![⟨0, 29⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47496⟩⟩, [21], [24]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2928, 0⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 9⟩], ⟨0, 24072⟩⟩, [23], [24]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 3, 3, 3, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [3, 3, 3, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 10, 11, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [12, 11, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [11, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 9, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [15, 16, 16, 16, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [16, 16, 16, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [10, 9, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [17, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [18, 19, 19, 19, 2, 20, 20, 20, 20], [19, 19, 19, 2, 20, 20, 20, 20], [21, 22, 23, 24, 24, 24, 24], [25, 23, 24, 24, 24, 24], [23, 24, 24, 24, 24], [26, 26, 26, 26], [27, 28, 29], [30, 23], [31], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0029 w150MassD5Chunk0029_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨9, by decide⟩],
    14134775254479536951368277501173620939817707047277910002367286794560471040⟩]

theorem w150D5Packet0045_fast : w150D5Packet0045.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0045_checked : w150D5Packet0045.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0045_fast

theorem w150D5Packet0045_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0045) 96745881600000000 4742388000 = true := by decide +kernel


end Goldbach.DS7.Finite
