import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part006
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0049 : List (ChamberPacket 4) := [
  ⟨⟨⟨![12560, 13532, 14018, 16110, 26580], 23⟩, [⟨![1796, 1796, 1796, 2028, 3384], 3⟩, ⟨![456, 660, 660, 696, 1128], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![558, 558, 600, 684, 1200], 1⟩, ⟨![558, 558, 660, 684, 1140], 1⟩, ⟨![558, 558, 558, 726, 1200], 1⟩, ⟨![558, 558, 660, 696, 1128], 1⟩, ⟨![558, 558, 570, 786, 1128], 1⟩, ⟨![558, 558, 558, 786, 1140], 1⟩, ⟨![546, 570, 570, 786, 1128], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![524, 600, 600, 676, 1200], 1⟩, ⟨![562, 562, 600, 676, 1200], 1⟩, ⟨![562, 562, 660, 676, 1140], 1⟩, ⟨![476, 660, 660, 676, 1128], 1⟩, ⟨![568, 568, 660, 676, 1128], 1⟩, ⟨![562, 562, 562, 786, 1128], 1⟩, ⟨![1724, 1724, 1724, 2028, 3600], 3⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 7, 5, 4], ![0, 1, 7, 8, 9], ![0, 1, 7, 9, 6], ![0, 1, 7, 6, 4], ![0, 1, 10, 8, 9], ![0, 11, 2, 3, 4], ![0, 11, 2, 5, 4], ![0, 11, 12, 3, 4], ![0, 11, 12, 13, 4], ![0, 11, 14, 5, 4], ![0, 11, 14, 13, 4], ![0, 15, 1, 2, 5], ![0, 15, 1, 7, 5], ![0, 15, 11, 2, 5], ![0, 15, 11, 14, 5], ![0, 15, 16, 7, 5], ![0, 15, 16, 14, 5], ![0, 17, 10, 8, 9], ![0, 18, 6, 3, 4], ![0, 18, 12, 3, 4], ![0, 18, 12, 13, 4]], [
      ⟨⟨![⟨322, 0⟩, ⟨0, 288⟩, ⟨1037, 0⟩, ⟨0, 0⟩], ⟨641172, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨29, 0⟩, ⟨29, 0⟩, ⟨0, 61⟩, ⟨305, 0⟩], ⟨204384, 0⟩⟩, [0, 1, 3], [2, 6]⟩,
      ⟨⟨![⟨163, 0⟩, ⟨41, 0⟩, ⟨0, 0⟩, ⟨1037, 0⟩], ⟨823140, 0⟩⟩, [0, 1], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨61, 0⟩], ⟨59196, 0⟩⟩, [0, 1, 3], [4, 7]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 61⟩], ⟨0, 48420⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨46, 0⟩, ⟨61, 0⟩, ⟨0, 0⟩], ⟨91596, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨165, 0⟩, ⟨0, 0⟩, ⟨122, 0⟩], ⟨280032, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [20]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 61⟩, ⟨0, 61⟩], ⟨0, 86136⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [21, 22, 23]⟩,
      ⟨⟨![⟨485, 0⟩, ⟨0, 247⟩, ⟨1037, 0⟩, ⟨1037, 0⟩], ⟨1464312, 0⟩⟩, [2], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨365, 0⟩, ⟨365, 0⟩, ⟨305, 0⟩, ⟨549, 0⟩], ⟨990744, 0⟩⟩, [2], [7]⟩,
      ⟨⟨![⟨163, 0⟩, ⟨163, 0⟩, ⟨0, 122⟩, ⟨1037, 0⟩], ⟨823140, 0⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨945, 0⟩, ⟨1860, 0⟩, ⟨0, 0⟩, ⟨1037, 0⟩], ⟨2380272, 0⟩⟩, [3, 4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 945⟩, ⟨0, 945⟩, ⟨0, 915⟩, ⟨0, 1037⟩], ⟨0, 2380272⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 365⟩, ⟨0, 365⟩, ⟨0, 305⟩, ⟨0, 549⟩], ⟨0, 990744⟩⟩, [4], [6]⟩,
      ⟨⟨![⟨0, 485⟩, ⟨0, 485⟩, ⟨0, 305⟩, ⟨0, 1037⟩], ⟨0, 1464312⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨322, 0⟩, ⟨0, 228⟩, ⟨935, 0⟩, ⟨322, 0⟩], ⟨833700, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 92⟩, ⟨0, 92⟩, ⟨0, 110⟩, ⟨0, 917⟩], ⟨0, 795900⟩⟩, [8, 9, 12], [10, 11, 13]⟩,
      ⟨⟨![⟨0, 184⟩, ⟨0, 404⟩, ⟨0, 0⟩, ⟨0, 2989⟩], ⟨0, 2372580⟩⟩, [8, 9], [12, 13]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨46, 0⟩, ⟨55, 0⟩, ⟨46, 0⟩], ⟨119100, 0⟩⟩, [8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨6972, 0⟩⟩, [8, 9, 10, 11, 12, 13], [20]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 55⟩, ⟨0, 1⟩], ⟨0, 34800⟩⟩, [8, 9, 10, 11, 12, 13], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 21⟩], ⟨0, 14196⟩⟩, [10, 22], [11, 23]⟩,
      ⟨⟨![⟨874, 0⟩, ⟨0, 776⟩, ⟨2695, 0⟩, ⟨49, 0⟩], ⟨1705200, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩], ⟨42024, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 5⟩], ⟨0, 6972⟩⟩, [14, 15, 18], [16, 17, 19]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨41, 0⟩, ⟨61, 0⟩, ⟨0, 0⟩], ⟨91596, 0⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 165⟩, ⟨92, 0⟩], ⟨0, 36588⟩⟩, [14, 15, 16, 17, 18, 19], [20]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 50⟩, ⟨0, 23⟩], ⟨0, 73020⟩⟩, [14, 15, 16, 17, 18, 19], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨43, 0⟩, ⟨55, 0⟩, ⟨46, 0⟩], ⟨119100, 0⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 91⟩], ⟨0, 160296⟩⟩, [20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 21⟩], ⟨0, 14196⟩⟩, [21], [22, 23]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 7, 7, 7], [1, 2, 2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 7, 7, 7], [8, 8, 8, 8, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 7, 7, 7], [3, 10, 1, 11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 7, 7, 7], [12, 13, 11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 7, 7, 7], [14, 11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 7, 7, 7], [11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 7, 7, 7], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 7, 7, 7], [15, 16, 16, 17, 17, 18, 18, 18, 18, 18, 18, 19, 20, 20, 20], [16, 16, 17, 17, 18, 18, 18, 18, 18, 18, 19, 20, 20, 20], [21, 22, 22, 18, 18, 18, 18, 18, 18, 19, 20, 20, 20], [22, 22, 18, 18, 18, 18, 18, 18, 19, 20, 20, 20], [16, 18, 18, 18, 18, 18, 18, 19, 20, 20, 20], [18, 18, 18, 18, 18, 18, 19, 20, 20, 20], [23, 24, 24, 25, 25, 26, 27, 27, 27], [24, 24, 25, 25, 26, 27, 27, 27], [28, 29, 29, 26, 27, 27, 27], [29, 29, 26, 27, 27, 27], [24, 26, 27, 27, 27], [26, 27, 27, 27], [30, 30, 30], [31, 31], [21], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨19, by decide⟩],
    14134775254479536951368277501173620939815100757643840762717809572770217984⟩]

theorem w150D5Packet0049_fast : w150D5Packet0049.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0049_checked : w150D5Packet0049.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0049_fast

theorem w150D5Packet0049_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0049) 96745881600000000 3287909376 = true := by decide +kernel

def w150D5Packet0050 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6296, 7128, 7576, 8144, 14056], 12⟩, [⟨![558, 558, 660, 676, 1148], 1⟩, ⟨![558, 558, 608, 676, 1200], 1⟩, ⟨![524, 600, 600, 676, 1200], 1⟩, ⟨![562, 562, 600, 676, 1200], 1⟩, ⟨![558, 558, 600, 684, 1200], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![562, 562, 660, 676, 1140], 1⟩, ⟨![558, 558, 660, 684, 1140], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 5], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 9, 4], ![0, 7, 10, 5, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 11, 6, 2, 5], ![0, 11, 7, 2, 5], ![0, 11, 7, 10, 5]], [
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 21204⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 21⟩], ⟨0, 35400⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩], ⟨28200, 0⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨47, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨66000, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩], ⟨11460, 0⟩⟩, [3, 10], [4, 11]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 54684⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 765⟩, ⟨0, 705⟩, ⟨0, 98⟩, ⟨0, 735⟩], ⟨0, 1381800⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 255⟩, ⟨0, 235⟩, ⟨0, 34⟩, ⟨0, 255⟩], ⟨0, 468240⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 11460⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 30⟩], ⟨0, 77604⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [8, 9, 9, 7, 7, 7], [9, 9, 7, 7, 7], [10, 7, 7, 7], [7, 7, 7], [2, 2], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0033 w150MassD5Chunk0033_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨3, by decide⟩],
    14134775254479536951368277501173620939815100757643991878445259202393800704⟩,
  ⟨⟨⟨![3904, 5040, 5056, 5424, 9376], 8⟩, [⟨![456, 660, 660, 676, 1148], 1⟩, ⟨![508, 608, 608, 676, 1200], 1⟩, ⟨![524, 600, 600, 676, 1200], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 3]], [
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨28200, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨11460, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨7, by decide⟩],
    14134775254479536951368277501173620939815100757643992468740506611146031104⟩,
  ⟨⟨⟨![5684, 5864, 6176, 8432, 13444], 11⟩, [⟨![538, 538, 538, 786, 1200], 1⟩, ⟨![456, 558, 558, 786, 1242], 1⟩, ⟨![524, 524, 524, 786, 1242], 1⟩, ⟨![524, 524, 524, 752, 1276], 1⟩, ⟨![507, 507, 558, 786, 1242], 1⟩, ⟨![558, 558, 558, 684, 1242], 1⟩, ⟨![507, 507, 600, 786, 1200], 1⟩, ⟨![516, 516, 600, 768, 1200], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩, ⟨![558, 558, 558, 726, 1200], 1⟩, ⟨![498, 558, 558, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 7, 8], ![0, 5, 6, 1, 4], ![0, 5, 6, 8, 1], ![0, 9, 5, 8, 1], ![0, 9, 5, 7, 8], ![0, 9, 10, 8, 1]], [
      ⟨⟨![⟨10, 0⟩, ⟨10, 0⟩, ⟨31, 0⟩, ⟨0, 21⟩], ⟨10932, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨0, 0⟩], ⟨54876, 0⟩⟩, [0], [5, 6, 7]⟩,
      ⟨⟨![⟨597, 0⟩, ⟨597, 0⟩, ⟨744, 0⟩, ⟨380, 0⟩], ⟨1341324, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨10, 0⟩, ⟨31, 0⟩, ⟨10, 0⟩], ⟨35298, 0⟩⟩, [1], [3, 4]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨51, 0⟩, ⟨31, 0⟩, ⟨20, 0⟩], ⟨70596, 0⟩⟩, [1, 2, 3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 10⟩], ⟨0, 35298⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨24, 0⟩, ⟨17, 0⟩, ⟨10, 0⟩], ⟨35298, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 17⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨51, 0⟩, ⟨31, 0⟩, ⟨34, 0⟩], ⟨81600, 0⟩⟩, [5, 6], [7]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1], [2, 3, 3, 4, 4, 4], [5, 5, 4, 4, 4], [6, 4, 4, 4], [4, 4, 4], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0034 w150MassD5Chunk0034_checked ⟨15, by decide⟩],
    14134775254479536951368277501173610050781966211072379288494549726329307136⟩]

theorem w150D5Packet0050_fast : w150D5Packet0050.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0050_checked : w150D5Packet0050.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0050_fast

theorem w150D5Packet0050_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0050) 96745881600000000 1096064448 = true := by decide +kernel


end Goldbach.DS7.Finite
