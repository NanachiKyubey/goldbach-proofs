import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part009
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0072 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4239, 4563, 5667, 7260, 10671], 9⟩, [⟨![456, 498, 660, 786, 1200], 1⟩, ⟨![456, 558, 600, 786, 1200], 1⟩, ⟨![456, 456, 660, 888, 1140], 1⟩, ⟨![456, 516, 600, 828, 1200], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩, ⟨![507, 507, 609, 786, 1191], 1⟩, ⟨![456, 558, 660, 786, 1140], 1⟩, ⟨![456, 456, 660, 828, 1200], 1⟩, ⟨![498, 498, 618, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 5], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨7, 0⟩], ⟨32940, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨7, 0⟩], ⟨31572, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 17⟩, ⟨0, 10⟩, ⟨0, 7⟩], ⟨0, 23760⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨9180, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 17⟩, ⟨0, 10⟩, ⟨0, 17⟩], ⟨0, 31620⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨7, by decide⟩],
    14134775254479536951368254117147423645371015788320737657566421929263366144⟩,
  ⟨⟨⟨![5571, 5811, 6825, 8874, 12519], 11⟩, [⟨![513, 513, 660, 786, 1128], 1⟩, ⟨![507, 507, 660, 786, 1140], 1⟩, ⟨![456, 456, 660, 888, 1140], 1⟩, ⟨![456, 558, 660, 786, 1140], 1⟩, ⟨![507, 507, 609, 786, 1191], 1⟩, ⟨![558, 558, 570, 786, 1128], 1⟩, ⟨![546, 570, 570, 786, 1128], 1⟩, ⟨![558, 558, 558, 798, 1128], 1⟩, ⟨![558, 558, 558, 786, 1140], 1⟩, ⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![456, 570, 660, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 7, 8], ![0, 9, 2, 3, 4], ![0, 9, 10, 3, 4], ![0, 9, 10, 6, 8], ![0, 9, 10, 8, 4], ![0, 9, 6, 7, 8]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨29232, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨19, 0⟩, ⟨0, 4⟩, ⟨19, 0⟩], ⟨29736, 0⟩⟩, [0], [2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 19⟩, ⟨0, 30⟩, ⟨0, 0⟩], ⟨0, 54684⟩⟩, [1], [2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨19, 0⟩, ⟨0, 4⟩, ⟨17, 0⟩], ⟨28164, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨0, 2⟩, ⟨17, 0⟩], ⟨29484, 0⟩⟩, [2], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1812, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 4⟩, ⟨17, 0⟩], ⟨28164, 0⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨19, 0⟩, ⟨30, 0⟩, ⟨34, 0⟩], ⟨81408, 0⟩⟩, [3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 40704⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2], [3, 3, 3, 4], [5, 6, 7], [8, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨14, by decide⟩],
    14134775254479536951368254117147423645371005647115784716003760326014140416⟩,
  ⟨⟨⟨![3813, 3957, 5187, 6432, 9411], 8⟩, [⟨![477, 477, 660, 786, 1200], 1⟩, ⟨![507, 507, 660, 786, 1140], 1⟩, ⟨![456, 456, 660, 888, 1140], 1⟩, ⟨![456, 558, 660, 786, 1140], 1⟩, ⟨![507, 507, 609, 786, 1191], 1⟩, ⟨![456, 456, 660, 828, 1200], 1⟩, ⟨![456, 498, 660, 786, 1200], 1⟩, ⟨![498, 498, 618, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 27⟩, ⟨0, 7⟩, ⟨0, 20⟩, ⟨0, 7⟩], ⟨0, 34920⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 27⟩, ⟨0, 7⟩, ⟨0, 20⟩, ⟨0, 17⟩], ⟨0, 42780⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 20⟩, ⟨0, 17⟩], ⟨0, 42780⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨18, by decide⟩],
    14134775254479536951368254117147423645371005647115935831731209955637723136⟩,
  ⟨⟨⟨![2782, 2806, 2818, 3942, 5652], 5⟩, [⟨![562, 562, 562, 786, 1128], 1⟩, ⟨![546, 570, 570, 786, 1128], 1⟩, ⟨![558, 558, 570, 786, 1128], 1⟩, ⟨![558, 558, 558, 798, 1128], 1⟩, ⟨![558, 558, 558, 786, 1140], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨19, by decide⟩],
    14134775254479536951368254117147423645368409498686517302189495077849530368⟩]

theorem w150D5Packet0072_fast : w150D5Packet0072.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0072_checked : w150D5Packet0072.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0072_fast

theorem w150D5Packet0072_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0072) 96745881600000000 2860920000 = true := by decide +kernel

def w150D5Packet0073 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5450, 5792, 6218, 8814, 13326], 11⟩, [⟨![538, 538, 538, 786, 1200], 1⟩, ⟨![456, 558, 558, 828, 1200], 1⟩, ⟨![524, 524, 524, 828, 1200], 1⟩, ⟨![507, 507, 558, 786, 1242], 1⟩, ⟨![486, 486, 600, 828, 1200], 1⟩, ⟨![524, 524, 524, 786, 1242], 1⟩, ⟨![456, 558, 558, 786, 1242], 1⟩, ⟨![456, 516, 600, 828, 1200], 1⟩, ⟨![498, 558, 558, 786, 1200], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩, ⟨![507, 507, 600, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 5, 3], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 8, 9, 6, 7], ![0, 8, 1, 6, 7], ![0, 10, 6, 3, 4], ![0, 10, 6, 7, 4], ![0, 10, 9, 6, 7]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 3⟩, ⟨0, 31⟩, ⟨0, 17⟩], ⟨0, 40800⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 13362⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨317, 0⟩, ⟨527, 0⟩, ⟨0, 357⟩], ⟨185844, 0⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨0, 0⟩], ⟨54876, 0⟩⟩, [0, 1, 2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨10, 0⟩, ⟨31, 0⟩, ⟨0, 21⟩], ⟨10932, 0⟩⟩, [0, 1, 2, 3, 4], [7, 8, 9]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨10, 0⟩, ⟨31, 0⟩, ⟨0, 0⟩], ⟨27438, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨190, 0⟩, ⟨337, 0⟩, ⟨442, 0⟩, ⟨0, 0⟩], ⟨521322, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 20⟩, ⟨0, 51⟩, ⟨0, 31⟩, ⟨0, 20⟩], ⟨0, 70596⟩⟩, [5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨24, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨40800, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨24, 0⟩, ⟨17, 0⟩, ⟨7, 0⟩], ⟨32940, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 3, 3, 4, 4, 4], [1, 2, 2, 3, 3, 4, 4, 4], [5, 5, 3, 3, 4, 4, 4], [6, 3, 3, 4, 4, 4], [3, 3, 4, 4, 4], [7, 8, 8, 8], [8, 8, 8], [9, 10], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨29, by decide⟩],
    14134775254479536951368254117147412756335274952115055827966235231408619520⟩,
  ⟨⟨⟨![6696, 7026, 7551, 11832, 17295], 14⟩, [⟨![456, 456, 456, 900, 1332], 1⟩, ⟨![507, 507, 507, 786, 1293], 1⟩, ⟨![456, 558, 558, 786, 1242], 1⟩, ⟨![524, 524, 524, 786, 1242], 1⟩, ⟨![507, 507, 558, 786, 1242], 1⟩, ⟨![456, 456, 456, 888, 1344], 1⟩, ⟨![456, 516, 600, 828, 1200], 1⟩, ⟨![486, 486, 600, 828, 1200], 1⟩, ⟨![456, 456, 600, 888, 1200], 1⟩, ⟨![456, 558, 558, 828, 1200], 1⟩, ⟨![524, 524, 524, 828, 1200], 1⟩, ⟨![456, 456, 588, 900, 1200], 1⟩, ⟨![456, 522, 522, 900, 1200], 1⟩, ⟨![500, 500, 500, 900, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4], ![0, 5, 2, 6, 7], ![0, 5, 2, 4, 7], ![0, 5, 8, 6, 7], ![0, 9, 2, 3, 4], ![0, 9, 2, 6, 7], ![0, 9, 2, 4, 7], ![0, 9, 10, 3, 4], ![0, 9, 10, 4, 7], ![0, 11, 9, 6, 7], ![0, 11, 9, 10, 7], ![0, 11, 8, 6, 7], ![0, 11, 12, 9, 10], ![0, 11, 12, 13, 10]], [
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 32628⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨34, 0⟩], ⟨56592, 0⟩⟩, [0], [5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨41, 0⟩], ⟨62892, 0⟩⟩, [0], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [1, 5], [2, 3, 6, 7]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 24⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨0, 14136⟩⟩, [1], [4]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨18, 0⟩, ⟨1, 0⟩, ⟨17, 0⟩], ⟨32172, 0⟩⟩, [1, 2, 3, 4], [5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨12, 0⟩, ⟨1, 0⟩, ⟨12, 0⟩], ⟨22200, 0⟩⟩, [1, 2, 3, 4], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨5, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨8664, 0⟩⟩, [2, 6], [3, 7]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 12⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨0, 8664⟩⟩, [2, 3], [4]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨5, 0⟩, ⟨19, 0⟩, ⟨34, 0⟩], ⟨56592, 0⟩⟩, [5], [8, 9]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨17, 0⟩], ⟨23508, 0⟩⟩, [5, 6, 7, 8, 9], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨11, 0⟩, ⟨1, 0⟩, ⟨17, 0⟩], ⟨32172, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 8⟩, ⟨20, 0⟩, ⟨17, 0⟩], ⟨23508, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨144, 0⟩, ⟨60, 0⟩, ⟨0, 0⟩, ⟨85, 0⟩], ⟨169524, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 9972⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨23508, 0⟩⟩, [10, 11], [13, 14]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩], ⟨22200, 0⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨23508, 0⟩⟩, [13], [14]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2], [3, 3, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6], [7, 8, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6], [8, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 6, 6, 6, 6, 6], [3, 3, 9, 9, 10, 10, 10, 10, 10], [7, 11, 11, 10, 10, 10, 10, 10], [11, 11, 10, 10, 10, 10, 10], [12, 10, 10, 10, 10, 10], [10, 10, 10, 10, 10], [13, 14, 15, 15], [14, 15, 15], [16, 16], [17], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0052 w150MassD5Chunk0052_checked ⟨9, by decide⟩],
    14134775254479536951368254117147412756335274971922096456532319629777829888⟩]

theorem w150D5Packet0073_fast : w150D5Packet0073.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0073_checked : w150D5Packet0073.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0073_fast

theorem w150D5Packet0073_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0073) 96745881600000000 6562049760 = true := by decide +kernel


end Goldbach.DS7.Finite
