import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part008
import Goldbach.DoubleSieve7Data150MassD5Part009
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0070 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7478, 7820, 8705, 12414, 17583], 15⟩, [⟨![538, 538, 538, 786, 1200], 1⟩, ⟨![524, 524, 524, 900, 1128], 1⟩, ⟨![456, 558, 558, 900, 1128], 1⟩, ⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![456, 456, 660, 888, 1140], 1⟩, ⟨![456, 516, 600, 828, 1200], 1⟩, ⟨![456, 558, 558, 828, 1200], 1⟩, ⟨![486, 486, 600, 828, 1200], 1⟩, ⟨![524, 524, 524, 828, 1200], 1⟩, ⟨![558, 558, 558, 798, 1128], 1⟩, ⟨![558, 558, 558, 786, 1140], 1⟩, ⟨![507, 507, 609, 786, 1191], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩, ⟨![498, 558, 558, 786, 1200], 1⟩, ⟨![507, 507, 600, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 2, 6, 5], ![0, 1, 4, 5, 7], ![0, 1, 6, 5, 7], ![0, 1, 6, 8, 7], ![0, 9, 1, 2, 3], ![0, 9, 2, 3, 4], ![0, 9, 2, 4, 5], ![0, 9, 2, 6, 5], ![0, 9, 10, 11, 12], ![0, 9, 10, 13, 12], ![0, 9, 13, 6, 5], ![0, 9, 13, 12, 5], ![0, 9, 11, 4, 5], ![0, 9, 11, 12, 5], ![0, 14, 4, 5, 7], ![0, 14, 11, 4, 5], ![0, 14, 11, 12, 5]], [
      ⟨⟨![⟨0, 323⟩, ⟨0, 316⟩, ⟨0, 330⟩, ⟨0, 119⟩], ⟨0, 614856⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 323⟩, ⟨0, 281⟩, ⟨0, 365⟩, ⟨0, 119⟩], ⟨0, 614856⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨0, 190⟩, ⟨0, 449⟩, ⟨0, 330⟩, ⟨0, 119⟩], ⟨0, 614856⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 239⟩, ⟨0, 365⟩, ⟨0, 365⟩, ⟨0, 119⟩], ⟨0, 614856⟩⟩, [0, 1, 2], [4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨7, 0⟩], ⟨36168, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨0, 0⟩], ⟨54876, 0⟩⟩, [0, 1, 2, 3, 4, 5], [7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨10, 0⟩, ⟨31, 0⟩, ⟨0, 21⟩], ⟨10932, 0⟩⟩, [0, 1, 2, 3, 4, 5], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 13⟩, ⟨0, 25⟩, ⟨0, 7⟩], ⟨0, 36168⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 319⟩, ⟨0, 319⟩, ⟨0, 445⟩, ⟨0, 133⟩], ⟨0, 687192⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 4541⟩, ⟨0, 6305⟩, ⟨0, 7565⟩, ⟨0, 2261⟩], ⟨0, 11682264⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 5⟩], ⟨0, 2316⟩⟩, [6], [7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 67⟩, ⟨0, 67⟩, ⟨0, 31⟩, ⟨0, 67⟩], ⟨0, 141432⟩⟩, [6], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 85⟩, ⟨73, 0⟩, ⟨63, 0⟩, ⟨0, 85⟩], ⟨0, 39372⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 85⟩, ⟨98, 0⟩, ⟨38, 0⟩, ⟨0, 85⟩], ⟨0, 39372⟩⟩, [7], [9]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨0, 170⟩], ⟨0, 78744⟩⟩, [7, 8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨38, 0⟩, ⟨38, 0⟩, ⟨0, 85⟩], ⟨0, 39372⟩⟩, [7, 8, 9], [12, 13]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨0, 22⟩, ⟨63, 0⟩, ⟨0, 85⟩], ⟨0, 39372⟩⟩, [7, 8, 9], [14, 15]⟩,
      ⟨⟨![⟨0, 20⟩, ⟨0, 51⟩, ⟨0, 31⟩, ⟨0, 20⟩], ⟨0, 70596⟩⟩, [7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨58, 0⟩, ⟨0, 2⟩, ⟨0, 35⟩], ⟨0, 16212⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨17, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨5, 0⟩], ⟨2316, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 20⟩, ⟨0, 51⟩, ⟨0, 31⟩, ⟨170, 0⟩], ⟨78744, 0⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 5⟩], ⟨0, 2316⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨0, 58⟩, ⟨2, 0⟩, ⟨35, 0⟩], ⟨16212, 0⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 113⟩, ⟨184, 0⟩, ⟨31, 0⟩, ⟨0, 170⟩], ⟨0, 78744⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨24, 0⟩, ⟨17, 0⟩, ⟨7, 0⟩], ⟨32940, 0⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 10⟩], ⟨0, 7860⟩⟩, [17], [18]⟩]⟩,
    [[0, 1, 2, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6], [7, 2, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6], [2, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6], [8, 8, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6], [9, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6], [4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6], [10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11], [12, 13, 14, 14, 15, 15, 16, 16, 17, 17, 17], [18, 14, 14, 15, 15, 16, 16, 17, 17, 17], [14, 14, 15, 15, 16, 16, 17, 17, 17], [19, 20, 20, 21, 21, 17, 17, 17], [20, 20, 21, 21, 17, 17, 17], [22, 23, 23, 17, 17, 17], [23, 23, 17, 17, 17], [24, 17, 17, 17], [17, 17, 17], [25, 25], [26], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0048 w150MassD5Chunk0048_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨15, by decide⟩],
    14134775254479536951368254117147423645371016422145886655953673047991386112⟩,
  ⟨⟨⟨![5682, 6012, 6894, 10488, 14124], 12⟩, [⟨![456, 456, 588, 900, 1200], 1⟩, ⟨![456, 456, 600, 888, 1200], 1⟩, ⟨![456, 456, 660, 888, 1140], 1⟩, ⟨![456, 516, 600, 828, 1200], 1⟩, ⟨![486, 486, 600, 828, 1200], 1⟩, ⟨![524, 524, 524, 900, 1128], 1⟩, ⟨![456, 558, 558, 900, 1128], 1⟩, ⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![456, 558, 558, 828, 1200], 1⟩, ⟨![524, 524, 524, 828, 1200], 1⟩, ⟨![456, 522, 522, 900, 1200], 1⟩, ⟨![500, 500, 500, 900, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 7, 2], ![0, 5, 6, 2, 3], ![0, 5, 6, 8, 3], ![0, 5, 2, 3, 4], ![0, 5, 8, 3, 4], ![0, 5, 8, 9, 4], ![0, 10, 5, 6, 8], ![0, 10, 5, 8, 9], ![0, 10, 11, 5, 9]], [
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩], ⟨12372, 0⟩⟩, [0], [1, 2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨12, 0⟩, ⟨0, 1⟩, ⟨11, 0⟩], ⟨19800, 0⟩⟩, [0], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 5⟩, ⟨0, 17⟩, ⟨0, 102⟩], ⟨0, 109092⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 5⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 32592⟩⟩, [1], [3]⟩,
      ⟨⟨![⟨103, 0⟩, ⟨0, 119⟩, ⟨0, 17⟩, ⟨0, 102⟩], ⟨0, 109092⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 32592⟩⟩, [1, 2, 3, 7], [5, 6, 8]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 5⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17292⟩⟩, [1, 2, 3, 4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 5⟩, ⟨0, 17⟩, ⟨0, 7⟩], ⟨0, 23592⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 34⟩, ⟨0, 19⟩], ⟨0, 51684⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 146⟩, ⟨0, 398⟩, ⟨0, 578⟩, ⟨0, 323⟩], ⟨0, 878628⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17292⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 1, 1, 1], [2, 3, 4, 5, 5, 6, 6, 6], [7, 4, 5, 5, 6, 6, 6], [4, 5, 5, 6, 6, 6], [8, 8, 6, 6, 6], [9, 6, 6, 6], [6, 6, 6], [5, 10], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨25, by decide⟩],
    14134775254479536951368254117147423645371016441952927284519757446360596480⟩]

theorem w150D5Packet0070_fast : w150D5Packet0070.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0070_checked : w150D5Packet0070.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0070_fast

theorem w150D5Packet0070_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0070) 96745881600000000 8439186528 = true := by decide +kernel

def w150D5Packet0071 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3864, 3942, 4947, 6516, 9531], 8⟩, [⟨![498, 498, 618, 786, 1200], 1⟩, ⟨![456, 456, 660, 828, 1200], 1⟩, ⟨![456, 456, 660, 888, 1140], 1⟩, ⟨![456, 516, 600, 828, 1200], 1⟩, ⟨![486, 486, 600, 828, 1200], 1⟩, ⟨![507, 507, 600, 786, 1200], 1⟩, ⟨![507, 507, 609, 786, 1191], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 7, 3]], [
      ⟨⟨![⟨10, 0⟩, ⟨10, 0⟩, ⟨3, 0⟩, ⟨7, 0⟩], ⟨17316, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨24, 0⟩, ⟨17, 0⟩, ⟨7, 0⟩], ⟨32940, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 10⟩], ⟨0, 7860⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨29, by decide⟩],
    14134775254479536951368254117147423645371016422146037771681122677614968832⟩,
  ⟨⟨⟨![2310, 2370, 3120, 4260, 5940], 5⟩, [⟨![456, 456, 600, 888, 1200], 1⟩, ⟨![456, 456, 660, 828, 1200], 1⟩, ⟨![456, 456, 660, 888, 1140], 1⟩, ⟨![456, 516, 600, 828, 1200], 1⟩, ⟨![486, 486, 600, 828, 1200], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0049 w150MassD5Chunk0049_checked ⟨30, by decide⟩],
    14134775254479536951368254117147423645371016441953078400247207075984179200⟩,
  ⟨⟨⟨![7725, 8691, 9603, 13002, 18579], 16⟩, [⟨![456, 615, 615, 786, 1128], 1⟩, ⟨![456, 558, 600, 786, 1200], 1⟩, ⟨![456, 558, 660, 786, 1140], 1⟩, ⟨![456, 456, 660, 888, 1140], 1⟩, ⟨![507, 507, 609, 786, 1191], 1⟩, ⟨![456, 516, 600, 828, 1200], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩, ⟨![456, 579, 579, 786, 1200], 1⟩, ⟨![498, 558, 558, 786, 1200], 1⟩, ⟨![456, 558, 558, 828, 1200], 1⟩, ⟨![456, 570, 660, 786, 1128], 1⟩, ⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![558, 558, 558, 786, 1140], 1⟩, ⟨![558, 558, 558, 798, 1128], 1⟩, ⟨![546, 570, 570, 786, 1128], 1⟩, ⟨![456, 558, 558, 900, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 6], ![0, 1, 3, 4, 6], ![0, 7, 1, 5, 6], ![0, 7, 8, 5, 6], ![0, 7, 8, 9, 5], ![0, 10, 11, 3, 4], ![0, 10, 11, 12, 4], ![0, 10, 11, 13, 12], ![0, 10, 2, 3, 4], ![0, 10, 14, 13, 12], ![0, 15, 11, 3, 4], ![0, 15, 11, 12, 4], ![0, 15, 11, 13, 12], ![0, 15, 3, 5, 6], ![0, 15, 3, 4, 6], ![0, 15, 12, 4, 6], ![0, 15, 12, 8, 6], ![0, 15, 8, 5, 6], ![0, 15, 8, 9, 5]], [
      ⟨⟨![⟨142, 0⟩, ⟨85, 0⟩, ⟨0, 323⟩, ⟨275, 0⟩], ⟨134532, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 19⟩, ⟨5, 0⟩], ⟨0, 2400⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨15, 0⟩, ⟨19, 0⟩, ⟨15, 0⟩], ⟨48204, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨2484, 0⟩⟩, [0, 1, 2, 3], [4, 5, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 85⟩, ⟨0, 85⟩, ⟨323, 0⟩, ⟨0, 275⟩], ⟨0, 108540⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨5, 0⟩, ⟨13, 0⟩, ⟨5, 0⟩], ⟨20928, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨19, 0⟩], ⟨32208, 0⟩⟩, [3, 4, 5], [11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨51600, 0⟩⟩, [6, 11], [7, 12]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨50688, 0⟩⟩, [6, 11], [8, 13]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 53172⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨29574, 0⟩⟩, [6, 7, 8], [10]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 15⟩, ⟨0, 53⟩, ⟨0, 0⟩], ⟨0, 59148⟩⟩, [6, 7, 8, 9, 10], [11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨42936, 0⟩⟩, [7, 12], [8, 13]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨48204, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 36⟩, ⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 50688⟩⟩, [11, 12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 15⟩, ⟨0, 53⟩, ⟨0, 34⟩], ⟨0, 85872⟩⟩, [11, 12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 29⟩, ⟨0, 11⟩, ⟨0, 23⟩, ⟨0, 17⟩], ⟨0, 47496⟩⟩, [11, 12, 13], [18, 19]⟩,
      ⟨⟨![⟨309, 0⟩, ⟨112, 0⟩, ⟨126, 0⟩, ⟨119, 0⟩], ⟨380808, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨912, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 7⟩], ⟨0, 17304⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨0, 133⟩, ⟨0, 24⟩, ⟨0, 214⟩, ⟨0, 119⟩], ⟨0, 300552⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 22776⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 7⟩], ⟨0, 22776⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 9, 10, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12], [13, 10, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12], [10, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12], [14, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12], [8, 9, 15, 15, 16, 16, 17, 17], [13, 15, 15, 16, 16, 17, 17], [15, 15, 16, 16, 17, 17], [18, 19, 19, 20, 20], [19, 19, 20, 20], [21, 22, 22], [22, 22], [23], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0050 w150MassD5Chunk0050_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0051 w150MassD5Chunk0051_checked ⟨1, by decide⟩],
    14134775254479536951368254117147423645371015788320586541838972299639783424⟩]

theorem w150D5Packet0071_fast : w150D5Packet0071.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0071_checked : w150D5Packet0071.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0071_fast

theorem w150D5Packet0071_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0071) 96745881600000000 7252807392 = true := by decide +kernel


end Goldbach.DS7.Finite
