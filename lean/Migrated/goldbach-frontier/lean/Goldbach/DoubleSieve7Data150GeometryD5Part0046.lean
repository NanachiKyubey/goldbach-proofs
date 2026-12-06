import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part005
import Goldbach.DoubleSieve7Data150MassD5Part006
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0046 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5271, 6111, 6867, 8280, 13071], 11⟩, [⟨![456, 498, 660, 786, 1200], 1⟩, ⟨![456, 600, 600, 744, 1200], 1⟩, ⟨![456, 558, 600, 786, 1200], 1⟩, ⟨![507, 507, 609, 786, 1191], 1⟩, ⟨![498, 516, 600, 786, 1200], 1⟩, ⟨![456, 558, 660, 786, 1140], 1⟩, ⟨![516, 516, 600, 768, 1200], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![498, 498, 618, 786, 1200], 1⟩, ⟨![456, 600, 660, 684, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 3, 6, 4], ![0, 1, 7, 3, 6], ![0, 1, 7, 8, 6], ![0, 1, 7, 5, 3], ![0, 9, 3, 6, 4], ![0, 10, 1, 7, 8]], [
      ⟨⟨![⟨14, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨39432, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 17⟩, ⟨0, 10⟩, ⟨0, 27⟩], ⟨0, 39480⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 10⟩], ⟨0, 48⟩⟩, [0, 1], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 17⟩, ⟨0, 10⟩, ⟨0, 7⟩], ⟨0, 23760⟩⟩, [0, 1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 27⟩, ⟨0, 17⟩, ⟨0, 10⟩, ⟨0, 27⟩], ⟨0, 48600⟩⟩, [0, 1, 2, 3, 4, 5], [7]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨17, 0⟩, ⟨24, 0⟩, ⟨7, 0⟩], ⟨39384, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 10⟩, ⟨0, 27⟩], ⟨0, 42216⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨17, 0⟩, ⟨10, 0⟩, ⟨27, 0⟩], ⟨39480, 0⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨17, 0⟩, ⟨10, 0⟩, ⟨27, 0⟩], ⟨40848, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨17, 0⟩, ⟨10, 0⟩, ⟨0, 7⟩], ⟨6372, 0⟩⟩, [6], [7]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 4], [1, 2, 2, 2, 3, 4], [5, 5, 5, 3, 4], [6, 7, 3, 4], [8, 3, 4], [3, 4], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨17, by decide⟩],
    14134775254479536951368277501173620939817707047278061118094736424184053760⟩,
  ⟨⟨⟨![3760, 4970, 5082, 5500, 9488], 8⟩, [⟨![456, 634, 634, 676, 1200], 1⟩, ⟨![456, 600, 600, 744, 1200], 1⟩, ⟨![456, 600, 660, 684, 1200], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![456, 608, 660, 676, 1200], 1⟩, ⟨![456, 660, 660, 676, 1148], 1⟩, ⟨![508, 608, 608, 676, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩], ⟨0, 4428⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩], ⟨0, 4428⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 9228⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨21, by decide⟩],
    14134775254479536951368277501173620939817707047278061708389983832936284160⟩]

theorem w150D5Packet0046_fast : w150D5Packet0046.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0046_checked : w150D5Packet0046.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0046_fast

theorem w150D5Packet0046_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0046) 96745881600000000 2026072896 = true := by decide +kernel

def w150D5Packet0047 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8277, 9009, 9945, 11910, 18459], 16⟩, [⟨![513, 513, 660, 786, 1128], 1⟩, ⟨![558, 558, 558, 726, 1200], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![558, 558, 600, 684, 1200], 1⟩, ⟨![516, 516, 600, 768, 1200], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![507, 507, 660, 786, 1140], 1⟩, ⟨![507, 507, 609, 786, 1191], 1⟩, ⟨![558, 558, 660, 684, 1140], 1⟩, ⟨![456, 558, 660, 786, 1140], 1⟩, ⟨![558, 558, 660, 696, 1128], 1⟩, ⟨![558, 558, 570, 786, 1128], 1⟩, ⟨![546, 570, 570, 786, 1128], 1⟩, ⟨![558, 558, 558, 786, 1140], 1⟩, ⟨![456, 660, 660, 696, 1128], 1⟩, ⟨![456, 570, 660, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 8, 3], ![0, 5, 6, 9, 7], ![0, 10, 1, 2, 3], ![0, 10, 5, 2, 3], ![0, 10, 5, 8, 3], ![0, 10, 11, 12, 13], ![0, 10, 14, 1, 2], ![0, 10, 14, 5, 2], ![0, 10, 14, 12, 13], ![0, 10, 14, 13, 1], ![0, 15, 1, 2, 4], ![0, 15, 5, 2, 4], ![0, 15, 5, 7, 4], ![0, 15, 5, 9, 7], ![0, 15, 14, 1, 2], ![0, 15, 14, 5, 2], ![0, 15, 14, 12, 13], ![0, 15, 14, 13, 1], ![0, 15, 13, 1, 4], ![0, 15, 13, 7, 4]], [
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨1, 0⟩, ⟨0, 5⟩], ⟨0, 8400⟩⟩, [0, 6, 10, 14, 18], [1, 2, 3, 4, 5, 7, 8, 11, 15, 16, 17, 19]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨16464, 0⟩⟩, [0, 14], [6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨19, 0⟩, ⟨0, 5⟩, ⟨19, 0⟩], ⟨18816, 0⟩⟩, [0], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 80⟩, ⟨0, 90⟩, ⟨17, 0⟩, ⟨0, 85⟩], ⟨0, 142800⟩⟩, [1, 7], [2, 3, 4, 8]⟩,
      ⟨⟨![⟨0, 85⟩, ⟨0, 85⟩, ⟨17, 0⟩, ⟨0, 75⟩], ⟨0, 134940⟩⟩, [1, 15], [5, 17]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨29232, 0⟩⟩, [1, 2, 3, 4, 5, 15, 16, 17], [6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨19, 0⟩, ⟨0, 4⟩, ⟨19, 0⟩], ⟨29736, 0⟩⟩, [1, 2, 3, 4, 5], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 3⟩, ⟨10, 0⟩], ⟨5880, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 5⟩, ⟨17, 0⟩, ⟨0, 10⟩], ⟨3360, 0⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [2, 3, 4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨0, 252⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨5, 0⟩, ⟨9, 0⟩], ⟨19608, 0⟩⟩, [6, 10, 18], [9, 12, 20]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨23, 0⟩, ⟨5, 0⟩, ⟨17, 0⟩], ⟨34104, 0⟩⟩, [6], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 19⟩, ⟨0, 30⟩, ⟨0, 0⟩], ⟨0, 54684⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1812, 0⟩⟩, [7, 8, 11, 19], [9, 12, 20]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨0, 2⟩, ⟨17, 0⟩], ⟨29484, 0⟩⟩, [7, 8], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 19⟩, ⟨0, 30⟩, ⟨0, 34⟩], ⟨0, 81408⟩⟩, [9], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨5, 0⟩, ⟨17, 0⟩], ⟨34104, 0⟩⟩, [10, 18], [13, 21]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 2⟩, ⟨17, 0⟩], ⟨29484, 0⟩⟩, [11, 19], [13, 21]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 40704⟩⟩, [12, 20], [13, 21]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 5⟩, ⟨19, 0⟩], ⟨18816, 0⟩⟩, [14], [22, 23]⟩,
      ⟨⟨![⟨0, 85⟩, ⟨0, 85⟩, ⟨14, 0⟩, ⟨0, 75⟩], ⟨0, 136920⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 4⟩, ⟨19, 0⟩], ⟨29736, 0⟩⟩, [15, 16, 17], [22, 23]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨4, 0⟩, ⟨0, 15⟩], ⟨0, 26592⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 27342⟩⟩, [18, 19, 20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 45⟩, ⟨133, 0⟩], ⟨22512, 0⟩⟩, [22], [23]⟩]⟩,
    [[0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 9, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 9, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 0, 11, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [3, 14, 15, 15, 15, 15, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [14, 15, 15, 15, 15, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [16, 16, 16, 16, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [0, 11, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [14, 18, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [19, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [0, 0, 0, 1, 1, 1, 1, 20, 20], [21, 4, 5, 5, 5, 5, 22, 22], [23, 5, 5, 5, 5, 22, 22], [5, 5, 5, 5, 22, 22], [0, 11, 17, 24, 24], [14, 18, 24, 24], [19, 24, 24], [24, 24], [25], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0030 w150MassD5Chunk0030_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨16, by decide⟩],
    14134775254479536951368277501173620939817696906073108176532074820934828032⟩]

theorem w150D5Packet0047_fast : w150D5Packet0047.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0047_checked : w150D5Packet0047.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0047_fast

theorem w150D5Packet0047_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0047) 96745881600000000 6115038624 = true := by decide +kernel

def w150D5Packet0048 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9053, 10037, 11503, 12960, 21247], 18⟩, [⟨![532, 532, 660, 676, 1200], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![456, 600, 660, 684, 1200], 1⟩, ⟨![507, 507, 660, 786, 1140], 1⟩, ⟨![558, 558, 660, 684, 1140], 1⟩, ⟨![558, 558, 600, 684, 1200], 1⟩, ⟨![507, 507, 609, 786, 1191], 1⟩, ⟨![516, 516, 600, 768, 1200], 1⟩, ⟨![456, 558, 660, 786, 1140], 1⟩, ⟨![558, 558, 660, 676, 1148], 1⟩, ⟨![558, 558, 608, 676, 1200], 1⟩, ⟨![456, 498, 660, 786, 1200], 1⟩, ⟨![498, 498, 618, 786, 1200], 1⟩, ⟨![477, 477, 660, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 3, 7, 8, 9], ![0, 3, 7, 10, 11], ![0, 3, 7, 9, 11], ![0, 3, 7, 12, 10], ![0, 3, 4, 9, 11], ![0, 13, 2, 3, 4], ![0, 13, 2, 5, 4], ![0, 13, 3, 8, 9], ![0, 13, 3, 4, 9], ![0, 13, 14, 5, 4], ![0, 13, 14, 4, 9], ![0, 15, 6, 3, 4], ![0, 15, 3, 10, 11], ![0, 15, 3, 12, 10], ![0, 15, 3, 4, 11], ![0, 15, 16, 10, 11], ![0, 17, 7, 12, 10], ![0, 17, 15, 12, 10], ![0, 17, 15, 16, 10]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 11460⟩⟩, [0, 8, 10, 11], [1, 9, 12, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨13, 0⟩], ⟨6660, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨32, 0⟩], ⟨57600, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨42372, 0⟩⟩, [0, 1, 2], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨15228, 0⟩⟩, [0, 1, 2], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨89, 0⟩], ⟨125724, 0⟩⟩, [0, 1, 2], [19, 20, 21]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 8⟩, ⟨0, 6⟩, ⟨0, 5⟩], ⟨0, 19044⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 70⟩, ⟨0, 40⟩, ⟨0, 51⟩, ⟨0, 25⟩], ⟨0, 109080⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 15084⟩⟩, [3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 22⟩, ⟨0, 12⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 40800⟩⟩, [3, 4, 5], [7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 6660⟩⟩, [3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 19⟩, ⟨0, 15⟩, ⟨0, 19⟩], ⟨0, 50940⟩⟩, [3, 4, 5, 6, 7], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 15084⟩⟩, [3, 4, 5, 6, 7], [19, 20, 21]⟩,
      ⟨⟨![⟨70, 0⟩, ⟨40, 0⟩, ⟨9, 0⟩, ⟨25, 0⟩], ⟨81360, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 26⟩], ⟨0, 46980⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨51, 0⟩], ⟨37116, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 28056⟩⟩, [8, 9], [12, 13]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 19⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 35712⟩⟩, [8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 0⟩, ⟨26, 0⟩], ⟨0, 40944⟩⟩, [8, 9, 10, 11, 12, 13], [19, 20, 21]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨10, 0⟩, ⟨0, 34⟩, ⟨0, 255⟩], ⟨0, 194820⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨21, 0⟩], ⟨14196, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨598, 0⟩, ⟨323, 0⟩, ⟨275, 0⟩, ⟨513, 0⟩], ⟨1018260, 0⟩⟩, [14], [15, 16, 17]⟩,
      ⟨⟨![⟨337, 0⟩, ⟨0, 323⟩, ⟨14, 0⟩, ⟨133, 0⟩], ⟨106596, 0⟩⟩, [14], [18]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨38, 0⟩], ⟨91248, 0⟩⟩, [14, 15, 16, 17, 18], [19, 20, 21]⟩,
      ⟨⟨![⟨598, 0⟩, ⟨323, 0⟩, ⟨655, 0⟩, ⟨513, 0⟩], ⟨1269060, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 598⟩, ⟨0, 323⟩, ⟨0, 541⟩, ⟨0, 513⟩], ⟨0, 1193820⟩⟩, [15], [17]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 323⟩, ⟨0, 105⟩, ⟨0, 133⟩], ⟨0, 356580⟩⟩, [15, 16, 17], [18]⟩,
      ⟨⟨![⟨0, 598⟩, ⟨0, 323⟩, ⟨0, 598⟩, ⟨0, 513⟩], ⟨0, 1231440⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 27⟩, ⟨0, 7⟩, ⟨0, 20⟩, ⟨0, 17⟩], ⟨0, 42780⟩⟩, [19], [20, 21]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 20⟩, ⟨0, 17⟩], ⟨0, 42780⟩⟩, [20], [21]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [6, 7, 8, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12], [13, 8, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12], [8, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12], [14, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12], [10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12], [0, 15, 15, 16, 16, 17, 17, 17, 17, 17, 18, 18, 18], [15, 15, 16, 16, 17, 17, 17, 17, 17, 18, 18, 18], [19, 0, 0, 17, 17, 17, 17, 17, 18, 18, 18], [0, 0, 17, 17, 17, 17, 17, 18, 18, 18], [20, 17, 17, 17, 17, 17, 18, 18, 18], [17, 17, 17, 17, 17, 18, 18, 18], [21, 21, 21, 22, 23, 23, 23], [24, 25, 26, 23, 23, 23], [27, 26, 23, 23, 23], [26, 23, 23, 23], [23, 23, 23], [28, 28], [29], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0031 w150MassD5Chunk0031_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨16, by decide⟩],
    14134775254479536951368277501173620939817696906073259292259524450558410752⟩,
  ⟨⟨⟨![4292, 5588, 5776, 6108, 10636], 9⟩, [⟨![456, 608, 660, 676, 1200], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![516, 600, 600, 684, 1200], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![456, 600, 660, 684, 1200], 1⟩, ⟨![456, 660, 660, 676, 1148], 1⟩, ⟨![508, 608, 608, 676, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 11460⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨13, 0⟩], ⟨6660, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 21168⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 25968⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0032 w150MassD5Chunk0032_checked ⟨22, by decide⟩],
    14134775254479536951368277501173620939817696906073259882554771859310641152⟩]

theorem w150D5Packet0048_fast : w150D5Packet0048.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0048_checked : w150D5Packet0048.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0048_fast

theorem w150D5Packet0048_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0048) 96745881600000000 5453068896 = true := by decide +kernel


end Goldbach.DS7.Finite
