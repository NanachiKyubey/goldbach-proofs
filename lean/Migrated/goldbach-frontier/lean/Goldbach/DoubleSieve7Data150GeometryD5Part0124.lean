import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part014
import Goldbach.DoubleSieve7Data150MassD5Part015
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0124 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8022, 9990, 10644, 13326, 15618], 16⟩, [⟨![456, 660, 660, 900, 924], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![570, 570, 660, 798, 1002], 1⟩, ⟨![564, 564, 672, 792, 1008], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![456, 660, 660, 810, 1014], 1⟩, ⟨![456, 660, 672, 798, 1014], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![468, 648, 660, 900, 924], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 10, 9, 4], ![0, 7, 10, 5, 4], ![0, 11, 1, 2, 5], ![0, 11, 1, 6, 5], ![0, 11, 7, 2, 5], ![0, 11, 7, 10, 5], ![0, 11, 12, 6, 5], ![0, 11, 12, 10, 5], ![0, 12, 13, 6, 4], ![0, 12, 13, 9, 4], ![0, 12, 10, 9, 4], ![0, 12, 10, 5, 4], ![0, 12, 6, 5, 4], ![0, 14, 1, 3, 4], ![0, 14, 1, 6, 4], ![0, 14, 8, 3, 4], ![0, 14, 8, 9, 4], ![0, 14, 13, 6, 4], ![0, 14, 13, 9, 4], ![0, 14, 13, 1, 6], ![0, 14, 13, 1, 15]], [
      ⟨⟨![⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 1⟩, ⟨0, 17⟩], ⟨0, 41772⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12], [2, 10, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨1, 0⟩], ⟨16428, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 52332⟩⟩, [0, 1, 2], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨17, 0⟩, ⟨1, 0⟩], ⟨12780, 0⟩⟩, [0, 1, 2, 20, 21], [15, 16, 17, 18, 19, 24, 25]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨1, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨34476, 0⟩⟩, [0, 1, 2], [20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5940, 0⟩⟩, [3, 22], [4, 23]⟩,
      ⟨⟨![⟨0, 285⟩, ⟨0, 293⟩, ⟨0, 319⟩, ⟨0, 60⟩], ⟨0, 587880⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 4⟩], ⟨0, 12264⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 4⟩], ⟨0, 37344⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2256, 0⟩⟩, [3, 4, 5, 6, 7, 8], [20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 36024⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨23, 0⟩, ⟨49, 0⟩, ⟨4, 0⟩], ⟨59784, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 76⟩, ⟨0, 77⟩, ⟨0, 76⟩, ⟨0, 16⟩], ⟨0, 150036⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨28368, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨10308, 0⟩⟩, [9, 10], [13, 14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨15252, 0⟩⟩, [9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨35592, 0⟩⟩, [9, 10, 11, 12, 13, 14], [20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨11220, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨18060, 0⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨9588, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨5040, 0⟩⟩, [15, 16], [17, 18]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 14136⟩⟩, [15, 16], [19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1356, 0⟩⟩, [15, 16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 17⟩, ⟨0, 136⟩, ⟨0, 16⟩], ⟨0, 122676⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 33312⟩⟩, [17, 18], [19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨33, 0⟩, ⟨17, 0⟩], ⟨27180, 0⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨1, 0⟩, ⟨0, 15⟩], ⟨0, 1620⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨16620, 0⟩⟩, [20, 21], [26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨900, 0⟩⟩, [22, 23], [24, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨1140, 0⟩⟩, [22, 23], [26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 1260⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨240, 0⟩⟩, [24, 25], [26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨5400, 0⟩⟩, [26], [27]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 7, 8, 8, 9, 9, 9, 9, 9, 9, 1, 1, 1, 1, 1, 10, 10, 10, 10, 10, 10, 10, 10], [7, 7, 8, 8, 9, 9, 9, 9, 9, 9, 1, 1, 1, 1, 1, 10, 10, 10, 10, 10, 10, 10, 10], [11, 12, 12, 9, 9, 9, 9, 9, 9, 1, 1, 1, 1, 1, 10, 10, 10, 10, 10, 10, 10, 10], [12, 12, 9, 9, 9, 9, 9, 9, 1, 1, 1, 1, 1, 10, 10, 10, 10, 10, 10, 10, 10], [13, 9, 9, 9, 9, 9, 9, 1, 1, 1, 1, 1, 10, 10, 10, 10, 10, 10, 10, 10], [9, 9, 9, 9, 9, 9, 1, 1, 1, 1, 1, 10, 10, 10, 10, 10, 10, 10, 10], [1, 14, 14, 15, 15, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17], [14, 14, 15, 15, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17], [18, 1, 1, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17], [1, 1, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17], [19, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17], [16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17], [20, 21, 21, 22, 23, 23, 23, 23, 23, 23, 23, 23], [21, 21, 22, 23, 23, 23, 23, 23, 23, 23, 23], [24, 25, 23, 23, 23, 23, 23, 23, 23, 23], [25, 23, 23, 23, 23, 23, 23, 23, 23], [23, 23, 23, 23, 23, 23, 23, 23], [26, 27, 27, 4, 4, 28, 28], [27, 27, 4, 4, 28, 28], [6, 29, 29, 30, 30], [29, 29, 30, 30], [31, 32, 32], [32, 32], [33], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0083 w150MassD5Chunk0083_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨18, by decide⟩],
    14134775254479530674266518730466812256079366871451732773805911123077103616⟩,
  ⟨⟨⟨![4536, 4572, 5328, 6306, 8058], 8⟩, [⟨![582, 582, 660, 786, 990], 1⟩, ⟨![570, 570, 672, 786, 1002], 1⟩, ⟨![564, 564, 672, 786, 1014], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![564, 564, 672, 792, 1008], 1⟩, ⟨![570, 570, 660, 786, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![570, 570, 660, 798, 1002], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 3144⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨912, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨912, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨22, by decide⟩],
    14134775254479530674266518730466812256079366861548212477951598599117733888⟩]

theorem w150D5Packet0124_fast : w150D5Packet0124.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0124_checked : w150D5Packet0124.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0124_fast

theorem w150D5Packet0124_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0124) 96745881600000000 644848128 = true := by decide +kernel

def w150D5Packet0125 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4500, 4536, 5328, 6342, 8094], 8⟩, [⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![564, 564, 672, 786, 1014], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![564, 564, 672, 792, 1008], 1⟩, ⟨![570, 570, 660, 786, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![570, 570, 660, 798, 1002], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4512, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4512, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨26, by decide⟩],
    14134775254479530674266518730466812256079366871451732792234640798277173248⟩,
  ⟨⟨⟨![3984, 4176, 5328, 7008, 8304], 8⟩, [⟨![513, 513, 660, 900, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![468, 468, 660, 900, 1104], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩, ⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![507, 507, 672, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 6], ![0, 1, 5, 2, 3], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨11220, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨4, 0⟩], ⟨18192, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 16392⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨30, by decide⟩],
    14134775254479530674266518730466725143796031259634353268573894559133597696⟩]

theorem w150D5Packet0125_fast : w150D5Packet0125.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0125_checked : w150D5Packet0125.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0125_fast

theorem w150D5Packet0125_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0125) 96745881600000000 513464832 = true := by decide +kernel

def w150D5Packet0126 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7692, 9138, 10644, 13332, 16794], 16⟩, [⟨![456, 570, 660, 900, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![468, 468, 660, 900, 1104], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![456, 570, 672, 786, 1116], 1⟩, ⟨![456, 660, 660, 786, 1038], 1⟩, ⟨![456, 660, 672, 786, 1026], 1⟩, ⟨![456, 660, 672, 798, 1014], 1⟩, ⟨![456, 660, 660, 810, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 3, 5], ![0, 1, 3, 4, 6], ![0, 7, 8, 2, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 3, 5], ![0, 7, 9, 3, 5], ![0, 7, 9, 10, 5], ![0, 7, 11, 2, 5], ![0, 7, 11, 10, 5], ![0, 12, 7, 9, 10], ![0, 12, 7, 11, 10], ![0, 12, 13, 11, 10], ![0, 13, 11, 2, 5], ![0, 13, 11, 10, 5], ![0, 13, 1, 2, 5], ![0, 13, 14, 1, 5], ![0, 12, 9, 3, 5], ![0, 12, 9, 10, 5], ![0, 12, 15, 3, 5], ![0, 12, 15, 14, 5], ![0, 12, 13, 10, 5], ![0, 12, 13, 14, 5]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 22140⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨27312, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 38532⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 21⟩], ⟨0, 40104⟩⟩, [0, 1, 2], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1356⟩⟩, [0, 1, 2], [13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 28188⟩⟩, [0, 1, 2], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨323, 0⟩, ⟨38, 0⟩, ⟨361, 0⟩, ⟨4, 0⟩], ⟨410808, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨323, 0⟩, ⟨608, 0⟩, ⟨285, 0⟩, ⟨64, 0⟩], ⟨739548, 0⟩⟩, [3], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨38, 0⟩, ⟨361, 0⟩, ⟨4, 0⟩], ⟨263520, 0⟩⟩, [3], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨25170, 0⟩⟩, [3, 4, 5, 6, 7, 8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨15480, 0⟩⟩, [3, 4, 5, 6, 7, 8, 9], [13, 14, 15, 16]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨49392, 0⟩⟩, [3, 4, 5, 6, 7, 8, 9], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨38, 0⟩, ⟨361, 0⟩, ⟨4, 0⟩], ⟨267168, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨15774, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨38, 0⟩, ⟨361, 0⟩, ⟨4, 0⟩], ⟨248016, 0⟩⟩, [4, 5], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨19, 0⟩, ⟨36, 0⟩, ⟨2, 0⟩], ⟨36390, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 38⟩, ⟨217, 0⟩, ⟨0, 4⟩], ⟨102456, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨26082, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨8988, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨38, 0⟩, ⟨285, 0⟩, ⟨30, 0⟩], ⟨236760, 0⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨14340, 0⟩⟩, [10, 11, 12], [13, 14, 15, 16]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨32994, 0⟩⟩, [10, 11, 12], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 323⟩, ⟨0, 34⟩], ⟨0, 241956⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨38, 0⟩, ⟨361, 0⟩, ⟨68, 0⟩], ⟨334800, 0⟩⟩, [13, 14], [15]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨34, 0⟩, ⟨17, 0⟩], ⟨54270, 0⟩⟩, [13, 14], [16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 7848⟩⟩, [13, 14, 15, 16], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩], ⟨46422, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨15, 0⟩, ⟨0, 15⟩], ⟨0, 23094⟩⟩, [17, 19, 20], [18, 21, 22]⟩,
      ⟨⟨![⟨263, 0⟩, ⟨323, 0⟩, ⟨255, 0⟩, ⟨255, 0⟩], ⟨701838, 0⟩⟩, [17, 18], [19, 20]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨38, 0⟩, ⟨225, 0⟩, ⟨30, 0⟩], ⟨200808, 0⟩⟩, [17, 18], [21, 22]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨10308, 0⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨293, 0⟩, ⟨323, 0⟩, ⟨0, 0⟩, ⟨255, 0⟩], ⟨547218, 0⟩⟩, [21], [22]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 6, 7, 7, 8, 8, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [12, 13, 13, 14, 14, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [13, 13, 14, 14, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [15, 16, 16, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [16, 16, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [17, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [18, 19, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21], [19, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21], [20, 20, 20, 20, 21, 21, 21, 21, 21, 21], [22, 23, 24, 25, 25, 25, 25, 25, 25], [23, 24, 25, 25, 25, 25, 25, 25], [26, 25, 25, 25, 25, 25, 25], [25, 25, 25, 25, 25, 25], [27, 28, 28, 29, 29], [28, 28, 29, 29], [30, 27, 27], [27, 27], [31], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0084 w150MassD5Chunk0084_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0085 w150MassD5Chunk0085_checked ⟨18, by decide⟩],
    14134775254479530674266518730466725143796031259634353563720673838579580928⟩]

theorem w150D5Packet0126_fast : w150D5Packet0126.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0126_checked : w150D5Packet0126.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0126_fast

theorem w150D5Packet0126_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0126) 96745881600000000 2964833280 = true := by decide +kernel


end Goldbach.DS7.Finite
