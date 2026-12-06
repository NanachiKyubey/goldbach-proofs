import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part026
import Goldbach.DoubleSieve7Data150MassD5Part027
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0221 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6228, 7992, 8096, 10100, 10784], 12⟩, [⟨![578, 660, 676, 786, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![472, 660, 676, 896, 896], 1⟩, ⟨![460, 672, 676, 896, 896], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 5, 4, 8], ![0, 7, 5, 8, 9], ![0, 7, 10, 3, 4], ![0, 7, 10, 4, 8], ![0, 11, 7, 2, 5], ![0, 11, 7, 5, 9], ![0, 11, 1, 2, 5]], [
      ⟨⟨![⟨165, 0⟩, ⟨220, 0⟩, ⟨159, 0⟩, ⟨159, 0⟩], ⟨473028, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 165⟩, ⟨0, 220⟩, ⟨6, 0⟩, ⟨0, 159⟩], ⟨0, 361488⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩, ⟨53, 0⟩], ⟨108396, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨27528, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨53, 0⟩], ⟨146928, 0⟩⟩, [3, 4, 7, 9], [5, 6, 8, 10]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨36, 0⟩, ⟨0, 2⟩, ⟨53, 0⟩], ⟨95856, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 5412⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨165, 0⟩, ⟨0, 6⟩], ⟨143124, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨2, 0⟩, ⟨0, 53⟩], ⟨0, 108396⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [8, 9, 9, 7, 7, 7], [9, 9, 7, 7, 7], [5, 7, 7, 7], [7, 7, 7], [5, 10], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨15, by decide⟩],
    14134775043854944198601277641290897644559381181404693055497160099805265920⟩,
  ⟨⟨⟨![4156, 5996, 6076, 8082, 8090], 9⟩, [⟨![456, 672, 676, 898, 898], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![472, 660, 676, 896, 896], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![460, 672, 676, 896, 896], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![456, 668, 676, 900, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 3, 4], ![0, 7, 6, 3, 4], ![0, 7, 1, 2, 4], ![0, 7, 1, 6, 4], ![0, 7, 8, 1, 2]], [
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨4056, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨6, 0⟩], ⟨6744, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨8772, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1128⟩⟩, [0, 1, 2], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨0, 15540⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨6, 0⟩], ⟨13512, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [4, 5], [6]⟩]⟩,
    [[0, 1, 2, 3, 3, 3], [1, 2, 3, 3, 3], [2, 3, 3, 3], [4, 4, 4], [5, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨22, by decide⟩],
    14134775043854944198601277641290897644559381181404674166031246213410455552⟩]

theorem w150D5Packet0221_fast : w150D5Packet0221.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0221_checked : w150D5Packet0221.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0221_fast

theorem w150D5Packet0221_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0221) 96745881600000000 6226944 = true := by decide +kernel

def w150D5Packet0222 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7132, 9296, 9440, 11876, 12656], 14⟩, [⟨![582, 660, 672, 786, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![456, 668, 676, 896, 904], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![578, 660, 676, 786, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 2, 5], ![0, 2, 7, 4, 5], ![0, 2, 3, 7, 4], ![0, 2, 3, 8, 7], ![0, 9, 1, 4, 5], ![0, 9, 1, 6, 5], ![0, 9, 7, 4, 5], ![0, 9, 10, 1, 4], ![0, 9, 10, 7, 4], ![0, 9, 10, 11, 7], ![0, 12, 1, 3, 4], ![0, 12, 3, 7, 4], ![0, 12, 3, 8, 7], ![0, 12, 13, 8, 7], ![0, 12, 13, 11, 7], ![0, 12, 10, 1, 4], ![0, 12, 10, 7, 4], ![0, 12, 10, 11, 7]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩], ⟨9456, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3372⟩⟩, [0, 1, 2, 12], [3, 4, 5, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩], ⟨35388, 0⟩⟩, [0, 1, 2, 12], [6, 7, 8, 9, 10, 11, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 41676⟩⟩, [0, 1, 2], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [3, 6, 7, 8, 9, 10, 11], [4, 5, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨59, 0⟩, ⟨0, 0⟩], ⟨42132, 0⟩⟩, [3, 4, 5, 13, 14], [6, 7, 8, 9, 10, 11, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 34932⟩⟩, [3, 4, 5, 8], [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 4716⟩⟩, [4, 13], [5, 14]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨110, 0⟩, ⟨165, 0⟩, ⟨171, 0⟩], ⟨413916, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 57⟩], ⟨0, 150072⟩⟩, [6, 7, 9, 17], [8, 10, 18]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 61⟩], ⟨0, 116916⟩⟩, [6, 7], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 61⟩], ⟨0, 153216⟩⟩, [9, 17], [11, 19]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 47472⟩⟩, [10, 13, 14, 18], [11, 15, 16, 19]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 54216⟩⟩, [12], [15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 2⟩], ⟨32700, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨4716, 0⟩⟩, [15, 16], [17, 18, 19]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [8, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [9, 10, 11, 11, 11, 5, 5, 5, 5, 5, 5, 5, 5], [10, 11, 11, 11, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 7, 5, 5, 5, 5, 5, 5, 5, 5], [10, 12, 5, 5, 5, 5, 5, 5, 5, 5], [13, 5, 5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 14, 14, 3, 3, 3], [8, 13, 13, 6, 6, 6], [13, 13, 6, 6, 6], [15, 16, 16, 16], [16, 16, 16], [10, 12], [13], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨5, by decide⟩],
    14134775043854944198601277641290549195415654140418106559899149969156734976⟩,
  ⟨⟨⟨![3688, 5300, 5392, 7164, 7256], 8⟩, [⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 668, 676, 896, 904], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 7, 2]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 228⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 2256⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨9, by decide⟩],
    14134775043854944198601277641290549195415654150321626874182192168316174336⟩,
  ⟨⟨⟨![3688, 5320, 5400, 7184, 7208], 8⟩, [⟨![456, 672, 676, 896, 900], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![456, 668, 676, 900, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![456, 668, 676, 896, 904], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 4, 6], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 2688⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 660⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨13, by decide⟩],
    14134775043854944198601277641290549195415654140418087670433236082761924608⟩]

theorem w150D5Packet0222_fast : w150D5Packet0222.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0222_checked : w150D5Packet0222.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0222_fast

theorem w150D5Packet0222_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0222) 96745881600000000 18640896 = true := by decide +kernel

def w150D5Packet0223 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4132, 5968, 6072, 8088, 8140], 9⟩, [⟨![456, 660, 676, 900, 908], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![456, 668, 676, 896, 904], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![456, 668, 676, 900, 900], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 4, 5], ![0, 7, 8, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2460⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4488, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 4944⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2916⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨19, by decide⟩],
    14134775043854944198601277641290549195415654150321607984716278281921363968⟩,
  ⟨⟨⟨![7052, 9352, 9440, 11844, 12712], 14⟩, [⟨![558, 672, 672, 786, 912], 1⟩, ⟨![456, 672, 672, 888, 912], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 668, 676, 896, 904], 1⟩, ⟨![456, 668, 676, 888, 912], 1⟩, ⟨![456, 672, 676, 884, 912], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 1, 2, 5], ![0, 7, 1, 6, 5], ![0, 7, 8, 2, 5], ![0, 7, 6, 5, 4], ![0, 7, 9, 10, 11], ![0, 7, 8, 11, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 10, 11], ![0, 12, 13, 3, 4], ![0, 12, 13, 11, 4], ![0, 12, 2, 3, 4], ![0, 12, 2, 5, 4], ![0, 12, 8, 2, 5], ![0, 12, 8, 11, 4], ![0, 12, 8, 5, 4], ![0, 12, 8, 10, 11]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0, 11, 12, 13], [1, 14, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨0, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1344, 0⟩⟩, [0, 1, 2, 13, 14], [3, 4, 5, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩], ⟨38076, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩], ⟨38076, 0⟩⟩, [0, 1, 2], [11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4032⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨51, 0⟩, ⟨68, 0⟩, ⟨17, 0⟩], ⟨103932, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨35388, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨35388, 0⟩⟩, [3, 4, 5], [11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨98, 0⟩, ⟨98, 0⟩, ⟨2597, 0⟩, ⟨0, 4⟩], ⟨1862580, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨6, 0⟩, ⟨155, 0⟩, ⟨2, 0⟩], ⟨114228, 0⟩⟩, [6], [8, 9, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨0, 0⟩⟩, [6, 7, 8, 9, 10], [11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨0, 0⟩, ⟨0, 98⟩, ⟨55, 0⟩], ⟨4716, 0⟩⟩, [7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 4⟩, ⟨0, 153⟩, ⟨0, 0⟩], ⟨0, 108852⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨153, 0⟩, ⟨0, 0⟩], ⟨143124, 0⟩⟩, [8], [10]⟩,
      ⟨⟨![⟨114, 0⟩, ⟨110, 0⟩, ⟨2907, 0⟩, ⟨0, 0⟩], ⟨2091036, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 2⟩], ⟨32700, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨12996, 0⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨15684, 0⟩⟩, [11, 12], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨57, 0⟩, ⟨0, 2⟩], ⟨38076, 0⟩⟩, [13, 14], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩], ⟨35388, 0⟩⟩, [15], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 165⟩, ⟨6, 0⟩], ⟨0, 108852⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨165, 0⟩, ⟨0, 6⟩], ⟨143124, 0⟩⟩, [16], [18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨110, 0⟩, ⟨3135, 0⟩, ⟨0, 114⟩], ⟨2091036, 0⟩⟩, [17], [18]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8], [6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8], [9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11], [12, 12, 12, 11, 11, 11, 11, 11, 11, 11, 11], [13, 14, 11, 11, 11, 11, 11, 11, 11, 11], [15, 11, 11, 11, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11, 11, 11, 11], [16, 17, 17, 18, 0, 0, 0], [17, 17, 18, 0, 0, 0], [0, 2, 19, 19, 19], [2, 19, 19, 19], [20, 20, 20], [21, 22], [23], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨38, by decide⟩],
    14134775043854944198601277641290549195415654140418106855045929248602718208⟩]

theorem w150D5Packet0223_fast : w150D5Packet0223.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0223_checked : w150D5Packet0223.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0223_fast

theorem w150D5Packet0223_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0223) 96745881600000000 17719296 = true := by decide +kernel


end Goldbach.DS7.Finite
