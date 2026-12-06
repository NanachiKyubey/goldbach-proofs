import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part016
import Goldbach.DoubleSieve7Data150MassD5Part017
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0141 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6176, 6848, 8088, 9064, 13024], 12⟩, [⟨![513, 513, 672, 786, 1116], 1⟩, ⟨![511, 511, 676, 786, 1116], 1⟩, ⟨![456, 566, 676, 786, 1116], 1⟩, ⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩, ⟨![558, 558, 676, 786, 1022], 1⟩, ⟨![558, 558, 676, 692, 1116], 1⟩, ⟨![558, 558, 672, 786, 1026], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![558, 558, 672, 696, 1116], 1⟩, ⟨![456, 570, 672, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 3], ![0, 7, 3, 8, 9], ![0, 7, 3, 9, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 3], ![0, 7, 6, 3, 8], ![0, 7, 6, 10, 8], ![0, 11, 2, 3, 4], ![0, 11, 3, 8, 9], ![0, 11, 3, 9, 4]], [
      ⟨⟨![⟨55, 0⟩, ⟨0, 39⟩, ⟨8, 0⟩, ⟨0, 94⟩], ⟨0, 60300⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩], ⟨0, 28188⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 53⟩, ⟨4, 0⟩], ⟨0, 30420⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 80172⟩⟩, [1, 5], [2, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨2, 0⟩], ⟨33156, 0⟩⟩, [3, 10], [4, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨4, 0⟩, ⟨0, 2⟩], ⟨1116, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 49572⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨11, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩], ⟨39636, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 33156⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 799⟩, ⟨0, 34⟩], ⟨0, 563652⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [3, 8, 8, 7, 7, 7], [8, 8, 7, 7, 7], [9, 7, 7, 7], [7, 7, 7], [1, 1], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨27, by decide⟩],
    14134775254479527535715674421152540520348010914758468991499995776683081728⟩,
  ⟨⟨⟨![4096, 5096, 5392, 5920, 8296], 8⟩, [⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 4, 6], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 34476⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩], ⟨0, 27984⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 33156⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0095 w150MassD5Chunk0095_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0095 w150MassD5Chunk0095_checked ⟨1, by decide⟩],
    14134775254479527535715674421152540520345414756425681244973958654158962688⟩]

theorem w150D5Packet0141_fast : w150D5Packet0141.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0141_checked : w150D5Packet0141.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0141_fast

theorem w150D5Packet0141_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0141) 96745881600000000 845131776 = true := by decide +kernel

def w150D5Packet0142 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5900, 7552, 8088, 9064, 12596], 12⟩, [⟨![456, 660, 672, 786, 1026], 1⟩, ⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩, ⟨![456, 660, 676, 786, 1022], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 2, 5], ![0, 1, 6, 7, 2], ![0, 1, 7, 2, 3], ![0, 1, 7, 8, 3], ![0, 9, 10, 3, 4], ![0, 9, 1, 3, 4], ![0, 9, 1, 8, 3], ![0, 11, 10, 3, 4], ![0, 11, 2, 3, 4], ![0, 11, 2, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 33156⟩⟩, [0, 10], [1, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 51216⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 705⟩, ⟨0, 799⟩, ⟨0, 799⟩, ⟨0, 34⟩], ⟨0, 1412472⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨47, 0⟩, ⟨2, 0⟩], ⟨34476, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨31056, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 18060⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨2, 0⟩], ⟨33156, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨94, 0⟩, ⟨4, 0⟩], ⟨13860, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 58236⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 228⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 55092⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 34476⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [5, 6, 6, 3, 3, 3, 4, 4, 4], [6, 6, 3, 3, 3, 4, 4, 4], [7, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [8, 8, 9, 9, 9], [10, 9, 9, 9], [9, 9, 9], [11, 11], [0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0095 w150MassD5Chunk0095_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0095 w150MassD5Chunk0095_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0095 w150MassD5Chunk0095_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0095 w150MassD5Chunk0095_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0095 w150MassD5Chunk0095_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0095 w150MassD5Chunk0095_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0095 w150MassD5Chunk0095_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0095 w150MassD5Chunk0095_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0095 w150MassD5Chunk0095_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0095 w150MassD5Chunk0095_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0095 w150MassD5Chunk0095_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0095 w150MassD5Chunk0095_checked ⟨13, by decide⟩],
    14134775254479527535715674421152540520345414766329201559257000853318402048⟩]

theorem w150D5Packet0142_fast : w150D5Packet0142.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0142_checked : w150D5Packet0142.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0142_fast

theorem w150D5Packet0142_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0142) 96745881600000000 97238016 = true := by decide +kernel

def w150D5Packet0143 : List (ChamberPacket 4) := [
  ⟨⟨⟨![10818, 12358, 13480, 14064, 21280], 20⟩, [⟨![617, 617, 676, 676, 1014], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![564, 564, 672, 786, 1014], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![562, 562, 676, 684, 1116], 1⟩, ⟨![564, 564, 672, 684, 1116], 1⟩, ⟨![562, 562, 676, 786, 1014], 1⟩, ⟨![574, 660, 676, 676, 1014], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![472, 660, 676, 676, 1116], 1⟩, ⟨![619, 619, 672, 676, 1014], 1⟩, ⟨![568, 568, 672, 676, 1116], 1⟩, ⟨![566, 566, 676, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 2, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 3], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 8, 9], ![0, 7, 10, 11, 9], ![0, 7, 12, 5, 3], ![0, 7, 12, 8, 3], ![0, 7, 12, 10, 8], ![0, 13, 1, 3, 4], ![0, 13, 1, 6, 4], ![0, 13, 8, 3, 4], ![0, 13, 8, 9, 4], ![0, 13, 14, 6, 4], ![0, 13, 14, 9, 4], ![0, 13, 14, 15, 9], ![0, 13, 16, 8, 9], ![0, 13, 16, 15, 9], ![0, 17, 6, 2, 4], ![0, 17, 7, 2, 4], ![0, 17, 7, 9, 4], ![0, 17, 7, 11, 9], ![0, 17, 14, 6, 4], ![0, 17, 14, 9, 4], ![0, 17, 14, 15, 9], ![0, 17, 18, 11, 9], ![0, 17, 18, 15, 9], ![0, 19, 10, 8, 9], ![0, 19, 10, 11, 9], ![0, 19, 16, 8, 9], ![0, 19, 16, 15, 9], ![0, 19, 18, 11, 9], ![0, 19, 18, 15, 9]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 32⟩, ⟨2741, 0⟩, ⟨86, 0⟩], ⟨1891308, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨118, 0⟩, ⟨150, 0⟩, ⟨0, 2623⟩, ⟨32, 0⟩], ⟨0, 1586160⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 169⟩, ⟨0, 169⟩, ⟨0, 110⟩], ⟨0, 329280⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨16, 0⟩, ⟨0, 43⟩, ⟨0, 43⟩], ⟨0, 48264⟩⟩, [0, 1, 2], [12, 13, 14, 15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 63⟩, ⟨0, 4⟩], ⟨0, 47760⟩⟩, [0, 1, 2], [21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 161⟩, ⟨0, 161⟩, ⟨0, 161⟩], ⟨0, 353412⟩⟩, [0, 1, 2], [30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨16, 0⟩, ⟨2601, 0⟩, ⟨110, 0⟩], ⟨1852380, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 901⟩, ⟨0, 2551⟩, ⟨0, 2661⟩, ⟨0, 1760⟩], ⟨0, 5118480⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 1011⟩, ⟨0, 2881⟩, ⟨0, 2881⟩, ⟨0, 1980⟩], ⟨0, 5687400⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 169⟩, ⟨0, 4⟩, ⟨0, 110⟩], ⟨0, 217740⟩⟩, [3, 4], [9, 10, 11]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨153, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨150000, 0⟩⟩, [3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 53⟩, ⟨0, 0⟩], ⟨0, 33360⟩⟩, [3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15], [16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 44820⟩⟩, [3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 22, 23, 24, 26], [18, 19, 20, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 773⟩, ⟨0, 2423⟩, ⟨0, 6053⟩, ⟨0, 1760⟩], ⟨0, 7253520⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 859⟩, ⟨0, 2729⟩, ⟨0, 859⟩, ⟨0, 1760⟩], ⟨0, 3984240⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 153⟩, ⟨2597, 0⟩, ⟨0, 0⟩], ⟨1634640, 0⟩⟩, [5, 6], [9, 10, 11]⟩,
      ⟨⟨![⟨807, 0⟩, ⟨0, 1063⟩, ⟨0, 45008⟩, ⟨0, 1760⟩], ⟨0, 31773120⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨2813, 0⟩, ⟨110, 0⟩], ⟨1985820, 0⟩⟩, [7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 145⟩, ⟨0, 98⟩, ⟨0, 98⟩], ⟨0, 253428⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 157⟩, ⟨0, 106⟩, ⟨0, 106⟩], ⟨0, 274116⟩⟩, [9], [11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 149⟩, ⟨0, 98⟩, ⟨0, 98⟩], ⟨0, 253428⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 43⟩, ⟨2, 0⟩], ⟨0, 25248⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 63⟩, ⟨0, 55⟩], ⟨0, 89640⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [12, 13], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 59⟩, ⟨0, 59⟩], ⟨0, 89640⟩⟩, [12, 13], [19, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 31536⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20], [21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 145⟩, ⟨0, 43⟩, ⟨0, 43⟩], ⟨0, 174132⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20], [30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 169⟩, ⟨0, 55⟩], ⟨0, 156360⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 11⟩], ⟨0, 11256⟩⟩, [16, 25], [17, 26]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 10⟩, ⟨0, 10⟩, ⟨0, 61⟩], ⟨0, 60336⟩⟩, [16, 25], [18, 27]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨29304, 0⟩⟩, [16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29], [19, 20, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2028⟩⟩, [19, 30, 31, 32], [20, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 61⟩, ⟨0, 171⟩, ⟨0, 116⟩, ⟨0, 110⟩], ⟨0, 295920⟩⟩, [21], [22, 23, 24]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨20, 0⟩, ⟨10, 0⟩, ⟨0, 41⟩], ⟨0, 8616⟩⟩, [21], [25, 26, 27]⟩,
      ⟨⟨![⟨0, 61⟩, ⟨0, 163⟩, ⟨0, 112⟩, ⟨0, 163⟩], ⟨0, 324108⟩⟩, [21], [28, 29]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 47⟩, ⟨0, 32⟩, ⟨0, 32⟩], ⟨0, 82752⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 53⟩, ⟨0, 36⟩, ⟨0, 36⟩], ⟨0, 93096⟩⟩, [22], [24]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨151, 0⟩, ⟨96, 0⟩, ⟨0, 0⟩], ⟨183360, 0⟩⟩, [22, 23, 24], [25, 26, 27]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 49⟩, ⟨0, 32⟩, ⟨0, 32⟩], ⟨0, 82752⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 143⟩, ⟨0, 92⟩, ⟨0, 41⟩], ⟨0, 203436⟩⟩, [25, 26, 27], [28, 29]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 24⟩], ⟨0, 16224⟩⟩, [28, 34], [29, 35]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 48⟩, ⟨0, 0⟩], ⟨0, 32448⟩⟩, [30], [31]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 49⟩], ⟨0, 34476⟩⟩, [30, 31], [32, 33]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 46⟩, ⟨1, 0⟩], ⟨0, 30420⟩⟩, [32, 33], [34, 35]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 7, 7, 8, 8, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [7, 7, 8, 8, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [13, 14, 14, 15, 15, 15, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [14, 14, 15, 15, 15, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [16, 17, 17, 17, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [17, 17, 17, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [18, 19, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [20, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [21, 22, 22, 23, 23, 23, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26], [22, 22, 23, 23, 23, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26], [27, 11, 11, 11, 12, 12, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26], [11, 11, 11, 12, 12, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26], [28, 29, 30, 30, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26], [12, 30, 30, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26], [30, 30, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26], [31, 25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26], [25, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26], [32, 32, 32, 33, 33, 33, 34, 34, 30, 30, 30, 30, 30, 30], [35, 36, 37, 37, 37, 12, 12, 30, 30, 30, 30, 30, 30], [38, 37, 37, 37, 12, 12, 30, 30, 30, 30, 30, 30], [37, 37, 37, 12, 12, 30, 30, 30, 30, 30, 30], [28, 29, 39, 39, 30, 30, 30, 30, 30, 30], [12, 39, 39, 30, 30, 30, 30, 30, 30], [39, 39, 30, 30, 30, 30, 30, 30], [40, 30, 30, 30, 30, 30, 30], [30, 30, 30, 30, 30, 30], [41, 42, 42, 31, 31], [42, 42, 31, 31], [31, 43, 43], [43, 43], [40], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0095 w150MassD5Chunk0095_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0095 w150MassD5Chunk0095_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0095 w150MassD5Chunk0095_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0095 w150MassD5Chunk0095_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0095 w150MassD5Chunk0095_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0095 w150MassD5Chunk0095_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0095 w150MassD5Chunk0095_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0095 w150MassD5Chunk0095_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0096 w150MassD5Chunk0096_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0097 w150MassD5Chunk0097_checked ⟨2, by decide⟩],
    14134775254479527535715674421152540520345414756425681263402688329359032320⟩]

theorem w150D5Packet0143_fast : w150D5Packet0143.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0143_checked : w150D5Packet0143.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0143_fast

theorem w150D5Packet0143_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0143) 96745881600000000 790339584 = true := by decide +kernel


end Goldbach.DS7.Finite
