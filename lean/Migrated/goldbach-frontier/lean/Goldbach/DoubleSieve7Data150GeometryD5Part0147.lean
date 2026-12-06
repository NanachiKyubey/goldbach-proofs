import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part017
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0147 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9198, 10986, 12128, 12304, 20184], 18⟩, [⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![562, 562, 676, 676, 1124], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![564, 564, 672, 684, 1116], 1⟩, ⟨![562, 562, 676, 684, 1116], 1⟩, ⟨![564, 564, 672, 676, 1124], 1⟩, ⟨![562, 562, 672, 676, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![456, 660, 676, 684, 1124], 1⟩, ⟨![558, 558, 676, 684, 1124], 1⟩, ⟨![558, 558, 672, 684, 1128], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩, ⟨![558, 558, 672, 696, 1116], 1⟩, ⟨![558, 558, 676, 692, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 3, 4, 6], ![0, 1, 3, 7, 6], ![0, 1, 4, 8, 5], ![0, 1, 4, 6, 8], ![0, 9, 1, 2, 5], ![0, 9, 1, 8, 5], ![0, 9, 10, 2, 5], ![0, 9, 10, 11, 12], ![0, 9, 10, 12, 2], ![0, 9, 12, 1, 2], ![0, 9, 12, 13, 1], ![0, 9, 11, 12, 13], ![0, 9, 11, 14, 13], ![0, 15, 4, 8, 5], ![0, 15, 4, 6, 8], ![0, 15, 9, 10, 11], ![0, 15, 9, 11, 14], ![0, 15, 9, 8, 5], ![0, 15, 9, 10, 5], ![0, 15, 16, 6, 8], ![0, 15, 16, 9, 8], ![0, 15, 16, 9, 14], ![0, 17, 1, 7, 6], ![0, 17, 1, 6, 8], ![0, 17, 9, 1, 8], ![0, 17, 16, 6, 8], ![0, 17, 16, 9, 8], ![0, 17, 16, 9, 14], ![0, 17, 9, 13, 1], ![0, 17, 9, 14, 13]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 5628⟩⟩, [0, 2, 3, 24], [1, 4, 5, 25]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨45, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨119076, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 147⟩, ⟨0, 0⟩], ⟨0, 156696⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4276⟩⟩, [0, 1, 2, 3, 4, 5, 24, 25], [6, 7, 8, 26]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3600⟩⟩, [0, 1, 2, 3, 4, 5, 15, 16, 21, 24, 25, 27], [9, 10, 11, 12, 13, 14, 17, 18, 23, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 3144⟩⟩, [0, 1, 2, 3, 4, 5, 24, 25], [15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 91800⟩⟩, [0, 1, 2, 3, 4, 5], [24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨45, 0⟩, ⟨145, 0⟩, ⟨49, 0⟩], ⟨183972, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨43, 0⟩, ⟨45, 0⟩, ⟨48, 0⟩], ⟨113448, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨196, 0⟩, ⟨188, 0⟩, ⟨0, 0⟩, ⟨147, 0⟩], ⟨315180, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 98⟩, ⟨0, 94⟩, ⟨0, 98⟩, ⟨0, 49⟩], ⟨0, 206884⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2924⟩⟩, [6, 7, 8, 26], [9, 10, 11, 12, 13, 14, 30, 31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨1, 0⟩], ⟨0, 2012⟩⟩, [6, 7, 8, 26], [15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [6, 7, 8], [24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨2468, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨31804, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [9, 10, 11, 17], [12, 13, 14, 18]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨456, 0⟩⟩, [9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨91800, 0⟩⟩, [9, 10, 11, 12, 13, 14], [24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2468⟩⟩, [11, 12, 30], [13, 14, 31]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 102⟩, ⟨51, 0⟩], ⟨0, 34068⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨11, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩], ⟨29148, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 9684⟩⟩, [15, 16, 21, 27], [19, 20, 22, 28]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 9588⟩⟩, [15, 16], [21, 22, 23]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨34272, 0⟩⟩, [15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨8316, 0⟩⟩, [17, 18], [19, 20]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨16, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨42024, 0⟩⟩, [17, 18], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 245⟩, ⟨0, 235⟩, ⟨0, 147⟩, ⟨0, 147⟩], ⟨0, 467916⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 5⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨68748, 0⟩⟩, [19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 8316⟩⟩, [22, 28], [23, 29]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨0, 456⟩⟩, [27, 28, 29], [30, 31]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [7, 0, 0, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [0, 0, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [8, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13], [10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13], [11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13], [14, 15, 15, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [15, 15, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [16, 19, 19, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [19, 19, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [20, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [21, 4, 4, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24], [4, 4, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24], [16, 25, 25, 26, 26, 26, 24, 24, 24, 24, 24, 24, 24, 24], [25, 25, 26, 26, 26, 24, 24, 24, 24, 24, 24, 24, 24], [27, 28, 28, 28, 24, 24, 24, 24, 24, 24, 24, 24], [28, 28, 28, 24, 24, 24, 24, 24, 24, 24, 24], [22, 4, 24, 24, 24, 24, 24, 24, 24, 24], [29, 24, 24, 24, 24, 24, 24, 24, 24], [24, 24, 24, 24, 24, 24, 24, 24], [0, 3, 5, 5, 5, 4, 4], [3, 5, 5, 5, 4, 4], [12, 12, 12, 11, 11], [22, 4, 30, 30], [29, 30, 30], [30, 30], [19], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0099 w150MassD5Chunk0099_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨25, by decide⟩],
    14134775254479527535715674421152496964202448886205878265159518509883981824⟩]

theorem w150D5Packet0147_fast : w150D5Packet0147.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0147_checked : w150D5Packet0147.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0147_fast

theorem w150D5Packet0147_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0147) 96745881600000000 22619136 = true := by decide +kernel

def w150D5Packet0148 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6114, 7318, 8096, 8152, 13520], 12⟩, [⟨![560, 560, 676, 676, 1128], 1⟩, ⟨![456, 660, 676, 680, 1128], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![456, 660, 676, 684, 1124], 1⟩, ⟨![558, 558, 676, 684, 1124], 1⟩, ⟨![558, 558, 672, 684, 1128], 1⟩, ⟨![558, 558, 676, 680, 1128], 1⟩, ⟨![562, 562, 672, 676, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![562, 562, 676, 676, 1124], 1⟩, ⟨![460, 660, 676, 676, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 8, 2, 3], ![0, 7, 8, 9, 3], ![0, 7, 10, 9, 3], ![0, 7, 10, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 11, 8, 2, 3], ![0, 11, 8, 9, 3], ![0, 11, 1, 2, 3]], [
      ⟨⟨![⟨0, 101⟩, ⟨0, 103⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 183192⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 101⟩, ⟨0, 103⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 148716⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2916, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨26, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨28560, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4268, 0⟩⟩, [3, 9], [4, 10]⟩,
      ⟨⟨![⟨50, 0⟩, ⟨48, 0⟩, ⟨49, 0⟩, ⟨50, 0⟩], ⟨121804, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 25⟩], ⟨0, 44340⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4268⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 100⟩, ⟨0, 104⟩, ⟨0, 102⟩, ⟨0, 51⟩], ⟨0, 217668⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [6, 8, 8, 7, 7, 7], [8, 8, 7, 7, 7], [9, 7, 7, 7], [7, 7, 7], [4, 10], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0100 w150MassD5Chunk0100_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨9, by decide⟩],
    14134775254479527535715674421152496964202448886206029380886968139507564544⟩]

theorem w150D5Packet0148_fast : w150D5Packet0148.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0148_checked : w150D5Packet0148.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0148_fast

theorem w150D5Packet0148_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0148) 96745881600000000 3081216 = true := by decide +kernel

def w150D5Packet0149 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9794, 11142, 13480, 14424, 23160], 20⟩, [⟨![456, 558, 672, 786, 1128], 1⟩, ⟨![456, 660, 676, 676, 1132], 1⟩, ⟨![456, 660, 672, 676, 1136], 1⟩, ⟨![558, 558, 672, 684, 1128], 1⟩, ⟨![558, 558, 672, 676, 1136], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![558, 558, 676, 680, 1128], 1⟩, ⟨![558, 558, 676, 676, 1132], 1⟩, ⟨![456, 660, 676, 680, 1128], 1⟩, ⟨![507, 507, 672, 786, 1128], 1⟩, ⟨![524, 524, 676, 676, 1200], 1⟩, ⟨![526, 526, 672, 676, 1200], 1⟩, ⟨![471, 471, 672, 786, 1200], 1⟩, ⟨![469, 469, 676, 786, 1200], 1⟩, ⟨![505, 505, 676, 786, 1128], 1⟩, ⟨![456, 592, 676, 676, 1200], 1⟩, ⟨![456, 596, 672, 676, 1200], 1⟩, ⟨![456, 486, 672, 786, 1200], 1⟩, ⟨![456, 482, 676, 786, 1200], 1⟩, ⟨![456, 554, 676, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 3], ![0, 1, 8, 6, 3], ![0, 9, 6, 3, 4], ![0, 9, 6, 7, 4], ![0, 9, 10, 11, 12], ![0, 9, 10, 12, 13], ![0, 9, 14, 6, 7], ![0, 9, 14, 10, 7], ![0, 9, 14, 10, 13], ![0, 9, 10, 7, 4], ![0, 9, 10, 11, 4], ![0, 15, 1, 2, 4], ![0, 15, 1, 7, 4], ![0, 15, 10, 7, 4], ![0, 15, 10, 11, 4], ![0, 15, 16, 2, 4], ![0, 15, 16, 11, 4], ![0, 15, 16, 11, 12], ![0, 15, 16, 17, 12], ![0, 15, 17, 12, 13], ![0, 15, 17, 18, 13], ![0, 15, 10, 11, 12], ![0, 15, 10, 12, 13], ![0, 19, 1, 6, 7], ![0, 19, 1, 8, 6], ![0, 19, 14, 6, 7], ![0, 19, 14, 10, 7], ![0, 19, 14, 10, 13], ![0, 19, 15, 10, 13], ![0, 19, 15, 18, 13], ![0, 19, 15, 1, 7], ![0, 19, 15, 10, 7]], [
      ⟨⟨![⟨51, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨94032, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨33156, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3144, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 95856⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [13, 14, 15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 29⟩, ⟨0, 29⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 54192⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨32244, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [10, 11, 12, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 57⟩, ⟨51, 0⟩, ⟨0, 51⟩], ⟨0, 62700⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨127188, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨51, 0⟩, ⟨0, 51⟩], ⟨0, 61584⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 29⟩, ⟨0, 5⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 40800⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨34476, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14], [27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨2, 0⟩], ⟨38532, 0⟩⟩, [8, 15, 16, 17, 18, 19, 20, 21, 22, 25], [9, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨19, 0⟩, ⟨1, 0⟩], ⟨14568, 0⟩⟩, [8, 9, 21, 22, 23, 24, 25, 26], [10, 11, 12, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨19, 0⟩], ⟨107664, 0⟩⟩, [8, 9, 32, 33], [13, 14, 34, 35]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 53⟩], ⟨0, 134388⟩⟩, [10, 27, 28, 29], [11, 30, 34, 35]⟩,
      ⟨⟨![⟨0, 89⟩, ⟨0, 89⟩, ⟨0, 89⟩, ⟨0, 53⟩], ⟨0, 191712⟩⟩, [10, 27, 28, 29], [12, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 2⟩], ⟨0, 38532⟩⟩, [10, 11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 19⟩], ⟨0, 107664⟩⟩, [11, 15, 16, 17, 18, 19, 20, 30], [12, 21, 22, 23, 24, 25, 26, 31]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 935⟩, ⟨0, 51⟩], ⟨0, 724176⟩⟩, [13, 15, 16, 17], [14, 18, 19, 20]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 0⟩, ⟨2805, 0⟩, ⟨102, 0⟩], ⟨2015292, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 165⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 157236⟩⟩, [15, 16], [17, 18]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 1870⟩, ⟨0, 51⟩], ⟨0, 1291116⟩⟩, [17, 18], [19, 20]⟩,
      ⟨⟨![⟨0, 1045⟩, ⟨0, 2805⟩, ⟨0, 2805⟩, ⟨0, 969⟩], ⟨0, 4688304⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 319⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 19⟩], ⟨0, 228048⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨29, 0⟩, ⟨5, 0⟩, ⟨425, 0⟩, ⟨17, 0⟩], ⟨314976, 0⟩⟩, [21, 22], [25, 26]⟩,
      ⟨⟨![⟨0, 220⟩, ⟨0, 0⟩, ⟨715, 0⟩, ⟨26, 0⟩], ⟨400596, 0⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨1595, 0⟩, ⟨275, 0⟩, ⟨935, 0⟩, ⟨119, 0⟩], ⟨1602624, 0⟩⟩, [23, 24], [25, 26]⟩,
      ⟨⟨![⟨2699, 0⟩, ⟨2805, 0⟩, ⟨2805, 0⟩, ⟨2703, 0⟩], ⟨6805452, 0⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 61818⟩⟩, [27, 28], [29, 30, 31]⟩,
      ⟨⟨![⟨0, 85⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 49⟩], ⟨0, 93264⟩⟩, [29, 30, 31], [32, 33]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 49⟩], ⟨4056, 0⟩⟩, [29, 30, 31], [34, 35]⟩,
      ⟨⟨![⟨0, 4675⟩, ⟨0, 715⟩, ⟨0, 715⟩, ⟨0, 247⟩], ⟨0, 3205392⟩⟩, [32], [33]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 165⟩, ⟨0, 165⟩, ⟨0, 57⟩], ⟨0, 272832⟩⟩, [34], [35]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 5, 5, 6, 6, 6, 4, 4, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12], [5, 5, 6, 6, 6, 4, 4, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12], [13, 14, 14, 14, 15, 15, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12], [14, 14, 14, 15, 15, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12], [16, 17, 18, 18, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12], [19, 18, 18, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12], [18, 18, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12], [20, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12], [10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12], [21, 22, 22, 20, 20, 19, 19, 19, 19, 19, 19, 13, 13, 13, 13, 13, 13, 13, 13, 13], [22, 22, 20, 20, 19, 19, 19, 19, 19, 19, 13, 13, 13, 13, 13, 13, 13, 13, 13], [20, 23, 23, 19, 19, 19, 19, 19, 19, 13, 13, 13, 13, 13, 13, 13, 13, 13], [23, 23, 19, 19, 19, 19, 19, 19, 13, 13, 13, 13, 13, 13, 13, 13, 13], [24, 19, 19, 19, 19, 19, 19, 13, 13, 13, 13, 13, 13, 13, 13, 13], [19, 19, 19, 19, 19, 19, 13, 13, 13, 13, 13, 13, 13, 13, 13], [25, 13, 13, 26, 26, 14, 14, 14, 14, 14, 14, 14, 14, 14], [13, 13, 26, 26, 14, 14, 14, 14, 14, 14, 14, 14, 14], [27, 28, 28, 14, 14, 14, 14, 14, 14, 14, 14, 14], [28, 28, 14, 14, 14, 14, 14, 14, 14, 14, 14], [13, 14, 14, 14, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14, 14, 14, 14], [29, 30, 30, 30, 17, 17, 16, 16], [30, 30, 30, 17, 17, 16, 16], [16, 17, 31, 31, 32, 32], [19, 31, 31, 32, 32], [31, 31, 32, 32], [33, 15, 15], [15, 15], [34], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0101 w150MassD5Chunk0101_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨17, by decide⟩],
    14134775254479527535715674421152475186133562094573635138726357754506641408⟩]

theorem w150D5Packet0149_fast : w150D5Packet0149.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0149_checked : w150D5Packet0149.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0149_fast

theorem w150D5Packet0149_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0149) 96745881600000000 1081304064 = true := by decide +kernel


end Goldbach.DS7.Finite
