import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part011
import Goldbach.DoubleSieve7Data150MassD5Part012
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0099 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5512, 7560, 7960, 8088, 14080], 12⟩, [⟨![456, 612, 660, 672, 1200], 1⟩, ⟨![456, 600, 672, 672, 1200], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![456, 660, 668, 676, 1140], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![456, 600, 668, 676, 1200], 1⟩, ⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![456, 608, 660, 676, 1200], 1⟩, ⟨![456, 660, 660, 676, 1148], 1⟩, ⟨![456, 660, 660, 672, 1152], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 2, 4], ![0, 1, 8, 7, 4], ![0, 9, 10, 3, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 3], ![0, 11, 10, 3, 4], ![0, 11, 6, 3, 4], ![0, 11, 6, 7, 4]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨28, 0⟩], ⟨8520, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 14⟩], ⟨0, 7224⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [0, 1, 2, 10], [3, 4, 5, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 6084⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨4, 0⟩], ⟨2784, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 12⟩], ⟨0, 6336⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 2⟩], ⟨11028, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩], ⟨0, 6996⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 2⟩], ⟨5100, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [2, 5, 5, 3, 3, 3, 4, 4, 4], [5, 5, 3, 3, 3, 4, 4, 4], [6, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [7, 7, 8, 8, 8], [9, 8, 8, 8], [8, 8, 8], [10, 10], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨5, by decide⟩],
    14134775254479530674266588882545251692921656216321490701255956385117503488⟩,
  ⟨⟨⟨![6210, 7350, 7968, 8088, 13584], 12⟩, [⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![570, 570, 660, 672, 1128], 1⟩, ⟨![568, 568, 660, 676, 1128], 1⟩, ⟨![562, 562, 672, 676, 1128], 1⟩, ⟨![562, 562, 660, 676, 1140], 1⟩, ⟨![564, 564, 672, 672, 1128], 1⟩, ⟨![564, 564, 660, 672, 1140], 1⟩, ⟨![476, 660, 660, 676, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 3, 8, 9], ![0, 7, 3, 9, 4], ![0, 7, 2, 3, 4], ![0, 5, 10, 11, 9], ![0, 5, 10, 8, 9], ![0, 5, 11, 9, 4], ![0, 5, 11, 6, 4], ![0, 5, 3, 8, 9], ![0, 5, 3, 9, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 3828⟩⟩, [0, 3, 4, 5], [1, 2, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨30420, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 27000⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 4488⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 36300⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩], ⟨84828, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨4488, 0⟩⟩, [6, 8, 9], [7, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 5940⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨32, 0⟩], ⟨29964, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 16⟩, ⟨0, 49⟩], ⟨0, 44808⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 7⟩, ⟨0, 49⟩, ⟨0, 4⟩], ⟨0, 40128⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 5, 0, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [6, 7, 7, 8, 8], [7, 7, 8, 8], [9, 6, 6], [6, 6], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨17, by decide⟩],
    14134775254479530674266588882545251692919060067892071581418994098577080320⟩]

theorem w150D5Packet0099_fast : w150D5Packet0099.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0099_checked : w150D5Packet0099.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0099_fast

theorem w150D5Packet0099_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0099) 96745881600000000 21964800 = true := by decide +kernel

def w150D5Packet0100 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8648, 10404, 11324, 11460, 19364], 17⟩, [⟨![456, 660, 672, 676, 1136], 1⟩, ⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![456, 660, 668, 676, 1140], 1⟩, ⟨![564, 564, 672, 672, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![562, 562, 660, 676, 1140], 1⟩, ⟨![564, 564, 660, 672, 1140], 1⟩, ⟨![562, 562, 672, 676, 1128], 1⟩, ⟨![558, 558, 672, 672, 1140], 1⟩, ⟨![558, 558, 660, 672, 1152], 1⟩, ⟨![558, 558, 660, 676, 1148], 1⟩, ⟨![558, 558, 672, 676, 1136], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 3, 4, 10], ![0, 7, 3, 11, 10], ![0, 7, 12, 9, 4], ![0, 7, 12, 4, 10], ![0, 13, 1, 2, 3], ![0, 13, 7, 8, 3], ![0, 13, 7, 3, 11], ![0, 13, 1, 8, 3], ![0, 13, 14, 2, 3], ![0, 13, 14, 3, 11], ![0, 14, 2, 3, 4], ![0, 14, 2, 5, 4], ![0, 14, 3, 4, 10], ![0, 14, 3, 11, 10], ![0, 14, 15, 5, 4], ![0, 14, 15, 4, 10], ![0, 13, 7, 11, 10], ![0, 13, 7, 12, 10], ![0, 13, 15, 12, 10], ![0, 13, 15, 16, 12], ![0, 13, 14, 11, 10], ![0, 13, 14, 15, 10]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 3372⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2], [15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨0, 1⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨91800, 0⟩⟩, [0, 1, 2], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨9, 0⟩], ⟨10776, 0⟩⟩, [3, 5, 6], [4, 7, 8]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 8⟩, ⟨0, 12⟩], ⟨0, 27540⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨24, 0⟩], ⟨15564, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6720⟩⟩, [3, 4, 5, 6, 7, 8], [15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [3, 4, 5, 6, 7, 8], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨0, 97⟩, ⟨0, 101⟩, ⟨0, 32⟩, ⟨0, 195⟩], ⟨0, 264216⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 147⟩, ⟨0, 159⟩, ⟨0, 98⟩, ⟨0, 153⟩], ⟨0, 341256⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩], ⟨55704, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1788, 0⟩⟩, [9], [12]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨51, 0⟩], ⟨25308, 0⟩⟩, [9], [13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩], ⟨1356, 0⟩⟩, [9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34272, 0⟩⟩, [9, 10, 11, 12, 13, 14], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 16⟩, ⟨51, 0⟩], ⟨23520, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 52128⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1788⟩⟩, [10, 11], [13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨51, 0⟩], ⟨21732, 0⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨52128, 0⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨6, 0⟩], ⟨0, 636⟩⟩, [15, 17, 18], [16, 19, 20]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨45, 0⟩, ⟨34, 0⟩, ⟨51, 0⟩], ⟨110280, 0⟩⟩, [15, 16], [17, 18]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨141, 0⟩], ⟨100740, 0⟩⟩, [15, 16], [19, 20]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨11220, 0⟩⟩, [15, 16, 17, 18, 19, 20], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨45, 0⟩, ⟨83, 0⟩, ⟨0, 96⟩], ⟨43836, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨47, 0⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨77124, 0⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩, ⟨51, 0⟩], ⟨45696, 0⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨11628, 0⟩⟩, [21, 22, 25], [23, 24, 26]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨0, 50⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 125460⟩⟩, [21, 22], [25, 26]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨34, 0⟩, ⟨102, 0⟩], ⟨34476, 0⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 51⟩], ⟨0, 45696⟩⟩, [23, 24], [25, 26]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 7, 7, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [7, 7, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [12, 6, 6, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [6, 6, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [13, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [14, 14, 15, 16, 16, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18], [19, 20, 21, 21, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18], [20, 21, 21, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18], [22, 22, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18], [23, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18], [17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18], [24, 25, 25, 26, 26, 27, 27, 27, 27, 27, 27], [25, 25, 26, 26, 27, 27, 27, 27, 27, 27], [28, 24, 24, 27, 27, 27, 27, 27, 27], [24, 24, 27, 27, 27, 27, 27, 27], [29, 27, 27, 27, 27, 27, 27], [27, 27, 27, 27, 27, 27], [30, 31, 31, 32, 32], [31, 31, 32, 32], [33, 34, 34], [34, 34], [31], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0067 w150MassD5Chunk0067_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨2, by decide⟩],
    14134775254479530674266588882545251692919060067892222697146443728200663040⟩,
  ⟨⟨⟨![3688, 5260, 5300, 5392, 9160], 8⟩, [⟨![456, 660, 660, 672, 1152], 1⟩, ⟨![456, 660, 660, 676, 1148], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![456, 660, 668, 676, 1140], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2004⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨6, by decide⟩],
    14134775254479530674266588882545251692919060067892223287441691136952893440⟩]

theorem w150D5Packet0100_fast : w150D5Packet0100.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0100_checked : w150D5Packet0100.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0100_fast

theorem w150D5Packet0100_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0100) 96745881600000000 27500544 = true := by decide +kernel


end Goldbach.DS7.Finite
