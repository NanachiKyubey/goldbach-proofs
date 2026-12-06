import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part026
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0218 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3688, 5300, 5392, 5512, 8908], 8⟩, [⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![456, 668, 676, 684, 1116], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 2, 6, 5], ![0, 7, 1, 3, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨5172, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 3144⟩⟩, [0, 1, 2], [3]⟩]⟩,
    [[0, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨29, by decide⟩],
    14134775043854944198601301025316485153004550128539010776587508019896516608⟩,
  ⟨⟨⟨![6472, 9328, 9440, 9500, 15660], 14⟩, [⟨![456, 672, 676, 676, 1120], 1⟩, ⟨![456, 672, 672, 676, 1124], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![456, 668, 676, 676, 1124], 1⟩, ⟨![456, 668, 676, 684, 1116], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![472, 660, 676, 676, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![464, 672, 672, 676, 1116], 1⟩, ⟨![460, 672, 676, 676, 1116], 1⟩, ⟨![456, 672, 676, 680, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 2, 5], ![0, 1, 6, 5, 7], ![0, 1, 8, 5, 3], ![0, 1, 8, 5, 7], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 3], ![0, 9, 10, 3, 4], ![0, 11, 1, 3, 4], ![0, 11, 1, 8, 3], ![0, 11, 10, 3, 4], ![0, 9, 8, 5, 3], ![0, 9, 8, 5, 7], ![0, 9, 12, 13, 8], ![0, 9, 12, 11, 8], ![0, 9, 13, 8, 7], ![0, 9, 11, 8, 3], ![0, 9, 11, 10, 3]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨0, 3396⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨3372, 0⟩⟩, [0, 1, 9], [4, 5, 10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4284, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨220, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2932, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2028, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨2028, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 1356⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8112, 0⟩⟩, [6, 7, 8], [12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨6096, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3156, 0⟩⟩, [9, 10, 11], [12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩], ⟨10140, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨8, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩], ⟨14196, 0⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩], ⟨8112, 0⟩⟩, [12, 13], [16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2028⟩⟩, [12, 13, 14], [15, 17, 18]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 4056⟩⟩, [14, 15], [16]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 6⟩, ⟨0, 3⟩], ⟨0, 10140⟩⟩, [14, 15], [17, 18]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 8⟩, ⟨0, 4⟩], ⟨0, 12168⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 8⟩, ⟨0, 12⟩, ⟨0, 9⟩], ⟨0, 22308⟩⟩, [17], [18]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5], [6, 7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5], [7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5], [1, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5], [8, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11], [9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11], [10, 10, 10, 11, 11, 11, 11, 11, 11, 11], [2, 12, 13, 13, 13, 13, 13, 13, 13], [12, 13, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13, 13], [14, 15, 15, 16, 17, 17], [15, 15, 16, 17, 17], [17, 18, 19, 19], [18, 19, 19], [20, 20], [21], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨48, by decide⟩],
    14134775043854944198601301025316441596861584238512167149778253802102587392⟩]

theorem w150D5Packet0218_fast : w150D5Packet0218.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0218_checked : w150D5Packet0218.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0218_fast

theorem w150D5Packet0218_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0218) 96745881600000000 1241088 = true := by decide +kernel

def w150D5Packet0219 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6432, 9288, 9432, 9548, 15700], 14⟩, [⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![456, 672, 672, 676, 1124], 1⟩, ⟨![456, 668, 676, 676, 1124], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![456, 668, 676, 684, 1116], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![456, 668, 672, 676, 1128], 1⟩, ⟨![456, 660, 676, 684, 1124], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 5, 3, 6], ![0, 1, 5, 6, 7], ![0, 1, 8, 3, 4], ![0, 1, 8, 3, 6], ![0, 9, 10, 2, 5], ![0, 9, 11, 10, 5], ![0, 9, 11, 12, 5], ![0, 13, 1, 8, 6], ![0, 13, 1, 6, 7], ![0, 13, 9, 11, 12], ![0, 13, 9, 1, 7], ![0, 13, 9, 12, 7], ![0, 9, 1, 2, 5], ![0, 9, 1, 5, 7], ![0, 9, 12, 5, 7]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3820⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨1132, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3600⟩⟩, [0, 1, 2, 3, 4, 5, 9, 10], [6, 7, 8, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 3144⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4276⟩⟩, [0, 1, 2, 3, 4, 5], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 8⟩, ⟨0, 12⟩, ⟨0, 3⟩], ⟨0, 18204⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2012⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨456, 0⟩⟩, [6, 7, 8], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2924, 0⟩⟩, [6, 7, 8], [14, 15, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨912, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 9684⟩⟩, [9, 10], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 1⟩], ⟨2012, 0⟩⟩, [9, 10, 11, 12, 13], [14, 15, 16]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨8316, 0⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 15⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨0, 22668⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨1, 0⟩], ⟨0, 1100⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4936⟩⟩, [14, 15], [16]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [6, 7, 7, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [7, 7, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [1, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [8, 8, 9, 9, 9, 9, 9, 10, 10, 10], [11, 9, 9, 9, 9, 9, 10, 10, 10], [9, 9, 9, 9, 9, 10, 10, 10], [12, 3, 13, 13, 14, 14, 14], [3, 13, 13, 14, 14, 14], [15, 15, 14, 14, 14], [16, 14, 14, 14], [14, 14, 14], [17, 18], [18], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨1, by decide⟩],
    14134775043854944198601301025316441596861584248415687464061296001262026752⟩,
  ⟨⟨⟨![4124, 5960, 6072, 6104, 10140], 9⟩, [⟨![456, 664, 676, 676, 1128], 1⟩, ⟨![456, 668, 672, 676, 1128], 1⟩, ⟨![456, 668, 676, 676, 1124], 1⟩, ⟨![456, 660, 676, 684, 1124], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![456, 660, 676, 680, 1128], 1⟩, ⟨![460, 660, 676, 676, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3812⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2460⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4488⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 3136⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨7, by decide⟩],
    14134775043854944198601301025316441596861584248415838579788745630885609472⟩,
  ⟨⟨⟨![3660, 5292, 5392, 5420, 9036], 8⟩, [⟨![456, 660, 676, 676, 1132], 1⟩, ⟨![456, 660, 672, 676, 1136], 1⟩, ⟨![456, 668, 672, 676, 1128], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![456, 664, 676, 676, 1128], 1⟩, ⟨![456, 660, 676, 680, 1128], 1⟩, ⟨![460, 660, 676, 676, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3144, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2484, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨1808, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨11, by decide⟩],
    14134775043854944198601301025316419818790101308354176923813869997720076288⟩]

theorem w150D5Packet0219_fast : w150D5Packet0219.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0219_checked : w150D5Packet0219.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0219_fast

theorem w150D5Packet0219_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0219) 96745881600000000 1333248 = true := by decide +kernel

def w150D5Packet0220 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9440, 10656, 10784, 13080, 13640], 16⟩, [⟨![660, 672, 672, 798, 798], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![472, 660, 676, 896, 896], 1⟩, ⟨![460, 672, 676, 896, 896], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![660, 660, 672, 804, 804], 1⟩, ⟨![660, 660, 676, 802, 802], 1⟩, ⟨![660, 660, 676, 786, 818], 1⟩, ⟨![660, 660, 672, 786, 822], 1⟩, ⟨![660, 672, 676, 796, 796], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 672, 672, 786, 810], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 4, 7], ![0, 1, 5, 4, 7], ![0, 1, 5, 7, 8], ![0, 9, 6, 3, 4], ![0, 9, 6, 4, 7], ![0, 9, 10, 4, 7], ![0, 9, 10, 11, 7], ![0, 9, 12, 6, 7], ![0, 9, 12, 11, 7], ![0, 10, 5, 4, 7], ![0, 10, 5, 7, 8], ![0, 10, 13, 5, 8], ![0, 10, 13, 14, 8], ![0, 10, 11, 7, 8], ![0, 10, 11, 14, 8], ![0, 15, 1, 6, 7], ![0, 15, 1, 7, 8], ![0, 15, 12, 6, 7], ![0, 15, 12, 11, 7], ![0, 15, 11, 7, 8], ![0, 15, 11, 14, 8]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0, 2, 3, 6, 7, 8, 9, 10, 11, 18, 20, 21], [1, 4, 5, 12, 13, 14, 15, 16, 17, 19, 22, 23]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 319⟩, ⟨0, 34⟩, ⟨0, 30⟩], ⟨0, 258516⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨935, 0⟩, ⟨0, 30⟩], ⟨609708, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 7164⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨38532, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 9306⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨947, 0⟩, ⟨2805, 0⟩, ⟨0, 90⟩], ⟨2457444, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 13⟩, ⟨880, 0⟩, ⟨0, 26⟩], ⟨565836, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨48, 0⟩, ⟨2, 0⟩], ⟨35844, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 26⟩], ⟨0, 25524⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 126⟩⟩, [6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 78⟩], ⟨0, 104100⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 9⟩, ⟨0, 2⟩], ⟨0, 8316⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩], ⟨27528, 0⟩⟩, [10, 20], [11, 21]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨2633, 0⟩, ⟨8133, 0⟩, ⟨0, 234⟩], ⟨7079700, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨53, 0⟩, ⟨153, 0⟩, ⟨6, 0⟩], ⟨147180, 0⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨63, 0⟩, ⟨0, 39⟩], ⟨21870, 0⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 2814⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 18⟩], ⟨0, 25140⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 9⟩, ⟨0, 3⟩], ⟨0, 11130⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨41640, 0⟩⟩, [16, 22], [17, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 7416⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨32904, 0⟩⟩, [18, 19], [22, 23]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 8, 8, 9, 9, 0, 0, 0, 0, 0, 0, 10, 10, 10, 10, 10, 10], [8, 8, 9, 9, 0, 0, 0, 0, 0, 0, 10, 10, 10, 10, 10, 10], [11, 12, 12, 0, 0, 0, 0, 0, 0, 10, 10, 10, 10, 10, 10], [12, 12, 0, 0, 0, 0, 0, 0, 10, 10, 10, 10, 10, 10], [13, 0, 0, 0, 0, 0, 0, 10, 10, 10, 10, 10, 10], [0, 0, 0, 0, 0, 0, 10, 10, 10, 10, 10, 10], [14, 15, 15, 16, 16, 17, 17, 17, 17, 17, 17], [15, 15, 16, 16, 17, 17, 17, 17, 17, 17], [18, 19, 19, 17, 17, 17, 17, 17, 17], [19, 19, 17, 17, 17, 17, 17, 17], [20, 17, 17, 17, 17, 17, 17], [17, 17, 17, 17, 17, 17], [0, 21, 21, 22, 22], [21, 21, 22, 22], [13, 0, 0], [0, 0], [20], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0155 w150MassD5Chunk0155_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0156 w150MassD5Chunk0156_checked ⟨3, by decide⟩],
    14134775043854944198601277641290897644559381181404617497633438583528357888⟩]

theorem w150D5Packet0220_fast : w150D5Packet0220.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0220_checked : w150D5Packet0220.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0220_fast

theorem w150D5Packet0220_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0220) 96745881600000000 167915520 = true := by decide +kernel


end Goldbach.DS7.Finite
