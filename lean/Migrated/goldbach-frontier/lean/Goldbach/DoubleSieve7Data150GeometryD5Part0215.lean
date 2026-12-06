import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part026
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0215 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9792, 10656, 10784, 10912, 15456], 16⟩, [⟨![660, 660, 676, 676, 928], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![558, 672, 672, 684, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![660, 672, 676, 676, 916], 1⟩, ⟨![660, 672, 672, 676, 920], 1⟩, ⟨![566, 672, 672, 676, 1014], 1⟩, ⟨![562, 672, 676, 676, 1014], 1⟩, ⟨![660, 660, 672, 676, 932], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![574, 660, 676, 676, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 4, 6], ![0, 1, 3, 7, 6], ![0, 1, 8, 5, 4], ![0, 1, 8, 4, 6], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 3, 4], ![0, 9, 10, 11, 4], ![0, 9, 12, 5, 4], ![0, 9, 12, 11, 4], ![0, 10, 3, 4, 6], ![0, 10, 3, 7, 6], ![0, 10, 13, 7, 6], ![0, 10, 13, 14, 6], ![0, 10, 11, 4, 6], ![0, 10, 11, 14, 6], ![0, 15, 8, 5, 4], ![0, 15, 8, 4, 6], ![0, 15, 12, 5, 4], ![0, 15, 12, 11, 4], ![0, 15, 11, 4, 6], ![0, 15, 11, 14, 6]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨33156, 0⟩⟩, [0, 2, 3, 6], [1, 4, 5, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [0, 1, 4, 6, 7, 8, 9, 10, 11, 18, 20, 21], [2, 3, 5, 12, 13, 14, 15, 16, 17, 19, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 12540⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 3396⟩⟩, [0, 1, 2, 3, 4, 5, 18, 19], [6, 7, 8, 9, 10, 11, 20, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4, 5, 18, 19], [12, 13, 14, 15, 16, 17, 22, 23]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 107892⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 44376⟩⟩, [2, 12], [3, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2028⟩⟩, [6, 7, 10, 20], [8, 9, 11, 21]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 70272⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 49⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨0, 44412⟩⟩, [6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 37116⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨0, 2⟩], ⟨29100, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 15⟩, ⟨0, 3⟩], ⟨0, 15468⟩⟩, [12, 13, 16, 22], [14, 15, 17, 23]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 153⟩, ⟨0, 51⟩], ⟨0, 174204⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨41, 0⟩, ⟨0, 2⟩], ⟨23724, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 41076⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨41, 0⟩, ⟨123, 0⟩, ⟨0, 6⟩], ⟨102192, 0⟩⟩, [14, 15], [16, 17]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 7, 7, 8, 8, 1, 1, 1, 1, 1, 1, 9, 9, 9, 9, 9, 9], [7, 7, 8, 8, 1, 1, 1, 1, 1, 1, 9, 9, 9, 9, 9, 9], [10, 11, 11, 1, 1, 1, 1, 1, 1, 9, 9, 9, 9, 9, 9], [11, 11, 1, 1, 1, 1, 1, 1, 9, 9, 9, 9, 9, 9], [7, 1, 1, 1, 1, 1, 1, 9, 9, 9, 9, 9, 9], [1, 1, 1, 1, 1, 1, 9, 9, 9, 9, 9, 9], [6, 12, 12, 13, 13, 14, 14, 14, 14, 14, 14], [12, 12, 13, 13, 14, 14, 14, 14, 14, 14], [15, 16, 16, 14, 14, 14, 14, 14, 14], [16, 16, 14, 14, 14, 14, 14, 14], [12, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14], [1, 3, 3, 4, 4], [3, 3, 4, 4], [7, 1, 1], [1, 1], [12], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨2, by decide⟩],
    14134775043854944198601301025316572265290481878882137086203968353399209984⟩]

theorem w150D5Packet0215_fast : w150D5Packet0215.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0215_checked : w150D5Packet0215.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0215_fast

theorem w150D5Packet0215_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0215) 96745881600000000 31666176 = true := by decide +kernel

def w150D5Packet0216 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6832, 9328, 9440, 10114, 14686], 14⟩, [⟨![456, 672, 676, 782, 1014], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![456, 668, 676, 786, 1014], 1⟩, ⟨![456, 668, 676, 684, 1116], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![558, 672, 672, 684, 1014], 1⟩, ⟨![456, 672, 676, 680, 1116], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 4, 5], ![0, 1, 8, 7, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 4, 5], ![0, 9, 10, 2, 5], ![0, 11, 1, 2, 5], ![0, 11, 1, 8, 5], ![0, 11, 10, 2, 5], ![0, 12, 8, 4, 5], ![0, 12, 8, 7, 4], ![0, 12, 11, 8, 5], ![0, 12, 11, 10, 5], ![0, 12, 9, 4, 5], ![0, 12, 9, 10, 5], ![0, 12, 9, 11, 10], ![0, 12, 9, 13, 11]], [
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨47844, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [0, 1, 4, 12], [2, 3, 5, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨7164, 0⟩⟩, [0, 1, 6, 7, 8], [4, 5, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13], [6, 7, 8, 16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13], [9, 10, 11, 14, 15]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨87744, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 31776⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨49, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨53268, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 23256⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩], ⟨0, 18084⟩⟩, [6, 7, 16], [8, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 1356⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨4908, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨25308, 0⟩⟩, [9, 10, 14], [11, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨30216, 0⟩⟩, [9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨92916, 0⟩⟩, [12, 13], [18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨1356, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨35388, 0⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨12336, 0⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨17, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨46812, 0⟩⟩, [18], [19]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [1, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [8, 9, 10, 10, 10, 2, 2, 2, 2, 2, 2, 2, 2], [9, 10, 10, 10, 2, 2, 2, 2, 2, 2, 2, 2], [10, 10, 10, 2, 2, 2, 2, 2, 2, 2, 2], [11, 12, 13, 13, 13, 13, 13, 13, 13, 13], [12, 13, 13, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13, 13, 13], [1, 4, 4, 3, 3, 14, 14], [4, 4, 3, 3, 14, 14], [12, 15, 15, 16, 16], [15, 15, 16, 16], [9, 17, 17], [17, 17], [18], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨22, by decide⟩],
    14134775043854944198601301025316485153004550118635490443875736145537007616⟩,
  ⟨⟨⟨![5512, 7960, 8088, 8860, 12780], 12⟩, [⟨![456, 660, 672, 786, 1026], 1⟩, ⟨![456, 660, 676, 786, 1022], 1⟩, ⟨![456, 668, 676, 786, 1014], 1⟩, ⟨![456, 668, 676, 684, 1116], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 6, 7, 3, 4], ![0, 6, 7, 4, 8], ![0, 6, 9, 7, 8], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 7, 3, 4], ![0, 10, 7, 4, 8], ![0, 10, 11, 5, 4], ![0, 10, 11, 4, 8]], [
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨24576, 0⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 58236⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 34476⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 228⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 44376⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 51216⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨31056, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 2⟩], ⟨0, 34932⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 888⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨19836, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 33156⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [0, 7, 7, 8, 8], [7, 7, 8, 8], [8, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨34, by decide⟩],
    14134775043854944198601301025316485153004550128539010758158778344696446976⟩]

theorem w150D5Packet0216_fast : w150D5Packet0216.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0216_checked : w150D5Packet0216.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0216_fast

theorem w150D5Packet0216_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0216) 96745881600000000 143425536 = true := by decide +kernel

def w150D5Packet0217 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9616, 12644, 12808, 12964, 20368], 19⟩, [⟨![574, 660, 676, 676, 1014], 1⟩, ⟨![456, 672, 676, 680, 1116], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![456, 668, 676, 684, 1116], 1⟩, ⟨![464, 660, 676, 692, 1108], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![558, 672, 672, 684, 1014], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![562, 672, 676, 676, 1014], 1⟩, ⟨![566, 672, 672, 676, 1014], 1⟩, ⟨![464, 672, 672, 676, 1116], 1⟩, ⟨![460, 672, 676, 676, 1116], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![472, 660, 676, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 2, 5], ![0, 1, 6, 7, 5], ![0, 1, 8, 4, 5], ![0, 1, 8, 7, 5], ![0, 1, 8, 9, 6], ![0, 1, 8, 6, 7], ![0, 2, 10, 3, 4], ![0, 2, 10, 4, 5], ![0, 2, 10, 11, 5], ![0, 12, 1, 6, 2], ![0, 12, 1, 9, 6], ![0, 12, 13, 6, 2], ![0, 12, 13, 14, 2], ![0, 12, 15, 1, 2], ![0, 12, 15, 14, 2], ![0, 13, 6, 2, 5], ![0, 13, 6, 7, 5], ![0, 13, 2, 11, 5], ![0, 13, 16, 7, 5], ![0, 13, 16, 11, 5], ![0, 13, 16, 17, 11], ![0, 13, 14, 2, 11], ![0, 13, 14, 17, 11], ![0, 18, 1, 2, 3], ![0, 18, 2, 10, 3], ![0, 18, 2, 10, 11], ![0, 18, 15, 1, 2], ![0, 18, 15, 14, 2], ![0, 18, 14, 2, 11], ![0, 18, 14, 17, 11]], [
      ⟨⟨![⟨24, 0⟩, ⟨181, 0⟩, ⟨165, 0⟩, ⟨165, 0⟩], ⟨356316, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨61, 0⟩, ⟨53, 0⟩, ⟨53, 0⟩], ⟨116508, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨181, 0⟩, ⟨189, 0⟩, ⟨165, 0⟩], ⟨372540, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨424, 0⟩, ⟨3229, 0⟩, ⟨3229, 0⟩, ⟨2821, 0⟩], ⟨6464316, 0⟩⟩, [0, 1], [6, 7]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 63⟩, ⟨0, 63⟩, ⟨0, 55⟩], ⟨0, 125940⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 3396⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 25], [11, 12, 13, 14, 15, 16, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 25], [17, 18, 19, 20, 21, 22, 23, 24, 30, 31]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 59⟩, ⟨0, 59⟩, ⟨0, 59⟩], ⟨0, 123300⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨11, 0⟩, ⟨77, 0⟩, ⟨26, 0⟩], ⟨78036, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨15, 0⟩, ⟨3, 0⟩], ⟨11508, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨59, 0⟩, ⟨263, 0⟩, ⟨59, 0⟩], ⟨261204, 0⟩⟩, [2, 3], [6, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨19, 0⟩, ⟨0, 43⟩, ⟨2, 0⟩], ⟨0, 14028⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨16392, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 53⟩, ⟨0, 2⟩], ⟨0, 50868⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [8, 11, 12, 13, 14, 15, 16, 26, 28, 29], [9, 10, 17, 18, 19, 20, 21, 22, 23, 24, 27, 30, 31]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨61, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨47760, 0⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 53⟩, ⟨0, 0⟩], ⟨0, 33360⟩⟩, [8, 9, 10], [17, 18, 19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 44820⟩⟩, [8, 9, 10, 13, 19, 21], [14, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 59⟩, ⟨0, 169⟩, ⟨0, 55⟩], ⟨0, 192660⟩⟩, [9, 17, 18], [10, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨104, 0⟩, ⟨53, 0⟩], ⟨108600, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2028⟩⟩, [11, 12, 15, 26, 27, 28], [13, 14, 16, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 53⟩], ⟨0, 74124⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 16392⟩⟩, [11, 12, 13, 14, 15, 16], [25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨29304, 0⟩⟩, [13, 14, 17, 18, 19, 20, 21, 22, 23, 24], [15, 16, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 43⟩, ⟨2, 0⟩], ⟨0, 35148⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 15⟩, ⟨0, 3⟩], ⟨0, 15468⟩⟩, [17, 18], [20, 21, 22]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 157⟩, ⟨0, 55⟩], ⟨0, 181908⟩⟩, [17, 18], [23, 24]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 49⟩, ⟨0, 159⟩, ⟨0, 0⟩], ⟨0, 136380⟩⟩, [19], [20, 21, 22]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 11⟩], ⟨0, 11256⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 10⟩, ⟨0, 10⟩, ⟨0, 61⟩], ⟨0, 60336⟩⟩, [20], [22]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨15, 0⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨40524, 0⟩⟩, [20, 21, 22], [23, 24]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨0, 3⟩], ⟨0, 7404⟩⟩, [23, 30], [24, 31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 660⟩⟩, [25], [26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 708⟩⟩, [26, 27], [28, 29]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [1, 1, 2, 2, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [8, 9, 9, 10, 10, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [9, 9, 10, 10, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [11, 12, 12, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [12, 12, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [13, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7], [14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17], [18, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17], [15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17], [19, 20, 20, 21, 21, 14, 14, 14, 14, 14, 14, 14, 14, 22, 22, 22, 22, 22, 22, 22], [20, 20, 21, 21, 14, 14, 14, 14, 14, 14, 14, 14, 22, 22, 22, 22, 22, 22, 22], [17, 23, 23, 14, 14, 14, 14, 14, 14, 14, 14, 22, 22, 22, 22, 22, 22, 22], [23, 23, 14, 14, 14, 14, 14, 14, 14, 14, 22, 22, 22, 22, 22, 22, 22], [20, 14, 14, 14, 14, 14, 14, 14, 14, 22, 22, 22, 22, 22, 22, 22], [14, 14, 14, 14, 14, 14, 14, 14, 22, 22, 22, 22, 22, 22, 22], [24, 18, 25, 25, 25, 26, 26, 23, 23, 23, 23, 23, 23, 23], [18, 25, 25, 25, 26, 26, 23, 23, 23, 23, 23, 23, 23], [27, 27, 27, 17, 17, 23, 23, 23, 23, 23, 23, 23], [28, 29, 30, 30, 23, 23, 23, 23, 23, 23, 23], [17, 30, 30, 23, 23, 23, 23, 23, 23, 23], [30, 30, 23, 23, 23, 23, 23, 23, 23], [31, 23, 23, 23, 23, 23, 23, 23], [23, 23, 23, 23, 23, 23, 23], [32, 32, 5, 5, 6, 6], [14, 33, 33, 20, 20], [33, 33, 20, 20], [20, 14, 14], [14, 14], [31], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0153 w150MassD5Chunk0153_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0154 w150MassD5Chunk0154_checked ⟨25, by decide⟩],
    14134775043854944198601301025316485153004550118635490462304465820737077248⟩]

theorem w150D5Packet0217_fast : w150D5Packet0217.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0217_checked : w150D5Packet0217.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0217_fast

theorem w150D5Packet0217_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0217) 96745881600000000 33441792 = true := by decide +kernel


end Goldbach.DS7.Finite
