import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part031
import Goldbach.DoubleSieve7Data150MassD5Part032
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0268 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7992, 8088, 8452, 8844, 9824], 12⟩, [⟨![660, 676, 739, 739, 786], 1⟩, ⟨![672, 676, 733, 733, 786], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![672, 672, 684, 684, 888], 1⟩, ⟨![672, 676, 680, 680, 892], 1⟩, ⟨![672, 672, 684, 786, 786], 1⟩, ⟨![672, 672, 735, 735, 786], 1⟩, ⟨![660, 672, 696, 696, 876], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![660, 672, 741, 741, 786], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![660, 676, 692, 692, 880], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 5, 3], ![0, 6, 5, 3, 7], ![0, 6, 5, 8, 7], ![0, 6, 9, 8, 7], ![0, 10, 3, 4, 11], ![0, 10, 3, 7, 11], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 3], ![0, 10, 5, 3, 7], ![0, 10, 5, 8, 7]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 28848⟩⟩, [0, 8], [1, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨0, 28848⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [0, 1, 2, 6, 8, 9], [3, 4, 5, 7, 10, 11]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 0⟩], ⟨0, 55920⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 43⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 34692⟩⟩, [3, 10], [4, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 43⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨0, 34692⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨43, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨23472, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨12, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨55920, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 43⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 23472⟩⟩, [6, 7], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [2, 7, 7, 8, 8], [7, 7, 8, 8], [0, 2, 2], [2, 2], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨70, by decide⟩],
    7067386679429113642435490477757202233078348727096005542395834803429572608⟩]

theorem w150D5Packet0268_fast : w150D5Packet0268.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0268_checked : w150D5Packet0268.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0268_fast

theorem w150D5Packet0268_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0268) 96745881600000000 66475008 = true := by decide +kernel

def w150D5Packet0269 : List (ChamberPacket 4) := [
  ⟨⟨⟨![10656, 10784, 10912, 11792, 13456], 16⟩, [⟨![660, 676, 676, 786, 802], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![672, 672, 684, 684, 888], 1⟩, ⟨![660, 672, 696, 696, 876], 1⟩, ⟨![660, 676, 692, 692, 880], 1⟩, ⟨![672, 676, 680, 680, 892], 1⟩, ⟨![672, 672, 684, 786, 786], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![672, 672, 676, 786, 794], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![672, 672, 676, 684, 896], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![672, 676, 676, 786, 790], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 3], ![0, 1, 6, 7, 3], ![0, 1, 8, 2, 5], ![0, 1, 8, 6, 2], ![0, 9, 6, 2, 3], ![0, 9, 6, 7, 3], ![0, 9, 10, 7, 3], ![0, 9, 10, 11, 3], ![0, 9, 12, 2, 3], ![0, 9, 12, 11, 3], ![0, 13, 2, 3, 4], ![0, 13, 2, 5, 4], ![0, 13, 14, 3, 4], ![0, 13, 14, 11, 3], ![0, 13, 12, 2, 3], ![0, 13, 12, 11, 3], ![0, 15, 8, 2, 5], ![0, 15, 8, 6, 2], ![0, 15, 13, 2, 5], ![0, 15, 13, 12, 2], ![0, 15, 9, 6, 2], ![0, 15, 9, 12, 2]], [
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0, 2, 3, 6, 7, 8, 9, 10, 11], [1, 4, 5, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 27528⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ⟨43752, 0⟩⟩, [0, 1, 12, 13, 14, 15, 16, 17], [4, 5, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 47⟩, ⟨0, 8⟩], ⟨0, 111540⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 3396⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 38748⟩⟩, [2, 6], [3, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 32904⟩⟩, [4, 18, 20, 21], [5, 19, 22, 23]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 15⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 15468⟩⟩, [6, 7, 10], [8, 9, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 165⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 185460⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨27528, 0⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 2⟩], ⟨0, 7656⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨38748, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨212, 0⟩, ⟨306, 0⟩, ⟨141, 0⟩, ⟨24, 0⟩], ⟨460956, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 212⟩, ⟨0, 165⟩, ⟨0, 141⟩, ⟨0, 24⟩], ⟨0, 365640⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 100⟩, ⟨0, 47⟩, ⟨0, 6⟩], ⟨0, 139068⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 4056⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨0, 135⟩, ⟨0, 0⟩, ⟨6, 0⟩], ⟨0, 51564⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 265⟩, ⟨0, 30⟩, ⟨0, 141⟩, ⟨0, 30⟩], ⟨0, 314076⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 53⟩, ⟨0, 2⟩], ⟨0, 74580⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 37620⟩⟩, [22], [23]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 8, 8, 9, 9, 10, 10, 10, 10, 10, 10, 0, 0, 0, 0, 0, 0], [8, 8, 9, 9, 10, 10, 10, 10, 10, 10, 0, 0, 0, 0, 0, 0], [11, 12, 12, 10, 10, 10, 10, 10, 10, 0, 0, 0, 0, 0, 0], [12, 12, 10, 10, 10, 10, 10, 10, 0, 0, 0, 0, 0, 0], [8, 10, 10, 10, 10, 10, 10, 0, 0, 0, 0, 0, 0], [10, 10, 10, 10, 10, 10, 0, 0, 0, 0, 0, 0], [13, 14, 14, 15, 15, 2, 2, 2, 2, 2, 2], [14, 14, 15, 15, 2, 2, 2, 2, 2, 2], [16, 17, 17, 2, 2, 2, 2, 2, 2], [17, 17, 2, 2, 2, 2, 2, 2], [18, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [7, 19, 19, 20, 20], [19, 19, 20, 20], [20, 7, 7], [7, 7], [21], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨88, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨89, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨90, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨91, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨92, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨93, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨94, by decide⟩],
    7067386679429113642435490477757202233078348732047765699537355902958960640⟩]

theorem w150D5Packet0269_fast : w150D5Packet0269.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0269_checked : w150D5Packet0269.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0269_fast

theorem w150D5Packet0269_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0269) 96745881600000000 32145408 = true := by decide +kernel

def w150D5Packet0270 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9324, 9432, 9532, 9600, 12512], 14⟩, [⟨![672, 672, 676, 680, 900], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![660, 672, 696, 696, 876], 1⟩, ⟨![660, 676, 692, 692, 880], 1⟩, ⟨![672, 672, 676, 684, 896], 1⟩, ⟨![672, 672, 684, 684, 888], 1⟩, ⟨![672, 676, 680, 680, 892], 1⟩, ⟨![672, 672, 678, 678, 900], 1⟩, ⟨![660, 672, 684, 684, 900], 1⟩, ⟨![660, 676, 684, 684, 896], 1⟩, ⟨![672, 676, 678, 678, 896], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 7, 4, 5], ![0, 1, 7, 8, 5], ![0, 9, 7, 4, 5], ![0, 9, 7, 8, 5], ![0, 9, 10, 4, 5], ![0, 9, 10, 11, 5], ![0, 9, 12, 8, 5], ![0, 9, 12, 11, 5], ![0, 13, 2, 3, 4], ![0, 13, 2, 4, 5], ![0, 13, 10, 4, 5], ![0, 13, 10, 11, 5], ![0, 13, 11, 2, 5], ![0, 12, 1, 2, 5], ![0, 12, 1, 8, 5], ![0, 12, 11, 2, 5]], [
      ⟨⟨![⟨0, 5⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 5⟩], ⟨0, 6084⟩⟩, [0, 12], [1, 13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨4728, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩], ⟨660, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 2028⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 6744⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1352⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨5388, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1356⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 6⟩], ⟨0, 3396⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [6, 8, 9, 12, 13, 14, 15, 16], [7, 10, 11, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4716⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2028⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩], ⟨0, 660⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨676, 0⟩⟩, [6, 7, 8, 9, 10, 11], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨4, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨660, 0⟩⟩, [8, 14], [9, 15]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 4⟩, ⟨1, 0⟩, ⟨0, 5⟩], ⟨0, 8772⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨4, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨3364, 0⟩⟩, [14, 15], [16]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 6⟩], ⟨0, 10800⟩⟩, [17, 18], [19]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [6, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5], [9, 10, 10, 11, 11, 12, 12, 12, 12, 12, 13, 13, 13], [10, 10, 11, 11, 12, 12, 12, 12, 12, 13, 13, 13], [14, 9, 9, 12, 12, 12, 12, 12, 13, 13, 13], [9, 9, 12, 12, 12, 12, 12, 13, 13, 13], [15, 12, 12, 12, 12, 12, 13, 13, 13], [12, 12, 12, 12, 12, 13, 13, 13], [0, 16, 16, 5, 9, 9, 9], [16, 16, 5, 9, 9, 9], [14, 17, 9, 9, 9], [17, 9, 9, 9], [9, 9, 9], [18, 19], [19], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨95, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨96, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨97, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨98, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨99, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨100, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨101, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨102, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨103, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨104, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨105, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨106, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨107, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨108, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨109, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨110, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨111, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨112, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨1, by decide⟩],
    7067386679429113642435490477757202233078348732047841257401077419235868672⟩,
  ⟨⟨⟨![7320, 7420, 7462, 7514, 9884], 11⟩, [⟨![672, 676, 676, 676, 900], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![660, 676, 684, 684, 896], 1⟩, ⟨![660, 672, 684, 684, 900], 1⟩, ⟨![672, 672, 678, 678, 900], 1⟩, ⟨![672, 676, 678, 678, 896], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![660, 676, 676, 688, 900], 1⟩, ⟨![660, 676, 682, 682, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 3, 4], ![0, 1, 8, 7, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 5, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4724⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨3372, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 6744⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨676, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3372⟩⟩, [6, 7], [8]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3], [1, 1, 2, 2, 3, 3, 3], [2, 4, 4, 3, 3, 3], [4, 4, 3, 3, 3], [1, 3, 3, 3], [3, 3, 3], [0, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨10, by decide⟩],
    7067386679429113642435490477757202233078348732047841552547856698681851904⟩]

theorem w150D5Packet0270_fast : w150D5Packet0270.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0270_checked : w150D5Packet0270.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0270_fast

theorem w150D5Packet0270_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0270) 96745881600000000 1640448 = true := by decide +kernel


end Goldbach.DS7.Finite
