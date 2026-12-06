import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part158
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0552 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2744, 2864, 3968, 3976, 3984, 4064], 6⟩, [⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 464, 668, 668, 668, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨26, by decide⟩],
    161390602950985656588226396359379242599746318217799032392385849411242834361605219244223276542967090578107229040254386176⟩,
  ⟨⟨⟨![4576, 4716, 6616, 6632, 6684, 6776], 10⟩, [⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 464, 668, 668, 668, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 460, 668, 668, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 3, 4], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 5400⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3372, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2712, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨1344, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨31, by decide⟩],
    161390602950985656588226396359379242599746318217799032392385861965446305134966746915802122958299922782809110769068670976⟩]

theorem w150D6Packet0552_fast : w150D6Packet0552.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0552_checked : w150D6Packet0552.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0552_fast

theorem w150D6Packet0552_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0552) 32651735040000000000000 81100800 = true := by decide +kernel

def w150D6Packet0553 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5960, 6064, 8604, 8660, 8700, 8812], 13⟩, [⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 460, 668, 668, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![456, 464, 668, 668, 668, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![464, 464, 660, 668, 668, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 7, 4, 5], ![0, 9, 1, 2, 3, 4], ![0, 9, 1, 6, 3, 4], ![0, 9, 1, 6, 7, 4], ![0, 9, 10, 6, 3, 4], ![0, 9, 10, 6, 7, 4], ![0, 9, 10, 11, 7, 4], ![0, 9, 10, 11, 12, 4]], [
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨7428, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 5400⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨6768, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 5400⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨2028, 0⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨3372, 0⟩⟩, [4, 5, 6], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨1368, 0⟩⟩, [5, 7], [6, 8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨2712, 0⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨5400, 0⟩⟩, [9], [10]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1, 1], [4, 4, 5, 5, 5, 5], [6, 5, 5, 5, 5], [5, 5, 5, 5], [6, 7, 7], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨42, by decide⟩],
    161390602950985656588226396359379242599746318217799032392385861965446308057970021577607959365630902589147481947343159296⟩,
  ⟨⟨⟨![2756, 2764, 3968, 4020, 4028, 4064], 6⟩, [⟨![460, 460, 660, 672, 672, 676], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![464, 464, 660, 668, 668, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨43, by decide⟩],
    161390602950985656588226396359379242599746318217799032392385861965446308057256397731254979583558084632951409566239686656⟩]

theorem w150D6Packet0553_fast : w150D6Packet0553.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0553_checked : w150D6Packet0553.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0553_fast

theorem w150D6Packet0553_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0553) 32651735040000000000000 151142400 = true := by decide +kernel


end Goldbach.DS7.Finite
