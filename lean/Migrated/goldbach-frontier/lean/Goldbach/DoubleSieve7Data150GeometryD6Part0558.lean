import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part158
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0558 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4606, 4614, 6646, 6654, 6728, 6752], 10⟩, [⟨![456, 456, 670, 670, 672, 676], 1⟩, ⟨![466, 466, 660, 660, 672, 676], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![456, 456, 668, 668, 676, 676], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![456, 460, 668, 668, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨5, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨9660, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨888, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨20, by decide⟩],
    161390602950985656588226396359347413913090376270217135064959412186275464534930586671279292132397229625521585719919771648⟩,
  ⟨⟨⟨![4576, 4660, 6616, 6632, 6740, 6776], 10⟩, [⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 456, 668, 668, 676, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![456, 460, 668, 668, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 5, 8], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨912, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨25, by decide⟩],
    161390602950985656588226396359347413912616091872701087928504465431679875941315716661885933263778760575000308633034555392⟩]

theorem w150D6Packet0558_fast : w150D6Packet0558.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0558_checked : w150D6Packet0558.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0558_fast

theorem w150D6Packet0558_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0558) 32651735040000000000000 39513600 = true := by decide +kernel

def w150D6Packet0559 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5952, 6008, 8604, 8660, 8756, 8820], 13⟩, [⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 456, 668, 668, 676, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![456, 460, 668, 668, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 5, 8], ![0, 9, 2, 3, 4, 5], ![0, 10, 1, 2, 3, 4], ![0, 10, 1, 6, 3, 4], ![0, 10, 1, 6, 7, 4], ![0, 10, 9, 2, 3, 4], ![0, 10, 11, 6, 3, 4], ![0, 10, 11, 6, 7, 4], ![0, 10, 11, 12, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨5172, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1124⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 5400⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4512, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3152⟩⟩, [4], [5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [5, 8], [6, 7, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [5, 6, 7], [8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨3372, 0⟩⟩, [5, 6, 7], [9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [6, 9], [7, 10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨2712, 0⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 2, 2, 2, 2, 2, 2, 2], [4, 1, 2, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 5, 5, 5, 5], [6, 6, 7, 8, 8, 8], [9, 7, 8, 8, 8], [7, 8, 8, 8], [6, 6, 6], [9, 10], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨37, by decide⟩],
    161390602950985656588226396359347413912616091872701087928504465431679878864318991323691769671109740381338679811309043712⟩]

theorem w150D6Packet0559_fast : w150D6Packet0559.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0559_checked : w150D6Packet0559.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0559_fast

theorem w150D6Packet0559_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0559) 32651735040000000000000 73728000 = true := by decide +kernel

def w150D6Packet0560 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5950, 5970, 8600, 8704, 8768, 8808], 13⟩, [⟨![456, 456, 660, 672, 676, 680], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 456, 668, 668, 676, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![460, 460, 660, 672, 672, 676], 1⟩, ⟨![456, 456, 664, 672, 676, 676], 1⟩, ⟨![458, 458, 660, 672, 676, 676], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 7], ![0, 1, 2, 3, 4, 7], ![0, 1, 3, 4, 5, 8], ![0, 9, 1, 2, 6, 7], ![0, 10, 1, 3, 6, 7], ![0, 10, 1, 3, 4, 7], ![0, 10, 1, 3, 4, 8], ![0, 10, 9, 1, 6, 7], ![0, 10, 11, 1, 4, 7], ![0, 10, 11, 1, 4, 8], ![0, 10, 11, 12, 1, 8], ![0, 10, 11, 9, 1, 7]], [
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨3372, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1352, 0⟩⟩, [0, 1, 2, 5, 6, 9], [3, 7, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 3, 5, 6, 7], [4, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4724, 0⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2916⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3596, 0⟩⟩, [4], [5, 6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1808, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4064, 0⟩⟩, [5, 6, 7], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2936, 0⟩⟩, [8], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨2696, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 680⟩⟩, [9, 10], [12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2024⟩⟩, [11], [12]⟩]⟩,
    [[0, 0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 2, 7, 7, 7, 7], [1, 2, 7, 7, 7, 7], [2, 7, 7, 7, 7], [8, 8, 8, 8], [1, 9, 10], [9, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨50, by decide⟩],
    161390602950985656588226396359347413912616091872701087928504465431679878863605367477338789889036922425142607430205571072⟩]

theorem w150D6Packet0560_fast : w150D6Packet0560.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0560_checked : w150D6Packet0560.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0560_fast

theorem w150D6Packet0560_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0560) 32651735040000000000000 29721600 = true := by decide +kernel


end Goldbach.DS7.Finite
