import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part018
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0153 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9912, 11224, 12136, 15224, 16304], 18⟩, [⟨![621, 621, 672, 786, 900], 1⟩, ⟨![564, 564, 676, 896, 900], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![562, 562, 676, 896, 904], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![562, 562, 676, 888, 912], 1⟩, ⟨![564, 564, 672, 888, 912], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![578, 660, 676, 786, 900], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![619, 619, 676, 786, 900], 1⟩, ⟨![613, 613, 676, 786, 912], 1⟩, ⟨![615, 615, 672, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 3, 4], ![0, 2, 3, 7, 4], ![0, 2, 3, 8, 7], ![0, 2, 7, 4, 5], ![0, 2, 7, 9, 5], ![0, 2, 8, 7, 9], ![0, 2, 8, 10, 9], ![0, 11, 6, 3, 4], ![0, 11, 3, 7, 4], ![0, 11, 3, 8, 7], ![0, 11, 12, 6, 4], ![0, 11, 12, 7, 4], ![0, 11, 12, 13, 7], ![0, 11, 14, 8, 7], ![0, 11, 14, 13, 7], ![0, 15, 1, 4, 5], ![0, 15, 1, 6, 4], ![0, 15, 7, 4, 5], ![0, 15, 7, 9, 5], ![0, 15, 12, 6, 4], ![0, 15, 12, 7, 4], ![0, 15, 12, 13, 7], ![0, 15, 16, 7, 9], ![0, 15, 16, 13, 7], ![0, 17, 8, 7, 9], ![0, 17, 8, 10, 9], ![0, 17, 14, 8, 7], ![0, 17, 14, 13, 7], ![0, 17, 16, 7, 9], ![0, 17, 16, 13, 7]], [
      ⟨⟨![⟨0, 48⟩, ⟨0, 50⟩, ⟨0, 49⟩, ⟨0, 49⟩], ⟨0, 132300⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨912, 0⟩, ⟨950, 0⟩, ⟨1811, 0⟩, ⟨899, 0⟩], ⟨3079908, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3372⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨38, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨4644, 0⟩⟩, [0, 1, 2], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩], ⟨35388, 0⟩⟩, [0, 1, 2, 9], [12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 54216⟩⟩, [0, 1, 2, 9], [15, 16, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 4716⟩⟩, [3, 5, 6, 10, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25], [4, 7, 8, 11, 15, 16, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨32928, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 16⟩], ⟨0, 42528⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨51, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨48480, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨59, 0⟩, ⟨0, 0⟩], ⟨42132, 0⟩⟩, [3, 4, 5, 6, 7, 8, 10, 11], [12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 47472⟩⟩, [3, 4, 5, 6, 7, 8, 10, 11, 13, 19, 20, 22], [14, 15, 16, 23, 24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 98⟩, ⟨0, 49⟩], ⟨0, 165228⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 64⟩, ⟨0, 16⟩], ⟨0, 75456⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨39, 0⟩, ⟨0, 0⟩], ⟨23724, 0⟩⟩, [9, 10, 11, 12, 13, 14, 15, 16], [17, 18, 19, 20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 37584⟩⟩, [9, 10, 11, 12, 13, 14, 15, 16], [26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 57⟩], ⟨0, 150072⟩⟩, [12, 17, 18, 21], [13, 19, 20, 22]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 61⟩], ⟨0, 153216⟩⟩, [12, 17, 18, 21], [14, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 2⟩], ⟨32700, 0⟩⟩, [15, 26, 27, 28], [16, 29, 30, 31]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨50, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨132300, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨110, 0⟩, ⟨55, 0⟩, ⟨0, 41⟩], ⟨73044, 0⟩⟩, [17, 18], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 2581⟩, ⟨0, 2809⟩, ⟨0, 2695⟩, ⟨0, 2793⟩], ⟨0, 7353528⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨155, 0⟩, ⟨98, 0⟩, ⟨0, 0⟩], ⟨187572, 0⟩⟩, [19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 53⟩, ⟨0, 47⟩, ⟨0, 41⟩], ⟨0, 122184⟩⟩, [21, 22, 23], [24, 25]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 98⟩], ⟨0, 77028⟩⟩, [24, 30], [25, 31]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 816⟩, ⟨32, 0⟩], ⟨0, 523200⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 32⟩], ⟨0, 36576⟩⟩, [26, 27], [28, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨47, 0⟩, ⟨2, 0⟩], ⟨33156, 0⟩⟩, [28, 29], [30, 31]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 7, 7, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [7, 7, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [12, 6, 6, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [6, 6, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [13, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [2, 2, 4, 4, 4, 5, 5, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [6, 10, 10, 10, 11, 11, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [10, 10, 10, 11, 11, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [16, 17, 6, 6, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [11, 6, 6, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [6, 6, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [18, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [19, 16, 16, 20, 20, 20, 17, 17, 6, 6, 6, 6, 6, 6], [16, 16, 20, 20, 20, 17, 17, 6, 6, 6, 6, 6, 6], [21, 22, 22, 22, 11, 11, 6, 6, 6, 6, 6, 6], [22, 22, 22, 11, 11, 6, 6, 6, 6, 6, 6], [16, 17, 23, 23, 6, 6, 6, 6, 6, 6], [11, 23, 23, 6, 6, 6, 6, 6, 6], [23, 23, 6, 6, 6, 6, 6, 6], [24, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [25, 26, 26, 18, 18], [26, 26, 18, 18], [18, 27, 27], [27, 27], [24], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨19, by decide⟩],
    14134775254479527535715651037126604562756518778208297360997372477778690048⟩]

theorem w150D5Packet0153_fast : w150D5Packet0153.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0153_checked : w150D5Packet0153.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0153_fast

theorem w150D5Packet0153_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0153) 96745881600000000 208339968 = true := by decide +kernel

def w150D5Packet0154 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6144, 7328, 8088, 10736, 10904], 12⟩, [⟨![456, 660, 672, 900, 912], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![562, 562, 676, 888, 912], 1⟩, ⟨![562, 562, 676, 896, 904], 1⟩, ⟨![564, 564, 672, 888, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![558, 558, 676, 896, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 3, 6, 7], ![0, 1, 3, 4, 7], ![0, 1, 5, 3, 6], ![0, 1, 5, 8, 6], ![0, 9, 3, 6, 7], ![0, 9, 3, 4, 7], ![0, 9, 10, 6, 7], ![0, 11, 10, 6, 7], ![0, 11, 1, 6, 7], ![0, 11, 1, 8, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [0, 2, 3, 10], [1, 4, 5, 11]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 9⟩, ⟨16, 0⟩, ⟨0, 0⟩], ⟨1164, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 8⟩, ⟨0, 8⟩], ⟨0, 22164⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨36, 0⟩, ⟨83, 0⟩, ⟨49, 0⟩], ⟨138228, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 65⟩, ⟨0, 16⟩], ⟨0, 77256⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨134352, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 34476⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 228⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [5, 0, 0, 3, 3, 3, 4, 4, 4], [0, 0, 3, 3, 3, 4, 4, 4], [6, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [7, 8, 9, 9, 9], [8, 9, 9, 9], [9, 9, 9], [10, 10], [0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0105 w150MassD5Chunk0105_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨3, by decide⟩],
    14134775254479527535715651037126604562756518788111817675280414676938129408⟩,
  ⟨⟨⟨![4116, 4892, 5400, 7184, 7208], 8⟩, [⟨![564, 564, 676, 896, 900], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![562, 562, 676, 900, 900], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![562, 562, 676, 896, 904], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 4, 7]], [
      ⟨⟨![⟨0, 24⟩, ⟨0, 25⟩, ⟨0, 24⟩, ⟨0, 0⟩], ⟨0, 43860⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 50⟩, ⟨0, 97⟩, ⟨0, 49⟩], ⟨0, 164748⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 50⟩, ⟨0, 49⟩, ⟨0, 49⟩], ⟨0, 132300⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨7, by decide⟩],
    14134775254479527535715651037126604562756518778208278471531458591383879680⟩]

theorem w150D5Packet0154_fast : w150D5Packet0154.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0154_checked : w150D5Packet0154.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0154_fast

theorem w150D5Packet0154_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0154) 96745881600000000 12103680 = true := by decide +kernel

def w150D5Packet0155 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6126, 7322, 8096, 10784, 10872], 12⟩, [⟨![456, 660, 676, 900, 908], 1⟩, ⟨![562, 562, 676, 900, 900], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![562, 562, 676, 896, 904], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![558, 558, 676, 900, 908], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![558, 558, 676, 896, 912], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 5, 3], ![0, 7, 1, 2, 4], ![0, 7, 8, 2, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 3], ![0, 10, 11, 3, 4], ![0, 10, 11, 9, 4], ![0, 10, 8, 2, 4], ![0, 10, 8, 9, 4]], [
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨98, 0⟩], ⟨180000, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨147, 0⟩, ⟨98, 0⟩], ⟨244896, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 91800⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 4944⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 80172⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2916⟩⟩, [4, 6, 7, 10], [5, 8, 9, 11]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨16, 0⟩], ⟨23988, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨0, 3876⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨45696, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [3, 3, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [6, 5, 5, 7, 7], [5, 5, 7, 7], [8, 9, 9], [9, 9], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨19, by decide⟩],
    14134775254479527535715651037126604562756518788111798785814500790543319040⟩,
  ⟨⟨⟨![5070, 5682, 6740, 8776, 9732], 10⟩, [⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![558, 558, 676, 896, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![456, 558, 676, 896, 1014], 1⟩, ⟨![507, 507, 676, 896, 1014], 1⟩, ⟨![507, 507, 672, 900, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 6, 7, 8, 3], ![0, 6, 7, 3, 4], ![0, 6, 2, 3, 4], ![0, 6, 2, 4, 5], ![0, 6, 9, 8, 3], ![0, 6, 9, 2, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩], ⟨0, 31332⟩⟩, [0, 1], [2, 3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨29100, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨39444, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [2, 3], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨29100, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩], ⟨0, 29100⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨34272, 0⟩⟩, [6], [7]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 3, 3, 4, 4], [3, 3, 4, 4], [5, 6, 6], [6, 6], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨27, by decide⟩],
    14134775254479527535715651037126430338187251416047791841295674859778473984⟩]

theorem w150D5Packet0155_fast : w150D5Packet0155.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0155_checked : w150D5Packet0155.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0155_fast

theorem w150D5Packet0155_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0155) 96745881600000000 615541248 = true := by decide +kernel


end Goldbach.DS7.Finite
