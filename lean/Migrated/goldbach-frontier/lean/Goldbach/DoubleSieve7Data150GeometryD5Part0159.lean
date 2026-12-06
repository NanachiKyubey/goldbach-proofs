import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part019
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0159 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4504, 4524, 5392, 6298, 8082], 8⟩, [⟨![570, 570, 672, 786, 1002], 1⟩, ⟨![566, 566, 676, 786, 1006], 1⟩, ⟨![562, 562, 676, 786, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![562, 562, 676, 790, 1010], 1⟩, ⟨![564, 564, 672, 786, 1014], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![564, 564, 672, 792, 1008], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 3828⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨114, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨13, by decide⟩],
    14134775254479527535715651037126430338184655257715004426773876367100477440⟩,
  ⟨⟨⟨![4484, 4504, 5392, 6318, 8102], 8⟩, [⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![562, 562, 676, 786, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![562, 562, 676, 790, 1010], 1⟩, ⟨![564, 564, 672, 786, 1014], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![564, 564, 672, 792, 1008], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 228⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨3828, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1914, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨17, by decide⟩],
    14134775254479527535715651037126430338184655267618524741056918566259916800⟩,
  ⟨⟨⟨![3954, 4158, 5392, 6980, 8316], 8⟩, [⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![456, 456, 676, 896, 1116], 1⟩, ⟨![456, 558, 676, 896, 1014], 1⟩, ⟨![507, 507, 676, 896, 1014], 1⟩, ⟨![507, 507, 672, 900, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![456, 456, 672, 900, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 7, 2]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩], ⟨0, 31332⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 53⟩, ⟨0, 2⟩], ⟨0, 39444⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 2⟩], ⟨0, 39444⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨21, by decide⟩],
    14134775254479527535715651037126343225901319655801145217396172327116341248⟩,
  ⟨⟨⟨![4255, 4557, 6072, 8088, 9428], 9⟩, [⟨![456, 456, 676, 900, 1112], 1⟩, ⟨![507, 507, 672, 900, 1014], 1⟩, ⟨![456, 456, 676, 896, 1116], 1⟩, ⟨![456, 558, 676, 896, 1014], 1⟩, ⟨![507, 507, 676, 896, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![456, 554, 676, 900, 1014], 1⟩, ⟨![505, 505, 676, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 6, 2], ![0, 1, 5, 2, 3], ![0, 7, 1, 3, 4], ![0, 7, 1, 5, 3], ![0, 7, 8, 1, 4]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 36300⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨82200, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨36300, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨82200, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨27, by decide⟩],
    14134775254479527535715651037126343225901319655801126327930258440721530880⟩]

theorem w150D5Packet0159_fast : w150D5Packet0159.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0159_checked : w150D5Packet0159.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0159_fast

theorem w150D5Packet0159_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0159) 96745881600000000 215626752 = true := by decide +kernel

def w150D5Packet0160 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6772, 8056, 9436, 11492, 14644], 14⟩, [⟨![456, 660, 672, 786, 1026], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![456, 456, 676, 896, 1116], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![456, 558, 676, 896, 1014], 1⟩, ⟨![456, 660, 676, 786, 1022], 1⟩, ⟨![456, 660, 676, 794, 1014], 1⟩, ⟨![456, 566, 676, 786, 1116], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩, ⟨![456, 660, 672, 798, 1014], 1⟩, ⟨![456, 570, 672, 786, 1116], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 4, 6], ![0, 7, 3, 4, 6], ![0, 7, 8, 4, 6], ![0, 7, 9, 3, 4], ![0, 7, 9, 10, 4], ![0, 11, 1, 5, 4], ![0, 11, 1, 4, 6], ![0, 11, 8, 4, 6], ![0, 12, 2, 3, 4], ![0, 12, 2, 5, 4], ![0, 12, 9, 3, 4], ![0, 12, 9, 10, 4], ![0, 12, 13, 5, 4], ![0, 12, 13, 10, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 33360⟩⟩, [0, 10], [1, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨38, 0⟩, ⟨1003, 0⟩, ⟨34, 0⟩], ⟨723996, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩], ⟨34476, 0⟩⟩, [0, 1, 2, 10, 11], [3, 4, 5, 6, 12, 13]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨45078, 0⟩⟩, [0, 1, 2], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 19⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 68952⟩⟩, [0, 1, 2], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨99642, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 137904⟩⟩, [3], [5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨558, 0⟩⟩, [3, 4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 34476⟩⟩, [3, 4, 5, 6], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 95178⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 38262⟩⟩, [5, 12], [6, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨33360, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨35592, 0⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 42846⟩⟩, [7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 23874⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 32244⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨558, 0⟩⟩, [14], [15]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 6, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8], [9, 9, 7, 7, 7, 8, 8, 8, 8, 8, 8], [10, 7, 7, 7, 8, 8, 8, 8, 8, 8], [7, 7, 7, 8, 8, 8, 8, 8, 8], [11, 12, 13, 13, 13, 13, 13, 13], [12, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13], [0, 2, 2, 14, 14], [2, 2, 14, 14], [10, 15, 15], [15, 15], [16], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨9, by decide⟩],
    14134775254479527535715651037126343225901319655801145512542951606562324480⟩,
  ⟨⟨⟨![6176, 6440, 8088, 9676, 12820], 12⟩, [⟨![513, 513, 672, 786, 1116], 1⟩, ⟨![511, 511, 676, 786, 1116], 1⟩, ⟨![558, 558, 676, 786, 1022], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩, ⟨![456, 566, 676, 786, 1116], 1⟩, ⟨![456, 456, 676, 896, 1116], 1⟩, ⟨![558, 558, 672, 786, 1026], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![456, 570, 672, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 3], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 3], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 5, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 55⟩, ⟨39, 0⟩, ⟨0, 8⟩, ⟨94, 0⟩], ⟨60300, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩], ⟨0, 28188⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 53⟩, ⟨4, 0⟩], ⟨0, 30420⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩], ⟨30150, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 4⟩, ⟨2, 0⟩], ⟨0, 1116⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨11, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩], ⟨39636, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 212⟩, ⟨2695, 0⟩, ⟨0, 110⟩], ⟨1611720, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩], ⟨0, 29304⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 53⟩, ⟨2, 0⟩], ⟨0, 31992⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨11, 0⟩, ⟨30, 0⟩, ⟨0, 4⟩], ⟨12912, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩, ⟨2, 0⟩], ⟨0, 26616⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [7, 8, 8, 9, 9], [8, 8, 9, 9], [6, 10, 10], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨21, by decide⟩],
    14134775254479527535715651037126343225901319655801145530971681281762394112⟩]

theorem w150D5Packet0160_fast : w150D5Packet0160.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0160_checked : w150D5Packet0160.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0160_fast

theorem w150D5Packet0160_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0160) 96745881600000000 1192387584 = true := by decide +kernel


end Goldbach.DS7.Finite
