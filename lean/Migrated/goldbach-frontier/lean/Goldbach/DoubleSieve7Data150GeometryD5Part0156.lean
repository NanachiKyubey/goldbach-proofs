import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part018
import Goldbach.DoubleSieve7Data150MassD5Part019
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0156 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5927, 6837, 8096, 10784, 11556], 12⟩, [⟨![456, 656, 676, 900, 912], 1⟩, ⟨![507, 507, 672, 900, 1014], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![558, 558, 676, 896, 912], 1⟩, ⟨![456, 558, 676, 896, 1014], 1⟩, ⟨![507, 507, 676, 896, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![556, 556, 676, 900, 912], 1⟩, ⟨![505, 505, 676, 900, 1014], 1⟩, ⟨![456, 554, 676, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 5, 4, 6], ![0, 1, 5, 6, 7], ![0, 1, 8, 3, 4], ![0, 1, 8, 4, 6], ![0, 9, 1, 2, 5], ![0, 9, 1, 5, 7], ![0, 9, 10, 1, 7], ![0, 11, 1, 8, 6], ![0, 11, 1, 6, 7], ![0, 11, 10, 1, 7]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨50, 0⟩, ⟨0, 1⟩], ⟨32700, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨29100, 0⟩⟩, [0, 1, 4, 6], [2, 3, 5, 7]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3600⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨50, 0⟩, ⟨50, 0⟩], ⟨78600, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨75000, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨149, 0⟩, ⟨98, 0⟩], ⟨186300, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 36300⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 151⟩, ⟨0, 49⟩, ⟨0, 100⟩, ⟨0, 100⟩], ⟨0, 258600⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨36300, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨82200, 0⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [5, 6, 6, 3, 3, 3, 4, 4, 4], [6, 6, 3, 3, 3, 4, 4, 4], [1, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [1, 4, 7, 7, 7], [4, 7, 7, 7], [7, 7, 7], [8, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0106 w150MassD5Chunk0106_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨9, by decide⟩],
    14134775254479527535715651037126430338187251416047772951829760973383663616⟩,
  ⟨⟨⟨![3852, 4872, 5392, 6776, 7908], 8⟩, [⟨![456, 660, 672, 798, 1014], 1⟩, ⟨![456, 660, 676, 794, 1014], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![456, 558, 676, 896, 1014], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 3], ![0, 5, 6, 2, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩], ⟨0, 30420⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩], ⟨0, 28188⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨33360, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨13, by decide⟩],
    14134775254479527535715651037126430338187251416047792136442454139224457216⟩]

theorem w150D5Packet0156_fast : w150D5Packet0156.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0156_checked : w150D5Packet0156.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0156_fast

theorem w150D5Packet0156_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0156) 96745881600000000 443146752 = true := by decide +kernel

def w150D5Packet0157 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6684, 7256, 8088, 9850, 11322], 12⟩, [⟨![615, 615, 672, 786, 912], 1⟩, ⟨![564, 564, 672, 888, 912], 1⟩, ⟨![562, 562, 676, 888, 912], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![562, 562, 676, 790, 1010], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![564, 564, 672, 792, 1008], 1⟩, ⟨![613, 613, 676, 786, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![566, 566, 676, 786, 1006], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![570, 570, 672, 786, 1002], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 2⟩], ⟨0, 38304⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩], ⟨38076, 0⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 8, 9]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨15, 0⟩, ⟨0, 19⟩, ⟨0, 34⟩], ⟨0, 41952⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 2⟩], ⟨0, 38304⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨47, 0⟩, ⟨0, 4⟩, ⟨0, 102⟩], ⟨0, 87780⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 4⟩], ⟨0, 38532⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 51⟩], ⟨0, 43890⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 34⟩], ⟨0, 41952⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 49⟩, ⟨0, 4⟩], ⟨0, 38532⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 114⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 1, 1, 7, 7], [1, 1, 7, 7], [6, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨25, by decide⟩],
    14134775254479527535715651037126430338184655257715004113198367412454424576⟩,
  ⟨⟨⟨![6328, 7124, 8088, 10318, 11342], 12⟩, [⟨![558, 558, 672, 900, 912], 1⟩, ⟨![564, 564, 672, 888, 912], 1⟩, ⟨![562, 562, 676, 888, 912], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![562, 562, 676, 790, 1010], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![564, 564, 672, 792, 1008], 1⟩, ⟨![558, 558, 676, 896, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 2⟩], ⟨0, 38304⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 34656⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 2⟩], ⟨0, 38304⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 65436⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 53⟩, ⟨0, 2⟩], ⟨0, 38532⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 53⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 65436⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 34656⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 53⟩, ⟨0, 2⟩], ⟨0, 38532⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 1, 1, 7, 7], [1, 1, 7, 7], [6, 8, 8], [8, 8], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0107 w150MassD5Chunk0107_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨7, by decide⟩],
    14134775254479527535715651037126430338184655267618524427481409611613863936⟩]

theorem w150D5Packet0157_fast : w150D5Packet0157.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0157_checked : w150D5Packet0157.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0157_fast

theorem w150D5Packet0157_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0157) 96745881600000000 665428992 = true := by decide +kernel

def w150D5Packet0158 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6378, 7358, 8088, 9646, 11730], 12⟩, [⟨![570, 660, 672, 786, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![566, 566, 676, 786, 1006], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![562, 562, 676, 790, 1010], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![570, 570, 672, 786, 1002], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![564, 564, 672, 792, 1008], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4]], [
      ⟨⟨![⟨0, 47⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨51, 0⟩], ⟨0, 15648⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 34476⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 0⟩], ⟨0, 38076⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩], ⟨39834, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 1800⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨7476, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨114, 0⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨2, 0⟩], ⟨0, 34020⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 34248⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 32⟩], ⟨0, 37896⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 7, 7, 1, 1], [7, 7, 1, 1], [8, 9, 9], [9, 9], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨19, by decide⟩],
    14134775254479527535715651037126430338184655257715004408345146691900407808⟩,
  ⟨⟨⟨![7046, 8658, 9436, 11482, 13778], 14⟩, [⟨![456, 660, 672, 798, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![562, 562, 676, 790, 1010], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![564, 564, 672, 792, 1008], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![456, 660, 676, 794, 1014], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 4], ![0, 1, 8, 7, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 3, 4], ![0, 9, 11, 5, 4], ![0, 9, 11, 10, 4], ![0, 12, 6, 3, 4], ![0, 12, 6, 7, 4], ![0, 12, 10, 3, 4], ![0, 13, 8, 5, 4], ![0, 13, 8, 7, 4], ![0, 13, 11, 5, 4], ![0, 13, 11, 10, 4], ![0, 13, 12, 7, 4], ![0, 13, 12, 10, 4]], [
      ⟨⟨![⟨49, 0⟩, ⟨51, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨128034, 0⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 2⟩], ⟨0, 38076⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩], ⟨0, 30420⟩⟩, [0, 1, 6, 7, 8, 9, 10], [4, 5, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 11, 12, 14, 15, 18], [6, 7, 8, 9, 10, 13, 16, 17, 19]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 34656⟩⟩, [0, 1, 2, 3, 4, 5], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 26544⟩⟩, [0, 1, 2, 3, 4, 5], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1914, 0⟩⟩, [2, 11], [3, 12]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨34, 0⟩, ⟨49, 0⟩, ⟨32, 0⟩], ⟨95496, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 34248⟩⟩, [4, 14], [5, 15]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 55⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 65436⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨0, 49212⟩⟩, [6, 7], [9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 2⟩], ⟨0, 38532⟩⟩, [6, 7, 8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [8, 11, 12, 13], [9, 10, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [9, 16], [10, 17]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 30600⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 34476⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 7, 7, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 7, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 9, 10, 10, 11, 11, 11, 2, 2, 2, 2, 2, 2], [9, 10, 10, 11, 11, 11, 2, 2, 2, 2, 2, 2], [12, 12, 11, 11, 11, 2, 2, 2, 2, 2, 2], [13, 11, 11, 11, 2, 2, 2, 2, 2, 2], [11, 11, 11, 2, 2, 2, 2, 2, 2], [6, 3, 12, 12, 12, 12, 12, 12], [3, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12], [8, 3, 3, 14, 14], [3, 3, 14, 14], [13, 15, 15], [15, 15], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0108 w150MassD5Chunk0108_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0109 w150MassD5Chunk0109_checked ⟨9, by decide⟩],
    14134775254479527535715651037126430338184655267618524722628188891059847168⟩]

theorem w150D5Packet0158_fast : w150D5Packet0158.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0158_checked : w150D5Packet0158.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0158_fast

theorem w150D5Packet0158_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0158) 96745881600000000 526958592 = true := by decide +kernel


end Goldbach.DS7.Finite
