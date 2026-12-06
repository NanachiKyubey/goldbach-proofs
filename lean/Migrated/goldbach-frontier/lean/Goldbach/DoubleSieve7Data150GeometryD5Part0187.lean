import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part023
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0187 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4461, 4665, 6379, 7514, 9381], 9⟩, [⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![507, 507, 735, 786, 1065], 1⟩, ⟨![456, 456, 684, 888, 1116], 1⟩, ⟨![456, 456, 676, 896, 1116], 1⟩, ⟨![456, 558, 676, 896, 1014], 1⟩, ⟨![507, 507, 676, 896, 1014], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4], ![0, 5, 6, 1, 2], ![0, 5, 6, 7, 1], ![0, 8, 5, 6, 7]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3372, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨4, 0⟩], ⟨0, 27276⟩⟩, [0], [4]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨106, 0⟩], ⟨182316, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 40764⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨106, 0⟩], ⟨182316, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 3], [4, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨29, by decide⟩],
    14134775254479525966440217190456152266953963853884541191807311211107713024⟩,
  ⟨⟨⟨![2382, 2484, 3777, 4032, 5325], 5⟩, [⟨![456, 456, 786, 786, 1116], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![507, 507, 735, 786, 1065], 1⟩, ⟨![456, 456, 684, 888, 1116], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨0, by decide⟩],
    14134775254479525966440217190456152266953963853884692307534760840731295744⟩,
  ⟨⟨⟨![5167, 5469, 7872, 9636, 11456], 11⟩, [⟨![456, 456, 676, 900, 1112], 1⟩, ⟨![456, 456, 786, 888, 1014], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![456, 456, 684, 888, 1116], 1⟩, ⟨![456, 456, 676, 896, 1116], 1⟩, ⟨![456, 558, 676, 896, 1014], 1⟩, ⟨![507, 507, 676, 896, 1014], 1⟩, ⟨![456, 456, 774, 900, 1014], 1⟩, ⟨![456, 554, 676, 900, 1014], 1⟩, ⟨![505, 505, 676, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 7, 2], ![0, 8, 1, 2, 3], ![0, 8, 9, 6, 7], ![0, 8, 9, 10, 7], ![0, 8, 6, 2, 3], ![0, 8, 6, 7, 2]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 2916⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨6, 0⟩, ⟨55, 0⟩], ⟨103716, 0⟩⟩, [0], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨15684, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨82200, 0⟩⟩, [1, 2, 3], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨15684, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1812, 0⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨32628, 0⟩⟩, [4], [7, 8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨47724, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 47724⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨112, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨97884, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1], [2, 2, 3, 3, 3, 3, 3], [4, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3], [5, 5, 6, 6], [7, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨9, by decide⟩],
    14134775254479525966440217190456152266953963853884522302341397324712902656⟩,
  ⟨⟨⟨![2331, 2433, 3828, 4134, 5274], 5⟩, [⟨![456, 456, 786, 786, 1116], 1⟩, ⟨![456, 456, 786, 888, 1014], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![456, 456, 684, 888, 1116], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨10, by decide⟩],
    14134775254479525966440217190456152266953963853884673418068846954336485376⟩]

theorem w150D5Packet0187_fast : w150D5Packet0187.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0187_checked : w150D5Packet0187.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0187_fast

theorem w150D5Packet0187_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0187) 96745881600000000 8800596096 = true := by decide +kernel

def w150D5Packet0188 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6277, 7321, 8989, 10556, 13657], 13⟩, [⟨![456, 660, 676, 786, 1022], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![456, 558, 684, 786, 1116], 1⟩, ⟨![456, 456, 684, 888, 1116], 1⟩, ⟨![507, 507, 735, 786, 1065], 1⟩, ⟨![456, 456, 676, 896, 1116], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![456, 558, 676, 896, 1014], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![456, 660, 676, 794, 1014], 1⟩, ⟨![456, 566, 676, 786, 1116], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 1, 4], ![0, 5, 6, 7, 1], ![0, 5, 6, 8, 7], ![0, 9, 6, 7, 1], ![0, 9, 6, 8, 7], ![0, 9, 10, 8, 7], ![0, 11, 5, 3, 4], ![0, 11, 5, 6, 4], ![0, 11, 5, 6, 8], ![0, 11, 2, 3, 4], ![0, 11, 12, 6, 8]], [
      ⟨⟨![⟨106, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨106, 0⟩], ⟨202428, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨55, 0⟩], ⟨139086, 0⟩⟩, [0], [5, 6, 7]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 18828⟩⟩, [0], [8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨106, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨102, 0⟩], ⟨199284, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨102, 0⟩], ⟨197460, 0⟩⟩, [1], [3, 4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨134118, 0⟩⟩, [1, 2, 3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 55⟩, ⟨0, 102⟩, ⟨0, 102⟩], ⟨0, 206856⟩⟩, [1, 2, 3, 4], [8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨102, 0⟩], ⟨174204, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 32652⟩⟩, [3, 9], [4, 10]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨101466, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨99642, 0⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 129654⟩⟩, [5, 6, 7], [8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 7572⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 9396⟩⟩, [8], [10]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 4⟩], ⟨4428, 0⟩⟩, [8, 9, 10], [11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 72738⟩⟩, [8, 9, 10], [12]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 14364⟩⟩, [11], [12]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2], [3, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6], [7, 7, 5, 5, 5, 6, 6, 6, 6, 6], [8, 5, 5, 5, 6, 6, 6, 6, 6], [5, 5, 5, 6, 6, 6, 6, 6], [9, 10, 11, 11, 11, 11, 11], [10, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11], [12, 13, 14, 15], [8, 14, 15], [14, 15], [16], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0137 w150MassD5Chunk0137_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨2, by decide⟩],
    14134775254479525966440217190456152266953963853884541486954090490553696256⟩,
  ⟨⟨⟨![2331, 2535, 3675, 4032, 5427], 5⟩, [⟨![456, 456, 786, 786, 1116], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![456, 558, 684, 786, 1116], 1⟩, ⟨![456, 456, 684, 888, 1116], 1⟩, ⟨![507, 507, 735, 786, 1065], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨3, by decide⟩],
    14134775254479525966440217190456152266953963853884692602681540120177278976⟩,
  ⟨⟨⟨![5573, 5801, 7527, 8866, 11833], 11⟩, [⟨![511, 511, 676, 786, 1116], 1⟩, ⟨![507, 507, 684, 786, 1116], 1⟩, ⟨![456, 558, 684, 786, 1116], 1⟩, ⟨![456, 456, 684, 888, 1116], 1⟩, ⟨![507, 507, 735, 786, 1065], 1⟩, ⟨![558, 558, 676, 786, 1022], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩, ⟨![456, 566, 676, 786, 1116], 1⟩, ⟨![456, 456, 676, 896, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 7, 8], ![0, 9, 2, 3, 4], ![0, 9, 10, 3, 4], ![0, 9, 10, 6, 4], ![0, 9, 10, 6, 7], ![0, 9, 6, 7, 8]], [
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨89064, 0⟩⟩, [0, 2], [1, 6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨63, 0⟩, ⟨8, 0⟩, ⟨63, 0⟩], ⟨115224, 0⟩⟩, [0], [2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨39, 0⟩, ⟨94, 0⟩, ⟨94, 0⟩], ⟨129252, 0⟩⟩, [1], [2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨59, 0⟩, ⟨8, 0⟩, ⟨63, 0⟩], ⟨115224, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨59, 0⟩, ⟨8, 0⟩, ⟨59, 0⟩], ⟨112080, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩], ⟨102144, 0⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 64626⟩⟩, [3, 4, 5], [6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 24540⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2], [3, 3, 3, 0], [4, 5, 6], [7, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨10, by decide⟩],
    14134775254479525966440217190456152266953963853884541505382820165753765888⟩]

theorem w150D5Packet0188_fast : w150D5Packet0188.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0188_checked : w150D5Packet0188.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0188_fast

theorem w150D5Packet0188_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0188) 96745881600000000 10621759200 = true := by decide +kernel


end Goldbach.DS7.Finite
