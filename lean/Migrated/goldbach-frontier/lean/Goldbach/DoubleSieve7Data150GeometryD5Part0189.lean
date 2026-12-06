import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part023
import Goldbach.DoubleSieve7Data150MassD5Part024
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0189 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2382, 2484, 3573, 4032, 5529], 5⟩, [⟨![456, 456, 786, 786, 1116], 1⟩, ⟨![507, 507, 684, 786, 1116], 1⟩, ⟨![456, 558, 684, 786, 1116], 1⟩, ⟨![456, 456, 684, 888, 1116], 1⟩, ⟨![507, 507, 735, 786, 1065], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨11, by decide⟩],
    14134775254479525966440217190456152266953963853884692621110269795377348608⟩,
  ⟨⟨⟨![4056, 4888, 5424, 6304, 8128], 8⟩, [⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩, ⟨![456, 660, 676, 786, 1022], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![456, 660, 676, 794, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4], ![0, 5, 6, 7, 2], ![0, 5, 6, 1, 2]], [
      ⟨⟨![⟨0, 47⟩, ⟨0, 43⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨0, 44340⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨77202, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 42726⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨15, by decide⟩],
    14134775254479525966440217190456152266951367705455274073139825242389086208⟩,
  ⟨⟨⟨![3344, 3368, 4064, 4724, 6100], 6⟩, [⟨![562, 562, 676, 786, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩, ⟨![558, 558, 676, 786, 1022], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨17, by decide⟩],
    14134775254479525966440217190456152266951367705455274091568554917589155840⟩,
  ⟨⟨⟨![4261, 4575, 6108, 7388, 10068], 9⟩, [⟨![456, 566, 676, 786, 1116], 1⟩, ⟨![456, 558, 684, 786, 1116], 1⟩, ⟨![456, 558, 676, 786, 1124], 1⟩, ⟨![456, 456, 676, 888, 1124], 1⟩, ⟨![507, 507, 676, 786, 1124], 1⟩, ⟨![456, 456, 684, 888, 1116], 1⟩, ⟨![507, 507, 684, 786, 1116], 1⟩, ⟨![456, 456, 676, 896, 1116], 1⟩, ⟨![511, 511, 676, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨59, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨55, 0⟩], ⟨133476, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩], ⟨99000, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨130332, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨95856, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨23, by decide⟩],
    14134775254479525966440217190456108710810997973761218192856608147119276032⟩]

theorem w150D5Packet0189_fast : w150D5Packet0189.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0189_checked : w150D5Packet0189.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0189_fast

theorem w150D5Packet0189_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0189) 96745881600000000 704921184 = true := by decide +kernel

def w150D5Packet0190 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5167, 5469, 7668, 8948, 12348], 11⟩, [⟨![456, 456, 786, 786, 1116], 1⟩, ⟨![456, 558, 684, 786, 1116], 1⟩, ⟨![456, 456, 684, 888, 1116], 1⟩, ⟨![507, 507, 684, 786, 1116], 1⟩, ⟨![507, 507, 676, 786, 1124], 1⟩, ⟨![456, 456, 676, 888, 1124], 1⟩, ⟨![456, 558, 676, 786, 1124], 1⟩, ⟨![456, 554, 676, 786, 1128], 1⟩, ⟨![456, 456, 676, 884, 1128], 1⟩, ⟨![505, 505, 676, 786, 1128], 1⟩, ⟨![456, 456, 774, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 6, 5, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 10, 7, 8, 9]], [
      ⟨⟨![⟨0, 59⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 130332⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 55⟩], ⟨0, 133476⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 55⟩], ⟨0, 133476⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 45624⟩⟩, [0, 1, 2], [6]⟩,
      ⟨⟨![⟨0, 2585⟩, ⟨0, 2805⟩, ⟨0, 2499⟩, ⟨0, 2695⟩], ⟨0, 6540324⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 49⟩, ⟨0, 55⟩], ⟨0, 131904⟩⟩, [3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 2585⟩, ⟨0, 2805⟩, ⟨0, 2499⟩, ⟨0, 2805⟩], ⟨0, 6626784⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2, 3], [1, 2, 2, 2, 3], [2, 2, 2, 3], [4, 4, 5], [6, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0138 w150MassD5Chunk0138_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨1, by decide⟩],
    14134775254479525966440217190456108710810997973761369308584057776742858752⟩,
  ⟨⟨⟨![3710, 3834, 5532, 6412, 9312], 8⟩, [⟨![456, 456, 774, 786, 1128], 1⟩, ⟨![456, 456, 702, 786, 1200], 1⟩, ⟨![456, 482, 676, 786, 1200], 1⟩, ⟨![456, 456, 676, 812, 1200], 1⟩, ⟨![469, 469, 676, 786, 1200], 1⟩, ⟨![456, 554, 676, 786, 1128], 1⟩, ⟨![456, 456, 676, 884, 1128], 1⟩, ⟨![505, 505, 676, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨13, 0⟩, ⟨49, 0⟩], ⟨93264, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨85, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨49, 0⟩], ⟨93264, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨85, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨64968, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨5, by decide⟩],
    14134775254479525966440217190456086932739515033699707652609182143577325568⟩,
  ⟨⟨⟨![2293, 2319, 3406, 3956, 6026], 5⟩, [⟨![456, 456, 676, 786, 1226], 1⟩, ⟨![456, 456, 702, 786, 1200], 1⟩, ⟨![456, 482, 676, 786, 1200], 1⟩, ⟨![456, 456, 676, 812, 1200], 1⟩, ⟨![469, 469, 676, 786, 1200], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨6, by decide⟩],
    14134775254479525966440217190456076043703773563668876824621744326994558976⟩]

theorem w150D5Packet0190_fast : w150D5Packet0190.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0190_checked : w150D5Packet0190.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0190_fast

theorem w150D5Packet0190_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0190) 96745881600000000 1706422464 = true := by decide +kernel

def w150D5Packet0191 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7931, 9201, 11492, 14456, 14520], 16⟩, [⟨![456, 558, 786, 900, 900], 1⟩, ⟨![456, 660, 676, 904, 904], 1⟩, ⟨![456, 660, 684, 900, 900], 1⟩, ⟨![558, 558, 684, 900, 900], 1⟩, ⟨![558, 558, 676, 900, 908], 1⟩, ⟨![456, 660, 676, 900, 908], 1⟩, ⟨![558, 558, 676, 904, 904], 1⟩, ⟨![507, 507, 786, 900, 900], 1⟩, ⟨![550, 550, 676, 912, 912], 1⟩, ⟨![556, 556, 676, 900, 912], 1⟩, ⟨![501, 501, 786, 900, 912], 1⟩, ⟨![495, 495, 786, 912, 912], 1⟩, ⟨![456, 644, 676, 912, 912], 1⟩, ⟨![456, 656, 676, 900, 912], 1⟩, ⟨![456, 546, 786, 900, 912], 1⟩, ⟨![456, 534, 786, 912, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 6, 4], ![0, 7, 3, 6, 4], ![0, 7, 8, 6, 4], ![0, 7, 8, 9, 4], ![0, 7, 8, 9, 10], ![0, 7, 8, 11, 10], ![0, 12, 1, 5, 4], ![0, 12, 1, 6, 4], ![0, 12, 8, 6, 4], ![0, 12, 8, 9, 4], ![0, 12, 9, 5, 4], ![0, 12, 9, 13, 5], ![0, 12, 9, 14, 10], ![0, 12, 9, 13, 14], ![0, 12, 15, 14, 10], ![0, 12, 15, 11, 10], ![0, 12, 8, 9, 10], ![0, 12, 8, 11, 10]], [
      ⟨⟨![⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 102⟩], ⟨0, 185424⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨44784, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 95856⟩⟩, [0, 1, 2, 3], [4, 5, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47928⟩⟩, [0, 1, 2, 3], [6, 7, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 34476⟩⟩, [3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 45696⟩⟩, [3, 4, 5, 6, 7], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 165⟩, ⟨0, 165⟩, ⟨0, 153⟩, ⟨0, 220⟩], ⟨0, 485568⟩⟩, [4, 8, 9, 10], [5, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 49⟩, ⟨0, 55⟩], ⟨0, 143784⟩⟩, [4, 5, 8, 9, 10, 11, 12, 13], [6, 7, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨55, 0⟩], ⟨54216, 0⟩⟩, [6, 14, 15, 18], [7, 16, 17, 19]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨102, 0⟩], ⟨185424, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 2365⟩, ⟨0, 2805⟩, ⟨0, 2193⟩, ⟨0, 0⟩], ⟨0, 4367328⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 165⟩, ⟨165, 0⟩, ⟨0, 153⟩, ⟨0, 2585⟩], ⟨0, 2429928⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 858⟩, ⟨0, 825⟩, ⟨0, 765⟩, ⟨0, 1100⟩], ⟨0, 2442888⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 275⟩], ⟨0, 286128⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨45, 0⟩, ⟨51, 0⟩, ⟨145, 0⟩], ⟨221688, 0⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨30, 0⟩], ⟨55824, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨1045, 0⟩, ⟨825, 0⟩, ⟨747, 0⟩, ⟨935, 0⟩], ⟨2365512, 0⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [3, 3, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [7, 8, 8, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [8, 8, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [9, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [10, 11, 11, 7, 7, 8, 8, 8, 8, 8, 8], [11, 11, 7, 7, 8, 8, 8, 8, 8, 8], [7, 12, 12, 8, 8, 8, 8, 8, 8], [12, 12, 8, 8, 8, 8, 8, 8], [13, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8], [14, 9, 9, 15, 15], [9, 9, 15, 15], [16, 17, 17], [17, 17], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨26, by decide⟩],
    14134775254479525966440205498443314956588413505145800443775747675238957056⟩,
  ⟨⟨⟨![4068, 4876, 5424, 7208, 7224], 8⟩, [⟨![562, 562, 676, 900, 900], 1⟩, ⟨![456, 660, 676, 904, 904], 1⟩, ⟨![558, 558, 684, 900, 900], 1⟩, ⟨![558, 558, 676, 904, 904], 1⟩, ⟨![558, 558, 676, 900, 908], 1⟩, ⟨![456, 660, 684, 900, 900], 1⟩, ⟨![456, 660, 676, 900, 908], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 4], ![0, 1, 5, 6, 4], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 45900⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 51⟩, ⟨0, 102⟩], ⟨0, 126276⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0139 w150MassD5Chunk0139_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨1, by decide⟩],
    14134775254479525966440205498443314956585817356716533029961482427074347008⟩]

theorem w150D5Packet0191_fast : w150D5Packet0191.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0191_checked : w150D5Packet0191.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0191_fast

theorem w150D5Packet0191_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0191) 96745881600000000 330690048 = true := by decide +kernel


end Goldbach.DS7.Finite
