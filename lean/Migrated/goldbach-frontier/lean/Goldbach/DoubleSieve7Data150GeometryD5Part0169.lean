import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part020
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0169 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2940, 3654, 4410, 4614, 5982], 6⟩, [⟨![456, 660, 735, 735, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![558, 558, 735, 735, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨12, by decide⟩],
    14134775254479525966440240574482436673686586863184991257098865318977077248⟩,
  ⟨⟨⟨![5195, 5493, 6379, 6827, 8506], 9⟩, [⟨![613, 613, 676, 786, 912], 1⟩, ⟨![558, 558, 786, 786, 912], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![558, 558, 735, 735, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![660, 660, 684, 684, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![566, 566, 676, 786, 1006], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 6, 2, 5, 3], ![0, 6, 7, 3, 4], ![0, 6, 7, 5, 3], ![0, 6, 7, 4, 8], ![0, 6, 2, 3, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1116, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨47, 0⟩, ⟨0, 110⟩, ⟨0, 110⟩], ⟨0, 170628⟩⟩, [0], [2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨0, 0⟩, ⟨0, 157⟩, ⟨0, 63⟩], ⟨0, 223080⟩⟩, [1], [2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 157⟩, ⟨0, 63⟩], ⟨0, 223080⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 1116⟩⟩, [2], [6]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨59, 0⟩, ⟨161, 0⟩, ⟨59, 0⟩], ⟨227544, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 45228⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨85314, 0⟩⟩, [3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 157⟩, ⟨0, 55⟩], ⟨0, 216792⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2], [3, 3, 3, 4], [5, 6, 7], [8, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨3, by decide⟩],
    14134775254479525966440240574482436673683990714755723548137820791366483968⟩,
  ⟨⟨⟨![7074, 8188, 9048, 9724, 12766], 13⟩, [⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![566, 566, 676, 786, 1006], 1⟩, ⟨![558, 558, 735, 735, 1014], 1⟩, ⟨![660, 660, 684, 684, 912], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![456, 660, 735, 735, 1014], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![558, 660, 684, 684, 1014], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 2, 6, 5], ![0, 1, 7, 6, 5], ![0, 1, 7, 5, 3], ![0, 8, 7, 5, 3], ![0, 8, 9, 7, 3], ![0, 8, 7, 6, 5], ![0, 8, 10, 6, 5], ![0, 11, 2, 3, 4], ![0, 11, 2, 5, 3], ![0, 11, 2, 6, 5], ![0, 11, 10, 6, 5], ![0, 11, 12, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨37116, 0⟩⟩, [0, 9], [1, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨102, 0⟩, ⟨0, 0⟩], ⟨105252, 0⟩⟩, [0, 9], [2, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨102, 0⟩, ⟨8, 0⟩], ⟨111540, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨77202, 0⟩⟩, [0, 1, 2], [4]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 65028⟩⟩, [0, 1, 2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 106⟩], ⟨0, 111540⟩⟩, [0, 1, 2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 98⟩, ⟨0, 98⟩], ⟨0, 198744⟩⟩, [0, 1, 2, 3, 4], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨59, 0⟩, ⟨102, 0⟩, ⟨0, 0⟩], ⟨107892, 0⟩⟩, [1, 10], [2, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨912, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨4, 0⟩], ⟨0, 58740⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨61380, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨43, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨44340, 0⟩⟩, [5, 6], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 106⟩, ⟨0, 114⟩], ⟨0, 223080⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 102⟩, ⟨0, 8⟩], ⟨0, 111540⟩⟩, [7, 8], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨51, 0⟩, ⟨94, 0⟩, ⟨0, 8⟩], ⟨87204, 0⟩⟩, [9, 10, 11], [12]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 98⟩, ⟨0, 47⟩], ⟨0, 158658⟩⟩, [9, 10, 11], [13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 105252⟩⟩, [12], [13]⟩]⟩,
    [[0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 6, 6, 6], [7, 2, 3, 4, 4, 5, 5, 6, 6, 6, 6, 6], [2, 3, 4, 4, 5, 5, 6, 6, 6, 6, 6], [8, 4, 4, 5, 5, 6, 6, 6, 6, 6], [4, 4, 5, 5, 6, 6, 6, 6, 6], [9, 10, 10, 11, 11, 11, 11, 11], [10, 10, 11, 11, 11, 11, 11], [12, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13], [0, 1, 14, 15], [7, 14, 15], [14, 15], [16], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0117 w150MassD5Chunk0117_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨0, by decide⟩],
    14134775254479525966440240574482436673683990714755723843284600070812467200⟩]

theorem w150D5Packet0169_fast : w150D5Packet0169.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0169_checked : w150D5Packet0169.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0169_fast

theorem w150D5Packet0169_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0169) 96745881600000000 21380029248 = true := by decide +kernel

def w150D5Packet0170 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7089, 7387, 8195, 8659, 11870], 12⟩, [⟨![660, 660, 676, 676, 928], 1⟩, ⟨![562, 562, 676, 786, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![566, 566, 676, 786, 1006], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![660, 660, 684, 684, 912], 1⟩, ⟨![558, 558, 735, 735, 1014], 1⟩, ⟨![558, 660, 684, 684, 1014], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![617, 617, 676, 676, 1014], 1⟩, ⟨![574, 660, 676, 676, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 7, 8], ![0, 5, 2, 3, 4], ![0, 5, 7, 2, 4], ![0, 5, 7, 9, 8], ![0, 5, 7, 9, 4], ![0, 10, 1, 2, 4], ![0, 10, 11, 9, 8], ![0, 10, 7, 2, 4], ![0, 10, 7, 9, 8], ![0, 10, 7, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨47, 0⟩], ⟨105252, 0⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 98⟩], ⟨0, 176028⟩⟩, [0], [6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 105252⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 51⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 107892⟩⟩, [1], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 107892⟩⟩, [1, 2, 3, 4, 5], [6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨37116, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨153, 0⟩, ⟨102, 0⟩, ⟨0, 0⟩], ⟨107892, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 2773⟩, ⟨3009, 0⟩, ⟨408, 0⟩, ⟨0, 0⟩], ⟨431568, 0⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 59⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 107892⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 55⟩, ⟨0, 98⟩], ⟨0, 103428⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 4⟩], ⟨34476, 0⟩⟩, [6], [8, 9, 10]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 8⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨68952, 0⟩⟩, [7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨0, 0⟩⟩, [8], [10]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 8⟩, ⟨0, 51⟩, ⟨51, 0⟩], ⟨0, 0⟩⟩, [9], [10]⟩]⟩,
    [[0, 0, 0, 0, 0, 1, 1, 1, 1, 1], [2, 3, 3, 3, 4, 4, 4, 4, 4], [5, 5, 5, 4, 4, 4, 4, 4], [6, 7, 4, 4, 4, 4, 4], [8, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4], [9, 10, 10, 10], [11, 11, 11], [12, 13], [14], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨11, by decide⟩],
    14134775254479525966440240574482436673683990714755723861713329746012536832⟩,
  ⟨⟨⟨![2603, 2705, 3743, 3845, 5104], 5⟩, [⟨![558, 558, 735, 735, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![524, 524, 752, 752, 1048], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨12, by decide⟩],
    14134775254479525966440240574482349561400655102938344338052583506868961280⟩,
  ⟨⟨⟨![2552, 2654, 3743, 3896, 5155], 5⟩, [⟨![507, 507, 735, 786, 1065], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![524, 524, 752, 752, 1048], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨13, by decide⟩],
    14134775254479525966440240574482349561400655112841864652335625706028400640⟩,
  ⟨⟨⟨![2450, 2552, 3845, 3896, 5257], 5⟩, [⟨![456, 456, 786, 786, 1116], 1⟩, ⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![524, 524, 752, 752, 1048], 1⟩, ⟨![507, 507, 735, 786, 1065], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨14, by decide⟩],
    14134775254479525966440240574482349561400655112842015768063075335651983360⟩,
  ⟨⟨⟨![3464, 4178, 5060, 5264, 7234], 7⟩, [⟨![456, 660, 735, 735, 1014], 1⟩, ⟨![558, 558, 735, 735, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![524, 524, 752, 752, 1048], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 2, 6, 4], ![0, 5, 6, 3, 4], ![0, 1, 2, 6, 4]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 5628⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [0, 1], [2, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5628⟩⟩, [1], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1572⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [1, 2, 3], [4, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0118 w150MassD5Chunk0118_checked ⟨19, by decide⟩],
    14134775254479525966440240574482349561400655102938344633199362786314944512⟩]

theorem w150D5Packet0170_fast : w150D5Packet0170.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0170_checked : w150D5Packet0170.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0170_fast

theorem w150D5Packet0170_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0170) 96745881600000000 5256405696 = true := by decide +kernel


end Goldbach.DS7.Finite
