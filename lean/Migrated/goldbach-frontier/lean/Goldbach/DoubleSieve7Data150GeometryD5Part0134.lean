import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part015
import Goldbach.DoubleSieve7Data150MassD5Part016
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0134 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5310, 5898, 7332, 10320, 10740], 11⟩, [⟨![456, 456, 672, 1008, 1008], 1⟩, ⟨![456, 456, 660, 1014, 1014], 1⟩, ⟨![456, 456, 672, 1002, 1014], 1⟩, ⟨![456, 546, 672, 912, 1014], 1⟩, ⟨![501, 501, 672, 912, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![507, 507, 660, 912, 1014], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![456, 648, 672, 912, 912], 1⟩, ⟨![552, 552, 672, 912, 912], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 6, 4], ![0, 1, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 6, 4], ![0, 7, 10, 9, 4], ![0, 7, 1, 5, 6], ![0, 7, 10, 1, 6]], [
      ⟨⟨![⟨32, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩, ⟨30, 0⟩], ⟨69504, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨15, 0⟩], ⟨40464, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4512, 0⟩⟩, [0, 1, 2], [9, 10]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 30⟩, ⟨0, 15⟩, ⟨0, 30⟩], ⟨0, 69504⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 0⟩, ⟨120, 0⟩, ⟨0, 15⟩], ⟨50928, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨16, 0⟩, ⟨152, 0⟩, ⟨15, 0⟩], ⟨131856, 0⟩⟩, [3, 4, 7], [5, 6, 8]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨8, 0⟩, ⟨16, 0⟩, ⟨15, 0⟩], ⟨40464, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨1, 0⟩], ⟨0, 4368⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨30, 0⟩], ⟨69504, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 11424⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4512, 0⟩⟩, [9], [10]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2], [4, 5, 5, 6, 6, 7, 7], [5, 5, 6, 6, 7, 7], [8, 9, 9, 7, 7], [9, 9, 7, 7], [5, 7, 7], [7, 7], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0089 w150MassD5Chunk0089_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨3, by decide⟩],
    14134775254479530674266501192447164285246944575662988407611247334210404352⟩,
  ⟨⟨⟨![3744, 3936, 5328, 7488, 8304], 8⟩, [⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![456, 456, 672, 912, 1104], 1⟩, ⟨![456, 456, 672, 1002, 1014], 1⟩, ⟨![456, 546, 672, 912, 1014], 1⟩, ⟨![501, 501, 672, 912, 1014], 1⟩, ⟨![456, 456, 660, 1014, 1014], 1⟩, ⟨![456, 558, 660, 912, 1014], 1⟩, ⟨![507, 507, 660, 912, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 6252⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 8076⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 8076⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨7, by decide⟩],
    14134775254479530674266501192447077172961012815416341783711744801548271616⟩,
  ⟨⟨⟨![5571, 5817, 6060, 6072, 8880], 9⟩, [⟨![660, 660, 672, 672, 936], 1⟩, ⟨![621, 621, 672, 672, 1014], 1⟩, ⟨![617, 617, 676, 676, 1014], 1⟩, ⟨![574, 660, 676, 676, 1014], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![619, 619, 672, 676, 1014], 1⟩, ⟨![582, 660, 672, 672, 1014], 1⟩, ⟨![660, 660, 676, 676, 928], 1⟩, ⟨![660, 660, 672, 676, 932], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 41⟩, ⟨41, 0⟩], ⟨0, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 41⟩], ⟨0, 28896⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨41, 0⟩], ⟨31536, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 41⟩, ⟨41, 0⟩], ⟨2640, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨13, by decide⟩],
    14134775254479527535715721189205022221524729034586974808358819851862540288⟩]

theorem w150D5Packet0134_fast : w150D5Packet0134.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0134_checked : w150D5Packet0134.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0134_fast

theorem w150D5Packet0134_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0134) 96745881600000000 2245370880 = true := by decide +kernel

def w150D5Packet0135 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6723, 7521, 8080, 8096, 12780], 12⟩, [⟨![621, 621, 672, 672, 1014], 1⟩, ⟨![570, 570, 672, 672, 1116], 1⟩, ⟨![480, 660, 672, 672, 1116], 1⟩, ⟨![472, 660, 676, 676, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![566, 566, 676, 676, 1116], 1⟩, ⟨![568, 568, 672, 676, 1116], 1⟩, ⟨![582, 660, 672, 672, 1014], 1⟩, ⟨![574, 660, 676, 676, 1014], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![617, 617, 676, 676, 1014], 1⟩, ⟨![619, 619, 672, 676, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨46, 0⟩], ⟨31584, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨47, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨54732, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨39444, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 46⟩, ⟨46, 0⟩], ⟨0, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨39, 0⟩], ⟨23724, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩, ⟨53, 0⟩], ⟨5172, 0⟩⟩, [4, 6, 7, 8], [5, 9, 10, 11]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨145, 0⟩, ⟨43, 0⟩, ⟨145, 0⟩], ⟨243084, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 43⟩, ⟨39, 0⟩], ⟨0, 5172⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨143, 0⟩, ⟨92, 0⟩, ⟨92, 0⟩], ⟨237912, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [2, 2, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [3, 6, 6, 5, 5], [6, 6, 5, 5], [5, 7, 7], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨25, by decide⟩],
    14134775254479527535715721189204935109238797274340328184459317319200407552⟩,
  ⟨⟨⟨![6222, 7354, 8080, 8096, 13448], 12⟩, [⟨![570, 570, 672, 672, 1116], 1⟩, ⟨![564, 564, 672, 672, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![562, 562, 676, 676, 1124], 1⟩, ⟨![564, 564, 672, 676, 1124], 1⟩, ⟨![480, 660, 672, 672, 1116], 1⟩, ⟨![472, 660, 676, 676, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![566, 566, 676, 676, 1116], 1⟩, ⟨![568, 568, 672, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨48, 0⟩], ⟨32928, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨28320, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3828, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 48⟩, ⟨48, 0⟩], ⟨0, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨29100, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩], ⟨2484, 0⟩⟩, [4, 6, 7, 8], [5, 9, 10, 11]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨51, 0⟩], ⟨121716, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨45, 0⟩], ⟨0, 2484⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨25, 0⟩, ⟨24, 0⟩, ⟨24, 0⟩], ⟨59616, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [2, 2, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [3, 6, 6, 5, 5], [6, 6, 5, 5], [5, 7, 7], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0090 w150MassD5Chunk0090_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0091 w150MassD5Chunk0091_checked ⟨8, by decide⟩],
    14134775254479527535715721189204891553095831394217004871933105300565917696⟩]

theorem w150D5Packet0135_fast : w150D5Packet0135.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0135_checked : w150D5Packet0135.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0135_fast

theorem w150D5Packet0135_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0135) 96745881600000000 35311104 = true := by decide +kernel


end Goldbach.DS7.Finite
