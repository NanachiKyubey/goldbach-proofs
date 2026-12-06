import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part011
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0096 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8388, 9836, 10656, 10784, 17936], 16⟩, [⟨![570, 570, 672, 672, 1116], 1⟩, ⟨![564, 564, 672, 672, 1128], 1⟩, ⟨![480, 660, 660, 676, 1124], 1⟩, ⟨![564, 564, 672, 676, 1124], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![570, 570, 660, 676, 1124], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![570, 570, 660, 672, 1128], 1⟩, ⟨![488, 660, 660, 676, 1116], 1⟩, ⟨![574, 574, 660, 676, 1116], 1⟩, ⟨![568, 568, 672, 676, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![480, 660, 672, 672, 1116], 1⟩, ⟨![492, 660, 660, 672, 1116], 1⟩, ⟨![576, 576, 660, 672, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 2, 4], ![0, 1, 6, 7, 2], ![0, 1, 7, 8, 5], ![0, 1, 7, 2, 5], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 3], ![0, 9, 10, 5, 3], ![0, 9, 10, 11, 3], ![0, 9, 11, 3, 4], ![0, 9, 11, 12, 4], ![0, 13, 6, 2, 4], ![0, 13, 6, 7, 2], ![0, 13, 14, 7, 2], ![0, 13, 14, 9, 2], ![0, 13, 9, 2, 4], ![0, 13, 9, 12, 4], ![0, 14, 7, 8, 5], ![0, 14, 7, 2, 5], ![0, 14, 15, 8, 5], ![0, 14, 15, 10, 5], ![0, 14, 9, 2, 5], ![0, 14, 9, 10, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 10080⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 48⟩], ⟨0, 32928⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [0, 1, 2, 6, 7, 8, 9, 10, 11, 12], [3, 4, 5, 13, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3828, 0⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13, 14, 18, 19, 20], [6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22, 23]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨28320, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1140, 0⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13], [14, 15, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨15, 0⟩, ⟨45, 0⟩], ⟨40320, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 16⟩, ⟨0, 3⟩], ⟨0, 13908⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨41, 0⟩, ⟨43, 0⟩, ⟨129, 0⟩], ⟨164604, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨9, 0⟩], ⟨12828, 0⟩⟩, [6, 7, 8, 16], [9, 10, 11, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 29100⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨28896, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨69, 0⟩, ⟨75, 0⟩, ⟨115, 0⟩, ⟨72, 0⟩], ⟨207744, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨45, 0⟩], ⟨41460, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨15960, 0⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨14, 0⟩, ⟨42, 0⟩], ⟨37632, 0⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨41, 0⟩, ⟨15, 0⟩, ⟨45, 0⟩], ⟨89340, 0⟩⟩, [22], [23]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 8, 8, 9, 9, 10, 10, 10, 10, 10, 10, 2, 2, 2, 2, 2, 2], [8, 8, 9, 9, 10, 10, 10, 10, 10, 10, 2, 2, 2, 2, 2, 2], [9, 11, 11, 10, 10, 10, 10, 10, 10, 2, 2, 2, 2, 2, 2], [11, 11, 10, 10, 10, 10, 10, 10, 2, 2, 2, 2, 2, 2], [12, 10, 10, 10, 10, 10, 10, 2, 2, 2, 2, 2, 2], [10, 10, 10, 10, 10, 10, 2, 2, 2, 2, 2, 2], [2, 5, 5, 3, 3, 13, 13, 13, 13, 13, 13], [5, 5, 3, 3, 13, 13, 13, 13, 13, 13], [3, 14, 14, 13, 13, 13, 13, 13, 13], [14, 14, 13, 13, 13, 13, 13, 13], [9, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13], [15, 16, 16, 3, 3], [16, 16, 3, 3], [3, 17, 17], [17, 17], [18], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨33, by decide⟩],
    14134775254479530674266588882545273470990542998050212923110827532583174144⟩]

theorem w150D5Packet0096_fast : w150D5Packet0096.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0096_checked : w150D5Packet0096.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0096_fast

theorem w150D5Packet0096_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0096) 96745881600000000 25012224 = true := by decide +kernel

def w150D5Packet0097 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6234, 7358, 7992, 8096, 13520], 12⟩, [⟨![476, 660, 660, 676, 1128], 1⟩, ⟨![562, 562, 672, 676, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![564, 564, 672, 672, 1128], 1⟩, ⟨![564, 564, 672, 676, 1124], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![480, 660, 660, 676, 1124], 1⟩, ⟨![570, 570, 660, 676, 1124], 1⟩, ⟨![570, 570, 660, 672, 1128], 1⟩, ⟨![568, 568, 660, 676, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 5, 7, 8, 9], ![0, 5, 7, 10, 9], ![0, 5, 8, 9, 6], ![0, 5, 8, 6, 4], ![0, 5, 3, 7, 8], ![0, 5, 3, 8, 4], ![0, 11, 5, 10, 9], ![0, 11, 5, 9, 6], ![0, 11, 1, 5, 6]], [
      ⟨⟨![⟨147, 0⟩, ⟨141, 0⟩, ⟨98, 0⟩, ⟨0, 0⟩], ⟨227712, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨4728, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 46⟩, ⟨0, 0⟩], ⟨0, 30912⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨147, 0⟩, ⟨141, 0⟩, ⟨98, 0⟩, ⟨144, 0⟩], ⟨325056, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 47⟩, ⟨0, 61⟩, ⟨0, 45⟩], ⟨0, 123120⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [3, 4, 7, 9], [5, 6, 8, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5940, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 47⟩, ⟨0, 46⟩, ⟨0, 0⟩], ⟨0, 82800⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 24⟩], ⟨0, 15564⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 4728⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [6, 8, 8, 7, 7, 7], [8, 8, 7, 7, 7], [5, 7, 7, 7], [7, 7, 7], [5, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨45, by decide⟩],
    14134775254479530674266588882545273470990543007953733237393869731742613504⟩]

theorem w150D5Packet0097_fast : w150D5Packet0097.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0097_checked : w150D5Packet0097.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0097_fast

theorem w150D5Packet0097_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0097) 96745881600000000 5179392 = true := by decide +kernel

def w150D5Packet0098 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8952, 10628, 11992, 12136, 21092], 18⟩, [⟨![528, 528, 672, 672, 1200], 1⟩, ⟨![456, 660, 672, 676, 1136], 1⟩, ⟨![558, 558, 672, 672, 1140], 1⟩, ⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![558, 558, 660, 672, 1152], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![456, 660, 668, 676, 1140], 1⟩, ⟨![558, 558, 660, 676, 1148], 1⟩, ⟨![558, 558, 672, 676, 1136], 1⟩, ⟨![456, 600, 672, 672, 1200], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![456, 600, 668, 676, 1200], 1⟩, ⟨![534, 534, 660, 672, 1200], 1⟩, ⟨![532, 532, 660, 676, 1200], 1⟩, ⟨![456, 596, 672, 676, 1200], 1⟩, ⟨![526, 526, 672, 676, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 4, 6], ![0, 1, 3, 7, 6], ![0, 1, 5, 4, 6], ![0, 1, 5, 8, 6], ![0, 1, 2, 5, 8], ![0, 1, 2, 8, 9], ![0, 10, 3, 4, 6], ![0, 10, 3, 7, 6], ![0, 10, 11, 4, 6], ![0, 10, 11, 12, 6], ![0, 10, 12, 7, 6], ![0, 10, 12, 13, 7], ![0, 14, 5, 4, 6], ![0, 14, 5, 8, 6], ![0, 14, 11, 4, 6], ![0, 14, 11, 12, 6], ![0, 14, 15, 8, 6], ![0, 14, 15, 12, 6], ![0, 16, 1, 3, 7], ![0, 16, 10, 3, 7], ![0, 16, 10, 13, 7], ![0, 15, 1, 7, 6], ![0, 15, 1, 8, 6], ![0, 15, 1, 8, 9], ![0, 15, 12, 7, 6], ![0, 15, 12, 13, 7], ![0, 15, 16, 1, 7], ![0, 15, 16, 13, 7], ![0, 15, 16, 1, 9], ![0, 15, 16, 17, 9]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 15⟩, ⟨51, 0⟩], ⟨24192, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 6⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 12336⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨15, 0⟩], ⟨5664, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34272, 0⟩⟩, [0, 1], [6, 7]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 6⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 15696⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 4416⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 8976⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [20, 21, 22]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨9024, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [12, 13, 23, 24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 18⟩, ⟨0, 10⟩, ⟨0, 0⟩], ⟨0, 33648⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨17, 0⟩, ⟨10, 0⟩, ⟨15, 0⟩], ⟨42672, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨566, 0⟩, ⟨301, 0⟩, ⟨255, 0⟩, ⟨255, 0⟩], ⟨800496, 0⟩⟩, [2, 3], [6, 7]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 11⟩, ⟨20, 0⟩, ⟨705, 0⟩], ⟨491424, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨12, 0⟩, ⟨85, 0⟩, ⟨0, 0⟩], ⟨75072, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩, ⟨51, 0⟩], ⟨45696, 0⟩⟩, [6, 24], [7, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [8, 10, 11, 14, 15, 16, 17, 18, 19], [9, 12, 13, 23, 24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨1, 0⟩], ⟨0, 2160⟩⟩, [8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1344, 0⟩⟩, [8, 9, 10, 11, 12, 13], [20, 21, 22]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨19, 0⟩], ⟨13968, 0⟩⟩, [8, 9, 10, 11, 12, 13], [23, 24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨12, 0⟩], ⟨6336, 0⟩⟩, [10, 14, 15, 16], [11, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨43, 0⟩], ⟨35520, 0⟩⟩, [12, 26], [13, 27]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨31584, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 11⟩, ⟨0, 15⟩, ⟨0, 8⟩], ⟨0, 31296⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨3504, 0⟩⟩, [14, 15, 16, 17, 18, 19], [20, 21, 22]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨35, 0⟩], ⟨25248, 0⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨0, 60⟩, ⟨0, 34⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 112800⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 6⟩, ⟨0, 96⟩, ⟨0, 96⟩], ⟨0, 138000⟩⟩, [20], [21, 22]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨18, 0⟩], ⟨12624, 0⟩⟩, [20, 21, 22], [23, 24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 16⟩, ⟨0, 1⟩], ⟨0, 12480⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨90, 0⟩, ⟨51, 0⟩, ⟨26, 0⟩, ⟨0, 63⟩], ⟨49584, 0⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨1543, 0⟩, ⟨854, 0⟩, ⟨663, 0⟩, ⟨0, 408⟩], ⟨1436976, 0⟩⟩, [23], [25]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨8, 0⟩], ⟨0, 28176⟩⟩, [23, 24, 25], [26, 27]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨7344, 0⟩⟩, [23, 24, 25], [28, 29]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨13, 0⟩, ⟨45, 0⟩], ⟨35808, 0⟩⟩, [23, 24, 25], [30, 31]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨55, 0⟩], ⟨50784, 0⟩⟩, [26, 27], [28, 29]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨20, 0⟩, ⟨57, 0⟩], ⟨53328, 0⟩⟩, [26, 27], [30, 31]⟩,
      ⟨⟨![⟨0, 64⟩, ⟨0, 19⟩, ⟨0, 304⟩, ⟨0, 829⟩], ⟨0, 805200⟩⟩, [28], [29]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨54, 0⟩], ⟨50640, 0⟩⟩, [28, 29], [30, 31]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 153⟩, ⟨455, 0⟩, ⟨1575, 0⟩], ⟨1253280, 0⟩⟩, [30], [31]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 1, 2, 2, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 9, 9, 10, 10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 9, 10, 10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [11, 12, 12, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [12, 12, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [13, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [14, 5, 5, 7, 7, 15, 15, 15, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17], [5, 5, 7, 7, 15, 15, 15, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17], [18, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17], [14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17], [19, 15, 15, 15, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17], [15, 15, 15, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17], [20, 21, 21, 18, 18, 22, 22, 22, 14, 14, 14, 14, 14, 14, 14, 14, 14], [21, 21, 18, 18, 22, 22, 22, 14, 14, 14, 14, 14, 14, 14, 14, 14], [18, 23, 23, 22, 22, 22, 14, 14, 14, 14, 14, 14, 14, 14, 14], [23, 23, 22, 22, 22, 14, 14, 14, 14, 14, 14, 14, 14, 14], [24, 22, 22, 22, 14, 14, 14, 14, 14, 14, 14, 14, 14], [22, 22, 22, 14, 14, 14, 14, 14, 14, 14, 14, 14], [25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26], [27, 26, 26, 26, 26, 26, 26, 26, 26, 26], [26, 26, 26, 26, 26, 26, 26, 26, 26], [28, 29, 30, 30, 31, 31, 32, 32], [13, 30, 30, 31, 31, 32, 32], [30, 30, 31, 31, 32, 32], [19, 33, 33, 34, 34], [33, 33, 34, 34], [35, 36, 36], [36, 36], [37], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0066 w150MassD5Chunk0066_checked ⟨27, by decide⟩],
    14134775254479530674266588882545251692921656216321490110960708976365273088⟩]

theorem w150D5Packet0098_fast : w150D5Packet0098.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0098_checked : w150D5Packet0098.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0098_fast

theorem w150D5Packet0098_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0098) 96745881600000000 129951744 = true := by decide +kernel


end Goldbach.DS7.Finite
