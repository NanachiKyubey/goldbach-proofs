import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part086
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0315 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5598, 5606, 5654, 5662, 6728, 6752], 10⟩, [⟨![558, 558, 568, 568, 672, 676], 1⟩, ⟨![562, 562, 564, 564, 672, 676], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 4, 8, 9], ![0, 6, 7, 4, 5, 9], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨9000, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 1116⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨40, by decide⟩],
    161390602950985728260060282036118072661325749481256780977340734234791289236980305296313250168835452975090590272788103168⟩,
  ⟨⟨⟨![3373, 3377, 3379, 3383, 4036, 4052], 6⟩, [⟨![563, 563, 563, 563, 672, 676], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![562, 562, 564, 564, 672, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨41, by decide⟩],
    161390602950985728260060282036118072661325749481256780977340734234791289236980479520884464652221429369436029026071216128⟩]

theorem w150D6Packet0315_fast : w150D6Packet0315.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0315_checked : w150D6Packet0315.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0315_fast

theorem w150D6Packet0315_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0315) 32651735040000000000000 1324800 = true := by decide +kernel

def w150D6Packet0316 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5096, 5240, 5312, 5800, 6740, 7812], 10⟩, [⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![511, 511, 511, 605, 676, 786], 1⟩, ⟨![524, 524, 524, 566, 676, 786], 1⟩, ⟨![524, 524, 524, 592, 676, 760], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![511, 511, 550, 566, 676, 786], 1⟩, ⟨![524, 524, 524, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 3, 7, 8, 9], ![0, 6, 3, 8, 9, 5], ![0, 6, 3, 8, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 33⟩], ⟨0, 16020⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨11, 0⟩], ⟨3108, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 10⟩, ⟨0, 6⟩, ⟨33, 0⟩], ⟨9324, 0⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 2⟩, ⟨0, 10⟩, ⟨0, 6⟩, ⟨33, 0⟩], ⟨9324, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨46, by decide⟩],
    161390602950985728260060282036118072660851465084627830721968389372934453053063839249975672381514388792892948011127144448⟩]

theorem w150D6Packet0316_fast : w150D6Packet0316.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0316_checked : w150D6Packet0316.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0316_fast

theorem w150D6Packet0316_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0316) 32651735040000000000000 6811840800 = true := by decide +kernel


end Goldbach.DS7.Finite
