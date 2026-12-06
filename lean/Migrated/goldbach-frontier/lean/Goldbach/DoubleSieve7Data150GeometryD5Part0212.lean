import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part025
import Goldbach.DoubleSieve7Data150MassD5Part026
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0212 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7584, 7992, 8088, 9096, 10440], 12⟩, [⟨![660, 672, 672, 786, 810], 1⟩, ⟨![660, 660, 672, 786, 822], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![660, 660, 676, 708, 896], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![660, 660, 676, 786, 818], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 6, 3, 4, 7], ![0, 6, 3, 8, 7], ![0, 6, 9, 8, 7], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 3, 4, 7], ![0, 10, 3, 8, 7], ![0, 10, 11, 5, 4], ![0, 10, 11, 4, 7]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 27528⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨39, 0⟩, ⟨2, 0⟩], ⟨29100, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨5844, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨41640, 0⟩⟩, [3, 8], [4, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨45, 0⟩, ⟨2, 0⟩], ⟨43212, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨0, 2⟩], ⟨0, 34476⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨7416, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨0, 0⟩], ⟨0, 32904⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [0, 2, 2, 7, 7], [2, 2, 7, 7], [4, 8, 8], [8, 8], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨51, by decide⟩],
    14134775043854944198601301025317094939006072440361940958161753078449045504⟩,
  ⟨⟨⟨![7408, 7992, 8096, 8920, 10784], 12⟩, [⟨![660, 660, 676, 704, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![578, 660, 676, 786, 900], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![660, 660, 676, 708, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 3, 8, 9], ![0, 7, 3, 9, 4], ![0, 7, 2, 3, 4], ![0, 5, 10, 8, 9], ![0, 5, 10, 11, 9], ![0, 5, 11, 9, 4], ![0, 5, 11, 6, 4], ![0, 5, 3, 8, 9], ![0, 5, 3, 9, 4]], [
      ⟨⟨![⟨47, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨92400, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 41⟩, ⟨0, 0⟩, ⟨6, 0⟩], ⟨0, 22836⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨5412, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨122820, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [3, 6, 7, 10], [4, 8, 9, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 5412⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨41, 0⟩, ⟨0, 0⟩, ⟨39, 0⟩], ⟨81576, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩], ⟨106620, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 39⟩], ⟨0, 71676⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨41640, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 45⟩, ⟨0, 39⟩], ⟨0, 111996⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [7, 4, 4, 8, 8], [4, 4, 8, 8], [9, 10, 10], [10, 10], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨63, by decide⟩],
    14134775043854944198601301025317094939006072440362016516025474594725953536⟩]

theorem w150D5Packet0212_fast : w150D5Packet0212.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0212_checked : w150D5Packet0212.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0212_fast

theorem w150D5Packet0212_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0212) 96745881600000000 102426624 = true := by decide +kernel

def w150D5Packet0213 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7392, 7968, 8088, 8904, 10848], 12⟩, [⟨![660, 660, 676, 704, 900], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![578, 660, 676, 786, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 6, 5, 4, 7], ![0, 6, 5, 8, 7], ![0, 6, 9, 8, 7], ![0, 10, 11, 3, 4], ![0, 10, 11, 4, 7], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 5, 4, 7], ![0, 10, 5, 8, 7]], [
      ⟨⟨![⟨13, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨39180, 0⟩⟩, [0, 8], [1, 9]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨29280, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨41, 0⟩, ⟨2, 0⟩], ⟨29124, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨0, 12⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨41, 0⟩, ⟨164, 0⟩, ⟨47, 0⟩], ⟨198072, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨0, 0⟩, ⟨164, 0⟩, ⟨47, 0⟩], ⟨171012, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 41⟩, ⟨0, 47⟩], ⟨0, 87864⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨29100, 0⟩⟩, [6, 8, 9], [7, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨672, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨47, 0⟩, ⟨41, 0⟩, ⟨47, 0⟩], ⟨118884, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨47, 0⟩, ⟨182, 0⟩, ⟨47, 0⟩], ⟨214200, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [7, 8, 8, 9, 9], [8, 8, 9, 9], [0, 7, 7], [7, 7], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨75, by decide⟩],
    14134775043854944198601301025316746489862345399375430020427464464077422592⟩,
  ⟨⟨⟨![7344, 8016, 8088, 8856, 10896], 12⟩, [⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![558, 672, 672, 786, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 6, 5, 4, 7], ![0, 6, 5, 8, 7], ![0, 6, 9, 8, 7], ![0, 10, 11, 3, 4], ![0, 10, 11, 4, 7], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 5, 4, 7], ![0, 10, 5, 8, 7]], [
      ⟨⟨![⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨8760, 0⟩⟩, [0, 8], [1, 9]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 31560⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨37188, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨4044, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨53, 0⟩, ⟨159, 0⟩, ⟨6, 0⟩], ⟨147180, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 0⟩, ⟨106, 0⟩, ⟨0, 47⟩], ⟨4716, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨0, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩], ⟨102768, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨29100, 0⟩⟩, [6, 8, 9], [7, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 1356⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨47, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨23568, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨47, 0⟩, ⟨135, 0⟩, ⟨0, 0⟩], ⟨118884, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [7, 8, 8, 9, 9], [8, 8, 9, 9], [0, 7, 7], [7, 7], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨1, by decide⟩],
    14134775043854944198601301025316746489862345399375430315574243743523405824⟩]

theorem w150D5Packet0213_fast : w150D5Packet0213.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0213_checked : w150D5Packet0213.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0213_fast

theorem w150D5Packet0213_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0213) 96745881600000000 30523392 = true := by decide +kernel

def w150D5Packet0214 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9876, 11996, 12136, 13360, 17432], 18⟩, [⟨![456, 672, 676, 786, 1010], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![558, 672, 672, 684, 1014], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![456, 672, 676, 782, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![456, 668, 676, 786, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![558, 672, 672, 786, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 2, 5], ![0, 1, 6, 7, 2], ![0, 1, 6, 8, 7], ![0, 1, 9, 2, 4], ![0, 1, 9, 7, 2], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 3], ![0, 10, 11, 3, 4], ![0, 10, 11, 12, 4], ![0, 10, 13, 5, 3], ![0, 10, 13, 11, 3], ![0, 14, 1, 3, 4], ![0, 14, 1, 9, 4], ![0, 14, 11, 3, 4], ![0, 14, 11, 12, 4], ![0, 14, 15, 9, 4], ![0, 14, 15, 12, 4], ![0, 15, 9, 2, 4], ![0, 15, 9, 7, 2], ![0, 15, 10, 2, 4], ![0, 15, 10, 12, 4], ![0, 15, 16, 7, 2], ![0, 15, 16, 10, 2], ![0, 14, 10, 11, 12], ![0, 14, 10, 13, 11], ![0, 14, 16, 10, 13], ![0, 14, 16, 17, 13], ![0, 14, 15, 10, 12], ![0, 14, 15, 16, 10]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 5070⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 98526⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 12336⟩⟩, [0, 1, 2], [3, 5, 6]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨133002, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1914, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨7098, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2590, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 58440⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨5070, 0⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 88386⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨47, 0⟩, ⟨153, 0⟩, ⟨0, 6⟩], ⟨130296, 0⟩⟩, [7, 9, 10], [8, 11, 12]⟩,
      ⟨⟨![⟨106, 0⟩, ⟨204, 0⟩, ⟨0, 2499⟩, ⟨204, 0⟩], ⟨0, 1343556⟩⟩, [7, 8, 11], [9, 10, 12]⟩,
      ⟨⟨![⟨106, 0⟩, ⟨1003, 0⟩, ⟨102, 0⟩, ⟨102, 0⟩], ⟨871476, 0⟩⟩, [7, 8], [11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 51⟩, ⟨2, 0⟩], ⟨0, 31560⟩⟩, [7, 8, 9, 10, 11, 12], [13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 47⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨0, 22812⟩⟩, [7, 8, 9, 10, 11, 12], [19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨102, 0⟩, ⟨102, 0⟩, ⟨102, 0⟩], ⟨241836, 0⟩⟩, [7, 8, 9, 10, 11, 12], [25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨106, 0⟩, ⟨0, 595⟩, ⟨0, 2397⟩, ⟨306, 0⟩], ⟨0, 1731360⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 8508⟩⟩, [13, 15, 16], [14, 17, 18]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨35388, 0⟩⟩, [13, 14], [15, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨26880, 0⟩⟩, [13, 14, 15], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨1356, 0⟩⟩, [13, 14, 15, 16, 17, 18], [19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨38304, 0⟩⟩, [13, 14, 15, 16, 17, 18], [25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨765, 0⟩, ⟨0, 4⟩], ⟨547836, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 47⟩, ⟨141, 0⟩, ⟨6, 0⟩], ⟨68448, 0⟩⟩, [19, 21, 22], [20, 23, 24]⟩,
      ⟨⟨![⟨90, 0⟩, ⟨859, 0⟩, ⟨0, 12⟩, ⟨0, 12⟩], ⟨600744, 0⟩⟩, [19, 20], [21, 22]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨4, 0⟩, ⟨159, 0⟩, ⟨6, 0⟩], ⟨117624, 0⟩⟩, [19, 20], [23, 24]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨48468, 0⟩⟩, [19, 20, 21, 22, 23, 24], [25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨90, 0⟩, ⟨1624, 0⟩, ⟨0, 2307⟩, ⟨0, 12⟩], ⟨0, 436596⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨282, 0⟩, ⟨2585, 0⟩, ⟨282, 0⟩, ⟨0, 24⟩], ⟨2037480, 0⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨153, 0⟩, ⟨6, 0⟩], ⟨147840, 0⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨106, 0⟩, ⟨204, 0⟩, ⟨2703, 0⟩, ⟨204, 0⟩], ⟨2172996, 0⟩⟩, [25, 26], [27, 28]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 731⟩, ⟨102, 0⟩, ⟨102, 0⟩], ⟨0, 340284⟩⟩, [25, 26], [29, 30]⟩,
      ⟨⟨![⟨318, 0⟩, ⟨2915, 0⟩, ⟨8109, 0⟩, ⟨612, 0⟩], ⟨8066604, 0⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 55⟩, ⟨0, 153⟩, ⟨0, 6⟩], ⟨0, 147840⟩⟩, [27, 28], [29, 30]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨2397, 0⟩, ⟨192, 0⟩], ⟨1877316, 0⟩⟩, [29], [30]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [1, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [2, 7, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [9, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [10, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [11, 12, 12, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16], [12, 12, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16], [17, 11, 11, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16], [11, 11, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16], [12, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16], [14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16], [18, 19, 19, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22], [19, 19, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22], [20, 18, 18, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22], [18, 18, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22], [23, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22], [21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22], [24, 25, 25, 26, 26, 27, 27, 27, 27, 27, 27], [25, 25, 26, 26, 27, 27, 27, 27, 27, 27], [28, 24, 24, 27, 27, 27, 27, 27, 27], [24, 24, 27, 27, 27, 27, 27, 27], [29, 27, 27, 27, 27, 27, 27], [27, 27, 27, 27, 27, 27], [30, 31, 31, 32, 32], [31, 31, 32, 32], [33, 34, 34], [34, 34], [35], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0151 w150MassD5Chunk0151_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0152 w150MassD5Chunk0152_checked ⟨9, by decide⟩],
    14134775043854944198601301025316572265290481878882137067775238678199140352⟩]

theorem w150D5Packet0214_fast : w150D5Packet0214.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0214_checked : w150D5Packet0214.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0214_fast

theorem w150D5Packet0214_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0214) 96745881600000000 276363264 = true := by decide +kernel


end Goldbach.DS7.Finite
