import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part029
import Goldbach.DoubleSieve7Data150MassD5Part030
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0245 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8370, 9432, 9956, 10338, 12304], 14⟩, [⟨![456, 676, 786, 786, 896], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![660, 676, 692, 692, 880], 1⟩, ⟨![660, 672, 696, 696, 876], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![660, 676, 684, 684, 896], 1⟩, ⟨![660, 672, 684, 684, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 3, 5], ![0, 1, 3, 6, 5], ![0, 1, 3, 7, 6], ![0, 1, 3, 4, 8], ![0, 1, 3, 7, 8], ![0, 9, 10, 3, 5], ![0, 9, 3, 6, 5], ![0, 9, 3, 7, 6], ![0, 9, 11, 10, 5], ![0, 9, 11, 6, 5], ![0, 9, 3, 4, 8], ![0, 9, 3, 7, 8], ![0, 9, 12, 4, 8], ![0, 13, 1, 7, 6], ![0, 13, 1, 7, 8], ![0, 13, 9, 7, 6], ![0, 13, 9, 11, 6], ![0, 13, 9, 7, 8], ![0, 13, 9, 12, 8]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨0, 55⟩], ⟨0, 6288⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 2679⟩, ⟨0, 0⟩, ⟨0, 204⟩], ⟨0, 2014212⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 57⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 42588⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 102⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 170556⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2704⟩⟩, [0, 1, 2, 3, 4, 5], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 57⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 41016⟩⟩, [0, 1, 2, 3, 4, 5], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 228⟩, ⟨0, 55⟩, ⟨47, 0⟩], ⟨0, 164064⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨57, 0⟩, ⟨0, 45⟩, ⟨57, 0⟩], ⟨48876, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨101604, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 2704⟩⟩, [6], [9, 10]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 105252⟩⟩, [6, 7, 8, 9, 10, 16, 17], [11, 12, 13, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 34932⟩⟩, [6, 7, 8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨85, 0⟩], ⟨67128, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 204⟩, ⟨51, 0⟩, ⟨0, 255⟩], ⟨0, 341112⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 204⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨0, 36300⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨2585, 0⟩, ⟨0, 0⟩, ⟨2679, 0⟩, ⟨2475, 0⟩], ⟨5229804, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 45⟩], ⟨0, 125516⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 35608⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨11, 0⟩], ⟨1572, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 34⟩], ⟨0, 33564⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 57⟩, ⟨0, 55⟩], ⟨0, 113112⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 85⟩], ⟨0, 67128⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 2585⟩, ⟨0, 0⟩, ⟨0, 2679⟩, ⟨0, 2475⟩], ⟨0, 5229804⟩⟩, [18], [19]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 7, 7, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 7, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11], [12, 13, 13, 10, 10, 10, 11, 11, 11, 11, 11, 11], [13, 13, 10, 10, 10, 11, 11, 11, 11, 11, 11], [14, 10, 10, 10, 11, 11, 11, 11, 11, 11], [10, 10, 10, 11, 11, 11, 11, 11, 11], [15, 16, 17, 17, 17, 17, 17, 17], [16, 17, 17, 17, 17, 17, 17], [17, 17, 17, 17, 17, 17], [18, 19, 19, 20, 20], [19, 19, 20, 20], [21, 10, 10], [10, 10], [22], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0173 w150MassD5Chunk0173_checked ⟨13, by decide⟩],
    14134774938542650960768680480728876296388284319550317089887502224406347776⟩,
  ⟨⟨⟨![7478, 8772, 9244, 9622, 11684], 13⟩, [⟨![456, 676, 784, 784, 900], 1⟩, ⟨![456, 676, 786, 786, 896], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![660, 672, 684, 684, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![660, 676, 684, 684, 896], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![660, 676, 676, 688, 900], 1⟩, ⟨![660, 676, 682, 682, 900], 1⟩, ⟨![562, 676, 676, 786, 900], 1⟩, ⟨![456, 676, 782, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 3, 5], ![0, 1, 3, 4, 6], ![0, 1, 3, 7, 6], ![0, 1, 3, 7, 8], ![0, 1, 3, 5, 8], ![0, 9, 3, 4, 6], ![0, 9, 3, 7, 6], ![0, 9, 10, 4, 6], ![0, 9, 3, 7, 8], ![0, 9, 3, 5, 8], ![0, 9, 11, 5, 8], ![0, 12, 1, 2, 5], ![0, 12, 1, 5, 8], ![0, 12, 11, 5, 8]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨51, 0⟩], ⟨0, 1824⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨34932, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨55, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨37636, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 102768⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 27⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 27⟩], ⟨0, 55432⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨2704, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 47⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 32228⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨34, 0⟩, ⟨17, 0⟩, ⟨34, 0⟩], ⟨74368, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 34⟩], ⟨0, 51384⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17432⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨79512, 0⟩⟩, [6, 7, 8], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 441⟩, ⟨0, 423⟩, ⟨0, 457⟩, ⟨0, 423⟩], ⟨0, 1176964⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 441⟩, ⟨0, 0⟩, ⟨0, 457⟩, ⟨0, 423⟩], ⟨0, 891016⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨54, 0⟩], ⟨43120, 0⟩⟩, [9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨38092, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 110408⟩⟩, [12, 13], [14]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5], [6, 0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5], [0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5], [7, 3, 3, 3, 4, 4, 4, 5, 5, 5], [3, 3, 3, 4, 4, 4, 5, 5, 5], [8, 9, 10, 10, 10, 11, 11, 11], [9, 10, 10, 10, 11, 11, 11], [10, 10, 10, 11, 11, 11], [12, 13, 14, 14, 14], [13, 14, 14, 14], [14, 14, 14], [15, 16], [16], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0174 w150MassD5Chunk0174_checked ⟨14, by decide⟩],
    14134774938542650960768680480728876296388284319550317385034281503852331008⟩]

theorem w150D5Packet0245_fast : w150D5Packet0245.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0245_checked : w150D5Packet0245.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0245_fast

theorem w150D5Packet0245_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0245) 96745881600000000 565128192 = true := by decide +kernel

def w150D5Packet0246 : List (ChamberPacket 4) := [
  ⟨⟨⟨![10044, 12132, 12906, 13410, 16308], 18⟩, [⟨![456, 672, 786, 786, 900], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![456, 676, 770, 786, 912], 1⟩, ⟨![456, 672, 774, 786, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩, ⟨![550, 676, 676, 786, 912], 1⟩, ⟨![456, 676, 778, 778, 912], 1⟩, ⟨![456, 672, 780, 780, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 678, 678, 912], 1⟩, ⟨![456, 676, 784, 784, 900], 1⟩, ⟨![660, 676, 676, 688, 900], 1⟩, ⟨![562, 676, 676, 786, 900], 1⟩, ⟨![660, 676, 682, 682, 900], 1⟩, ⟨![456, 676, 782, 786, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![660, 672, 684, 684, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 3], ![0, 1, 6, 7, 3], ![0, 1, 7, 3, 4], ![0, 1, 7, 8, 4], ![0, 1, 7, 8, 9], ![0, 10, 1, 2, 5], ![0, 10, 1, 6, 2], ![0, 10, 11, 1, 5], ![0, 10, 11, 12, 5], ![0, 10, 11, 13, 1], ![0, 10, 14, 2, 5], ![0, 10, 14, 12, 5], ![0, 11, 1, 5, 4], ![0, 11, 1, 8, 4], ![0, 11, 15, 8, 4], ![0, 11, 15, 16, 4], ![0, 11, 12, 5, 4], ![0, 11, 12, 16, 4], ![0, 11, 1, 8, 9], ![0, 11, 13, 1, 9], ![0, 11, 13, 17, 9], ![0, 11, 15, 8, 9], ![0, 11, 15, 17, 9]], [
      ⟨⟨![⟨3025, 0⟩, ⟨10780, 0⟩, ⟨2695, 0⟩, ⟨3307, 0⟩], ⟨13341132, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 105252⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 38532⟩⟩, [0, 1], [4, 5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4716, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨49, 0⟩, ⟨55, 0⟩], ⟨143784, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨46356, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [11, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 33816⟩⟩, [2, 3, 7, 8, 9, 10, 11, 12, 13], [4, 5, 6, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 2805⟩, ⟨49, 0⟩, ⟨0, 49⟩], ⟨0, 1859880⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨0, 918⟩, ⟨17, 0⟩, ⟨0, 17⟩], ⟨0, 608688⟩⟩, [4], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 51⟩, ⟨51, 0⟩, ⟨0, 51⟩], ⟨0, 33816⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 72⟩, ⟨0, 68⟩, ⟨0, 17⟩, ⟨0, 119⟩], ⟨0, 185424⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨17, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩], ⟨46356, 0⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩], ⟨9432, 0⟩⟩, [7, 8], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 38532⟩⟩, [7, 8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨147, 0⟩, ⟨148, 0⟩, ⟨131, 0⟩, ⟨165, 0⟩], ⟨399144, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨17, 0⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨46356, 0⟩⟩, [9, 10, 20], [11, 21, 22]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨2, 0⟩, ⟨108, 0⟩], ⟨123420, 0⟩⟩, [9, 10], [12, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨113988, 0⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨129636, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 2915⟩, ⟨98, 0⟩, ⟨0, 0⟩], ⟨0, 1831692⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 110⟩, ⟨49, 0⟩, ⟨55, 0⟩], ⟨32904, 0⟩⟩, [14, 15, 18], [16, 17, 19]⟩,
      ⟨⟨![⟨2695, 0⟩, ⟨2695, 0⟩, ⟨2401, 0⟩, ⟨3025, 0⟩], ⟨7304796, 0⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩, ⟨0, 0⟩], ⟨105252, 0⟩⟩, [14, 15, 16, 17, 18, 19], [20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨2585, 0⟩, ⟨2915, 0⟩, ⟨2303, 0⟩, ⟨2915, 0⟩], ⟨7238988, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨34500, 0⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨0, 34⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨12084, 0⟩⟩, [20, 21], [22, 23, 24]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 2016⟩⟩, [21, 22], [23, 24]⟩,
      ⟨⟨![⟨72, 0⟩, ⟨17, 0⟩, ⟨119, 0⟩, ⟨17, 0⟩], ⟨151152, 0⟩⟩, [23], [24]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [6, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [8, 9, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [10, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5], [11, 12, 12, 5, 13, 13, 14, 14, 14, 14, 14, 14, 7, 7, 7, 7, 7], [12, 12, 5, 13, 13, 14, 14, 14, 14, 14, 14, 7, 7, 7, 7, 7], [15, 16, 17, 17, 14, 14, 14, 14, 14, 14, 7, 7, 7, 7, 7], [16, 17, 17, 14, 14, 14, 14, 14, 14, 7, 7, 7, 7, 7], [18, 18, 14, 14, 14, 14, 14, 14, 7, 7, 7, 7, 7], [19, 14, 14, 14, 14, 14, 14, 7, 7, 7, 7, 7], [14, 14, 14, 14, 14, 14, 7, 7, 7, 7, 7], [20, 21, 21, 22, 22, 23, 23, 23, 23, 23], [21, 21, 22, 22, 23, 23, 23, 23, 23], [24, 25, 25, 23, 23, 23, 23, 23], [25, 25, 23, 23, 23, 23, 23], [21, 23, 23, 23, 23, 23], [23, 23, 23, 23, 23], [16, 16, 26, 26], [26, 27, 27], [27, 27], [28], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0175 w150MassD5Chunk0175_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨9, by decide⟩],
    14134774938542650960768680480728527847244557278563730889436271373203800064⟩]

theorem w150D5Packet0246_fast : w150D5Packet0246.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0246_checked : w150D5Packet0246.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0246_fast

theorem w150D5Packet0246_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0246) 96745881600000000 166201344 = true := by decide +kernel


end Goldbach.DS7.Finite
