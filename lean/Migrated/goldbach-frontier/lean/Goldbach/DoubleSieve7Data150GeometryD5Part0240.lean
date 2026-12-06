import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part029
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0240 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7596, 9428, 9448, 10356, 13572], 14⟩, [⟨![456, 676, 676, 786, 1006], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![558, 676, 676, 676, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![558, 672, 672, 684, 1014], 1⟩, ⟨![456, 676, 676, 778, 1014], 1⟩, ⟨![456, 672, 676, 782, 1014], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![558, 672, 672, 786, 912], 1⟩, ⟨![550, 676, 676, 786, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩, ⟨![456, 672, 676, 786, 1010], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 3], ![0, 1, 5, 6, 3], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 7, 8, 9], ![0, 10, 11, 7, 8], ![0, 10, 11, 12, 8], ![0, 13, 1, 3, 4], ![0, 13, 1, 6, 3], ![0, 13, 8, 3, 4], ![0, 13, 8, 9, 4], ![0, 13, 10, 1, 4], ![0, 13, 10, 9, 4], ![0, 13, 10, 8, 9], ![0, 13, 10, 12, 8]], [
      ⟨⟨![⟨0, 55⟩, ⟨0, 51⟩, ⟨51, 0⟩, ⟨0, 51⟩], ⟨0, 65166⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨134118, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2594, 0⟩⟩, [0, 1, 2], [6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1242, 0⟩⟩, [0, 1, 2], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 51⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨0, 912⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 2601⟩, ⟨204, 0⟩, ⟨204, 0⟩], ⟨0, 1409868⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨102, 0⟩, ⟨102, 0⟩, ⟨102, 0⟩], ⟨243156, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 53⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 32904⟩⟩, [3, 4, 5], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨204, 0⟩, ⟨0, 2601⟩, ⟨204, 0⟩], ⟨0, 1409868⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨204, 0⟩, ⟨2601, 0⟩, ⟨204, 0⟩], ⟨2106684, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 36960⟩⟩, [6, 7, 8], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 53⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 64254⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨98730, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1242, 0⟩⟩, [9, 10], [13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1918, 0⟩⟩, [9, 10], [15, 16]⟩,
      ⟨⟨![⟨106, 0⟩, ⟨0, 0⟩, ⟨0, 2499⟩, ⟨204, 0⟩], ⟨0, 1480644⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨2, 0⟩], ⟨0, 32904⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩, ⟨102, 0⟩], ⟨173292, 0⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨35388, 0⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨36960, 0⟩⟩, [13, 14], [15, 16]⟩,
      ⟨⟨![⟨106, 0⟩, ⟨0, 0⟩, ⟨2703, 0⟩, ⟨204, 0⟩], ⟨2035908, 0⟩⟩, [15], [16]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [8, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [9, 9, 10, 10, 10, 10, 10, 10, 10, 10], [11, 10, 10, 10, 10, 10, 10, 10, 10], [10, 10, 10, 10, 10, 10, 10, 10], [12, 13, 13, 14, 14, 15, 15], [13, 13, 14, 14, 15, 15], [16, 17, 17, 18, 18], [17, 17, 18, 18], [19, 20, 20], [20, 20], [21], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨2, by decide⟩],
    14134774938542652530044114327398544581620049559987041667226127423888162816⟩,
  ⟨⟨⟨![6102, 6728, 6744, 6784, 9642], 10⟩, [⟨![660, 672, 676, 676, 916], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![558, 676, 676, 676, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![558, 672, 672, 684, 1014], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![660, 672, 672, 676, 920], 1⟩, ⟨![566, 672, 672, 676, 1014], 1⟩, ⟨![562, 672, 676, 676, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 8, 2, 4], ![0, 7, 1, 2, 4], ![0, 7, 1, 6, 4], ![0, 9, 2, 3, 4], ![0, 9, 8, 2, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨70272, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2028⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 104544⟩⟩, [0, 1, 2], [6, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 33156⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨102, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨105660, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 51⟩, ⟨47, 0⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨37116, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2], [3, 1, 1, 1, 2, 2], [1, 1, 1, 2, 2], [4, 4, 5, 5], [6, 5, 5], [5, 5], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨10, by decide⟩],
    14134774938542652530044114327398544581620049559987041685654857099088232448⟩]

theorem w150D5Packet0240_fast : w150D5Packet0240.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0240_checked : w150D5Packet0240.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0240_fast

theorem w150D5Packet0240_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0240) 96745881600000000 51615744 = true := by decide +kernel

def w150D5Packet0241 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4410, 6060, 6072, 6426, 9432], 9⟩, [⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![558, 676, 676, 676, 1014], 1⟩, ⟨![456, 672, 676, 680, 1116], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![558, 672, 672, 684, 1014], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![456, 676, 676, 676, 1116], 1⟩, ⟨![456, 676, 676, 778, 1014], 1⟩, ⟨![456, 672, 676, 782, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 5], ![0, 7, 1, 2, 3], ![0, 7, 1, 6, 2], ![0, 7, 8, 2, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 53⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨33360, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨38532, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨4260, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨16, by decide⟩],
    14134774938542652530044114327398457469334117799740395043326624891226030080⟩,
  ⟨⟨⟨![5094, 6728, 6744, 6784, 10650], 10⟩, [⟨![562, 672, 676, 676, 1014], 1⟩, ⟨![558, 676, 676, 676, 1014], 1⟩, ⟨![456, 676, 676, 676, 1116], 1⟩, ⟨![456, 672, 676, 680, 1116], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![558, 672, 672, 684, 1014], 1⟩, ⟨![566, 672, 672, 676, 1014], 1⟩, ⟨![464, 672, 672, 676, 1116], 1⟩, ⟨![460, 672, 676, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 6], ![0, 1, 3, 4, 6], ![0, 7, 8, 2, 4], ![0, 7, 1, 2, 4], ![0, 7, 1, 4, 6], ![0, 9, 2, 3, 4], ![0, 9, 8, 2, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩, ⟨53, 0⟩], ⟨74124, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2028⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 53⟩, ⟨0, 53⟩], ⟨0, 108396⟩⟩, [0, 1, 2], [6, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 104⟩, ⟨0, 53⟩], ⟨0, 108600⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨106, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩], ⟨113364, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 53⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨0, 4968⟩⟩, [3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩], ⟨44820, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2], [3, 1, 1, 1, 2, 2], [1, 1, 1, 2, 2], [4, 4, 5, 5], [6, 5, 5], [5, 5], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨24, by decide⟩],
    14134774938542652530044114327398457469334117799740395061755354566426099712⟩,
  ⟨⟨⟨![3204, 4708, 4720, 4744, 7824], 7⟩, [⟨![456, 672, 676, 676, 1120], 1⟩, ⟨![456, 676, 676, 676, 1116], 1⟩, ⟨![460, 672, 676, 676, 1116], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![464, 672, 672, 676, 1116], 1⟩, ⟨![456, 672, 676, 680, 1116], 1⟩, ⟨![456, 672, 672, 676, 1124], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 6, 1, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2028, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2484⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨27, by decide⟩],
    14134774938542652530044114327398413913191151919617071749229142547791609856⟩]

theorem w150D5Packet0241_fast : w150D5Packet0241.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0241_checked : w150D5Packet0241.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0241_fast

theorem w150D5Packet0241_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0241) 96745881600000000 25893888 = true := by decide +kernel


end Goldbach.DS7.Finite
