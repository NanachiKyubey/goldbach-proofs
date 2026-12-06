import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part027
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0224 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3668, 5320, 5392, 7144, 7276], 8⟩, [⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![456, 668, 676, 888, 912], 1⟩, ⟨![456, 668, 676, 896, 904], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 672, 672, 888, 912], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 228⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨1800, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 888⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨42, by decide⟩],
    14134775043854944198601277641290549195415654150321627169328971447762157568⟩,
  ⟨⟨⟨![6848, 9328, 9440, 11510, 13274], 14⟩, [⟨![456, 672, 676, 786, 1010], 1⟩, ⟨![456, 672, 672, 888, 912], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![456, 668, 676, 786, 1014], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![456, 668, 676, 888, 912], 1⟩, ⟨![558, 672, 672, 786, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![456, 672, 676, 884, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 4, 6], ![0, 1, 3, 7, 6], ![0, 1, 5, 4, 6], ![0, 1, 5, 6, 8], ![0, 9, 1, 2, 3], ![0, 9, 1, 3, 7], ![0, 9, 10, 3, 7], ![0, 10, 3, 4, 6], ![0, 10, 3, 7, 6], ![0, 10, 11, 4, 6], ![0, 9, 1, 7, 6], ![0, 9, 1, 6, 8], ![0, 9, 11, 6, 8], ![0, 9, 11, 12, 8], ![0, 9, 11, 12, 13], ![0, 9, 12, 1, 8], ![0, 9, 10, 7, 6], ![0, 9, 10, 11, 6]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨34, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨82152, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨36048, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨93576, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨85, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨139680, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨102, 0⟩, ⟨4, 0⟩], ⟨48840, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨26880, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨25308, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨1356, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨38304, 0⟩⟩, [6, 7, 8], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 51⟩, ⟨2, 0⟩], ⟨0, 21480⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨4, 0⟩, ⟨159, 0⟩, ⟨0, 0⟩], ⟨112908, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨48468, 0⟩⟩, [9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨153, 0⟩, ⟨6, 0⟩], ⟨147840, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨102, 0⟩, ⟨2601, 0⟩, ⟨4, 0⟩], ⟨1876476, 0⟩⟩, [12, 13, 18], [14, 15, 16, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨71232, 0⟩⟩, [12, 13], [17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 12996⟩⟩, [12, 13], [18, 19]⟩,
      ⟨⟨![⟨306, 0⟩, ⟨2805, 0⟩, ⟨7803, 0⟩, ⟨110, 0⟩], ⟨7385784, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨935, 0⟩, ⟨2601, 0⟩, ⟨4, 0⟩], ⟨2436252, 0⟩⟩, [14], [16]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 35388⟩⟩, [14, 15, 16], [17]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 55⟩, ⟨0, 153⟩, ⟨0, 6⟩], ⟨0, 147840⟩⟩, [14, 15, 16], [18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨153, 0⟩, ⟨0, 0⟩], ⟨143124, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 935⟩, ⟨0, 102⟩, ⟨0, 102⟩], ⟨0, 779268⟩⟩, [17], [18, 19]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [6, 0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [8, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11], [9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11], [10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11], [12, 13, 14, 14, 14, 14, 14, 14, 14, 14], [13, 14, 14, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14, 14, 14], [15, 16, 16, 16, 17, 18, 18], [16, 16, 16, 17, 18, 18], [19, 20, 21, 22, 22], [23, 21, 22, 22], [21, 22, 22], [24, 24], [16], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0157 w150MassD5Chunk0157_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨8, by decide⟩],
    14134775043854944198601277641290374970843790619924813607246924183278452736⟩]

theorem w150D5Packet0224_fast : w150D5Packet0224.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0224_checked : w150D5Packet0224.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0224_fast

theorem w150D5Packet0224_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0224) 96745881600000000 143603712 = true := by decide +kernel

def w150D5Packet0225 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5512, 7960, 8088, 10084, 11556], 12⟩, [⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![456, 660, 676, 794, 1014], 1⟩, ⟨![456, 668, 676, 786, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 668, 676, 888, 912], 1⟩, ⟨![456, 660, 672, 798, 1014], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![456, 672, 672, 888, 912], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 4, 5], ![0, 1, 3, 5, 6], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 2, 3, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 9, 4, 5], ![0, 10, 9, 11, 5], ![0, 10, 3, 4, 5], ![0, 10, 3, 5, 6]], [
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨67668, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 2⟩], ⟨0, 39648⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 228⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨44412, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 888⟩⟩, [3, 6], [4, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨228, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨35772, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨24552, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨39648, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨2, 0⟩, ⟨0, 32⟩, ⟨2, 0⟩], ⟨0, 9720⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨888, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨4, 0⟩, ⟨106, 0⟩, ⟨4, 0⟩], ⟨56040, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [4, 7, 7, 8, 8], [7, 7, 8, 8], [9, 10, 10], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨20, by decide⟩],
    14134775043854944198601277641290374970843790629828333921529966382437892096⟩,
  ⟨⟨⟨![3668, 5300, 5392, 6308, 8132], 8⟩, [⟨![456, 660, 672, 786, 1026], 1⟩, ⟨![456, 660, 676, 786, 1022], 1⟩, ⟨![456, 668, 676, 786, 1014], 1⟩, ⟨![456, 660, 676, 794, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![456, 660, 672, 798, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨558, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨0, 102⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 888⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨24, by decide⟩],
    14134775043854944198601277641290287858557858869581687297630463849775759360⟩,
  ⟨⟨⟨![3668, 5300, 5392, 7210, 7230], 8⟩, [⟨![456, 660, 672, 906, 906], 1⟩, ⟨![456, 660, 676, 904, 904], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![456, 668, 676, 900, 900], 1⟩, ⟨![456, 660, 676, 900, 908], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 3828⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 4488⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 4944⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨28, by decide⟩],
    14134775043854944198601265949277450548192308520842946254452121034461020160⟩]

theorem w150D5Packet0225_fast : w150D5Packet0225.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0225_checked : w150D5Packet0225.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0225_fast

theorem w150D5Packet0225_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0225) 96745881600000000 12506112 = true := by decide +kernel

def w150D5Packet0226 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5112, 5328, 5980, 6148, 6232], 8⟩, [⟨![660, 660, 760, 760, 760], 1⟩, ⟨![660, 672, 756, 756, 756], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![660, 672, 741, 741, 786], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![660, 660, 708, 786, 786], 1⟩, ⟨![660, 660, 747, 747, 786], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨0, 25620⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨0, 24300⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 4⟩, ⟨0, 8⟩], ⟨0, 24300⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨32, by decide⟩],
    14134775043854942629325867178647600878346170715466749766627391124208091136⟩,
  ⟨⟨⟨![5112, 5328, 5868, 6036, 6456], 8⟩, [⟨![660, 660, 747, 747, 786], 1⟩, ⟨![660, 672, 741, 741, 786], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![660, 672, 696, 696, 876], 1⟩, ⟨![660, 660, 708, 786, 786], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![660, 660, 708, 708, 864], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 16848⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 16848⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 15528⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨36, by decide⟩],
    14134775043854942629325867178646903980058716633493576775431370862911029248⟩,
  ⟨⟨⟨![7584, 7992, 8436, 9096, 10092], 12⟩, [⟨![660, 660, 676, 786, 818], 1⟩, ⟨![660, 660, 708, 786, 786], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![660, 672, 696, 696, 876], 1⟩, ⟨![660, 660, 708, 708, 864], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![660, 660, 676, 708, 896], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 6, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 3], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 3], ![0, 10, 11, 2, 3], ![0, 10, 11, 9, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 11472⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨12792, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 708⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 8, 9]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 39⟩, ⟨0, 16⟩], ⟨0, 111540⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 2⟩], ⟨0, 14916⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 12792⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 0⟩], ⟨0, 13344⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 65⟩, ⟨39, 0⟩, ⟨0, 0⟩], ⟨19764, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 98964⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨32244, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [7, 2, 2, 8, 8], [2, 2, 8, 8], [6, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0158 w150MassD5Chunk0158_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0159 w150MassD5Chunk0159_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0159 w150MassD5Chunk0159_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0159 w150MassD5Chunk0159_checked ⟨2, by decide⟩],
    14134775043854942629325867178646903980058716638445336932572891962440417280⟩]

theorem w150D5Packet0226_fast : w150D5Packet0226.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0226_checked : w150D5Packet0226.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0226_fast

theorem w150D5Packet0226_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0226) 96745881600000000 1771932672 = true := by decide +kernel


end Goldbach.DS7.Finite
