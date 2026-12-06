import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part030
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0247 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9318, 12128, 12674, 13358, 17322], 18⟩, [⟨![456, 676, 676, 786, 1006], 1⟩, ⟨![456, 676, 676, 778, 1014], 1⟩, ⟨![558, 676, 676, 676, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![558, 672, 678, 678, 1014], 1⟩, ⟨![456, 672, 676, 782, 1014], 1⟩, ⟨![456, 672, 729, 729, 1014], 1⟩, ⟨![456, 676, 727, 727, 1014], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 678, 678, 912], 1⟩, ⟨![456, 672, 676, 786, 1010], 1⟩, ⟨![456, 672, 780, 780, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩, ⟨![456, 672, 774, 786, 912], 1⟩, ⟨![456, 676, 778, 778, 912], 1⟩, ⟨![456, 676, 770, 786, 912], 1⟩, ⟨![550, 676, 676, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 1, 7, 2, 4], ![0, 1, 7, 6, 4], ![0, 8, 2, 3, 4], ![0, 8, 9, 3, 4], ![0, 8, 9, 10, 4], ![0, 11, 5, 3, 4], ![0, 11, 5, 6, 4], ![0, 11, 9, 3, 4], ![0, 11, 9, 10, 4], ![0, 11, 12, 6, 4], ![0, 11, 12, 10, 4], ![0, 11, 12, 9, 10], ![0, 11, 12, 13, 9], ![0, 11, 12, 14, 13], ![0, 15, 7, 2, 4], ![0, 15, 7, 6, 4], ![0, 15, 8, 2, 4], ![0, 15, 8, 10, 4], ![0, 15, 12, 6, 4], ![0, 15, 12, 10, 4], ![0, 15, 8, 9, 10], ![0, 15, 16, 17, 13], ![0, 15, 16, 14, 13], ![0, 15, 17, 8, 9], ![0, 15, 17, 13, 9], ![0, 15, 12, 9, 10], ![0, 15, 12, 13, 9], ![0, 15, 12, 14, 13]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 35388⟩⟩, [0, 3, 17], [1, 2, 4, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨2028, 0⟩⟩, [0, 5, 6, 7], [3, 4, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨134118, 0⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1242, 0⟩⟩, [0, 1, 2, 3, 4], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨59, 0⟩, ⟨51, 0⟩], ⟨142230, 0⟩⟩, [0, 1, 2, 3, 4], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2594, 0⟩⟩, [0, 1, 2, 3, 4], [23, 24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨34020, 0⟩⟩, [1, 8], [2, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨53, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨39444, 0⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 2601⟩, ⟨204, 0⟩, ⟨204, 0⟩], ⟨0, 1409868⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 53⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 32904⟩⟩, [5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨102, 0⟩, ⟨102, 0⟩, ⟨102, 0⟩], ⟨243156, 0⟩⟩, [5, 6, 7], [23, 24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨102, 0⟩, ⟨2907, 0⟩, ⟨102, 0⟩], ⟨2139336, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨98730, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨57, 0⟩, ⟨53, 0⟩], ⟨105270, 0⟩⟩, [8, 9], [12, 13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1918, 0⟩⟩, [8, 9], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨36960, 0⟩⟩, [8, 9, 10, 11, 12, 13, 14, 15, 16], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨49, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨36960, 0⟩⟩, [8, 9, 10, 11, 12, 13, 14, 15, 16], [23, 24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨0, 0⟩, ⟨2805, 0⟩, ⟨102, 0⟩], ⟨2000520, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨54, 0⟩, ⟨1, 0⟩], ⟨37290, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩, ⟨102, 0⟩], ⟨173292, 0⟩⟩, [10, 11], [14, 15, 16]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨52, 0⟩], ⟨67980, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨104, 0⟩], ⟨110880, 0⟩⟩, [12, 13], [14, 15, 16]⟩,
      ⟨⟨![⟨1378, 0⟩, ⟨0, 0⟩, ⟨153, 0⟩, ⟨2652, 0⟩], ⟨2816268, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩, ⟨1768, 0⟩], ⟨1482768, 0⟩⟩, [14], [16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨52, 0⟩], ⟨42900, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨55, 0⟩, ⟨8, 0⟩, ⟨102, 0⟩], ⟨172920, 0⟩⟩, [17, 18, 21], [19, 20, 22]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 2695⟩, ⟨16, 0⟩, ⟨204, 0⟩], ⟨0, 1600500⟩⟩, [17, 18, 19], [20, 21, 22]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨8, 0⟩, ⟨102, 0⟩], ⟨147840, 0⟩⟩, [17, 18, 19, 20, 21, 22], [23, 24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1375⟩, ⟨4, 0⟩, ⟨51, 0⟩], ⟨0, 886710⟩⟩, [19, 20], [21, 22]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨204, 0⟩, ⟨204, 0⟩, ⟨2601, 0⟩], ⟨2370354, 0⟩⟩, [23], [24, 25]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨102, 0⟩, ⟨8, 0⟩, ⟨102, 0⟩], ⟨179612, 0⟩⟩, [23], [26, 27]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 34932⟩⟩, [23], [28, 29, 30]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 34036⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 51⟩], ⟨0, 42790⟩⟩, [24, 25], [26, 27]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 98⟩, ⟨0, 4⟩, ⟨0, 51⟩], ⟨0, 110862⟩⟩, [24, 25], [28, 29, 30]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2703⟩, ⟨8, 0⟩, ⟨102, 0⟩], ⟨0, 1741648⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨0, 102⟩, ⟨0, 2499⟩, ⟨0, 8⟩, ⟨0, 102⟩], ⟨0, 1821416⟩⟩, [26, 27], [28, 29, 30]⟩,
      ⟨⟨![⟨2758, 0⟩, ⟨2805, 0⟩, ⟨408, 0⟩, ⟨5202, 0⟩], ⟨7518408, 0⟩⟩, [28], [29]⟩,
      ⟨⟨![⟨89, 0⟩, ⟨935, 0⟩, ⟨136, 0⟩, ⟨1734, 0⟩], ⟨2127504, 0⟩⟩, [28], [30]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨2695, 0⟩, ⟨392, 0⟩, ⟨4998, 0⟩], ⟨6065400, 0⟩⟩, [29], [30]⟩]⟩,
    [[0, 0, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 7, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [0, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1, 1, 1, 1, 1, 1, 10, 10, 10, 10, 10, 10, 10, 10], [11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1, 1, 1, 1, 1, 1, 10, 10, 10, 10, 10, 10, 10, 10], [9, 9, 9, 9, 9, 9, 9, 9, 9, 1, 1, 1, 1, 1, 1, 10, 10, 10, 10, 10, 10, 10, 10], [6, 12, 12, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16], [12, 12, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16], [17, 18, 18, 19, 19, 19, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16], [18, 18, 19, 19, 19, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16], [20, 21, 21, 21, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16], [21, 21, 21, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16], [22, 23, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16], [24, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16], [15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16], [0, 25, 25, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27], [25, 25, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27], [26, 28, 28, 27, 27, 27, 27, 27, 27, 27, 27], [28, 28, 27, 27, 27, 27, 27, 27, 27, 27], [25, 27, 27, 27, 27, 27, 27, 27, 27], [27, 27, 27, 27, 27, 27, 27, 27], [29, 29, 30, 30, 31, 31, 31], [32, 33, 33, 34, 34, 34], [33, 33, 34, 34, 34], [35, 36, 36, 36], [36, 36, 36], [37, 38], [39], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0176 w150MassD5Chunk0176_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0177 w150MassD5Chunk0177_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨4, by decide⟩],
    14134774938542650960768680480728353622672693758070437641637266307879534592⟩,
  ⟨⟨⟨![4876, 5384, 5412, 5420, 7708], 8⟩, [⟨![660, 672, 676, 676, 916], 1⟩, ⟨![562, 672, 676, 676, 1014], 1⟩, ⟨![558, 676, 676, 676, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![558, 672, 678, 678, 1014], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 678, 678, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨104544, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨70272, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨35136, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨8, by decide⟩],
    14134774938542650960768680480728353622672693758070437660065995983079604224⟩]

theorem w150D5Packet0247_fast : w150D5Packet0247.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0247_checked : w150D5Packet0247.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0247_fast

theorem w150D5Packet0247_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0247) 96745881600000000 1122643968 = true := by decide +kernel

def w150D5Packet0248 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4866, 6736, 6868, 7084, 10446], 10⟩, [⟨![456, 676, 676, 778, 1014], 1⟩, ⟨![558, 676, 676, 676, 1014], 1⟩, ⟨![456, 676, 676, 676, 1116], 1⟩, ⟨![456, 672, 676, 680, 1116], 1⟩, ⟨![456, 672, 678, 678, 1116], 1⟩, ⟨![558, 672, 678, 678, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![456, 676, 727, 727, 1014], 1⟩, ⟨![456, 672, 729, 729, 1014], 1⟩, ⟨![456, 672, 676, 782, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 4, 5], ![0, 1, 3, 6, 5], ![0, 7, 8, 4, 5], ![0, 7, 1, 2, 4], ![0, 7, 1, 4, 5], ![0, 9, 3, 4, 5], ![0, 9, 3, 6, 5], ![0, 9, 8, 4, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 29304⟩⟩, [0, 4], [1, 2, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨2028, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 30216⟩⟩, [0, 1, 2], [6, 7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨0, 100⟩, ⟨2, 0⟩], ⟨0, 98256⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨49, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨30216, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 34272⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 34020⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨52, 0⟩, ⟨1, 0⟩], ⟨36606, 0⟩⟩, [6, 7], [8]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2], [1, 1, 1, 2, 2, 2], [4, 4, 5, 5, 5], [0, 5, 5, 5], [5, 5, 5], [6, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨17, by decide⟩],
    14134774938542650960768680480728266510386761997823791017737763775217401856⟩,
  ⟨⟨⟨![4064, 5384, 5412, 5420, 8520], 8⟩, [⟨![562, 672, 676, 676, 1014], 1⟩, ⟨![460, 672, 676, 676, 1116], 1⟩, ⟨![456, 676, 676, 676, 1116], 1⟩, ⟨![456, 672, 676, 680, 1116], 1⟩, ⟨![456, 672, 678, 678, 1116], 1⟩, ⟨![558, 676, 676, 676, 1014], 1⟩, ⟨![558, 672, 676, 680, 1014], 1⟩, ⟨![558, 672, 678, 678, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 3, 6, 7], ![0, 5, 3, 4, 7], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨53, 0⟩, ⟨53, 0⟩, ⟨53, 0⟩], ⟨108396, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 53⟩], ⟨0, 5172⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 53⟩], ⟨0, 74124⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨21, by decide⟩],
    14134774938542650960768680480728266510386761997823791036166493450417471488⟩,
  ⟨⟨⟨![2284, 3364, 3382, 3386, 5584], 5⟩, [⟨![456, 672, 676, 676, 1120], 1⟩, ⟨![456, 676, 676, 676, 1116], 1⟩, ⟨![460, 672, 676, 676, 1116], 1⟩, ⟨![456, 672, 676, 680, 1116], 1⟩, ⟨![456, 672, 678, 678, 1116], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨22, by decide⟩],
    14134774938542650960768680480728222954243796117700467723640281431782981632⟩]

theorem w150D5Packet0248_fast : w150D5Packet0248.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0248_checked : w150D5Packet0248.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0248_fast

theorem w150D5Packet0248_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0248) 96745881600000000 216053760 = true := by decide +kernel

def w150D5Packet0249 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7148, 8088, 8368, 9670, 9926], 12⟩, [⟨![660, 676, 676, 794, 794], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![456, 676, 676, 896, 896], 1⟩, ⟨![460, 672, 676, 896, 896], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![660, 672, 676, 796, 796], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![660, 676, 676, 786, 802], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 2, 4, 6], ![0, 7, 2, 4, 6], ![0, 7, 8, 2, 6], ![0, 7, 8, 9, 6], ![0, 10, 1, 2, 5], ![0, 10, 1, 2, 6], ![0, 10, 11, 1, 6], ![0, 10, 11, 9, 6], ![0, 10, 8, 2, 6], ![0, 10, 8, 9, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨38532, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 2797⟩, ⟨0, 102⟩, ⟨0, 94⟩], ⟨0, 2029080⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 30216⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 31974⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 18⟩], ⟨0, 19056⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨558, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 18⟩], ⟨0, 25140⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 2569⟩, ⟨0, 94⟩, ⟨0, 188⟩], ⟨0, 1938900⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 47⟩, ⟨0, 94⟩], ⟨0, 95720⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 29100⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨0, 440⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [7, 8, 8, 9, 9], [8, 8, 9, 9], [9, 10, 10], [10, 10], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0178 w150MassD5Chunk0178_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨8, by decide⟩],
    14134774938542650960768657096702679001941593060592918071495466213208752128⟩,
  ⟨⟨⟨![5122, 6736, 7200, 8190, 8752], 10⟩, [⟨![566, 672, 676, 786, 900], 1⟩, ⟨![456, 676, 786, 786, 896], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![456, 676, 676, 896, 896], 1⟩, ⟨![460, 672, 676, 896, 896], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 2, 5], ![0, 1, 6, 7, 5], ![0, 1, 7, 4, 5], ![0, 8, 2, 3, 4], ![0, 8, 2, 4, 5], ![0, 8, 2, 5, 9], ![0, 1, 8, 3, 4]], [
      ⟨⟨![⟨0, 110⟩, ⟨0, 3135⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨0, 2163132⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨0, 3135⟩, ⟨4, 0⟩, ⟨0, 106⟩], ⟨0, 2249592⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 53⟩, ⟨0, 53⟩], ⟨0, 145576⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩, ⟨53, 0⟩], ⟨108396, 0⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨34036, 0⟩⟩, [0, 1, 2, 3, 4], [8]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 53⟩], ⟨0, 109968⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨35608, 0⟩⟩, [2, 3], [4]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨55, 0⟩], ⟨73008, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨53, 0⟩], ⟨71436, 0⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1352⟩⟩, [5, 6, 7], [8]⟩]⟩,
    [[0, 1, 1, 2, 3, 3, 3, 4], [1, 1, 2, 3, 3, 3, 4], [5, 6, 3, 3, 3, 4], [6, 3, 3, 3, 4], [3, 3, 3, 4], [7, 8, 9], [8, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0179 w150MassD5Chunk0179_checked ⟨17, by decide⟩],
    14134774938542650960768657096702679001941593060592993629359187729485660160⟩]

theorem w150D5Packet0249_fast : w150D5Packet0249.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0249_checked : w150D5Packet0249.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0249_fast

theorem w150D5Packet0249_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0249) 96745881600000000 1048952832 = true := by decide +kernel


end Goldbach.DS7.Finite
