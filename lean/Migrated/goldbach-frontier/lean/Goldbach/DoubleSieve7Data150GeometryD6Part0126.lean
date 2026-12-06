import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part029
import Goldbach.DoubleSieve7Data150MassD6Part030
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0126Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10205, 11342, 11825, 12322, 12658, 17248], 21⟩, [⟨![534, 558, 558, 582, 582, 786], 1⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![456, 558, 558, 564, 564, 900], 1⟩, ⟨![990, 1077, 1077, 1242, 1242, 1572], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 6, 3, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 9, 7, 5], ![0, 10, 8, 6, 3, 5], ![0, 10, 8, 6, 7, 5], ![0, 10, 8, 9, 7, 5], ![0, 10, 11, 9, 7, 5], ![0, 10, 11, 12, 7, 5], ![0, 10, 11, 12, 13, 5], ![0, 10, 11, 14, 12, 13], ![0, 10, 11, 14, 13, 15], ![0, 10, 16, 8, 6, 3], ![0, 10, 17, 11, 14, 15], ![0, 18, 1, 2, 4, 5], ![0, 18, 1, 2, 7, 5], ![0, 18, 1, 9, 7, 5], ![0, 18, 19, 1, 2, 4], ![0, 18, 12, 2, 4, 5], ![0, 18, 12, 2, 7, 5], ![0, 18, 12, 19, 2, 4], ![0, 18, 12, 19, 4, 5], ![0, 18, 12, 19, 13, 5], ![0, 18, 11, 9, 7, 5], ![0, 18, 11, 12, 7, 5], ![0, 18, 11, 12, 13, 5], ![0, 18, 11, 14, 12, 13], ![0, 18, 11, 14, 13, 15], ![0, 17, 18, 11, 14, 15]], [
      ⟨⟨![⟨0, 21⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 45144⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 25⟩], ⟨0, 45144⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 21708⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3372⟩⟩, [0, 1, 2, 3, 4, 5], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 32⟩], ⟨0, 69300⟩⟩, [0, 1, 2, 3, 4, 5], [30]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 37746⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 37746⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 105⟩, ⟨0, 12⟩, ⟨0, 57⟩, ⟨0, 20⟩, ⟨0, 85⟩], ⟨0, 155682⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 2⟩, ⟨0, 33⟩], ⟨0, 51894⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 38⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 49104⟩⟩, [6, 7, 8], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨8, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩], ⟨37386, 0⟩⟩, [6, 7, 8], [14]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨10, 0⟩, ⟨0, 12⟩, ⟨5, 0⟩, ⟨0, 12⟩], ⟨0, 8928⟩⟩, [6, 7, 8], [15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨8220, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨15, 0⟩, ⟨0, 4⟩, ⟨15, 0⟩, ⟨0, 4⟩], ⟨10404, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [30]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 64⟩, ⟨0, 304⟩, ⟨0, 32⟩, ⟨17, 0⟩], ⟨0, 222084⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨145, 0⟩, ⟨0, 191⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 49104⟩⟩, [9], [12, 13]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨8, 0⟩, ⟨21, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩], ⟨39618, 0⟩⟩, [9, 10, 11, 12, 13], [14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨30, 0⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 17⟩], ⟨13392, 0⟩⟩, [9, 10, 11, 12, 13], [15]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 64⟩, ⟨0, 304⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 222084⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨8, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1116⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨16, 0⟩, ⟨0, 16⟩, ⟨15, 0⟩, ⟨0, 17⟩], ⟨0, 2232⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1674⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨12834, 0⟩⟩, [16, 20], [17, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨12834, 0⟩⟩, [16, 17], [18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [16, 17, 18, 20, 21], [19, 22]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 16⟩, ⟨0, 32⟩, ⟨0, 16⟩, ⟨3, 0⟩], ⟨0, 32748⟩⟩, [16, 17, 18], [20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨0, 184⟩, ⟨50, 0⟩, ⟨0, 260⟩, ⟨0, 13⟩], ⟨0, 200016⟩⟩, [16, 17, 18], [25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 5232⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [30]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨3, 0⟩], ⟨0, 23820⟩⟩, [19], [20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨0, 184⟩, ⟨63, 0⟩, ⟨0, 260⟩, ⟨0, 13⟩], ⟨0, 192762⟩⟩, [19], [25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 272⟩, ⟨0, 544⟩, ⟨0, 208⟩, ⟨0, 13⟩], ⟨0, 556716⟩⟩, [20, 21], [23, 24]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 144⟩, ⟨64, 0⟩, ⟨0, 208⟩, ⟨0, 13⟩], ⟨0, 146028⟩⟩, [20, 21, 22, 23, 24], [25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 272⟩, ⟨0, 272⟩, ⟨0, 208⟩, ⟨0, 13⟩], ⟨0, 404940⟩⟩, [22], [23, 24]⟩,
      ⟨⟨![⟨1173, 0⟩, ⟨0, 5168⟩, ⟨0, 7344⟩, ⟨0, 4784⟩, ⟨0, 299⟩], ⟨0, 9313620⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨0, 176⟩, ⟨0, 176⟩, ⟨0, 208⟩, ⟨13, 0⟩], ⟨0, 285876⟩⟩, [25], [26, 27]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨0, 67⟩, ⟨0, 67⟩, ⟨0, 260⟩, ⟨0, 13⟩], ⟨0, 200016⟩⟩, [25], [28, 29]⟩,
      ⟨⟨![⟨765, 0⟩, ⟨0, 2992⟩, ⟨0, 2992⟩, ⟨0, 3120⟩, ⟨0, 195⟩], ⟨0, 4859892⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 40⟩, ⟨0, 40⟩, ⟨0, 208⟩, ⟨0, 13⟩], ⟨0, 146028⟩⟩, [26, 27], [28, 29]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨0, 80⟩, ⟨0, 80⟩, ⟨0, 221⟩, ⟨0, 221⟩], ⟨0, 292056⟩⟩, [28], [29]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4], [5, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4], [6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4], [7, 8, 9, 9, 9, 9, 9, 10, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13], [8, 9, 9, 9, 9, 9, 10, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13], [9, 9, 9, 9, 9, 10, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13], [14, 14, 15, 15, 16, 17, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13], [18, 19, 19, 16, 17, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13], [19, 19, 16, 17, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13], [20, 16, 17, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13], [16, 17, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13], [21, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13], [22, 23, 24, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 27], [23, 24, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 27], [24, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 27], [28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 27], [22, 24, 30, 30, 31, 31, 31, 31, 31, 27], [24, 30, 30, 31, 31, 31, 31, 31, 27], [32, 32, 31, 31, 31, 31, 31, 27], [33, 31, 31, 31, 31, 31, 27], [31, 31, 31, 31, 31, 27], [34, 34, 35, 35, 27], [36, 37, 37, 27], [37, 37, 27], [38, 27], [27], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0174 w150MassD6Chunk0174_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0175 w150MassD6Chunk0175_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0175 w150MassD6Chunk0175_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0175 w150MassD6Chunk0175_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0175 w150MassD6Chunk0175_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0175 w150MassD6Chunk0175_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0175 w150MassD6Chunk0175_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0175 w150MassD6Chunk0175_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0175 w150MassD6Chunk0175_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0175 w150MassD6Chunk0175_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0175 w150MassD6Chunk0175_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0175 w150MassD6Chunk0175_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0176 w150MassD6Chunk0176_checked ⟨8, by decide⟩],
    161390602950985728260060282036213558722005001921163633802094574202539479452392498133234687087055784762860518961930305536⟩

theorem w150D6Packet0126_misc : w150D6Packet0126Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0126_vertices01 : sliceAll w150D6Packet0126Packet.geometry.vertices (fastVertexTest w150D6Packet0126Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0126_vertices02 : sliceAll w150D6Packet0126Packet.geometry.vertices (fastVertexTest w150D6Packet0126Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0126_vertices03 : sliceAll w150D6Packet0126Packet.geometry.vertices (fastVertexTest w150D6Packet0126Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0126_vertices04 : sliceAll w150D6Packet0126Packet.geometry.vertices (fastVertexTest w150D6Packet0126Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0126_vertices05 : sliceAll w150D6Packet0126Packet.geometry.vertices (fastVertexTest w150D6Packet0126Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0126_vertices_all : sliceLedger w150D6Packet0126Packet.geometry.vertices (fastVertexTest w150D6Packet0126Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0126_vertices01, w150D6Packet0126_vertices02, w150D6Packet0126_vertices03, w150D6Packet0126_vertices04, w150D6Packet0126_vertices05] <;> decide

theorem w150D6Packet0126_vertices_all_standard : sliceLedger w150D6Packet0126Packet.geometry.vertices (w150D6Packet0126Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0126_vertices_all

theorem w150D6Packet0126_planes01 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0126_planes02 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0126_planes03 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0126_planes04 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0126_planes05 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0126_planes06 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0126_planes07 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0126_planes08 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0126_planes09 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0126_planes10 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0126_planes11 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0126_planes12 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0126_planes13 : sliceAll w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0126_planes_all : sliceLedger w150D6Packet0126Packet.geometry.planes (fun G => G.check w150D6Packet0126Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0126_planes01, w150D6Packet0126_planes02, w150D6Packet0126_planes03, w150D6Packet0126_planes04, w150D6Packet0126_planes05, w150D6Packet0126_planes06, w150D6Packet0126_planes07, w150D6Packet0126_planes08, w150D6Packet0126_planes09, w150D6Packet0126_planes10, w150D6Packet0126_planes11, w150D6Packet0126_planes12, w150D6Packet0126_planes13] <;> decide

theorem w150D6Packet0126_pairs01 : sliceAll (List.range w150D6Packet0126Packet.geometry.faces.length) w150D6Packet0126Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0126_pairs02 : sliceAll (List.range w150D6Packet0126Packet.geometry.faces.length) w150D6Packet0126Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0126_pairs03 : sliceAll (List.range w150D6Packet0126Packet.geometry.faces.length) w150D6Packet0126Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0126_pairs04 : sliceAll (List.range w150D6Packet0126Packet.geometry.faces.length) w150D6Packet0126Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0126_pairs05 : sliceAll (List.range w150D6Packet0126Packet.geometry.faces.length) w150D6Packet0126Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0126_pairs06 : sliceAll (List.range w150D6Packet0126Packet.geometry.faces.length) w150D6Packet0126Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0126_pairs07 : sliceAll (List.range w150D6Packet0126Packet.geometry.faces.length) w150D6Packet0126Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0126_pairs08 : sliceAll (List.range w150D6Packet0126Packet.geometry.faces.length) w150D6Packet0126Packet.pairTests 28 3 = true := by
  decide +kernel

theorem w150D6Packet0126_pairs_all : sliceLedger (List.range w150D6Packet0126Packet.geometry.faces.length) w150D6Packet0126Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0126_pairs01, w150D6Packet0126_pairs02, w150D6Packet0126_pairs03, w150D6Packet0126_pairs04, w150D6Packet0126_pairs05, w150D6Packet0126_pairs06, w150D6Packet0126_pairs07, w150D6Packet0126_pairs08] <;> decide

theorem w150D6Packet0126_volumes01 : sliceAll (List.finRange w150D6Packet0126Packet.masses.length) (w150D6Packet0126Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0126_volumes02 : sliceAll (List.finRange w150D6Packet0126Packet.masses.length) (w150D6Packet0126Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0126_volumes03 : sliceAll (List.finRange w150D6Packet0126Packet.masses.length) (w150D6Packet0126Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0126_volumes04 : sliceAll (List.finRange w150D6Packet0126Packet.masses.length) (w150D6Packet0126Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0126_volumes05 : sliceAll (List.finRange w150D6Packet0126Packet.masses.length) (w150D6Packet0126Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0126_volumes06 : sliceAll (List.finRange w150D6Packet0126Packet.masses.length) (w150D6Packet0126Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0126_volumes07 : sliceAll (List.finRange w150D6Packet0126Packet.masses.length) (w150D6Packet0126Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0126_volumes08 : sliceAll (List.finRange w150D6Packet0126Packet.masses.length) (w150D6Packet0126Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0126_volumes09 : sliceAll (List.finRange w150D6Packet0126Packet.masses.length) (w150D6Packet0126Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0126_volumes10 : sliceAll (List.finRange w150D6Packet0126Packet.masses.length) (w150D6Packet0126Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0126_volumes11 : sliceAll (List.finRange w150D6Packet0126Packet.masses.length) (w150D6Packet0126Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 1 = true := by
  decide +kernel

theorem w150D6Packet0126_volumes_all : sliceLedger (List.finRange w150D6Packet0126Packet.masses.length) (w150D6Packet0126Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0126_volumes01, w150D6Packet0126_volumes02, w150D6Packet0126_volumes03, w150D6Packet0126_volumes04, w150D6Packet0126_volumes05, w150D6Packet0126_volumes06, w150D6Packet0126_volumes07, w150D6Packet0126_volumes08, w150D6Packet0126_volumes09, w150D6Packet0126_volumes10, w150D6Packet0126_volumes11] <;> decide

def w150D6Packet0126 : List (ChamberPacket 5) := [w150D6Packet0126Packet]

theorem w150D6Packet0126_checked : w150D6Packet0126.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0126_misc w150D6Packet0126_vertices_all_standard w150D6Packet0126_planes_all w150D6Packet0126_pairs_all w150D6Packet0126_volumes_all, rfl⟩

theorem w150D6Packet0126_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0126) 32651735040000000000000 2061511762500 = true := by decide +kernel


end Goldbach.DS7.Finite
