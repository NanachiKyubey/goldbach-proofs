import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part023
import Goldbach.DoubleSieve7Data150MassD6Part024
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0096Packet : ChamberPacket 5 :=
  ⟨⟨⟨![12626, 13010, 14442, 14640, 15238, 16444], 24⟩, [⟨![472, 472, 660, 660, 660, 676], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![480, 480, 644, 660, 660, 676], 1⟩, ⟨![558, 558, 566, 621, 621, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![558, 558, 600, 600, 600, 684], 1⟩, ⟨![558, 558, 570, 570, 660, 684], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![1674, 1674, 1808, 1808, 1808, 2028], 3⟩, ⟨![558, 558, 574, 574, 660, 676], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 2, 6, 7], ![0, 1, 8, 9, 2, 6], ![0, 1, 8, 9, 2, 10], ![0, 1, 9, 2, 3, 4], ![0, 1, 9, 2, 6, 4], ![0, 1, 9, 2, 3, 11], ![0, 1, 9, 2, 10, 11], ![0, 1, 9, 12, 3, 4], ![0, 1, 9, 12, 3, 11], ![0, 13, 14, 15, 1, 8], ![0, 13, 15, 1, 9, 12], ![0, 13, 15, 1, 8, 9], ![0, 13, 15, 16, 9, 12], ![0, 17, 1, 6, 4, 5], ![0, 17, 1, 6, 5, 7], ![0, 17, 1, 9, 6, 4], ![0, 17, 1, 9, 12, 4], ![0, 17, 1, 8, 6, 7], ![0, 17, 1, 8, 9, 6], ![0, 17, 13, 1, 9, 12], ![0, 17, 13, 1, 8, 9], ![0, 17, 13, 14, 1, 8], ![0, 17, 18, 1, 5, 7], ![0, 17, 18, 1, 8, 7], ![0, 17, 18, 14, 1, 8], ![0, 19, 1, 9, 10, 11], ![0, 19, 1, 9, 12, 11], ![0, 19, 1, 8, 9, 10], ![0, 19, 15, 1, 9, 12], ![0, 19, 15, 1, 8, 9], ![0, 19, 15, 16, 9, 12]], [
      ⟨⟨![⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 86⟩, ⟨0, 86⟩], ⟨0, 150336⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [0, 1, 2, 16, 17, 25], [3, 4, 5, 20, 21, 26]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 35⟩, ⟨0, 43⟩], ⟨0, 114036⟩⟩, [0, 1, 2, 16, 17], [6, 7, 8, 9, 10, 11, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 45⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 84600⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 43⟩], ⟨0, 75168⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 86⟩, ⟨0, 31⟩], ⟨0, 114036⟩⟩, [1, 16], [2, 17]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 49⟩], ⟨0, 131580⟩⟩, [3, 20], [4, 5, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 4⟩], ⟨0, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 43⟩], ⟨0, 127620⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨10725, 0⟩, ⟨10725, 0⟩, ⟨11739, 0⟩, ⟨8299, 0⟩, ⟨10707, 0⟩], ⟨30416100, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 195⟩, ⟨0, 195⟩, ⟨0, 195⟩, ⟨0, 175⟩, ⟨0, 189⟩], ⟨0, 553020⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 247⟩, ⟨0, 299⟩, ⟨0, 273⟩, ⟨0, 245⟩, ⟨0, 301⟩], ⟨0, 798252⟩⟩, [6, 7, 18], [10, 11, 19]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 10⟩, ⟨0, 20⟩, ⟨0, 13⟩], ⟨0, 42540⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨0, 4620⟩⟩, [8, 9, 28], [10, 11, 29]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 37⟩, ⟨0, 39⟩, ⟨0, 35⟩, ⟨0, 35⟩], ⟨0, 108756⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 90⟩, ⟨0, 0⟩, ⟨0, 82⟩, ⟨8, 0⟩, ⟨0, 55⟩], ⟨0, 127620⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩], ⟨127620, 0⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 41⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨0, 43020⟩⟩, [12, 13, 14, 15], [28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨82, 0⟩, ⟨0, 8⟩, ⟨55, 0⟩], ⟨127620, 0⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 31⟩, ⟨0, 55⟩], ⟨0, 127620⟩⟩, [13, 14], [15]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 69⟩, ⟨0, 55⟩, ⟨0, 67⟩, ⟨0, 67⟩], ⟨0, 184212⟩⟩, [16, 17, 18, 19, 20, 21], [22, 23, 24]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 82⟩, ⟨0, 0⟩, ⟨0, 86⟩, ⟨0, 31⟩], ⟨0, 114036⟩⟩, [16, 17, 18, 19, 20, 21], [25, 26, 27]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52452⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [28, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 0⟩⟩, [18, 19, 22, 28, 29], [20, 21, 23, 30]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 0⟩⟩, [22, 23], [24]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨49, 0⟩], ⟨131580, 0⟩⟩, [22, 23, 24], [25, 26, 27]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [25, 26], [27]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 13860⟩⟩, [28, 29, 30], [31, 32, 33]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩], ⟨4620, 0⟩⟩, [31], [32]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 13860⟩⟩, [31, 32], [33]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 7, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [9, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [10, 11, 11, 12, 12, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [11, 11, 12, 12, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [13, 14, 14, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [14, 14, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [15, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18], [19, 20, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18], [20, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18], [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18], [6, 2, 2, 1, 1, 21, 21, 21, 22, 22, 22, 23, 23, 23, 23, 23, 23], [2, 2, 1, 1, 21, 21, 21, 22, 22, 22, 23, 23, 23, 23, 23, 23], [12, 24, 24, 21, 21, 21, 22, 22, 22, 23, 23, 23, 23, 23, 23], [24, 24, 21, 21, 21, 22, 22, 22, 23, 23, 23, 23, 23, 23], [7, 21, 21, 21, 22, 22, 22, 23, 23, 23, 23, 23, 23], [21, 21, 21, 22, 22, 22, 23, 23, 23, 23, 23, 23], [24, 25, 26, 26, 26, 23, 23, 23, 23, 23, 23], [25, 26, 26, 26, 23, 23, 23, 23, 23, 23], [26, 26, 26, 23, 23, 23, 23, 23, 23], [1, 27, 23, 23, 23, 23, 23, 23], [27, 23, 23, 23, 23, 23, 23], [23, 23, 23, 23, 23, 23], [14, 24, 28, 28, 28], [24, 28, 28, 28], [28, 28, 28], [29, 30], [30], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0134 w150MassD6Chunk0134_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0134 w150MassD6Chunk0134_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0135 w150MassD6Chunk0135_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0135 w150MassD6Chunk0135_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0135 w150MassD6Chunk0135_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0135 w150MassD6Chunk0135_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0135 w150MassD6Chunk0135_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0136 w150MassD6Chunk0136_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0136 w150MassD6Chunk0136_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0136 w150MassD6Chunk0136_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0136 w150MassD6Chunk0136_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0136 w150MassD6Chunk0136_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0137 w150MassD6Chunk0137_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0137 w150MassD6Chunk0137_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0137 w150MassD6Chunk0137_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0137 w150MassD6Chunk0137_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0137 w150MassD6Chunk0137_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0138 w150MassD6Chunk0138_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0138 w150MassD6Chunk0138_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0138 w150MassD6Chunk0138_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0138 w150MassD6Chunk0138_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0138 w150MassD6Chunk0138_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0139 w150MassD6Chunk0139_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0139 w150MassD6Chunk0139_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0139 w150MassD6Chunk0139_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0139 w150MassD6Chunk0139_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0139 w150MassD6Chunk0139_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0139 w150MassD6Chunk0139_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0139 w150MassD6Chunk0139_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0140 w150MassD6Chunk0140_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0140 w150MassD6Chunk0140_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0140 w150MassD6Chunk0140_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0140 w150MassD6Chunk0140_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0140 w150MassD6Chunk0140_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558722242144119917990764919169246286639897737861458785097450531130813481387602531581952⟩

theorem w150D6Packet0096_misc : w150D6Packet0096Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0096_vertices01 : sliceAll w150D6Packet0096Packet.geometry.vertices (fastVertexTest w150D6Packet0096Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0096_vertices02 : sliceAll w150D6Packet0096Packet.geometry.vertices (fastVertexTest w150D6Packet0096Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0096_vertices03 : sliceAll w150D6Packet0096Packet.geometry.vertices (fastVertexTest w150D6Packet0096Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0096_vertices04 : sliceAll w150D6Packet0096Packet.geometry.vertices (fastVertexTest w150D6Packet0096Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0096_vertices05 : sliceAll w150D6Packet0096Packet.geometry.vertices (fastVertexTest w150D6Packet0096Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0096_vertices_all : sliceLedger w150D6Packet0096Packet.geometry.vertices (fastVertexTest w150D6Packet0096Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0096_vertices01, w150D6Packet0096_vertices02, w150D6Packet0096_vertices03, w150D6Packet0096_vertices04, w150D6Packet0096_vertices05] <;> decide

theorem w150D6Packet0096_vertices_all_standard : sliceLedger w150D6Packet0096Packet.geometry.vertices (w150D6Packet0096Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0096_vertices_all

theorem w150D6Packet0096_planes01 : sliceAll w150D6Packet0096Packet.geometry.planes (fun G => G.check w150D6Packet0096Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0096_planes02 : sliceAll w150D6Packet0096Packet.geometry.planes (fun G => G.check w150D6Packet0096Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0096_planes03 : sliceAll w150D6Packet0096Packet.geometry.planes (fun G => G.check w150D6Packet0096Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0096_planes04 : sliceAll w150D6Packet0096Packet.geometry.planes (fun G => G.check w150D6Packet0096Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0096_planes05 : sliceAll w150D6Packet0096Packet.geometry.planes (fun G => G.check w150D6Packet0096Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0096_planes06 : sliceAll w150D6Packet0096Packet.geometry.planes (fun G => G.check w150D6Packet0096Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0096_planes07 : sliceAll w150D6Packet0096Packet.geometry.planes (fun G => G.check w150D6Packet0096Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0096_planes08 : sliceAll w150D6Packet0096Packet.geometry.planes (fun G => G.check w150D6Packet0096Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0096_planes09 : sliceAll w150D6Packet0096Packet.geometry.planes (fun G => G.check w150D6Packet0096Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0096_planes10 : sliceAll w150D6Packet0096Packet.geometry.planes (fun G => G.check w150D6Packet0096Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0096_planes11 : sliceAll w150D6Packet0096Packet.geometry.planes (fun G => G.check w150D6Packet0096Packet.geometry) 30 1 = true := by
  decide +kernel

theorem w150D6Packet0096_planes_all : sliceLedger w150D6Packet0096Packet.geometry.planes (fun G => G.check w150D6Packet0096Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0096_planes01, w150D6Packet0096_planes02, w150D6Packet0096_planes03, w150D6Packet0096_planes04, w150D6Packet0096_planes05, w150D6Packet0096_planes06, w150D6Packet0096_planes07, w150D6Packet0096_planes08, w150D6Packet0096_planes09, w150D6Packet0096_planes10, w150D6Packet0096_planes11] <;> decide

theorem w150D6Packet0096_pairs01 : sliceAll (List.range w150D6Packet0096Packet.geometry.faces.length) w150D6Packet0096Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0096_pairs02 : sliceAll (List.range w150D6Packet0096Packet.geometry.faces.length) w150D6Packet0096Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0096_pairs03 : sliceAll (List.range w150D6Packet0096Packet.geometry.faces.length) w150D6Packet0096Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0096_pairs04 : sliceAll (List.range w150D6Packet0096Packet.geometry.faces.length) w150D6Packet0096Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0096_pairs05 : sliceAll (List.range w150D6Packet0096Packet.geometry.faces.length) w150D6Packet0096Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0096_pairs06 : sliceAll (List.range w150D6Packet0096Packet.geometry.faces.length) w150D6Packet0096Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0096_pairs07 : sliceAll (List.range w150D6Packet0096Packet.geometry.faces.length) w150D6Packet0096Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0096_pairs08 : sliceAll (List.range w150D6Packet0096Packet.geometry.faces.length) w150D6Packet0096Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0096_pairs09 : sliceAll (List.range w150D6Packet0096Packet.geometry.faces.length) w150D6Packet0096Packet.pairTests 32 2 = true := by
  decide +kernel

theorem w150D6Packet0096_pairs_all : sliceLedger (List.range w150D6Packet0096Packet.geometry.faces.length) w150D6Packet0096Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0096_pairs01, w150D6Packet0096_pairs02, w150D6Packet0096_pairs03, w150D6Packet0096_pairs04, w150D6Packet0096_pairs05, w150D6Packet0096_pairs06, w150D6Packet0096_pairs07, w150D6Packet0096_pairs08, w150D6Packet0096_pairs09] <;> decide

theorem w150D6Packet0096_volumes01 : sliceAll (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0096_volumes02 : sliceAll (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0096_volumes03 : sliceAll (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0096_volumes04 : sliceAll (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0096_volumes05 : sliceAll (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0096_volumes06 : sliceAll (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0096_volumes07 : sliceAll (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0096_volumes08 : sliceAll (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0096_volumes09 : sliceAll (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0096_volumes10 : sliceAll (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0096_volumes11 : sliceAll (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0096_volumes12 : sliceAll (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 1 = true := by
  decide +kernel

theorem w150D6Packet0096_volumes_all : sliceLedger (List.finRange w150D6Packet0096Packet.masses.length) (w150D6Packet0096Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0096_volumes01, w150D6Packet0096_volumes02, w150D6Packet0096_volumes03, w150D6Packet0096_volumes04, w150D6Packet0096_volumes05, w150D6Packet0096_volumes06, w150D6Packet0096_volumes07, w150D6Packet0096_volumes08, w150D6Packet0096_volumes09, w150D6Packet0096_volumes10, w150D6Packet0096_volumes11, w150D6Packet0096_volumes12] <;> decide

def w150D6Packet0096 : List (ChamberPacket 5) := [w150D6Packet0096Packet]

theorem w150D6Packet0096_checked : w150D6Packet0096.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0096_misc w150D6Packet0096_vertices_all_standard w150D6Packet0096_planes_all w150D6Packet0096_pairs_all w150D6Packet0096_volumes_all, rfl⟩

theorem w150D6Packet0096_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0096) 32651735040000000000000 1386507260800 = true := by decide +kernel


end Goldbach.DS7.Finite
