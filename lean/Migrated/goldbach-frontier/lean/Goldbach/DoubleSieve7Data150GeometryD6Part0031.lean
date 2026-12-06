import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part006
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0031Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11106, 11382, 11688, 11901, 12579, 13344], 20⟩, [⟨![558, 558, 608, 608, 608, 660], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![528, 600, 600, 600, 600, 672], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![564, 564, 564, 618, 618, 672], 1⟩, ⟨![570, 570, 570, 615, 615, 660], 1⟩, ⟨![540, 600, 600, 600, 600, 660], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![558, 558, 570, 621, 621, 672], 1⟩, ⟨![558, 558, 582, 621, 621, 660], 1⟩, ⟨![532, 584, 608, 608, 608, 660], 1⟩, ⟨![558, 558, 576, 576, 660, 672], 1⟩, ⟨![564, 564, 570, 570, 660, 672], 1⟩, ⟨![558, 558, 604, 604, 604, 672], 1⟩, ⟨![564, 564, 600, 600, 600, 672], 1⟩, ⟨![570, 570, 600, 600, 600, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 3, 6], ![0, 1, 2, 7, 8, 3], ![0, 1, 3, 4, 9, 10], ![0, 1, 3, 4, 5, 10], ![0, 1, 3, 11, 9, 10], ![0, 1, 3, 11, 12, 9], ![0, 1, 3, 6, 4, 9], ![0, 1, 3, 6, 12, 9], ![0, 1, 7, 13, 11, 12], ![0, 1, 7, 13, 14, 11], ![0, 1, 7, 3, 11, 12], ![0, 1, 7, 3, 6, 12], ![0, 1, 7, 8, 14, 11], ![0, 1, 7, 8, 3, 11], ![0, 15, 1, 2, 4, 5], ![0, 15, 1, 4, 9, 10], ![0, 15, 1, 4, 5, 10], ![0, 15, 16, 2, 4, 5], ![0, 17, 3, 4, 9, 10], ![0, 17, 3, 4, 5, 10], ![0, 17, 3, 11, 9, 10], ![0, 17, 3, 11, 12, 9], ![0, 17, 3, 6, 4, 9], ![0, 17, 3, 6, 12, 9], ![0, 17, 18, 3, 4, 5], ![0, 17, 18, 3, 6, 4], ![0, 17, 18, 16, 4, 5], ![0, 17, 15, 4, 9, 10], ![0, 17, 15, 4, 5, 10], ![0, 17, 15, 16, 4, 5], ![0, 19, 2, 3, 4, 5], ![0, 19, 2, 3, 6, 4], ![0, 19, 2, 7, 3, 6], ![0, 19, 2, 7, 8, 3], ![0, 19, 18, 3, 4, 5], ![0, 19, 18, 3, 6, 4], ![0, 19, 18, 16, 4, 5], ![0, 19, 16, 2, 4, 5]], [
      ⟨⟨![⟨5, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩, ⟨6, 0⟩], ⟨17640, 0⟩⟩, [0, 4, 5, 32], [1, 8, 9, 33]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨21, 0⟩, ⟨14, 0⟩, ⟨22, 0⟩, ⟨18, 0⟩], ⟨52920, 0⟩⟩, [0, 1, 32, 33], [2, 3, 34, 35]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨12, 0⟩, ⟨13, 0⟩, ⟨29, 0⟩, ⟨21, 0⟩], ⟨45000, 0⟩⟩, [0, 1, 2, 3], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2940⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 32, 33, 34, 35], [16, 17, 18, 19, 39]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 19⟩, ⟨0, 13⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 48864⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 25⟩, ⟨0, 25⟩], ⟨0, 45000⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨7, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨17640, 0⟩⟩, [2, 34], [3, 35]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨0, 7⟩, ⟨0, 1⟩], ⟨2640, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨0, 2640⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩], ⟨48864, 0⟩⟩, [4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩, ⟨17, 0⟩], ⟨48864, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨6696, 0⟩⟩, [6, 7, 22, 23], [8, 9, 24, 25]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩], ⟨0, 3864⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨20, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨49980, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 25⟩, ⟨0, 26⟩, ⟨0, 42⟩, ⟨0, 34⟩], ⟨0, 83220⟩⟩, [10, 11, 14], [12, 13, 15]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨8, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨16740, 0⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 163⟩, ⟨0, 156⟩, ⟨0, 252⟩, ⟨0, 204⟩], ⟨0, 499320⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨195, 0⟩, ⟨285, 0⟩, ⟨247, 0⟩, ⟨263, 0⟩, ⟨255, 0⟩], ⟨732960, 0⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 1116⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 39⟩, ⟨0, 32⟩], ⟨0, 65580⟩⟩, [16, 17, 18], [19]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 16⟩], ⟨0, 40044⟩⟩, [16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 19⟩], ⟨0, 27360⟩⟩, [16, 17, 18, 19], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [17, 29], [18, 30]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨35, 0⟩, ⟨49, 0⟩, ⟨0, 50⟩, ⟨1, 0⟩], ⟨46872, 0⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 98⟩, ⟨0, 70⟩, ⟨0, 13⟩, ⟨15, 0⟩, ⟨0, 2⟩], ⟨0, 93744⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨5, 0⟩, ⟨0, 78⟩, ⟨90, 0⟩, ⟨0, 12⟩], ⟨6696, 0⟩⟩, [20, 21], [24, 25]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨20088, 0⟩⟩, [20, 21, 22, 23, 24, 25], [26, 27, 28]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 15⟩, ⟨13, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 1116⟩⟩, [20, 21, 22, 23, 24, 25], [29, 30, 31]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨15, 0⟩, ⟨0, 2⟩], ⟨0, 0⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 273⟩, ⟨0, 195⟩, ⟨0, 52⟩, ⟨60, 0⟩, ⟨0, 8⟩], ⟨0, 261144⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨8, 0⟩, ⟨0, 1⟩], ⟨0, 0⟩⟩, [26, 36], [27, 37]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨14, 0⟩, ⟨0, 16⟩, ⟨2, 0⟩], ⟨0, 0⟩⟩, [26, 27, 36, 37], [28, 38]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨0, 16740⟩⟩, [26, 27, 28], [29, 30, 31]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [29, 30], [31]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 21⟩, ⟨0, 14⟩, ⟨0, 20⟩, ⟨0, 20⟩], ⟨0, 52920⟩⟩, [32, 33, 34, 35], [36, 37, 38]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩], ⟨44100, 0⟩⟩, [36, 37, 38], [39]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [7, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [8, 9, 9, 0, 0, 10, 10, 10, 10, 10, 10, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 0, 0, 10, 10, 10, 10, 10, 10, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [11, 12, 12, 10, 10, 10, 10, 10, 10, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [12, 12, 10, 10, 10, 10, 10, 10, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [13, 10, 10, 10, 10, 10, 10, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [10, 10, 10, 10, 10, 10, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [14, 15, 15, 16, 16, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [15, 15, 16, 16, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [17, 18, 18, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [18, 18, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [15, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [19, 19, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22], [23, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22], [20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22], [21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22], [24, 25, 25, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29], [25, 25, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29], [30, 12, 12, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29], [12, 12, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29], [31, 27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29], [27, 27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 29], [32, 33, 34, 34, 34, 29, 29, 29, 29, 29, 29, 29, 29], [33, 34, 34, 34, 29, 29, 29, 29, 29, 29, 29, 29], [34, 34, 34, 29, 29, 29, 29, 29, 29, 29, 29], [23, 35, 29, 29, 29, 29, 29, 29, 29, 29], [35, 29, 29, 29, 29, 29, 29, 29, 29], [29, 29, 29, 29, 29, 29, 29, 29], [0, 1, 1, 36, 36, 36, 4], [1, 1, 36, 36, 36, 4], [7, 36, 36, 36, 4], [36, 36, 36, 4], [32, 33, 37], [33, 37], [37], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0034 w150MassD6Chunk0034_checked ⟨28, by decide⟩],
    161390602950985728260060282036213558723664997311582708641894817345281748159067383772442746753010176126709821038900805632⟩

theorem w150D6Packet0031_misc : w150D6Packet0031Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0031_vertices01 : sliceAll w150D6Packet0031Packet.geometry.vertices (fastVertexTest w150D6Packet0031Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0031_vertices02 : sliceAll w150D6Packet0031Packet.geometry.vertices (fastVertexTest w150D6Packet0031Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0031_vertices03 : sliceAll w150D6Packet0031Packet.geometry.vertices (fastVertexTest w150D6Packet0031Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0031_vertices04 : sliceAll w150D6Packet0031Packet.geometry.vertices (fastVertexTest w150D6Packet0031Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0031_vertices05 : sliceAll w150D6Packet0031Packet.geometry.vertices (fastVertexTest w150D6Packet0031Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0031_vertices_all : sliceLedger w150D6Packet0031Packet.geometry.vertices (fastVertexTest w150D6Packet0031Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0031_vertices01, w150D6Packet0031_vertices02, w150D6Packet0031_vertices03, w150D6Packet0031_vertices04, w150D6Packet0031_vertices05] <;> decide

theorem w150D6Packet0031_vertices_all_standard : sliceLedger w150D6Packet0031Packet.geometry.vertices (w150D6Packet0031Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0031_vertices_all

theorem w150D6Packet0031_planes01 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0031_planes02 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0031_planes03 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0031_planes04 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0031_planes05 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0031_planes06 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0031_planes07 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0031_planes08 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0031_planes09 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0031_planes10 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0031_planes11 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0031_planes12 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0031_planes13 : sliceAll w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 36 2 = true := by
  decide +kernel

theorem w150D6Packet0031_planes_all : sliceLedger w150D6Packet0031Packet.geometry.planes (fun G => G.check w150D6Packet0031Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0031_planes01, w150D6Packet0031_planes02, w150D6Packet0031_planes03, w150D6Packet0031_planes04, w150D6Packet0031_planes05, w150D6Packet0031_planes06, w150D6Packet0031_planes07, w150D6Packet0031_planes08, w150D6Packet0031_planes09, w150D6Packet0031_planes10, w150D6Packet0031_planes11, w150D6Packet0031_planes12, w150D6Packet0031_planes13] <;> decide

theorem w150D6Packet0031_pairs01 : sliceAll (List.range w150D6Packet0031Packet.geometry.faces.length) w150D6Packet0031Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0031_pairs02 : sliceAll (List.range w150D6Packet0031Packet.geometry.faces.length) w150D6Packet0031Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0031_pairs03 : sliceAll (List.range w150D6Packet0031Packet.geometry.faces.length) w150D6Packet0031Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0031_pairs04 : sliceAll (List.range w150D6Packet0031Packet.geometry.faces.length) w150D6Packet0031Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0031_pairs05 : sliceAll (List.range w150D6Packet0031Packet.geometry.faces.length) w150D6Packet0031Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0031_pairs06 : sliceAll (List.range w150D6Packet0031Packet.geometry.faces.length) w150D6Packet0031Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0031_pairs07 : sliceAll (List.range w150D6Packet0031Packet.geometry.faces.length) w150D6Packet0031Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0031_pairs08 : sliceAll (List.range w150D6Packet0031Packet.geometry.faces.length) w150D6Packet0031Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0031_pairs09 : sliceAll (List.range w150D6Packet0031Packet.geometry.faces.length) w150D6Packet0031Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0031_pairs10 : sliceAll (List.range w150D6Packet0031Packet.geometry.faces.length) w150D6Packet0031Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0031_pairs_all : sliceLedger (List.range w150D6Packet0031Packet.geometry.faces.length) w150D6Packet0031Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0031_pairs01, w150D6Packet0031_pairs02, w150D6Packet0031_pairs03, w150D6Packet0031_pairs04, w150D6Packet0031_pairs05, w150D6Packet0031_pairs06, w150D6Packet0031_pairs07, w150D6Packet0031_pairs08, w150D6Packet0031_pairs09, w150D6Packet0031_pairs10] <;> decide

theorem w150D6Packet0031_volumes01 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0031_volumes02 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0031_volumes03 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0031_volumes04 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0031_volumes05 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0031_volumes06 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0031_volumes07 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0031_volumes08 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0031_volumes09 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0031_volumes10 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0031_volumes11 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0031_volumes12 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0031_volumes13 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0031_volumes14 : sliceAll (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 1 = true := by
  decide +kernel

theorem w150D6Packet0031_volumes_all : sliceLedger (List.finRange w150D6Packet0031Packet.masses.length) (w150D6Packet0031Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0031_volumes01, w150D6Packet0031_volumes02, w150D6Packet0031_volumes03, w150D6Packet0031_volumes04, w150D6Packet0031_volumes05, w150D6Packet0031_volumes06, w150D6Packet0031_volumes07, w150D6Packet0031_volumes08, w150D6Packet0031_volumes09, w150D6Packet0031_volumes10, w150D6Packet0031_volumes11, w150D6Packet0031_volumes12, w150D6Packet0031_volumes13, w150D6Packet0031_volumes14] <;> decide

def w150D6Packet0031 : List (ChamberPacket 5) := [w150D6Packet0031Packet]

theorem w150D6Packet0031_checked : w150D6Packet0031.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0031_misc w150D6Packet0031_vertices_all_standard w150D6Packet0031_planes_all w150D6Packet0031_pairs_all w150D6Packet0031_volumes_all, rfl⟩

theorem w150D6Packet0031_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0031) 32651735040000000000000 88937222400 = true := by decide +kernel


end Goldbach.DS7.Finite
