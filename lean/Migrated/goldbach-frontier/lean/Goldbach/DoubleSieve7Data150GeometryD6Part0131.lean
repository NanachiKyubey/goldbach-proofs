import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part031
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0131Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9976, 10132, 10279, 11715, 12799, 17099], 20⟩, [⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![524, 524, 524, 524, 660, 844], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![507, 507, 558, 558, 660, 810], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![524, 524, 524, 524, 604, 900], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![462, 462, 462, 654, 660, 900], 1⟩, ⟨![524, 524, 524, 582, 660, 786], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 3, 7, 6], ![0, 1, 2, 7, 8, 6], ![0, 1, 3, 4, 5, 9], ![0, 1, 3, 4, 9, 10], ![0, 1, 3, 6, 4, 10], ![0, 1, 3, 7, 11, 9], ![0, 1, 3, 7, 9, 10], ![0, 1, 3, 7, 6, 10], ![0, 12, 1, 2, 6, 4], ![0, 12, 1, 2, 8, 6], ![0, 12, 1, 6, 4, 10], ![0, 12, 13, 2, 6, 4], ![0, 12, 13, 2, 8, 6], ![0, 12, 13, 14, 2, 4], ![0, 15, 1, 7, 8, 6], ![0, 15, 1, 7, 11, 9], ![0, 15, 1, 7, 9, 10], ![0, 15, 1, 7, 6, 10], ![0, 15, 13, 7, 8, 6], ![0, 15, 12, 1, 8, 6], ![0, 15, 12, 1, 6, 10], ![0, 15, 12, 13, 8, 6], ![0, 16, 2, 3, 4, 5], ![0, 16, 2, 3, 6, 4], ![0, 16, 2, 3, 7, 6], ![0, 16, 2, 7, 8, 6], ![0, 16, 17, 2, 4, 5], ![0, 16, 17, 14, 2, 4], ![0, 16, 17, 18, 2, 5], ![0, 16, 17, 18, 19, 5], ![0, 16, 13, 7, 8, 6], ![0, 16, 13, 2, 6, 4], ![0, 16, 13, 2, 8, 6], ![0, 16, 13, 14, 2, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [0, 4, 5, 24], [1, 6, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨30, 0⟩, ⟨0, 30⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 11220⟩⟩, [0, 24], [2, 26]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨30, 0⟩, ⟨0, 16⟩, ⟨14, 0⟩, ⟨0, 17⟩], ⟨4404, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨289, 0⟩, ⟨0, 341⟩, ⟨0, 21⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 40872⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 18, 19], [10, 11, 12, 13, 14, 15, 21, 22, 23]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 21⟩, ⟨17, 0⟩, ⟨0, 21⟩], ⟨3036, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨21, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨40872, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨16, 0⟩, ⟨0, 16⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 1980⟩⟩, [1, 25], [2, 26]⟩,
      ⟨⟨![⟨289, 0⟩, ⟨289, 0⟩, ⟨0, 651⟩, ⟨0, 5⟩, ⟨0, 630⟩], ⟨0, 456672⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨289, 0⟩, ⟨289, 0⟩, ⟨0, 651⟩, ⟨0, 5⟩, ⟨0, 357⟩], ⟨0, 276492⟩⟩, [4, 5], [7, 8, 9]⟩,
      ⟨⟨![⟨289, 0⟩, ⟨0, 5⟩, ⟨0, 357⟩, ⟨0, 5⟩, ⟨0, 63⟩], ⟨0, 82452⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 289⟩, ⟨0, 289⟩, ⟨651, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨40872, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 289⟩, ⟨5, 0⟩, ⟨357, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨40872, 0⟩⟩, [7], [9]⟩,
      ⟨⟨![⟨0, 289⟩, ⟨68, 0⟩, ⟨294, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨40872, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 16⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 3348⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨289, 0⟩, ⟨0, 630⟩, ⟨0, 21⟩, ⟨0, 294⟩, ⟨289, 0⟩], ⟨0, 172656⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨315, 0⟩, ⟨21, 0⟩, ⟨294, 0⟩, ⟨0, 289⟩], ⟨172656, 0⟩⟩, [10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨17, 0⟩], ⟨0, 14292⟩⟩, [10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨38592, 0⟩⟩, [10, 11, 12, 13, 14, 15], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 42⟩, ⟨0, 357⟩, ⟨0, 357⟩, ⟨289, 0⟩], ⟨0, 242964⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨315, 0⟩, ⟨84, 0⟩, ⟨357, 0⟩, ⟨0, 289⟩], ⟨242964, 0⟩⟩, [13, 14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 30⟩, ⟨16, 0⟩, ⟨0, 14⟩, ⟨17, 0⟩], ⟨0, 4404⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 16⟩, ⟨14, 0⟩, ⟨0, 17⟩], ⟨4404, 0⟩⟩, [16, 17, 18, 19], [20]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨73236, 0⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 17⟩], ⟨4404, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 17⟩], ⟨4404, 0⟩⟩, [17], [19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 3⟩, ⟨14, 0⟩, ⟨0, 17⟩], ⟨4404, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨17, 0⟩, ⟨0, 14⟩], ⟨9732, 0⟩⟩, [20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨16, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨3348, 0⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 2⟩, ⟨0, 16⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 3348⟩⟩, [21, 22], [23]⟩,
      ⟨⟨![⟨364, 0⟩, ⟨1234, 0⟩, ⟨0, 170⟩, ⟨476, 0⟩, ⟨0, 493⟩], ⟨699924, 0⟩⟩, [24, 25, 26], [27]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨25, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨36618, 0⟩⟩, [24, 25, 26, 27], [28, 29, 30, 31]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 10⟩, ⟨28, 0⟩, ⟨0, 29⟩], ⟨41172, 0⟩⟩, [24, 25, 26, 27], [32]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨55, 0⟩, ⟨21, 0⟩, ⟨34, 0⟩, ⟨0, 29⟩], ⟨54096, 0⟩⟩, [24, 25, 26, 27], [33, 34, 35]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨4, 0⟩, ⟨0, 42⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47838⟩⟩, [28], [29]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨25, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47838, 0⟩⟩, [28], [30, 31]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 100⟩, ⟨0, 62⟩, ⟨0, 5⟩], ⟨0, 136848⟩⟩, [28, 29, 30, 31], [32]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 21⟩, ⟨0, 55⟩, ⟨0, 34⟩, ⟨0, 5⟩], ⟨0, 76536⟩⟩, [28, 29, 30, 31], [33, 34, 35]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨21, 0⟩, ⟨55, 0⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨95676, 0⟩⟩, [29], [30, 31]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨9, 0⟩, ⟨25, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47838, 0⟩⟩, [30], [31]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨53, 0⟩, ⟨53, 0⟩, ⟨34, 0⟩, ⟨0, 23⟩], ⟨58056, 0⟩⟩, [32], [33, 34, 35]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 23⟩, ⟨0, 53⟩, ⟨0, 34⟩, ⟨23, 0⟩], ⟨0, 58056⟩⟩, [33], [34]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨49, 0⟩, ⟨27, 0⟩, ⟨34, 0⟩, ⟨0, 23⟩], ⟨58056, 0⟩⟩, [33, 34], [35]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 0, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 10, 10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 12, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [13, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [14, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [19, 20, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [20, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [21, 21, 21, 22, 4, 4, 4, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [24, 25, 22, 4, 4, 4, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [26, 22, 4, 4, 4, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [22, 4, 4, 4, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [27, 27, 27, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [28, 29, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [29, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [0, 1, 30, 31, 31, 31, 31, 32, 33, 33, 33], [7, 30, 31, 31, 31, 31, 32, 33, 33, 33], [30, 31, 31, 31, 31, 32, 33, 33, 33], [31, 31, 31, 31, 32, 33, 33, 33], [34, 35, 35, 36, 37, 37, 37], [38, 38, 36, 37, 37, 37], [39, 36, 37, 37, 37], [36, 37, 37, 37], [40, 40, 40], [41, 42], [42], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0182 w150MassD6Chunk0182_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0182 w150MassD6Chunk0182_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0182 w150MassD6Chunk0182_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0182 w150MassD6Chunk0182_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0182 w150MassD6Chunk0182_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0183 w150MassD6Chunk0183_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0183 w150MassD6Chunk0183_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0183 w150MassD6Chunk0183_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0183 w150MassD6Chunk0183_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0183 w150MassD6Chunk0183_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0183 w150MassD6Chunk0183_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0183 w150MassD6Chunk0183_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0184 w150MassD6Chunk0184_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0184 w150MassD6Chunk0184_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0184 w150MassD6Chunk0184_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0184 w150MassD6Chunk0184_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0184 w150MassD6Chunk0184_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0184 w150MassD6Chunk0184_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0184 w150MassD6Chunk0184_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0185 w150MassD6Chunk0185_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0185 w150MassD6Chunk0185_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0185 w150MassD6Chunk0185_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0185 w150MassD6Chunk0185_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0185 w150MassD6Chunk0185_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0185 w150MassD6Chunk0185_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0185 w150MassD6Chunk0185_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0185 w150MassD6Chunk0185_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0185 w150MassD6Chunk0185_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0185 w150MassD6Chunk0185_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0186 w150MassD6Chunk0186_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722005001921163640545385105596935947798733433083129009589925066284271148329726902272⟩

theorem w150D6Packet0131_misc : w150D6Packet0131Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0131_vertices01 : sliceAll w150D6Packet0131Packet.geometry.vertices (fastVertexTest w150D6Packet0131Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0131_vertices02 : sliceAll w150D6Packet0131Packet.geometry.vertices (fastVertexTest w150D6Packet0131Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0131_vertices03 : sliceAll w150D6Packet0131Packet.geometry.vertices (fastVertexTest w150D6Packet0131Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0131_vertices04 : sliceAll w150D6Packet0131Packet.geometry.vertices (fastVertexTest w150D6Packet0131Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0131_vertices05 : sliceAll w150D6Packet0131Packet.geometry.vertices (fastVertexTest w150D6Packet0131Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0131_vertices_all : sliceLedger w150D6Packet0131Packet.geometry.vertices (fastVertexTest w150D6Packet0131Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0131_vertices01, w150D6Packet0131_vertices02, w150D6Packet0131_vertices03, w150D6Packet0131_vertices04, w150D6Packet0131_vertices05] <;> decide

theorem w150D6Packet0131_vertices_all_standard : sliceLedger w150D6Packet0131Packet.geometry.vertices (w150D6Packet0131Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0131_vertices_all

theorem w150D6Packet0131_planes01 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0131_planes02 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0131_planes03 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0131_planes04 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0131_planes05 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0131_planes06 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0131_planes07 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0131_planes08 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0131_planes09 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0131_planes10 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0131_planes11 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0131_planes12 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0131_planes13 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0131_planes14 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 39 3 = true := by
  decide +kernel

theorem w150D6Packet0131_planes15 : sliceAll w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 42 1 = true := by
  decide +kernel

theorem w150D6Packet0131_planes_all : sliceLedger w150D6Packet0131Packet.geometry.planes (fun G => G.check w150D6Packet0131Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0131_planes01, w150D6Packet0131_planes02, w150D6Packet0131_planes03, w150D6Packet0131_planes04, w150D6Packet0131_planes05, w150D6Packet0131_planes06, w150D6Packet0131_planes07, w150D6Packet0131_planes08, w150D6Packet0131_planes09, w150D6Packet0131_planes10, w150D6Packet0131_planes11, w150D6Packet0131_planes12, w150D6Packet0131_planes13, w150D6Packet0131_planes14, w150D6Packet0131_planes15] <;> decide

theorem w150D6Packet0131_pairs01 : sliceAll (List.range w150D6Packet0131Packet.geometry.faces.length) w150D6Packet0131Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0131_pairs02 : sliceAll (List.range w150D6Packet0131Packet.geometry.faces.length) w150D6Packet0131Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0131_pairs03 : sliceAll (List.range w150D6Packet0131Packet.geometry.faces.length) w150D6Packet0131Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0131_pairs04 : sliceAll (List.range w150D6Packet0131Packet.geometry.faces.length) w150D6Packet0131Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0131_pairs05 : sliceAll (List.range w150D6Packet0131Packet.geometry.faces.length) w150D6Packet0131Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0131_pairs06 : sliceAll (List.range w150D6Packet0131Packet.geometry.faces.length) w150D6Packet0131Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0131_pairs07 : sliceAll (List.range w150D6Packet0131Packet.geometry.faces.length) w150D6Packet0131Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0131_pairs08 : sliceAll (List.range w150D6Packet0131Packet.geometry.faces.length) w150D6Packet0131Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0131_pairs09 : sliceAll (List.range w150D6Packet0131Packet.geometry.faces.length) w150D6Packet0131Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0131_pairs_all : sliceLedger (List.range w150D6Packet0131Packet.geometry.faces.length) w150D6Packet0131Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0131_pairs01, w150D6Packet0131_pairs02, w150D6Packet0131_pairs03, w150D6Packet0131_pairs04, w150D6Packet0131_pairs05, w150D6Packet0131_pairs06, w150D6Packet0131_pairs07, w150D6Packet0131_pairs08, w150D6Packet0131_pairs09] <;> decide

theorem w150D6Packet0131_volumes01 : sliceAll (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0131_volumes02 : sliceAll (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0131_volumes03 : sliceAll (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0131_volumes04 : sliceAll (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0131_volumes05 : sliceAll (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0131_volumes06 : sliceAll (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0131_volumes07 : sliceAll (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0131_volumes08 : sliceAll (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0131_volumes09 : sliceAll (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0131_volumes10 : sliceAll (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0131_volumes11 : sliceAll (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0131_volumes12 : sliceAll (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0131_volumes_all : sliceLedger (List.finRange w150D6Packet0131Packet.masses.length) (w150D6Packet0131Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0131_volumes01, w150D6Packet0131_volumes02, w150D6Packet0131_volumes03, w150D6Packet0131_volumes04, w150D6Packet0131_volumes05, w150D6Packet0131_volumes06, w150D6Packet0131_volumes07, w150D6Packet0131_volumes08, w150D6Packet0131_volumes09, w150D6Packet0131_volumes10, w150D6Packet0131_volumes11, w150D6Packet0131_volumes12] <;> decide

def w150D6Packet0131 : List (ChamberPacket 5) := [w150D6Packet0131Packet]

theorem w150D6Packet0131_checked : w150D6Packet0131.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0131_misc w150D6Packet0131_vertices_all_standard w150D6Packet0131_planes_all w150D6Packet0131_pairs_all w150D6Packet0131_volumes_all, rfl⟩

theorem w150D6Packet0131_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0131) 32651735040000000000000 2021238198000 = true := by decide +kernel


end Goldbach.DS7.Finite
