import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part067
import Goldbach.DoubleSieve7Data150MassD6Part068
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0256Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10122, 10230, 11682, 12342, 13320, 14304], 20⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 4], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 8, 5], ![0, 1, 9, 2, 6, 7], ![0, 1, 9, 2, 7, 8], ![0, 1, 9, 10, 7, 8], ![0, 11, 12, 2, 6, 7], ![0, 11, 12, 2, 7, 8], ![0, 11, 12, 13, 7, 8], ![0, 11, 12, 13, 14, 8], ![0, 11, 12, 15, 6, 7], ![0, 11, 12, 15, 13, 7], ![0, 11, 9, 2, 6, 7], ![0, 11, 9, 2, 7, 8], ![0, 11, 9, 10, 7, 8], ![0, 11, 16, 13, 7, 8], ![0, 11, 16, 13, 14, 8], ![0, 11, 16, 10, 7, 8], ![0, 12, 17, 3, 4, 5], ![0, 12, 17, 18, 4, 5], ![0, 12, 17, 18, 19, 5], ![0, 12, 2, 3, 4, 5], ![0, 12, 2, 6, 7, 4], ![0, 12, 2, 7, 4, 5], ![0, 12, 2, 7, 8, 5], ![0, 12, 13, 18, 4, 5], ![0, 12, 13, 18, 19, 5], ![0, 12, 13, 7, 4, 5], ![0, 12, 13, 7, 8, 5], ![0, 12, 13, 14, 19, 5], ![0, 12, 13, 14, 8, 5], ![0, 12, 15, 6, 7, 4], ![0, 12, 15, 13, 18, 4], ![0, 12, 15, 13, 7, 4]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18060⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 34800⟩⟩, [0], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 16⟩], ⟨0, 11880⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨15828, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨70, 0⟩, ⟨0, 100⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 34800⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1116⟩⟩, [4, 7, 13], [5, 8, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 18⟩, ⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 22320⟩⟩, [4, 5, 13, 14], [6, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 14568⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [7, 8, 22, 23, 24, 25], [11, 12, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [7, 8, 9, 10, 11, 12, 16, 17], [13, 14, 15, 18]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36888⟩⟩, [7, 8, 9, 10, 11, 12], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨30600, 0⟩⟩, [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 34⟩], ⟨0, 29136⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨19, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨17916, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 4416⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 16⟩], ⟨0, 15024⟩⟩, [13, 14, 15], [16, 17, 18]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1776⟩⟩, [19], [20, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨13, 0⟩], ⟨0, 8568⟩⟩, [19, 20, 21], [22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 31656⟩⟩, [19, 20, 21], [26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17148⟩⟩, [19, 20, 21], [32, 33, 34]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1776⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 28368⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 13⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61848⟩⟩, [22], [24, 25]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨13, 0⟩, ⟨0, 4⟩, ⟨17, 0⟩, ⟨0, 17⟩], ⟨1464, 0⟩⟩, [22, 23, 24, 25], [26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨0, 21⟩, ⟨0, 4⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨23904, 0⟩⟩, [23], [24, 25]⟩,
      ⟨⟨![⟨140, 0⟩, ⟨0, 183⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61848⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨17, 0⟩, ⟨0, 17⟩], ⟨1464, 0⟩⟩, [26, 28, 29], [27, 30, 31]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 247⟩, ⟨0, 26⟩, ⟨0, 323⟩, ⟨221, 0⟩], ⟨0, 208968⟩⟩, [26, 27], [28, 29]⟩,
      ⟨⟨![⟨143, 0⟩, ⟨0, 299⟩, ⟨0, 78⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 189936⟩⟩, [26, 27], [30, 31]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 12684⟩⟩, [26, 27, 28, 29, 30, 31], [32, 33, 34]⟩,
      ⟨⟨![⟨364, 0⟩, ⟨0, 367⟩, ⟨0, 146⟩, ⟨187, 0⟩, ⟨0, 289⟩], ⟨0, 165048⟩⟩, [28], [29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨11, 0⟩], ⟨0, 12120⟩⟩, [30], [31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨0, 4⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨4104, 0⟩⟩, [32], [33, 34]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨13, 0⟩], ⟨0, 10800⟩⟩, [33], [34]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 9, 9, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [9, 9, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [14, 15, 15, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [15, 15, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [16, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [7, 8, 17, 17, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [8, 17, 17, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [17, 17, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [18, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [19, 19, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22], [23, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22], [20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22], [24, 25, 25, 26, 26, 26, 26, 26, 26, 10, 10, 10], [27, 27, 26, 26, 26, 26, 26, 26, 10, 10, 10], [28, 26, 26, 26, 26, 26, 26, 10, 10, 10], [26, 26, 26, 26, 26, 26, 10, 10, 10], [29, 30, 30, 31, 31, 32, 32, 32], [30, 30, 31, 31, 32, 32, 32], [33, 29, 29, 32, 32, 32], [29, 29, 32, 32, 32], [34, 32, 32, 32], [32, 32, 32], [35, 35], [36], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0399 w150MassD6Chunk0399_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0399 w150MassD6Chunk0399_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0400 w150MassD6Chunk0400_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0400 w150MassD6Chunk0400_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0400 w150MassD6Chunk0400_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0400 w150MassD6Chunk0400_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0400 w150MassD6Chunk0400_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0401 w150MassD6Chunk0401_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0401 w150MassD6Chunk0401_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0401 w150MassD6Chunk0401_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0401 w150MassD6Chunk0401_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0401 w150MassD6Chunk0401_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0402 w150MassD6Chunk0402_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0402 w150MassD6Chunk0402_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0402 w150MassD6Chunk0402_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0402 w150MassD6Chunk0402_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0402 w150MassD6Chunk0402_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0403 w150MassD6Chunk0403_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0403 w150MassD6Chunk0403_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0403 w150MassD6Chunk0403_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0403 w150MassD6Chunk0403_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0403 w150MassD6Chunk0403_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0403 w150MassD6Chunk0403_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0403 w150MassD6Chunk0403_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0404 w150MassD6Chunk0404_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0404 w150MassD6Chunk0404_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0404 w150MassD6Chunk0404_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0404 w150MassD6Chunk0404_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0404 w150MassD6Chunk0404_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0405 w150MassD6Chunk0405_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0405 w150MassD6Chunk0405_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0405 w150MassD6Chunk0405_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0405 w150MassD6Chunk0405_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0405 w150MassD6Chunk0405_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨0, by decide⟩],
    161390602950985728260060282036149901347981691429725768389903108665765856224487635620724332713130271915721213421457244160⟩

theorem w150D6Packet0256_misc : w150D6Packet0256Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0256_vertices01 : sliceAll w150D6Packet0256Packet.geometry.vertices (fastVertexTest w150D6Packet0256Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0256_vertices02 : sliceAll w150D6Packet0256Packet.geometry.vertices (fastVertexTest w150D6Packet0256Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0256_vertices03 : sliceAll w150D6Packet0256Packet.geometry.vertices (fastVertexTest w150D6Packet0256Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0256_vertices04 : sliceAll w150D6Packet0256Packet.geometry.vertices (fastVertexTest w150D6Packet0256Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0256_vertices05 : sliceAll w150D6Packet0256Packet.geometry.vertices (fastVertexTest w150D6Packet0256Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0256_vertices_all : sliceLedger w150D6Packet0256Packet.geometry.vertices (fastVertexTest w150D6Packet0256Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0256_vertices01, w150D6Packet0256_vertices02, w150D6Packet0256_vertices03, w150D6Packet0256_vertices04, w150D6Packet0256_vertices05] <;> decide

theorem w150D6Packet0256_vertices_all_standard : sliceLedger w150D6Packet0256Packet.geometry.vertices (w150D6Packet0256Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0256_vertices_all

theorem w150D6Packet0256_planes01 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0256_planes02 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0256_planes03 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0256_planes04 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0256_planes05 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0256_planes06 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0256_planes07 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0256_planes08 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0256_planes09 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0256_planes10 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0256_planes11 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0256_planes12 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0256_planes13 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 36 1 = true := by
  decide +kernel

theorem w150D6Packet0256_planes_all : sliceLedger w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0256_planes01, w150D6Packet0256_planes02, w150D6Packet0256_planes03, w150D6Packet0256_planes04, w150D6Packet0256_planes05, w150D6Packet0256_planes06, w150D6Packet0256_planes07, w150D6Packet0256_planes08, w150D6Packet0256_planes09, w150D6Packet0256_planes10, w150D6Packet0256_planes11, w150D6Packet0256_planes12, w150D6Packet0256_planes13] <;> decide

theorem w150D6Packet0256_pairs01 : sliceAll (List.range w150D6Packet0256Packet.geometry.faces.length) w150D6Packet0256Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0256_pairs02 : sliceAll (List.range w150D6Packet0256Packet.geometry.faces.length) w150D6Packet0256Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0256_pairs03 : sliceAll (List.range w150D6Packet0256Packet.geometry.faces.length) w150D6Packet0256Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0256_pairs04 : sliceAll (List.range w150D6Packet0256Packet.geometry.faces.length) w150D6Packet0256Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0256_pairs05 : sliceAll (List.range w150D6Packet0256Packet.geometry.faces.length) w150D6Packet0256Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0256_pairs06 : sliceAll (List.range w150D6Packet0256Packet.geometry.faces.length) w150D6Packet0256Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0256_pairs07 : sliceAll (List.range w150D6Packet0256Packet.geometry.faces.length) w150D6Packet0256Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0256_pairs08 : sliceAll (List.range w150D6Packet0256Packet.geometry.faces.length) w150D6Packet0256Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0256_pairs09 : sliceAll (List.range w150D6Packet0256Packet.geometry.faces.length) w150D6Packet0256Packet.pairTests 32 3 = true := by
  decide +kernel

theorem w150D6Packet0256_pairs_all : sliceLedger (List.range w150D6Packet0256Packet.geometry.faces.length) w150D6Packet0256Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0256_pairs01, w150D6Packet0256_pairs02, w150D6Packet0256_pairs03, w150D6Packet0256_pairs04, w150D6Packet0256_pairs05, w150D6Packet0256_pairs06, w150D6Packet0256_pairs07, w150D6Packet0256_pairs08, w150D6Packet0256_pairs09] <;> decide

theorem w150D6Packet0256_volumes01 : sliceAll (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0256_volumes02 : sliceAll (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0256_volumes03 : sliceAll (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0256_volumes04 : sliceAll (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0256_volumes05 : sliceAll (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0256_volumes06 : sliceAll (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0256_volumes07 : sliceAll (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0256_volumes08 : sliceAll (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0256_volumes09 : sliceAll (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0256_volumes10 : sliceAll (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0256_volumes11 : sliceAll (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0256_volumes12 : sliceAll (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 2 = true := by
  decide +kernel

theorem w150D6Packet0256_volumes_all : sliceLedger (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0256_volumes01, w150D6Packet0256_volumes02, w150D6Packet0256_volumes03, w150D6Packet0256_volumes04, w150D6Packet0256_volumes05, w150D6Packet0256_volumes06, w150D6Packet0256_volumes07, w150D6Packet0256_volumes08, w150D6Packet0256_volumes09, w150D6Packet0256_volumes10, w150D6Packet0256_volumes11, w150D6Packet0256_volumes12] <;> decide

def w150D6Packet0256 : List (ChamberPacket 5) := [w150D6Packet0256Packet]

theorem w150D6Packet0256_checked : w150D6Packet0256.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0256_misc w150D6Packet0256_vertices_all_standard w150D6Packet0256_planes_all w150D6Packet0256_pairs_all w150D6Packet0256_volumes_all, rfl⟩

theorem w150D6Packet0256_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0256) 32651735040000000000000 306735206400 = true := by decide +kernel


end Goldbach.DS7.Finite
