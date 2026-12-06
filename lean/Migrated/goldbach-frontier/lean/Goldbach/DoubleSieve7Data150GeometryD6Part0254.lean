import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part066
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0254Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9884, 10514, 11486, 12652, 13320, 14144], 20⟩, [⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![468, 552, 552, 660, 672, 696], 1⟩, ⟨![468, 558, 558, 660, 672, 684], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![480, 546, 546, 660, 660, 708], 1⟩, ⟨![480, 558, 558, 660, 660, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![456, 558, 558, 660, 672, 696], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 9, 6, 5], ![0, 1, 2, 9, 8, 5], ![0, 1, 10, 3, 4, 5], ![0, 1, 10, 3, 6, 5], ![0, 1, 10, 11, 4, 5], ![0, 1, 12, 7, 4, 5], ![0, 1, 12, 7, 8, 5], ![0, 1, 12, 11, 4, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 3, 6, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 14, 10, 3, 4], ![0, 13, 14, 10, 11, 4], ![0, 13, 14, 15, 3, 4], ![0, 13, 14, 16, 11, 4], ![0, 13, 14, 16, 15, 4], ![0, 17, 1, 2, 3, 4], ![0, 17, 1, 2, 7, 4], ![0, 17, 1, 10, 3, 4], ![0, 17, 1, 10, 11, 4], ![0, 17, 1, 12, 7, 4], ![0, 17, 1, 12, 11, 4], ![0, 17, 18, 2, 3, 4], ![0, 17, 18, 2, 7, 4], ![0, 17, 18, 15, 3, 4], ![0, 17, 14, 10, 3, 4], ![0, 17, 14, 10, 11, 4], ![0, 17, 14, 15, 3, 4], ![0, 17, 14, 16, 11, 4], ![0, 17, 14, 16, 15, 4], ![0, 17, 19, 12, 7, 4], ![0, 17, 19, 12, 11, 4], ![0, 17, 19, 16, 11, 4], ![0, 17, 19, 16, 15, 4], ![0, 17, 19, 18, 7, 4], ![0, 17, 19, 18, 15, 4]], [
      ⟨⟨![⟨13, 0⟩, ⟨32, 0⟩, ⟨28, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨61848, 0⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1776⟩⟩, [0, 1, 4, 20, 26], [2, 3, 5, 21, 27]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨8568, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨13, 0⟩], ⟨0, 8568⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 31656⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 20, 21, 22, 23, 24, 25, 26, 27, 34, 35, 38], [12, 13, 14, 15, 16, 17, 18, 19, 28, 29, 30, 31, 32, 33, 36, 37, 39]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 11⟩], ⟨12120, 0⟩⟩, [2, 9], [3, 10]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨15, 0⟩, ⟨11, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨31656, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61848⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨17, 0⟩, ⟨0, 17⟩], ⟨1464, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨11, 0⟩], ⟨0, 12120⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨16, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨34800, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 34800⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [12, 13, 14], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 12336⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [15, 22, 29], [16, 23, 30]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [15, 16, 29, 30], [17, 31]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 22320⟩⟩, [15, 16, 29, 30], [18, 19, 32, 33]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2232⟩⟩, [17, 26, 27, 28, 31], [18, 19, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [18, 32, 36], [19, 33, 37]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨11016, 0⟩⟩, [20, 21, 26, 27, 28], [22, 23, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨0, 1056⟩⟩, [20, 21], [24, 25]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 27960⟩⟩, [20, 21, 22, 23, 24, 25], [26, 27, 28]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36888⟩⟩, [20, 21, 22, 23, 24, 25], [34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 14568⟩⟩, [22, 23], [24, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨14, 0⟩], ⟨9240, 0⟩⟩, [24, 34], [25, 35]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 15480⟩⟩, [29, 30, 31, 32, 33], [34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨0, 17⟩], ⟨0, 23496⟩⟩, [34, 35], [38, 39]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 15⟩], ⟨0, 8784⟩⟩, [36, 37], [38, 39]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 9, 10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 11, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [12, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [16, 17, 18, 18, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [17, 18, 18, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [19, 19, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [20, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [1, 21, 21, 22, 22, 23, 23, 23, 5, 5, 5, 5, 5, 24, 24, 24, 24, 24, 24], [21, 21, 22, 22, 23, 23, 23, 5, 5, 5, 5, 5, 24, 24, 24, 24, 24, 24], [16, 25, 25, 23, 23, 23, 5, 5, 5, 5, 5, 24, 24, 24, 24, 24, 24], [25, 25, 23, 23, 23, 5, 5, 5, 5, 5, 24, 24, 24, 24, 24, 24], [26, 23, 23, 23, 5, 5, 5, 5, 5, 24, 24, 24, 24, 24, 24], [23, 23, 23, 5, 5, 5, 5, 5, 24, 24, 24, 24, 24, 24], [1, 5, 21, 21, 21, 21, 21, 19, 19, 19, 19, 19, 19], [5, 21, 21, 21, 21, 21, 19, 19, 19, 19, 19, 19], [21, 21, 21, 21, 21, 19, 19, 19, 19, 19, 19], [16, 17, 18, 18, 27, 27, 27, 27, 27, 27], [17, 18, 18, 27, 27, 27, 27, 27, 27], [19, 19, 27, 27, 27, 27, 27, 27], [20, 27, 27, 27, 27, 27, 27], [27, 27, 27, 27, 27, 27], [26, 5, 5, 28, 28], [5, 5, 28, 28], [20, 29, 29], [29, 29], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0393 w150MassD6Chunk0393_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0393 w150MassD6Chunk0393_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0393 w150MassD6Chunk0393_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0393 w150MassD6Chunk0393_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0393 w150MassD6Chunk0393_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0393 w150MassD6Chunk0393_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0393 w150MassD6Chunk0393_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0393 w150MassD6Chunk0393_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0393 w150MassD6Chunk0393_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0394 w150MassD6Chunk0394_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0394 w150MassD6Chunk0394_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0394 w150MassD6Chunk0394_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0394 w150MassD6Chunk0394_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0394 w150MassD6Chunk0394_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0394 w150MassD6Chunk0394_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0394 w150MassD6Chunk0394_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0394 w150MassD6Chunk0394_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0394 w150MassD6Chunk0394_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0395 w150MassD6Chunk0395_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0395 w150MassD6Chunk0395_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0395 w150MassD6Chunk0395_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0395 w150MassD6Chunk0395_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0395 w150MassD6Chunk0395_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0395 w150MassD6Chunk0395_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0395 w150MassD6Chunk0395_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0395 w150MassD6Chunk0395_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0395 w150MassD6Chunk0395_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0395 w150MassD6Chunk0395_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0396 w150MassD6Chunk0396_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0396 w150MassD6Chunk0396_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0396 w150MassD6Chunk0396_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0396 w150MassD6Chunk0396_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0396 w150MassD6Chunk0396_checked ⟨4, by decide⟩],
    161390602950985728260060282036149901347981691429725768389903108665765856224443034130327274002148400935634719691851694080⟩

theorem w150D6Packet0254_misc : w150D6Packet0254Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0254_vertices01 : sliceAll w150D6Packet0254Packet.geometry.vertices (fastVertexTest w150D6Packet0254Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0254_vertices02 : sliceAll w150D6Packet0254Packet.geometry.vertices (fastVertexTest w150D6Packet0254Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0254_vertices03 : sliceAll w150D6Packet0254Packet.geometry.vertices (fastVertexTest w150D6Packet0254Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0254_vertices04 : sliceAll w150D6Packet0254Packet.geometry.vertices (fastVertexTest w150D6Packet0254Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0254_vertices05 : sliceAll w150D6Packet0254Packet.geometry.vertices (fastVertexTest w150D6Packet0254Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0254_vertices_all : sliceLedger w150D6Packet0254Packet.geometry.vertices (fastVertexTest w150D6Packet0254Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0254_vertices01, w150D6Packet0254_vertices02, w150D6Packet0254_vertices03, w150D6Packet0254_vertices04, w150D6Packet0254_vertices05] <;> decide

theorem w150D6Packet0254_vertices_all_standard : sliceLedger w150D6Packet0254Packet.geometry.vertices (w150D6Packet0254Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0254_vertices_all

theorem w150D6Packet0254_planes01 : sliceAll w150D6Packet0254Packet.geometry.planes (fun G => G.check w150D6Packet0254Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0254_planes02 : sliceAll w150D6Packet0254Packet.geometry.planes (fun G => G.check w150D6Packet0254Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0254_planes03 : sliceAll w150D6Packet0254Packet.geometry.planes (fun G => G.check w150D6Packet0254Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0254_planes04 : sliceAll w150D6Packet0254Packet.geometry.planes (fun G => G.check w150D6Packet0254Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0254_planes05 : sliceAll w150D6Packet0254Packet.geometry.planes (fun G => G.check w150D6Packet0254Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0254_planes06 : sliceAll w150D6Packet0254Packet.geometry.planes (fun G => G.check w150D6Packet0254Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0254_planes07 : sliceAll w150D6Packet0254Packet.geometry.planes (fun G => G.check w150D6Packet0254Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0254_planes08 : sliceAll w150D6Packet0254Packet.geometry.planes (fun G => G.check w150D6Packet0254Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0254_planes09 : sliceAll w150D6Packet0254Packet.geometry.planes (fun G => G.check w150D6Packet0254Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0254_planes10 : sliceAll w150D6Packet0254Packet.geometry.planes (fun G => G.check w150D6Packet0254Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0254_planes_all : sliceLedger w150D6Packet0254Packet.geometry.planes (fun G => G.check w150D6Packet0254Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0254_planes01, w150D6Packet0254_planes02, w150D6Packet0254_planes03, w150D6Packet0254_planes04, w150D6Packet0254_planes05, w150D6Packet0254_planes06, w150D6Packet0254_planes07, w150D6Packet0254_planes08, w150D6Packet0254_planes09, w150D6Packet0254_planes10] <;> decide

theorem w150D6Packet0254_pairs01 : sliceAll (List.range w150D6Packet0254Packet.geometry.faces.length) w150D6Packet0254Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0254_pairs02 : sliceAll (List.range w150D6Packet0254Packet.geometry.faces.length) w150D6Packet0254Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0254_pairs03 : sliceAll (List.range w150D6Packet0254Packet.geometry.faces.length) w150D6Packet0254Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0254_pairs04 : sliceAll (List.range w150D6Packet0254Packet.geometry.faces.length) w150D6Packet0254Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0254_pairs05 : sliceAll (List.range w150D6Packet0254Packet.geometry.faces.length) w150D6Packet0254Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0254_pairs06 : sliceAll (List.range w150D6Packet0254Packet.geometry.faces.length) w150D6Packet0254Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0254_pairs07 : sliceAll (List.range w150D6Packet0254Packet.geometry.faces.length) w150D6Packet0254Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0254_pairs08 : sliceAll (List.range w150D6Packet0254Packet.geometry.faces.length) w150D6Packet0254Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0254_pairs09 : sliceAll (List.range w150D6Packet0254Packet.geometry.faces.length) w150D6Packet0254Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0254_pairs10 : sliceAll (List.range w150D6Packet0254Packet.geometry.faces.length) w150D6Packet0254Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0254_pairs_all : sliceLedger (List.range w150D6Packet0254Packet.geometry.faces.length) w150D6Packet0254Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0254_pairs01, w150D6Packet0254_pairs02, w150D6Packet0254_pairs03, w150D6Packet0254_pairs04, w150D6Packet0254_pairs05, w150D6Packet0254_pairs06, w150D6Packet0254_pairs07, w150D6Packet0254_pairs08, w150D6Packet0254_pairs09, w150D6Packet0254_pairs10] <;> decide

theorem w150D6Packet0254_volumes01 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0254_volumes02 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0254_volumes03 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0254_volumes04 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0254_volumes05 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0254_volumes06 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0254_volumes07 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0254_volumes08 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0254_volumes09 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0254_volumes10 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0254_volumes11 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0254_volumes12 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0254_volumes13 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0254_volumes14 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 1 = true := by
  decide +kernel

theorem w150D6Packet0254_volumes_all : sliceLedger (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0254_volumes01, w150D6Packet0254_volumes02, w150D6Packet0254_volumes03, w150D6Packet0254_volumes04, w150D6Packet0254_volumes05, w150D6Packet0254_volumes06, w150D6Packet0254_volumes07, w150D6Packet0254_volumes08, w150D6Packet0254_volumes09, w150D6Packet0254_volumes10, w150D6Packet0254_volumes11, w150D6Packet0254_volumes12, w150D6Packet0254_volumes13, w150D6Packet0254_volumes14] <;> decide

def w150D6Packet0254 : List (ChamberPacket 5) := [w150D6Packet0254Packet]

theorem w150D6Packet0254_checked : w150D6Packet0254.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0254_misc w150D6Packet0254_vertices_all_standard w150D6Packet0254_planes_all w150D6Packet0254_pairs_all w150D6Packet0254_volumes_all, rfl⟩

theorem w150D6Packet0254_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0254) 32651735040000000000000 983825740800 = true := by decide +kernel


end Goldbach.DS7.Finite
