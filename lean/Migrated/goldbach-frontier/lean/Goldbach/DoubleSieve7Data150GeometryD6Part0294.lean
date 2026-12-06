import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part081
import Goldbach.DoubleSieve7Data150MassD6Part082
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0294Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9118, 9196, 9280, 12162, 12636, 16008], 19⟩, [⟨![460, 460, 460, 660, 660, 900], 1⟩, ⟨![480, 480, 480, 660, 660, 840], 1⟩, ⟨![468, 468, 468, 660, 672, 864], 1⟩, ⟨![507, 507, 507, 621, 672, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 462, 462, 660, 660, 900], 1⟩, ⟨![462, 462, 462, 654, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 6, 8, 4, 5], ![0, 1, 6, 8, 9, 5], ![0, 1, 6, 7, 9, 5], ![0, 1, 6, 7, 10, 9], ![0, 1, 6, 11, 8, 9], ![0, 1, 6, 11, 10, 9], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 8, 4, 5], ![0, 1, 12, 8, 9, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 13, 14, 3, 4, 5], ![0, 15, 12, 3, 4, 5], ![0, 15, 12, 8, 4, 5], ![0, 15, 12, 8, 9, 5], ![0, 15, 14, 3, 4, 5], ![0, 13, 6, 8, 4, 5], ![0, 13, 6, 8, 9, 5], ![0, 13, 6, 7, 9, 5], ![0, 13, 6, 7, 10, 9], ![0, 13, 6, 11, 8, 9], ![0, 13, 6, 11, 10, 9], ![0, 13, 15, 8, 4, 5], ![0, 13, 15, 8, 9, 5], ![0, 13, 15, 14, 4, 5], ![0, 13, 16, 11, 8, 9], ![0, 13, 16, 11, 10, 9], ![0, 13, 16, 15, 8, 9], ![0, 13, 16, 17, 10, 9], ![0, 13, 16, 17, 15, 9], ![0, 13, 16, 17, 15, 18]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [0, 12], [1, 2, 13, 14]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [0, 1, 2, 9, 16], [3, 4, 5, 6, 7, 8, 10, 11, 17, 18]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 11220⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨2, 0⟩], ⟨0, 2040⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨10, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 74460⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 6⟩, ⟨0, 1⟩], ⟨0, 7380⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [1, 13], [2, 14]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨8, 0⟩, ⟨0, 17⟩], ⟨0, 5940⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨30, 0⟩, ⟨0, 17⟩, ⟨8, 0⟩, ⟨17, 0⟩], ⟨16500, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨17, 0⟩, ⟨8, 0⟩, ⟨0, 17⟩], ⟨0, 5940⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 8⟩, ⟨0, 17⟩], ⟨0, 16500⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨8, 0⟩, ⟨0, 13⟩], ⟨0, 3300⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5280, 0⟩⟩, [7, 24, 29], [8, 25, 30]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [10, 17], [11, 18]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 13⟩], ⟨0, 60180⟩⟩, [12, 13, 14], [15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 17⟩], ⟨0, 7140⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 4020⟩⟩, [12, 13, 14, 15], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 59⟩, ⟨0, 59⟩, ⟨55, 0⟩], ⟨0, 31620⟩⟩, [16, 17, 18], [19]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 59⟩, ⟨0, 2⟩], ⟨0, 69240⟩⟩, [16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 66⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 17⟩], ⟨0, 65700⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨17, 0⟩], ⟨70980, 0⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 17⟩], ⟨0, 65700⟩⟩, [20, 21], [24, 25]⟩,
      ⟨⟨![⟨0, 36⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 55⟩, ⟨0, 17⟩], ⟨0, 70980⟩⟩, [20, 21, 22, 23, 24, 25, 29, 30], [26, 27, 28, 31]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 6⟩, ⟨0, 2⟩], ⟨0, 8040⟩⟩, [20, 21, 22, 23, 24, 25], [29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 35⟩, ⟨0, 13⟩], ⟨0, 49620⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 2⟩], ⟨0, 8040⟩⟩, [22, 23], [24, 25]⟩,
      ⟨⟨![⟨0, 78⟩, ⟨17, 0⟩, ⟨0, 2⟩, ⟨0, 59⟩, ⟨0, 21⟩], ⟨0, 81780⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨78, 0⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨59, 0⟩, ⟨21, 0⟩], ⟨81780, 0⟩⟩, [26, 27], [28]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 59⟩, ⟨0, 21⟩], ⟨0, 81780⟩⟩, [26, 27, 28], [29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨0, 2⟩], ⟨0, 8040⟩⟩, [29, 30], [32, 33, 34]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨17, 0⟩, ⟨0, 21⟩, ⟨0, 59⟩, ⟨0, 21⟩], ⟨0, 81780⟩⟩, [31], [32, 33, 34]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 51⟩, ⟨0, 13⟩], ⟨0, 60180⟩⟩, [32], [33]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 4020⟩⟩, [32], [34]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 59⟩, ⟨0, 21⟩], ⟨0, 81780⟩⟩, [33], [34]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 8, 8, 9, 9, 10, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 9, 9, 10, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 12, 12, 10, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 12, 10, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [13, 10, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [14, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 15, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [6, 15, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [15, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [1, 1, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [14, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [20, 21, 21, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24], [21, 21, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24], [25, 26, 26, 23, 23, 23, 24, 24, 24, 24, 24, 24], [26, 26, 23, 23, 23, 24, 24, 24, 24, 24, 24], [13, 23, 23, 23, 24, 24, 24, 24, 24, 24], [23, 23, 23, 24, 24, 24, 24, 24, 24], [27, 28, 29, 29, 29, 29, 29, 29], [28, 29, 29, 29, 29, 29, 29], [29, 29, 29, 29, 29, 29], [13, 23, 30, 30, 30], [23, 30, 30, 30], [31, 31, 31], [32, 33], [34], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0485 w150MassD6Chunk0485_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0485 w150MassD6Chunk0485_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0485 w150MassD6Chunk0485_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0485 w150MassD6Chunk0485_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0485 w150MassD6Chunk0485_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0485 w150MassD6Chunk0485_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0485 w150MassD6Chunk0485_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0486 w150MassD6Chunk0486_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0486 w150MassD6Chunk0486_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0486 w150MassD6Chunk0486_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0486 w150MassD6Chunk0486_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0486 w150MassD6Chunk0486_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0486 w150MassD6Chunk0486_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0486 w150MassD6Chunk0486_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0486 w150MassD6Chunk0486_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0486 w150MassD6Chunk0486_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0486 w150MassD6Chunk0486_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0486 w150MassD6Chunk0486_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0487 w150MassD6Chunk0487_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0487 w150MassD6Chunk0487_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0487 w150MassD6Chunk0487_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0487 w150MassD6Chunk0487_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0487 w150MassD6Chunk0487_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0487 w150MassD6Chunk0487_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0487 w150MassD6Chunk0487_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0487 w150MassD6Chunk0487_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0487 w150MassD6Chunk0487_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0487 w150MassD6Chunk0487_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0487 w150MassD6Chunk0487_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0488 w150MassD6Chunk0488_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0488 w150MassD6Chunk0488_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0488 w150MassD6Chunk0488_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0488 w150MassD6Chunk0488_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0488 w150MassD6Chunk0488_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0488 w150MassD6Chunk0488_checked ⟨5, by decide⟩],
    161390602950985728260060282036149901347744549230967751561662302076128012055958084671607983730649544813161566361123553280⟩

theorem w150D6Packet0294_misc : w150D6Packet0294Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0294_vertices01 : sliceAll w150D6Packet0294Packet.geometry.vertices (fastVertexTest w150D6Packet0294Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0294_vertices02 : sliceAll w150D6Packet0294Packet.geometry.vertices (fastVertexTest w150D6Packet0294Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0294_vertices03 : sliceAll w150D6Packet0294Packet.geometry.vertices (fastVertexTest w150D6Packet0294Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0294_vertices04 : sliceAll w150D6Packet0294Packet.geometry.vertices (fastVertexTest w150D6Packet0294Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0294_vertices05 : sliceAll w150D6Packet0294Packet.geometry.vertices (fastVertexTest w150D6Packet0294Packet witness150Geometry) 16 3 = true := by
  decide +kernel

theorem w150D6Packet0294_vertices_all : sliceLedger w150D6Packet0294Packet.geometry.vertices (fastVertexTest w150D6Packet0294Packet witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0294_vertices01, w150D6Packet0294_vertices02, w150D6Packet0294_vertices03, w150D6Packet0294_vertices04, w150D6Packet0294_vertices05] <;> decide

theorem w150D6Packet0294_vertices_all_standard : sliceLedger w150D6Packet0294Packet.geometry.vertices (w150D6Packet0294Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0294_vertices_all

theorem w150D6Packet0294_planes01 : sliceAll w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0294_planes02 : sliceAll w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0294_planes03 : sliceAll w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0294_planes04 : sliceAll w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0294_planes05 : sliceAll w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0294_planes06 : sliceAll w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0294_planes07 : sliceAll w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0294_planes08 : sliceAll w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0294_planes09 : sliceAll w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0294_planes10 : sliceAll w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0294_planes11 : sliceAll w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0294_planes12 : sliceAll w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 33 2 = true := by
  decide +kernel

theorem w150D6Packet0294_planes_all : sliceLedger w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0294_planes01, w150D6Packet0294_planes02, w150D6Packet0294_planes03, w150D6Packet0294_planes04, w150D6Packet0294_planes05, w150D6Packet0294_planes06, w150D6Packet0294_planes07, w150D6Packet0294_planes08, w150D6Packet0294_planes09, w150D6Packet0294_planes10, w150D6Packet0294_planes11, w150D6Packet0294_planes12] <;> decide

theorem w150D6Packet0294_pairs01 : sliceAll (List.range w150D6Packet0294Packet.geometry.faces.length) w150D6Packet0294Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0294_pairs02 : sliceAll (List.range w150D6Packet0294Packet.geometry.faces.length) w150D6Packet0294Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0294_pairs03 : sliceAll (List.range w150D6Packet0294Packet.geometry.faces.length) w150D6Packet0294Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0294_pairs04 : sliceAll (List.range w150D6Packet0294Packet.geometry.faces.length) w150D6Packet0294Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0294_pairs05 : sliceAll (List.range w150D6Packet0294Packet.geometry.faces.length) w150D6Packet0294Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0294_pairs06 : sliceAll (List.range w150D6Packet0294Packet.geometry.faces.length) w150D6Packet0294Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0294_pairs07 : sliceAll (List.range w150D6Packet0294Packet.geometry.faces.length) w150D6Packet0294Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0294_pairs08 : sliceAll (List.range w150D6Packet0294Packet.geometry.faces.length) w150D6Packet0294Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0294_pairs09 : sliceAll (List.range w150D6Packet0294Packet.geometry.faces.length) w150D6Packet0294Packet.pairTests 32 3 = true := by
  decide +kernel

theorem w150D6Packet0294_pairs_all : sliceLedger (List.range w150D6Packet0294Packet.geometry.faces.length) w150D6Packet0294Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0294_pairs01, w150D6Packet0294_pairs02, w150D6Packet0294_pairs03, w150D6Packet0294_pairs04, w150D6Packet0294_pairs05, w150D6Packet0294_pairs06, w150D6Packet0294_pairs07, w150D6Packet0294_pairs08, w150D6Packet0294_pairs09] <;> decide

theorem w150D6Packet0294_volumes01 : sliceAll (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0294_volumes02 : sliceAll (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0294_volumes03 : sliceAll (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0294_volumes04 : sliceAll (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0294_volumes05 : sliceAll (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0294_volumes06 : sliceAll (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0294_volumes07 : sliceAll (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0294_volumes08 : sliceAll (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0294_volumes09 : sliceAll (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0294_volumes10 : sliceAll (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0294_volumes11 : sliceAll (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0294_volumes12 : sliceAll (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 2 = true := by
  decide +kernel

theorem w150D6Packet0294_volumes_all : sliceLedger (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0294_volumes01, w150D6Packet0294_volumes02, w150D6Packet0294_volumes03, w150D6Packet0294_volumes04, w150D6Packet0294_volumes05, w150D6Packet0294_volumes06, w150D6Packet0294_volumes07, w150D6Packet0294_volumes08, w150D6Packet0294_volumes09, w150D6Packet0294_volumes10, w150D6Packet0294_volumes11, w150D6Packet0294_volumes12] <;> decide

def w150D6Packet0294 : List (ChamberPacket 5) := [w150D6Packet0294Packet]

theorem w150D6Packet0294_checked : w150D6Packet0294.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0294_misc w150D6Packet0294_vertices_all_standard w150D6Packet0294_planes_all w150D6Packet0294_pairs_all w150D6Packet0294_volumes_all, rfl⟩

theorem w150D6Packet0294_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0294) 32651735040000000000000 32211302400 = true := by decide +kernel


end Goldbach.DS7.Finite
