import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part068
import Goldbach.DoubleSieve7Data150MassD6Part069
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0259Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9718, 10754, 11986, 12650, 13324, 13568], 20⟩, [⟨![456, 568, 568, 660, 672, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![456, 570, 570, 660, 668, 676], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![464, 564, 564, 660, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 564, 564, 660, 672, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 6, 7], ![0, 1, 2, 4, 5, 7], ![0, 1, 8, 3, 4, 5], ![0, 9, 10, 11, 2, 3], ![0, 9, 10, 11, 12, 3], ![0, 9, 10, 13, 11, 12], ![0, 9, 14, 1, 2, 3], ![0, 9, 14, 1, 8, 3], ![0, 9, 14, 11, 2, 3], ![0, 9, 14, 11, 12, 3], ![0, 9, 14, 15, 8, 3], ![0, 9, 14, 15, 12, 3], ![0, 9, 16, 14, 11, 12], ![0, 9, 16, 14, 15, 12], ![0, 9, 16, 13, 11, 12], ![0, 17, 1, 2, 3, 5], ![0, 17, 1, 2, 5, 7], ![0, 17, 1, 8, 3, 5], ![0, 17, 9, 1, 2, 3], ![0, 17, 9, 1, 8, 3], ![0, 17, 9, 10, 2, 3], ![0, 18, 1, 2, 6, 7], ![0, 18, 9, 14, 1, 2], ![0, 18, 9, 14, 11, 2], ![0, 18, 9, 10, 11, 2], ![0, 18, 9, 10, 13, 11], ![0, 18, 9, 16, 14, 11], ![0, 18, 9, 16, 13, 11], ![0, 18, 17, 1, 2, 7], ![0, 18, 17, 9, 1, 2], ![0, 18, 17, 9, 10, 2], ![0, 18, 17, 19, 16, 13], ![0, 18, 17, 9, 16, 13], ![0, 18, 17, 9, 10, 13]], [
      ⟨⟨![⟨4, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨4, 0⟩, ⟨45, 0⟩], ⟨85824, 0⟩⟩, [0, 16], [1, 2, 17]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 131580⟩⟩, [0, 1, 2, 16, 17], [3, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 5400⟩⟩, [0, 1, 2, 3, 22], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 23, 24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 6060⟩⟩, [0, 1, 2, 3, 22], [16, 17, 18, 19, 20, 21, 29, 30, 31]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 23⟩, ⟨0, 22⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 40284⟩⟩, [0, 1, 2, 3], [22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 45⟩], ⟨0, 111564⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 63⟩, ⟨0, 69⟩, ⟨0, 0⟩, ⟨0, 22⟩], ⟨0, 89760⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨41136, 0⟩⟩, [4, 5, 25], [6, 26]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 41⟩, ⟨0, 45⟩], ⟨0, 128940⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 7428⟩⟩, [4, 5, 6, 25, 26], [13, 14, 15, 27, 28]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨4080, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 23, 24, 25, 26, 27, 28], [16, 17, 18, 19, 20, 21, 29, 30, 31]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨23, 0⟩, ⟨25, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨43632, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 46⟩, ⟨0, 50⟩, ⟨0, 41⟩, ⟨0, 46⟩], ⟨0, 133020⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨41, 0⟩, ⟨30, 0⟩], ⟨67740, 0⟩⟩, [7, 8, 11, 23], [9, 10, 12, 24]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 25⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 32640⟩⟩, [7, 8], [11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨15, 0⟩], ⟨8760, 0⟩⟩, [7, 8, 9, 10, 11, 12, 23, 24], [13, 14, 15, 27, 28]⟩,
      ⟨⟨![⟨0, 90⟩, ⟨0, 1035⟩, ⟨0, 1125⟩, ⟨0, 82⟩, ⟨0, 420⟩], ⟨0, 1604280⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 360⟩, ⟨0, 345⟩, ⟨0, 375⟩, ⟨0, 328⟩, ⟨0, 360⟩], ⟨0, 1031520⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 23⟩, ⟨0, 25⟩, ⟨0, 22⟩, ⟨0, 23⟩], ⟨0, 68184⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨24, 0⟩, ⟨24, 0⟩, ⟨22, 0⟩, ⟨23, 0⟩], ⟨68184, 0⟩⟩, [13, 14, 27], [15, 28]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 129⟩, ⟨0, 129⟩, ⟨0, 12⟩, ⟨0, 43⟩], ⟨0, 183360⟩⟩, [16, 17, 18, 29], [19, 20, 21, 30, 31]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨18528, 0⟩⟩, [16, 17, 18, 19, 20, 21], [22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 135⟩, ⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 123⟩, ⟨0, 92⟩], ⟨0, 211380⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨135, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨123, 0⟩, ⟨92, 0⟩], ⟨211380, 0⟩⟩, [19, 20, 30], [21, 31]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 46⟩, ⟨0, 0⟩], ⟨0, 80568⟩⟩, [22], [32, 33, 34]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨41, 0⟩, ⟨45, 0⟩], ⟨128940, 0⟩⟩, [23, 24], [25, 26]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨24, 0⟩, ⟨24, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨43632, 0⟩⟩, [23, 24, 25, 26, 27, 28], [32, 33, 34]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨46, 0⟩], ⟨37056, 0⟩⟩, [29, 30, 31], [32, 33, 34]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 72⟩, ⟨0, 72⟩, ⟨0, 0⟩, ⟨0, 115⟩], ⟨0, 161808⟩⟩, [32], [33, 34]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨69, 0⟩, ⟨0, 46⟩], ⟨39948, 0⟩⟩, [33], [34]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [8, 8, 8, 8, 8, 8, 9, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [12, 13, 13, 14, 14, 15, 15, 15, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [13, 13, 14, 14, 15, 15, 15, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [16, 17, 17, 15, 15, 15, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [17, 17, 15, 15, 15, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [13, 15, 15, 15, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [15, 15, 15, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [18, 19, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [19, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [0, 1, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [1, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [22, 23, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [23, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [2, 2, 2, 2, 2, 2, 3, 3, 3, 24, 24, 24], [13, 25, 25, 15, 15, 10, 10, 10, 26, 26, 26], [25, 25, 15, 15, 10, 10, 10, 26, 26, 26], [7, 9, 9, 10, 10, 10, 26, 26, 26], [9, 9, 10, 10, 10, 26, 26, 26], [19, 10, 10, 10, 26, 26, 26], [10, 10, 10, 26, 26, 26], [20, 20, 27, 27, 27], [23, 27, 27, 27], [27, 27, 27], [28, 28], [29], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0408 w150MassD6Chunk0408_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0408 w150MassD6Chunk0408_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0408 w150MassD6Chunk0408_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0408 w150MassD6Chunk0408_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0408 w150MassD6Chunk0408_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0408 w150MassD6Chunk0408_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0408 w150MassD6Chunk0408_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0408 w150MassD6Chunk0408_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0408 w150MassD6Chunk0408_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0408 w150MassD6Chunk0408_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0408 w150MassD6Chunk0408_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0408 w150MassD6Chunk0408_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0409 w150MassD6Chunk0409_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0409 w150MassD6Chunk0409_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0409 w150MassD6Chunk0409_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0409 w150MassD6Chunk0409_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0409 w150MassD6Chunk0409_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0409 w150MassD6Chunk0409_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0409 w150MassD6Chunk0409_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0409 w150MassD6Chunk0409_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0409 w150MassD6Chunk0409_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0409 w150MassD6Chunk0409_checked ⟨9, by decide⟩],
    161390602950985728260060282036149901347981691429725552710329771460647495965319063311476048497662040804716499684695212032⟩

theorem w150D6Packet0259_misc : w150D6Packet0259Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0259_vertices01 : sliceAll w150D6Packet0259Packet.geometry.vertices (fastVertexTest w150D6Packet0259Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0259_vertices02 : sliceAll w150D6Packet0259Packet.geometry.vertices (fastVertexTest w150D6Packet0259Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0259_vertices03 : sliceAll w150D6Packet0259Packet.geometry.vertices (fastVertexTest w150D6Packet0259Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0259_vertices04 : sliceAll w150D6Packet0259Packet.geometry.vertices (fastVertexTest w150D6Packet0259Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0259_vertices05 : sliceAll w150D6Packet0259Packet.geometry.vertices (fastVertexTest w150D6Packet0259Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0259_vertices_all : sliceLedger w150D6Packet0259Packet.geometry.vertices (fastVertexTest w150D6Packet0259Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0259_vertices01, w150D6Packet0259_vertices02, w150D6Packet0259_vertices03, w150D6Packet0259_vertices04, w150D6Packet0259_vertices05] <;> decide

theorem w150D6Packet0259_vertices_all_standard : sliceLedger w150D6Packet0259Packet.geometry.vertices (w150D6Packet0259Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0259_vertices_all

theorem w150D6Packet0259_planes01 : sliceAll w150D6Packet0259Packet.geometry.planes (fun G => G.check w150D6Packet0259Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0259_planes02 : sliceAll w150D6Packet0259Packet.geometry.planes (fun G => G.check w150D6Packet0259Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0259_planes03 : sliceAll w150D6Packet0259Packet.geometry.planes (fun G => G.check w150D6Packet0259Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0259_planes04 : sliceAll w150D6Packet0259Packet.geometry.planes (fun G => G.check w150D6Packet0259Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0259_planes05 : sliceAll w150D6Packet0259Packet.geometry.planes (fun G => G.check w150D6Packet0259Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0259_planes06 : sliceAll w150D6Packet0259Packet.geometry.planes (fun G => G.check w150D6Packet0259Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0259_planes07 : sliceAll w150D6Packet0259Packet.geometry.planes (fun G => G.check w150D6Packet0259Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0259_planes08 : sliceAll w150D6Packet0259Packet.geometry.planes (fun G => G.check w150D6Packet0259Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0259_planes09 : sliceAll w150D6Packet0259Packet.geometry.planes (fun G => G.check w150D6Packet0259Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0259_planes10 : sliceAll w150D6Packet0259Packet.geometry.planes (fun G => G.check w150D6Packet0259Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0259_planes_all : sliceLedger w150D6Packet0259Packet.geometry.planes (fun G => G.check w150D6Packet0259Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0259_planes01, w150D6Packet0259_planes02, w150D6Packet0259_planes03, w150D6Packet0259_planes04, w150D6Packet0259_planes05, w150D6Packet0259_planes06, w150D6Packet0259_planes07, w150D6Packet0259_planes08, w150D6Packet0259_planes09, w150D6Packet0259_planes10] <;> decide

theorem w150D6Packet0259_pairs01 : sliceAll (List.range w150D6Packet0259Packet.geometry.faces.length) w150D6Packet0259Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0259_pairs02 : sliceAll (List.range w150D6Packet0259Packet.geometry.faces.length) w150D6Packet0259Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0259_pairs03 : sliceAll (List.range w150D6Packet0259Packet.geometry.faces.length) w150D6Packet0259Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0259_pairs04 : sliceAll (List.range w150D6Packet0259Packet.geometry.faces.length) w150D6Packet0259Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0259_pairs05 : sliceAll (List.range w150D6Packet0259Packet.geometry.faces.length) w150D6Packet0259Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0259_pairs06 : sliceAll (List.range w150D6Packet0259Packet.geometry.faces.length) w150D6Packet0259Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0259_pairs07 : sliceAll (List.range w150D6Packet0259Packet.geometry.faces.length) w150D6Packet0259Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0259_pairs08 : sliceAll (List.range w150D6Packet0259Packet.geometry.faces.length) w150D6Packet0259Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0259_pairs09 : sliceAll (List.range w150D6Packet0259Packet.geometry.faces.length) w150D6Packet0259Packet.pairTests 32 3 = true := by
  decide +kernel

theorem w150D6Packet0259_pairs_all : sliceLedger (List.range w150D6Packet0259Packet.geometry.faces.length) w150D6Packet0259Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0259_pairs01, w150D6Packet0259_pairs02, w150D6Packet0259_pairs03, w150D6Packet0259_pairs04, w150D6Packet0259_pairs05, w150D6Packet0259_pairs06, w150D6Packet0259_pairs07, w150D6Packet0259_pairs08, w150D6Packet0259_pairs09] <;> decide

theorem w150D6Packet0259_volumes01 : sliceAll (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0259_volumes02 : sliceAll (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0259_volumes03 : sliceAll (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0259_volumes04 : sliceAll (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0259_volumes05 : sliceAll (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0259_volumes06 : sliceAll (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0259_volumes07 : sliceAll (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0259_volumes08 : sliceAll (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0259_volumes09 : sliceAll (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0259_volumes10 : sliceAll (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0259_volumes11 : sliceAll (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0259_volumes12 : sliceAll (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 2 = true := by
  decide +kernel

theorem w150D6Packet0259_volumes_all : sliceLedger (List.finRange w150D6Packet0259Packet.masses.length) (w150D6Packet0259Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0259_volumes01, w150D6Packet0259_volumes02, w150D6Packet0259_volumes03, w150D6Packet0259_volumes04, w150D6Packet0259_volumes05, w150D6Packet0259_volumes06, w150D6Packet0259_volumes07, w150D6Packet0259_volumes08, w150D6Packet0259_volumes09, w150D6Packet0259_volumes10, w150D6Packet0259_volumes11, w150D6Packet0259_volumes12] <;> decide

def w150D6Packet0259 : List (ChamberPacket 5) := [w150D6Packet0259Packet]

theorem w150D6Packet0259_checked : w150D6Packet0259.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0259_misc w150D6Packet0259_vertices_all_standard w150D6Packet0259_planes_all w150D6Packet0259_pairs_all w150D6Packet0259_volumes_all, rfl⟩

theorem w150D6Packet0259_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0259) 32651735040000000000000 81398476800 = true := by decide +kernel


end Goldbach.DS7.Finite
