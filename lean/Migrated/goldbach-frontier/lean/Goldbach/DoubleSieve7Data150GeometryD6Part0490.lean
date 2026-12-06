import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part138
import Goldbach.DoubleSieve7Data150MassD6Part139
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0490 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6572, 6596, 9088, 9300, 9356, 9488], 14⟩, [⟨![460, 460, 660, 672, 672, 676], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![480, 480, 644, 660, 660, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![464, 464, 660, 668, 668, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![464, 464, 652, 672, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 4], ![0, 1, 2, 7, 8, 4], ![0, 1, 3, 4, 5, 9], ![0, 1, 3, 6, 5, 9], ![0, 1, 3, 6, 10, 9], ![0, 11, 12, 4, 5, 9], ![0, 11, 3, 4, 5, 9], ![0, 11, 3, 6, 5, 9], ![0, 11, 3, 6, 10, 9], ![0, 11, 1, 2, 6, 5], ![0, 11, 1, 6, 5, 9], ![0, 11, 1, 6, 10, 9], ![0, 11, 13, 12, 5, 9], ![0, 11, 13, 1, 2, 5], ![0, 11, 13, 1, 5, 9]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨708, 0⟩⟩, [0, 4], [1, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 708⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩], ⟨9480, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨684, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨1980, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨4, 0⟩], ⟨9480, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 5⟩], ⟨0, 6084⟩⟩, [7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [7, 8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 5⟩], ⟨0, 8772⟩⟩, [8, 14], [9, 10, 15, 16]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨0, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨6, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨5376, 0⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨5, 0⟩], ⟨3396, 0⟩⟩, [11, 12, 13], [14, 15, 16]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨5376, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩], ⟨8772, 0⟩⟩, [15], [16]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [0, 0, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [6, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [7, 7, 7, 8, 8, 8, 8, 8, 8], [9, 9, 8, 8, 8, 8, 8, 8], [10, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8], [11, 11, 12, 12, 12], [13, 12, 12, 12], [12, 12, 12], [9, 9], [14], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨54, by decide⟩],
    161390602950985728260058146049113980437899296408015932285041773474231424856907628572594857348708336821031194257667391488⟩]

theorem w150D6Packet0490_fast : w150D6Packet0490.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0490_checked : w150D6Packet0490.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0490_fast

theorem w150D6Packet0490_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0490) 32651735040000000000000 328089600 = true := by decide +kernel

def w150D6Packet0491 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6970, 7026, 9844, 9924, 10004, 10232], 15⟩, [⟨![472, 472, 660, 660, 660, 676], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![464, 464, 660, 668, 668, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![480, 480, 644, 660, 660, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![466, 466, 660, 660, 672, 676], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 3, 4, 8, 9], ![0, 1, 3, 4, 5, 9], ![0, 1, 3, 10, 8, 9], ![0, 1, 3, 10, 11, 9], ![0, 1, 3, 6, 5, 9], ![0, 1, 3, 6, 11, 9], ![0, 12, 13, 1, 11, 9], ![0, 12, 1, 7, 6, 5], ![0, 12, 1, 6, 5, 9], ![0, 12, 1, 6, 11, 9], ![0, 14, 1, 10, 8, 9], ![0, 14, 1, 10, 11, 9], ![0, 14, 13, 1, 11, 9]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨1980, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨1980, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 10092⟩⟩, [0, 1, 2, 10], [3, 4, 5, 6, 7, 8, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [13, 14, 15]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩], ⟨10092, 0⟩⟩, [3, 5, 6], [4, 7, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 9432⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 2⟩], ⟨0, 8112⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [5, 13], [6, 14]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [7, 11], [8, 12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨5, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 6036⟩⟩, [9, 10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [13, 14], [15]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4], [5, 6, 6, 7, 7, 3, 3, 3, 3, 4, 4, 4], [6, 6, 7, 7, 3, 3, 3, 3, 4, 4, 4], [8, 5, 5, 3, 3, 3, 3, 4, 4, 4], [5, 5, 3, 3, 3, 3, 4, 4, 4], [9, 3, 3, 3, 3, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4], [10, 10, 10, 11, 11, 11], [2, 2, 11, 11, 11], [9, 11, 11, 11], [11, 11, 11], [8, 12], [12], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0829 w150MassD6Chunk0829_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0829 w150MassD6Chunk0829_checked ⟨1, by decide⟩],
    161390602950985728260058146049113980437899296408015932285041773474231424857665853909344895841763025757313760368376414208⟩]

theorem w150D6Packet0491_fast : w150D6Packet0491.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0491_checked : w150D6Packet0491.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0491_fast

theorem w150D6Packet0491_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0491) 32651735040000000000000 1561881600 = true := by decide +kernel


end Goldbach.DS7.Finite
