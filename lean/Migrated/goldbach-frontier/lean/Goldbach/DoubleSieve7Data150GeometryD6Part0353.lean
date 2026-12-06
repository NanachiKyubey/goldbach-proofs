import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part105
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0353 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7814, 7842, 7888, 7916, 9428, 9512], 14⟩, [⟨![558, 558, 568, 568, 672, 676], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![558, 558, 562, 562, 676, 684], 1⟩, ⟨![562, 562, 564, 564, 672, 676], 1⟩, ⟨![558, 558, 564, 564, 672, 684], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 2, 7, 8, 5], ![0, 1, 3, 4, 5, 9], ![0, 1, 3, 6, 5, 9], ![0, 1, 3, 6, 10, 9], ![0, 11, 1, 2, 7, 8], ![0, 12, 2, 3, 4, 5], ![0, 12, 2, 3, 6, 5], ![0, 12, 2, 7, 6, 5], ![0, 12, 2, 7, 8, 5], ![0, 12, 11, 2, 7, 8], ![0, 12, 11, 7, 6, 5], ![0, 12, 11, 7, 8, 5], ![0, 12, 11, 13, 6, 5]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [0, 8], [1, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [0, 1, 8, 9], [2, 3, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨7656, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2924⟩⟩, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11], [7, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 9000⟩⟩, [0, 1, 2, 3, 4, 5, 6], [8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [2, 10], [3, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1116⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨7656, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3152⟩⟩, [7], [8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 10116⟩⟩, [8, 9, 10, 11], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 4268⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨9, 0⟩], ⟨12804, 0⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 9⟩], ⟨0, 12804⟩⟩, [13, 14], [15]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4], [5, 2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4], [6, 6, 3, 4, 4, 4, 4, 4, 4, 4, 4], [7, 3, 4, 4, 4, 4, 4, 4, 4, 4], [3, 4, 4, 4, 4, 4, 4, 4, 4], [8, 8, 8, 8, 8, 8, 8, 8], [0, 1, 1, 3, 9, 9, 9], [1, 1, 3, 9, 9, 9], [5, 3, 9, 9, 9], [3, 9, 9, 9], [10, 10, 10], [11, 12], [12], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨50, by decide⟩],
    161390602950985728260060282036118072660851465083740733840885787480195703566413311439122786418529834710994178093782925312⟩]

theorem w150D6Packet0353_fast : w150D6Packet0353.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0353_checked : w150D6Packet0353.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0353_fast

theorem w150D6Packet0353_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0353) 32651735040000000000000 23040000 = true := by decide +kernel

def w150D6Packet0354 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7263, 7287, 7299, 7323, 8756, 8872], 13⟩, [⟨![563, 563, 563, 563, 672, 676], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![558, 558, 564, 564, 672, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![562, 562, 564, 564, 672, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 7, 6, 5], ![0, 1, 8, 9, 6, 5], ![0, 1, 8, 9, 10, 5], ![0, 11, 1, 2, 3, 4], ![0, 11, 2, 3, 4, 5], ![0, 11, 2, 3, 6, 5], ![0, 11, 2, 7, 6, 5], ![0, 11, 12, 7, 6, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2924⟩⟩, [0, 1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 10116⟩⟩, [0, 1, 2, 3, 4, 5], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 5612⟩⟩, [6], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨5, 0⟩, ⟨0, 5⟩, ⟨0, 15⟩], ⟨0, 16836⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨4, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 15⟩], ⟨0, 16836⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 15⟩], ⟨0, 16836⟩⟩, [7, 8, 9], [10]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 4, 4, 4, 4], [1, 2, 2, 2, 3, 4, 4, 4, 4], [2, 2, 2, 3, 4, 4, 4, 4], [5, 5, 3, 4, 4, 4, 4], [6, 3, 4, 4, 4, 4], [3, 4, 4, 4, 4], [7, 7, 7, 7], [8, 9, 10], [9, 10], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0626 w150MassD6Chunk0626_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0627 w150MassD6Chunk0627_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0627 w150MassD6Chunk0627_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0627 w150MassD6Chunk0627_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0627 w150MassD6Chunk0627_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0627 w150MassD6Chunk0627_checked ⟨4, by decide⟩],
    161390602950985728260060282036118072660851465083740733840885787480195703566413485663694000901915811105339616847066038272⟩]

theorem w150D6Packet0354_fast : w150D6Packet0354.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0354_checked : w150D6Packet0354.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0354_fast

theorem w150D6Packet0354_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0354) 32651735040000000000000 24249600 = true := by decide +kernel


end Goldbach.DS7.Finite
