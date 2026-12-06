import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part057
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0239 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6580, 7252, 7756, 8876, 9324, 10612], 14⟩, [⟨![456, 519, 519, 660, 660, 786], 1⟩, ⟨![456, 513, 513, 660, 672, 786], 1⟩, ⟨![456, 558, 558, 660, 672, 696], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩, ⟨![456, 558, 558, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 6, 4, 5], ![0, 1, 3, 6, 7, 5], ![0, 8, 3, 6, 4, 5], ![0, 8, 3, 6, 7, 5], ![0, 8, 9, 10, 4, 5], ![0, 8, 9, 10, 11, 5], ![0, 8, 9, 12, 11, 5], ![0, 8, 9, 12, 7, 5], ![0, 8, 9, 6, 4, 5], ![0, 8, 9, 6, 7, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 8, 3, 4, 5], ![0, 13, 8, 10, 4, 5], ![0, 13, 8, 10, 11, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 15936⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 5592⟩⟩, [0, 1, 2], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5628⟩⟩, [1, 3, 5, 6, 9], [2, 4, 7, 8, 10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 17⟩], ⟨0, 13704⟩⟩, [3, 4], [5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [3, 4, 5, 6, 7, 8, 9, 10], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 9900⟩⟩, [5, 13], [6, 14]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 6⟩, ⟨9, 0⟩], ⟨0, 6984⟩⟩, [5, 6], [9, 10]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩], ⟨4272, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨15528, 0⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 10764⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 8532⟩⟩, [12], [13, 14]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [6, 3, 3, 7, 7, 5, 5, 5, 5], [3, 3, 7, 7, 5, 5, 5, 5], [8, 9, 9, 5, 5, 5, 5], [9, 9, 5, 5, 5, 5], [3, 5, 5, 5, 5], [5, 5, 5, 5], [10, 10, 10], [11, 11], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0341 w150MassD6Chunk0341_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0341 w150MassD6Chunk0341_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0341 w150MassD6Chunk0341_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0341 w150MassD6Chunk0341_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0341 w150MassD6Chunk0341_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0341 w150MassD6Chunk0341_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0342 w150MassD6Chunk0342_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0342 w150MassD6Chunk0342_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0342 w150MassD6Chunk0342_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0342 w150MassD6Chunk0342_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0342 w150MassD6Chunk0342_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0342 w150MassD6Chunk0342_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0342 w150MassD6Chunk0342_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0342 w150MassD6Chunk0342_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0342 w150MassD6Chunk0342_checked ⟨8, by decide⟩],
    161390602950985728260060282036149901347981691429725775182545921287704398240155819727070158570882054271052395594892967936⟩]

theorem w150D6Packet0239_fast : w150D6Packet0239.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0239_checked : w150D6Packet0239.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0239_fast

theorem w150D6Packet0239_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0239) 32651735040000000000000 1471141245600 = true := by decide +kernel


end Goldbach.DS7.Finite
