import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part106
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0359 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6536, 6872, 7176, 7784, 9448, 12584], 14⟩, [⟨![456, 456, 456, 656, 676, 900], 1⟩, ⟨![507, 507, 507, 507, 672, 900], 1⟩, ⟨![456, 524, 524, 524, 672, 900], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 558, 558, 676, 896], 1⟩, ⟨![456, 524, 524, 524, 676, 896], 1⟩, ⟨![507, 507, 507, 507, 676, 896], 1⟩, ⟨![456, 456, 556, 556, 676, 900], 1⟩, ⟨![506, 506, 506, 506, 676, 900], 1⟩, ⟨![1368, 1568, 1568, 1568, 2028, 2700], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 6], ![0, 1, 2, 4, 6, 7], ![0, 1, 4, 6, 8, 7], ![0, 9, 1, 2, 3, 6], ![0, 9, 1, 2, 6, 7], ![0, 9, 1, 6, 8, 7], ![0, 9, 10, 11, 2, 7], ![0, 9, 10, 1, 2, 7], ![0, 9, 10, 1, 8, 7]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨36300, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨36300, 0⟩⟩, [0, 1, 4], [2, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨36300, 0⟩⟩, [0, 1, 2, 4, 5], [3, 6]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨0, 50⟩, ⟨0, 49⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 101400⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨0, 48⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 101400⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨16, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨34408, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨16, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨45900, 0⟩⟩, [8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [1, 2, 4, 4, 4], [2, 4, 4, 4], [4, 4, 4], [5, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0633 w150MassD6Chunk0633_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0633 w150MassD6Chunk0633_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0633 w150MassD6Chunk0633_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0633 w150MassD6Chunk0633_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0633 w150MassD6Chunk0633_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0634 w150MassD6Chunk0634_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0634 w150MassD6Chunk0634_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0634 w150MassD6Chunk0634_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0634 w150MassD6Chunk0634_checked ⟨3, by decide⟩],
    161390602950985728260060282036118072660614322885869807153844187265706100351374516468707891984718446618721262946165456896⟩]

theorem w150D6Packet0359_fast : w150D6Packet0359.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0359_checked : w150D6Packet0359.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0359_fast

theorem w150D6Packet0359_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0359) 32651735040000000000000 24974476800 = true := by decide +kernel


end Goldbach.DS7.Finite
