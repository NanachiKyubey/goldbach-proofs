import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part150
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0520 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4580, 4600, 4620, 6620, 6740, 8840], 10⟩, [⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![456, 456, 456, 668, 676, 888], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![464, 464, 464, 660, 676, 872], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![456, 456, 456, 672, 672, 888], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![468, 468, 468, 660, 672, 864], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0898 w150MassD6Chunk0898_checked ⟨17, by decide⟩],
    161390602950985728260058146049082151750531927864163637545666302837839226209537107376083971816402601964802741263002501120⟩]

theorem w150D6Packet0520_fast : w150D6Packet0520.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0520_checked : w150D6Packet0520.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0520_fast

theorem w150D6Packet0520_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0520) 32651735040000000000000 97228800 = true := by decide +kernel


end Goldbach.DS7.Finite
