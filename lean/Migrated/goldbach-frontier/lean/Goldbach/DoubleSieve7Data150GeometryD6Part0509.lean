import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part146
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0509 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4600, 4620, 6520, 6620, 6740, 6900], 10⟩, [⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2460⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2460⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0874 w150MassD6Chunk0874_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0874 w150MassD6Chunk0874_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0874 w150MassD6Chunk0874_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0874 w150MassD6Chunk0874_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0874 w150MassD6Chunk0874_checked ⟨9, by decide⟩],
    161390602950985728260058146049082151750769070062921654373907109427477070378066658325200320798883329067362388323336192000⟩]

theorem w150D6Packet0509_fast : w150D6Packet0509.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0509_checked : w150D6Packet0509.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0509_fast

theorem w150D6Packet0509_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0509) 32651735040000000000000 97228800 = true := by decide +kernel


end Goldbach.DS7.Finite
