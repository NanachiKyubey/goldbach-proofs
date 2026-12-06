import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part059
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0242 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4840, 5356, 5692, 6152, 6660, 7300], 10⟩, [⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![456, 558, 558, 660, 672, 696], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 8, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 12336⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 10104⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 13248⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨9900, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0350 w150MassD6Chunk0350_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0350 w150MassD6Chunk0350_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0350 w150MassD6Chunk0350_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0350 w150MassD6Chunk0350_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0350 w150MassD6Chunk0350_checked ⟨10, by decide⟩],
    161390602950985728260060282036149901347981691429725768442559254500044449573402047972162490161595948635909275319007182848⟩]

theorem w150D6Packet0242_fast : w150D6Packet0242.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0242_checked : w150D6Packet0242.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0242_fast

theorem w150D6Packet0242_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0242) 32651735040000000000000 905317689600 = true := by decide +kernel


end Goldbach.DS7.Finite
