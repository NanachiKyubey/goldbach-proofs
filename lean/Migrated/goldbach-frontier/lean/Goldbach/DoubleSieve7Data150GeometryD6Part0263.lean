import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part071
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0263 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5508, 5580, 5616, 5688, 6660, 6948], 10⟩, [⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1776⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1776⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨6, by decide⟩],
    161390602950985728260060282036149901347981691429725552710329771460647498888367113688250158099360867985486803345858363392⟩,
  ⟨⟨⟨![2760, 2912, 3944, 3952, 3968, 4064], 6⟩, [⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨7, by decide⟩],
    161390602950985728260060282036149901347981691429722101837156363624550307814026397127170976527843123406737036693769027584⟩]

theorem w150D6Packet0263_fast : w150D6Packet0263.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0263_checked : w150D6Packet0263.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0263_fast

theorem w150D6Packet0263_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0263) 32651735040000000000000 1750348800 = true := by decide +kernel


end Goldbach.DS7.Finite
