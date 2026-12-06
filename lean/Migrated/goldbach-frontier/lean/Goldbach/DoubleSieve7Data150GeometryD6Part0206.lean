import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part046
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0206 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4212, 4464, 5868, 5904, 5952, 6000], 9⟩, [⟨![456, 504, 660, 660, 660, 660], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 6], ![0, 8, 1, 2, 4, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4716, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [0, 1, 2], [3]⟩]⟩,
    [[0, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨7, by decide⟩],
    161390602950985728260060282036149901349404544622270243246521203888337064825727378698742367778759978199026273230784561152⟩]

theorem w150D6Packet0206_fast : w150D6Packet0206.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0206_checked : w150D6Packet0206.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0206_fast

theorem w150D6Packet0206_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0206) 32651735040000000000000 1679616000 = true := by decide +kernel


end Goldbach.DS7.Finite
