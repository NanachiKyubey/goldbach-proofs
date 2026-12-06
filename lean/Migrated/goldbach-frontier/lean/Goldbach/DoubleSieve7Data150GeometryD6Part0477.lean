import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part135
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0477 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6100, 6132, 8548, 8598, 8654, 8768], 13⟩, [⟨![474, 474, 660, 660, 660, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![464, 464, 660, 668, 668, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![480, 480, 644, 660, 660, 676], 1⟩, ⟨![468, 468, 660, 666, 666, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![480, 480, 648, 660, 660, 672], 1⟩, ⟨![466, 466, 660, 660, 672, 676], 1⟩, ⟨![472, 472, 660, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 6, 7], ![0, 1, 8, 9, 6, 7], ![0, 1, 8, 9, 10, 7], ![0, 11, 1, 3, 4, 5], ![0, 12, 2, 3, 4, 5], ![0, 12, 2, 6, 4, 5], ![0, 12, 2, 6, 7, 5], ![0, 12, 11, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5196, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨6, 0⟩, ⟨4, 0⟩], ⟨12372, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2928⟩⟩, [0, 1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 12372⟩⟩, [0, 1, 2, 3, 4, 5], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨4, 0⟩], ⟨10392, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨11052, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨11052, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 9444⟩⟩, [6], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 1980⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [7, 8, 9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 1980⟩⟩, [8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 3, 3, 3, 3], [4, 1, 1, 1, 2, 3, 3, 3, 3], [1, 1, 1, 2, 3, 3, 3, 3], [5, 5, 2, 3, 3, 3, 3], [6, 2, 3, 3, 3, 3], [2, 3, 3, 3, 3], [7, 7, 7, 7], [8, 8, 9], [10, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨83, by decide⟩],
    161390602950985728260058146049113980438373580805531979421496720228827010528232847766535359592068644021410172547381592064⟩]

theorem w150D6Packet0477_fast : w150D6Packet0477.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0477_checked : w150D6Packet0477.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0477_fast

theorem w150D6Packet0477_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0477) 32651735040000000000000 89740800 = true := by decide +kernel


end Goldbach.DS7.Finite
