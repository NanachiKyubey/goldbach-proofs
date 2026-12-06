import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part051
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0222 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4620, 4880, 6560, 6580, 6620, 6740], 10⟩, [⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 3, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 2, 3, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6972, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨5196, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5196⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6312⟩⟩, [1, 2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0305 w150MassD6Chunk0305_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0305 w150MassD6Chunk0305_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0305 w150MassD6Chunk0305_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0305 w150MassD6Chunk0305_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0305 w150MassD6Chunk0305_checked ⟨6, by decide⟩],
    161390602950985728260060282036149901348455975827238148973611310379145893484593390984361440278148741670833448872774205440⟩]

theorem w150D6Packet0222_fast : w150D6Packet0222.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0222_checked : w150D6Packet0222.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0222_fast

theorem w150D6Packet0222_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0222) 32651735040000000000000 97228800 = true := by decide +kernel


end Goldbach.DS7.Finite
