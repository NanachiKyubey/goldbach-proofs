import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part016
import Goldbach.DoubleSieve7Data150MassD6Part017
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0076 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7293, 8064, 8844, 8979, 9717, 11103], 15⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 558, 570, 570, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![456, 570, 570, 570, 660, 774], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 3, 4], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 5, 6], ![0, 1, 8, 9, 3, 6], ![0, 1, 8, 2, 5, 6], ![0, 1, 8, 10, 11, 2], ![0, 1, 8, 9, 2, 6], ![0, 1, 8, 9, 10, 2], ![0, 2, 3, 4, 12, 13], ![0, 2, 3, 4, 5, 13], ![0, 2, 3, 5, 6, 13], ![0, 2, 7, 3, 4, 12], ![0, 14, 1, 10, 11, 2]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 38⟩], ⟨0, 61200⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨34, 0⟩], ⟨56736, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 28368⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47340⟩⟩, [0, 1, 2], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨30600, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61020⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 21⟩], ⟨0, 32832⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 21⟩], ⟨0, 32832⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 49164⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 21⟩], ⟨0, 51804⟩⟩, [6], [8, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 9⟩], ⟨32004, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 37944⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 26136⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨0, 10200⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 4464⟩⟩, [10, 11, 12], [13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34656⟩⟩, [10, 11, 12, 13], [14]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5], [1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5], [2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5], [6, 7, 8, 8, 8, 8, 4, 4, 4, 4, 5], [7, 8, 8, 8, 8, 4, 4, 4, 4, 5], [8, 8, 8, 8, 4, 4, 4, 4, 5], [9, 10, 10, 4, 4, 4, 4, 5], [11, 11, 4, 4, 4, 4, 5], [12, 4, 4, 4, 4, 5], [4, 4, 4, 4, 5], [13, 14, 15, 16], [14, 15, 16], [15, 16], [16], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0095 w150MassD6Chunk0095_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0095 w150MassD6Chunk0095_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0095 w150MassD6Chunk0095_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0095 w150MassD6Chunk0095_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0095 w150MassD6Chunk0095_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0096 w150MassD6Chunk0096_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0096 w150MassD6Chunk0096_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0096 w150MassD6Chunk0096_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0096 w150MassD6Chunk0096_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0096 w150MassD6Chunk0096_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0097 w150MassD6Chunk0097_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0097 w150MassD6Chunk0097_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0097 w150MassD6Chunk0097_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0097 w150MassD6Chunk0097_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0097 w150MassD6Chunk0097_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558722242144119921441690748710362458950624628013813346539164464763707033524491798970368⟩]

theorem w150D6Packet0076_fast : w150D6Packet0076.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0076_checked : w150D6Packet0076.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0076_fast

theorem w150D6Packet0076_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0076) 32651735040000000000000 2598009033600 = true := by decide +kernel


end Goldbach.DS7.Finite
