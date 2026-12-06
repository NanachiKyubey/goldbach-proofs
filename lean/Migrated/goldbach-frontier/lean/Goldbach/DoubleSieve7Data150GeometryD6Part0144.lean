import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part036
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0144 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2772, 3276, 3432, 3456, 3936, 4728], 6⟩, [⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 558, 570, 570, 660, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0211 w150MassD6Chunk0211_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722005001921163418122521236985161157789344516884751307289311954574985318402296381440⟩,
  ⟨⟨⟨![6442, 7198, 7354, 7402, 8126, 10278], 13⟩, [⟨![456, 566, 566, 566, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 558, 570, 570, 660, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩, ⟨![480, 558, 558, 558, 660, 786], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![534, 558, 558, 582, 582, 786], 1⟩, ⟨![550, 566, 566, 566, 566, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 3, 4, 5], ![0, 6, 7, 1, 4, 5], ![0, 6, 7, 8, 1, 5], ![0, 6, 9, 1, 3, 5], ![0, 6, 9, 8, 1, 5], ![0, 6, 9, 10, 1, 3], ![0, 6, 9, 10, 11, 1], ![0, 12, 6, 9, 10, 11]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0], [1, 2, 3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 47⟩], ⟨0, 80136⟩⟩, [0], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 39⟩, ⟨0, 26⟩, ⟨8, 0⟩], ⟨0, 38868⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨0, 4⟩, ⟨0, 21⟩], ⟨0, 28404⟩⟩, [1], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨61380, 0⟩⟩, [1, 2, 3, 4, 5, 6, 7], [8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5628⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 17148⟩⟩, [2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 51⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 61380⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨19, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨30690, 0⟩⟩, [4], [6, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨30690, 0⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨47, 0⟩, ⟨21, 0⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨61380, 0⟩⟩, [6], [7]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 0, 1], [2, 2, 3, 3, 3, 3, 4], [5, 6, 6, 6, 6, 4], [6, 6, 6, 6, 4], [7, 8, 8, 4], [9, 9, 4], [10, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0211 w150MassD6Chunk0211_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0211 w150MassD6Chunk0211_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0211 w150MassD6Chunk0211_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0211 w150MassD6Chunk0211_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0211 w150MassD6Chunk0211_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0211 w150MassD6Chunk0211_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0211 w150MassD6Chunk0211_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0211 w150MassD6Chunk0211_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0211 w150MassD6Chunk0211_checked ⟨12, by decide⟩],
    161390602950985728260060282036213558722005001921163418122521236985161157789344691109322521772697930969330757155579494400⟩]

theorem w150D6Packet0144_fast : w150D6Packet0144.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0144_checked : w150D6Packet0144.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0144_fast

theorem w150D6Packet0144_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0144) 32651735040000000000000 42799104000 = true := by decide +kernel

def w150D6Packet0145 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5306, 5518, 5650, 7141, 7207, 8778], 11⟩, [⟨![456, 519, 519, 660, 660, 786], 1⟩, ⟨![480, 480, 480, 660, 660, 840], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![1014, 1014, 1014, 1293, 1293, 1572], 2⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![480, 507, 507, 660, 660, 786], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 3, 4], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 13⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 26544⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 9⟩, ⟨0, 25⟩], ⟨0, 26544⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 9⟩, ⟨0, 0⟩], ⟨0, 10044⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0211 w150MassD6Chunk0211_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0212 w150MassD6Chunk0212_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0212 w150MassD6Chunk0212_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0212 w150MassD6Chunk0212_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0212 w150MassD6Chunk0212_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722005001921163640489425095143660870443215369464472089925324021854347238150303121408⟩,
  ⟨⟨⟨![3459, 3486, 3540, 4566, 4593, 5556], 7⟩, [⟨![498, 498, 498, 660, 660, 786], 1⟩, ⟨![480, 480, 480, 660, 660, 840], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![1014, 1014, 1014, 1293, 1293, 1572], 2⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![480, 507, 507, 660, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0212 w150MassD6Chunk0212_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558722005001921163640489425095143660870442501745618119110143251203898151165769199648768⟩]

theorem w150D6Packet0145_fast : w150D6Packet0145.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0145_checked : w150D6Packet0145.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0145_fast

theorem w150D6Packet0145_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0145) 32651735040000000000000 99659694600 = true := by decide +kernel


end Goldbach.DS7.Finite
