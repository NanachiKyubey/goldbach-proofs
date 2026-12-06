import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part115
import Goldbach.DoubleSieve7Data150MassD6Part116
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0396 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4985, 5291, 5546, 5818, 7095, 7265], 10⟩, [⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![507, 507, 558, 558, 735, 735], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![2484, 2688, 2688, 2892, 3624, 3624], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0690 w150MassD6Chunk0690_checked ⟨0, by decide⟩],
    161390602950985728260060282036102158317286351912078851750028168814037217867235440956402906629779677055463231841653227520⟩,
  ⟨⟨⟨![5053, 5257, 5512, 5852, 7129, 7197], 10⟩, [⟨![524, 524, 524, 592, 718, 718], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![507, 507, 558, 558, 735, 735], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![2484, 2688, 2688, 2892, 3624, 3624], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0690 w150MassD6Chunk0690_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158317286351912078851750028168814037217866521817110049926847706859099267159460549754880⟩]

theorem w150D6Packet0396_fast : w150D6Packet0396.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0396_checked : w150D6Packet0396.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0396_fast

theorem w150D6Packet0396_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0396) 32651735040000000000000 883264642560 = true := by decide +kernel

def w150D6Packet0397 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8479, 8855, 9598, 9878, 11591, 12799], 17⟩, [⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![507, 507, 558, 558, 735, 735], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![507, 507, 558, 566, 676, 786], 1⟩, ⟨![507, 507, 562, 562, 676, 786], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![503, 503, 566, 566, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 8, 9, 10], ![0, 6, 7, 8, 11, 10], ![0, 6, 7, 12, 9, 10], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 9, 4], ![0, 6, 7, 12, 4, 5], ![0, 6, 7, 12, 9, 4], ![0, 13, 6, 8, 9, 4], ![0, 13, 6, 8, 9, 10], ![0, 13, 6, 8, 11, 10], ![0, 13, 14, 6, 11, 10]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 51⟩], ⟨0, 94032⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0], [2, 3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 95856⟩⟩, [0], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 51⟩], ⟨0, 37116⟩⟩, [1], [2, 3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 102⟩, ⟨0, 102⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 102⟩], ⟨0, 234576⟩⟩, [1], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨43, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 43404⟩⟩, [2, 10], [3, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 43⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨43404, 0⟩⟩, [2, 3, 6], [4, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨51, 0⟩], ⟨43404, 0⟩⟩, [2, 3, 4], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 98⟩, ⟨0, 98⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 191172⟩⟩, [2, 3, 4, 5, 6, 7, 8], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 51⟩], ⟨0, 43404⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 6⟩, ⟨0, 2⟩, ⟨0, 51⟩], ⟨0, 43404⟩⟩, [5], [7, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 51⟩], ⟨0, 43404⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 51⟩], ⟨0, 43404⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 102⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 191172⟩⟩, [9, 10, 11], [12]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4], [5, 6, 7, 7, 7, 7, 8, 8, 8, 8], [6, 7, 7, 7, 7, 8, 8, 8, 8], [7, 7, 7, 7, 8, 8, 8, 8], [9, 10, 10, 8, 8, 8, 8], [6, 6, 8, 8, 8, 8], [11, 8, 8, 8, 8], [8, 8, 8, 8], [12, 12, 13], [5, 13], [13], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0690 w150MassD6Chunk0690_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0690 w150MassD6Chunk0690_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0690 w150MassD6Chunk0690_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0691 w150MassD6Chunk0691_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0691 w150MassD6Chunk0691_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0691 w150MassD6Chunk0691_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0691 w150MassD6Chunk0691_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0691 w150MassD6Chunk0691_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0692 w150MassD6Chunk0692_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0692 w150MassD6Chunk0692_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0692 w150MassD6Chunk0692_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0692 w150MassD6Chunk0692_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0692 w150MassD6Chunk0692_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317286351912078851750028168814037217867280042446799965340761548035549725571258777600⟩]

theorem w150D6Packet0397_fast : w150D6Packet0397.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0397_checked : w150D6Packet0397.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0397_fast

theorem w150D6Packet0397_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0397) 32651735040000000000000 1428431412000 = true := by decide +kernel


end Goldbach.DS7.Finite
