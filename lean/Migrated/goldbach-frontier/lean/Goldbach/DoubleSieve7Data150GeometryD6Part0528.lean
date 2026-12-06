import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part154
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0528 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2744, 2760, 3944, 3968, 4064, 4120], 6⟩, [⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨3, by decide⟩],
    161390602950985728260058146049066237407203956890372466462393073955475498445120447041196836854467367638878138426437140480⟩,
  ⟨⟨⟨![2752, 2792, 3952, 3968, 4064, 4072], 6⟩, [⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨4, by decide⟩],
    161390602950985728260058146049066237407203956890369015589219678673581778144141432376267716181668431659175692256445202432⟩,
  ⟨⟨⟨![3216, 3240, 4604, 4636, 4740, 4764], 7⟩, [⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2460⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨6, by decide⟩],
    161390602950985728260058146049066237407203956890369015589219678673581781067144707038073552588999411465514063434719690752⟩]

theorem w150D6Packet0528_fast : w150D6Packet0528.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0528_checked : w150D6Packet0528.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0528_fast

theorem w150D6Packet0528_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0528) 32651735040000000000000 58982400 = true := by decide +kernel

def w150D6Packet0529 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5518, 5538, 7884, 7996, 8122, 8142], 12⟩, [⟨![458, 458, 660, 672, 676, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 678, 678], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩, ⟨![460, 460, 656, 672, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 7, 2, 3, 4, 5], ![0, 7, 2, 3, 6, 5], ![0, 7, 8, 3, 4, 5], ![0, 7, 8, 3, 6, 5], ![0, 7, 8, 9, 4, 5], ![0, 7, 8, 10, 3, 4], ![0, 7, 8, 10, 9, 4], ![0, 7, 8, 10, 9, 11], ![0, 7, 9, 2, 4, 5], ![0, 9, 1, 2, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨660, 0⟩⟩, [0, 2], [1, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨0, 1548⟩⟩, [0, 1], [2, 3, 4, 5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2940, 0⟩⟩, [0, 1, 2, 3], [10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 3576⟩⟩, [2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨6036, 0⟩⟩, [2, 3, 4, 5, 6, 7, 8, 9, 10], [11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨4236, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 636⟩⟩, [4, 5, 7], [6, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 3576⟩⟩, [4, 5], [7, 8, 9]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 1⟩, ⟨6, 0⟩], ⟨10092, 0⟩⟩, [4, 5, 6, 7, 8, 9], [10]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 6⟩, ⟨1, 0⟩, ⟨0, 6⟩], ⟨0, 10092⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨12, 0⟩⟩, [7], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨708, 0⟩⟩, [8], [9]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 2], [0, 3, 3, 3, 3, 3, 3, 2, 4], [3, 3, 3, 3, 3, 3, 2, 4], [5, 6, 7, 7, 7, 8, 4], [6, 7, 7, 7, 8, 4], [9, 9, 9, 8, 4], [6, 10, 8, 4], [11, 8, 4], [8, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨18, by decide⟩],
    161390602950985728260058146049066237407203956890369015589219678673581781066431083191720572806926593509317991053616218112⟩,
  ⟨⟨⟨![2752, 2760, 3952, 3968, 4064, 4104], 6⟩, [⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨19, by decide⟩],
    161390602950985728260058146049066237407203956890369015589219678673581781067189308528470611299981282445600557164325240832⟩]

theorem w150D6Packet0529_fast : w150D6Packet0529.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0529_checked : w150D6Packet0529.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0529_fast

theorem w150D6Packet0529_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0529) 32651735040000000000000 73612800 = true := by decide +kernel

def w150D6Packet0530 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5496, 5712, 6096, 7944, 8136, 9816], 12⟩, [⟨![456, 511, 511, 660, 676, 786], 1⟩, ⟨![456, 456, 456, 668, 676, 888], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![464, 507, 507, 660, 676, 786], 1⟩, ⟨![456, 507, 507, 668, 676, 786], 1⟩, ⟨![456, 456, 558, 668, 676, 786], 1⟩, ⟨![456, 507, 507, 660, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![464, 464, 464, 660, 676, 872], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 2, 3, 4], ![0, 1, 8, 2, 7, 4], ![0, 1, 8, 9, 3, 4], ![0, 10, 1, 2, 3, 6], ![0, 10, 1, 8, 2, 3], ![0, 10, 1, 8, 9, 3], ![0, 10, 11, 2, 3, 6]], [
      ⟨⟨![⟨0, 43⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 54084⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 44916⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 99000⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨79392, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 79392⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨54084, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 87744⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨19608, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 5, 3, 3, 3, 3], [5, 3, 3, 3, 3], [3, 3, 3, 3], [6, 6, 7], [8, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0923 w150MassD6Chunk0923_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0924 w150MassD6Chunk0924_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0924 w150MassD6Chunk0924_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0924 w150MassD6Chunk0924_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0924 w150MassD6Chunk0924_checked ⟨3, by decide⟩],
    161390602950985728260058146049066237406966814691614665313725604570956011612666816534157603774774173486466407712096780288⟩]

theorem w150D6Packet0530_fast : w150D6Packet0530.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0530_checked : w150D6Packet0530.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0530_fast

theorem w150D6Packet0530_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0530) 32651735040000000000000 10626969600 = true := by decide +kernel


end Goldbach.DS7.Finite
