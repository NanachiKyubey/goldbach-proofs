import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part021
import Goldbach.DoubleSieve7Data150MassD6Part022
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0089 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6236, 6490, 6934, 7587, 7809, 8144], 12⟩, [⟨![558, 558, 558, 625, 625, 676], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![480, 562, 562, 660, 660, 676], 1⟩, ⟨![480, 558, 558, 660, 660, 684], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![554, 562, 562, 623, 623, 676], 1⟩, ⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![488, 558, 558, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 7, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 3, 5, 6], ![0, 9, 2, 7, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 3, 5, 6], ![0, 9, 10, 11, 5, 6]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 37⟩, ⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 45756⟩⟩, [0, 4, 7], [1, 5, 8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨45756, 0⟩⟩, [0, 1, 4, 5], [2, 6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨45756, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨35, 0⟩, ⟨43, 0⟩], ⟨68280, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩], ⟨68280, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨39, 0⟩, ⟨39, 0⟩], ⟨68280, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [0, 1, 4, 4, 4], [1, 4, 4, 4], [4, 4, 4], [0, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0124 w150MassD6Chunk0124_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0124 w150MassD6Chunk0124_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0124 w150MassD6Chunk0124_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0124 w150MassD6Chunk0124_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0124 w150MassD6Chunk0124_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0124 w150MassD6Chunk0124_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0125 w150MassD6Chunk0125_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0125 w150MassD6Chunk0125_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0125 w150MassD6Chunk0125_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0125 w150MassD6Chunk0125_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722242144119921441638092564528180357274910774634761284511962527070476402753934458880⟩]

theorem w150D6Packet0089_fast : w150D6Packet0089.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0089_checked : w150D6Packet0089.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0089_fast

theorem w150D6Packet0089_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0089) 32651735040000000000000 58437504000 = true := by decide +kernel

def w150D6Packet0090 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6117, 6360, 7164, 7386, 7722, 8451], 12⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 7, 9, 5], ![0, 10, 1, 2, 6, 7], ![0, 10, 1, 8, 6, 7], ![0, 10, 1, 8, 7, 9], ![0, 10, 11, 1, 8, 9]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨0, 10200⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 45108⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 45108⟩⟩, [3, 4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 30600⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [3, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [1, 1, 5], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0125 w150MassD6Chunk0125_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0125 w150MassD6Chunk0125_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0125 w150MassD6Chunk0125_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0126 w150MassD6Chunk0126_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0126 w150MassD6Chunk0126_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0126 w150MassD6Chunk0126_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0126 w150MassD6Chunk0126_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0126 w150MassD6Chunk0126_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0127 w150MassD6Chunk0127_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0127 w150MassD6Chunk0127_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558722242144119921441638092564528180357275668999971511323005017216006758968864643481600⟩]

theorem w150D6Packet0090_fast : w150D6Packet0090.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0090_checked : w150D6Packet0090.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0090_fast

theorem w150D6Packet0090_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0090) 32651735040000000000000 1518922238400 = true := by decide +kernel

def w150D6Packet0091 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7561, 7796, 7952, 8162, 8624, 10305], 14⟩, [⟨![550, 566, 566, 566, 566, 786], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![558, 558, 558, 570, 570, 786], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![534, 558, 558, 582, 582, 786], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 4, 5, 7], ![0, 1, 6, 4, 8, 7], ![0, 1, 6, 3, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 10, 6, 4, 5, 7], ![0, 10, 6, 4, 8, 7], ![0, 10, 6, 3, 4, 5], ![0, 10, 9, 4, 5, 7], ![0, 10, 9, 4, 8, 7], ![0, 10, 9, 11, 8, 7], ![0, 10, 9, 11, 12, 7], ![0, 10, 9, 13, 11, 12], ![0, 10, 9, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 4⟩], ⟨0, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 50940⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 59⟩, ⟨0, 8⟩, ⟨0, 8⟩], ⟨0, 71316⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨0, 0⟩⟩, [1, 5], [2, 6]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨15, 0⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨4, 0⟩], ⟨14508, 0⟩⟩, [1, 2, 5, 6], [3, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 57732⟩⟩, [4], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 68⟩, ⟨0, 51⟩, ⟨0, 59⟩, ⟨0, 76⟩, ⟨0, 8⟩], ⟨0, 147204⟩⟩, [5, 6, 7], [8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 43⟩, ⟨0, 60⟩, ⟨8, 0⟩], ⟨0, 44148⟩⟩, [5, 6, 7], [13]⟩,
      ⟨⟨![⟨0, 1156⟩, ⟨0, 987⟩, ⟨0, 883⟩, ⟨0, 1260⟩, ⟨0, 168⟩], ⟨0, 2502468⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 1156⟩, ⟨0, 867⟩, ⟨0, 1003⟩, ⟨0, 1260⟩, ⟨0, 168⟩], ⟨0, 2502468⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 916⟩, ⟨0, 695⟩, ⟨0, 799⟩, ⟨0, 1020⟩, ⟨0, 136⟩], ⟨0, 2003700⟩⟩, [8, 9], [12]⟩,
      ⟨⟨![⟨60, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨60, 0⟩, ⟨8, 0⟩], ⟨124692, 0⟩⟩, [8, 9, 10, 11, 12], [13]⟩,
      ⟨⟨![⟨0, 578⟩, ⟨0, 357⟩, ⟨0, 578⟩, ⟨0, 630⟩, ⟨0, 84⟩], ⟨0, 1251234⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 4⟩], ⟨0, 47838⟩⟩, [10, 11], [12]⟩]⟩,
    [[0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 4, 6, 6, 6, 6, 6, 7], [4, 6, 6, 6, 6, 6, 7], [6, 6, 6, 6, 6, 7], [8, 9, 9, 10, 11], [9, 9, 10, 11], [12, 13, 11], [13, 11], [11], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0127 w150MassD6Chunk0127_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0127 w150MassD6Chunk0127_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0127 w150MassD6Chunk0127_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0127 w150MassD6Chunk0127_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0127 w150MassD6Chunk0127_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0127 w150MassD6Chunk0127_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0127 w150MassD6Chunk0127_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0127 w150MassD6Chunk0127_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558722242144119921441638092564528180357275669174196082537488403192401104407617926594560⟩]

theorem w150D6Packet0091_fast : w150D6Packet0091.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0091_checked : w150D6Packet0091.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0091_fast

theorem w150D6Packet0091_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0091) 32651735040000000000000 790963250400 = true := by decide +kernel


end Goldbach.DS7.Finite
