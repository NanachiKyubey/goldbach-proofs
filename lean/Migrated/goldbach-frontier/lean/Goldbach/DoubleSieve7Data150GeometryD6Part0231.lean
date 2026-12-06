import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part055
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0231 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7308, 7340, 7356, 7388, 8640, 8768], 13⟩, [⟨![567, 567, 567, 567, 660, 672], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![562, 562, 570, 570, 660, 676], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![562, 562, 564, 564, 672, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![564, 564, 570, 570, 660, 672], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![563, 563, 563, 563, 672, 676], 1⟩, ⟨![566, 566, 566, 566, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 7, 3], ![0, 1, 8, 2, 6, 7], ![0, 1, 8, 9, 6, 7], ![0, 1, 8, 9, 10, 7], ![0, 11, 1, 3, 4, 5], ![0, 12, 2, 3, 4, 5], ![0, 12, 2, 6, 3, 5], ![0, 12, 2, 6, 7, 3], ![0, 12, 11, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2928⟩⟩, [0, 1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 12372⟩⟩, [0, 1, 2, 3, 4, 5], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 9444⟩⟩, [6], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [7, 8, 9], [10]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 3, 3, 3, 3], [4, 1, 1, 1, 2, 3, 3, 3, 3], [1, 1, 1, 2, 3, 3, 3, 3], [5, 5, 2, 3, 3, 3, 3], [6, 2, 3, 3, 3, 3], [2, 3, 3, 3, 3], [7, 7, 7, 7], [8, 8, 9], [10, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨30, by decide⟩],
    161390602950985728260060282036149901348455975826354725441222130768557718430631509774800654346742591577244831162105331712⟩]

theorem w150D6Packet0231_fast : w150D6Packet0231.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0231_checked : w150D6Packet0231.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0231_fast

theorem w150D6Packet0231_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0231) 32651735040000000000000 44928000 = true := by decide +kernel

def w150D6Packet0232 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5144, 5240, 5288, 5840, 6660, 7828], 10⟩, [⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![524, 524, 524, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 582, 660, 786], 1⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨2928, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨10, 0⟩, ⟨6, 0⟩, ⟨0, 5⟩], ⟨9624, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩], ⟨0, 7260⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩], ⟨0, 7260⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨35, by decide⟩],
    161390602950985728260060282036149901347981691429725775185849785906700882246714869503891862076035551000701750147161260032⟩]

theorem w150D6Packet0232_fast : w150D6Packet0232.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0232_checked : w150D6Packet0232.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0232_fast

theorem w150D6Packet0232_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0232) 32651735040000000000000 5116802400 = true := by decide +kernel


end Goldbach.DS7.Finite
