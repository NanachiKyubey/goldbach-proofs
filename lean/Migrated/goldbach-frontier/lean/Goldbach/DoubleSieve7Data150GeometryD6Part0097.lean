import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part024
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0097 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7672, 7796, 8014, 8113, 8587, 10218], 14⟩, [⟨![558, 558, 566, 566, 566, 786], 1⟩, ⟨![558, 558, 600, 600, 600, 684], 1⟩, ⟨![558, 558, 570, 570, 660, 684], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![550, 566, 566, 566, 566, 786], 1⟩, ⟨![558, 558, 558, 570, 570, 786], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 6, 7, 8], ![0, 1, 3, 4, 6, 7], ![0, 1, 3, 4, 5, 6], ![0, 9, 2, 3, 4, 5], ![0, 9, 3, 6, 7, 8], ![0, 9, 3, 4, 6, 7], ![0, 9, 3, 4, 5, 6], ![0, 9, 10, 6, 7, 8], ![0, 9, 10, 11, 7, 8], ![0, 9, 10, 11, 12, 8], ![0, 9, 10, 11, 13, 12]], [
      ⟨⟨![⟨0, 30⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 4⟩], ⟨0, 16740⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 50940⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 64116⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩], ⟨16740, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨16740, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 55092⟩⟩, [4], [5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨927, 0⟩, ⟨60, 0⟩, ⟨935, 0⟩, ⟨52, 0⟩, ⟨84, 0⟩], ⟨1156932, 0⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 867⟩, ⟨0, 0⟩, ⟨0, 935⟩, ⟨0, 52⟩, ⟨0, 84⟩], ⟨0, 1089972⟩⟩, [5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 679⟩, ⟨0, 16⟩, ⟨0, 731⟩, ⟨0, 68⟩, ⟨0, 68⟩], ⟨0, 878532⟩⟩, [5, 6, 7], [11]⟩,
      ⟨⟨![⟨309, 0⟩, ⟨20, 0⟩, ⟨329, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩], ⟨385644, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 867⟩, ⟨0, 867⟩, ⟨0, 1870⟩, ⟨0, 104⟩, ⟨0, 168⟩], ⟨0, 2179944⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 4⟩], ⟨0, 47838⟩⟩, [8, 9, 10], [11]⟩,
      ⟨⟨![⟨0, 289⟩, ⟨0, 289⟩, ⟨0, 238⟩, ⟨0, 420⟩, ⟨0, 56⟩], ⟨0, 726648⟩⟩, [9], [10]⟩]⟩,
    [[0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 2, 2, 2, 2, 2, 2, 2], [4, 1, 2, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 5, 5, 5, 5], [6, 6, 7, 7, 7, 8], [9, 7, 7, 7, 8], [7, 7, 7, 8], [10, 10, 11], [12, 11], [11], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0140 w150MassD6Chunk0140_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558722242144119917990764919169246286639897738035683356311933917107207826826355814694912⟩]

theorem w150D6Packet0097_fast : w150D6Packet0097.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0097_checked : w150D6Packet0097.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0097_fast

theorem w150D6Packet0097_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0097) 32651735040000000000000 528005563200 = true := by decide +kernel

def w150D6Packet0098 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6216, 7184, 7208, 7232, 7240, 8120], 12⟩, [⟨![1540, 1808, 1808, 1808, 1808, 2028], 3⟩, ⟨![524, 600, 600, 600, 600, 676], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨11, by decide⟩],
    161390602950985728260060282036213558722242144119034567232529964527291517450956998377089613968447638343293837865190948864⟩,
  ⟨⟨⟨![7414, 8226, 8258, 8290, 8732, 9480], 14⟩, [⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![524, 600, 600, 600, 600, 676], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 3, 4], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 4⟩, ⟨0, 39⟩], ⟨0, 77400⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 88⟩, ⟨0, 43⟩, ⟨0, 4⟩, ⟨0, 39⟩], ⟨0, 127620⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 43⟩, ⟨2, 0⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨3960, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 41⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨3960, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0141 w150MassD6Chunk0141_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558722242144119034567232529977081494988224318526048668460383780470547995719594005233664⟩]

theorem w150D6Packet0098_fast : w150D6Packet0098.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0098_checked : w150D6Packet0098.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0098_fast

theorem w150D6Packet0098_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0098) 32651735040000000000000 266649600 = true := by decide +kernel


end Goldbach.DS7.Finite
