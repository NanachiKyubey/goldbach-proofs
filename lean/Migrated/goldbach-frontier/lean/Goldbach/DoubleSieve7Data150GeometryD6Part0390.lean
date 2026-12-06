import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part114
import Goldbach.DoubleSieve7Data150MassD6Part115
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0390 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2787, 3059, 3416, 3484, 4376, 4478], 6⟩, [⟨![456, 558, 558, 558, 735, 735], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![507, 507, 558, 558, 735, 735], 1⟩, ⟨![456, 524, 524, 592, 752, 752], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0681 w150MassD6Chunk0681_checked ⟨7, by decide⟩],
    161390602950985728260060282036102158317286351912078858490117679636529738988620623623414573038296223875870078581212184576⟩,
  ⟨⟨⟨![3733, 3954, 4447, 4787, 5778, 6101], 8⟩, [⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![507, 507, 558, 558, 735, 735], 1⟩, ⟨![456, 524, 524, 592, 752, 752], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 4, 5], ![0, 6, 7, 1, 2, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3828⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0681 w150MassD6Chunk0681_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0682 w150MassD6Chunk0682_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0682 w150MassD6Chunk0682_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158317286351912078858490117679636529741911623898285220409445627203682208449759486672896⟩,
  ⟨⟨⟨![3733, 3852, 4345, 4889, 5880, 6101], 8⟩, [⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![507, 507, 558, 558, 735, 735], 1⟩, ⟨![456, 524, 524, 592, 752, 752], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3600⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4512⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0682 w150MassD6Chunk0682_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0682 w150MassD6Chunk0682_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0682 w150MassD6Chunk0682_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317286351912078858490117679636529741910910274438867429663554385726012377378383200256⟩]

theorem w150D6Packet0390_fast : w150D6Packet0390.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0390_checked : w150D6Packet0390.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0390_fast

theorem w150D6Packet0390_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0390) 32651735040000000000000 5796424216800 = true := by decide +kernel

def w150D6Packet0391 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5655, 5851, 6945, 7209, 8355, 9185], 12⟩, [⟨![456, 456, 613, 613, 676, 786], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 558, 558, 735, 735], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![503, 503, 566, 566, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 2, 6, 3, 4, 5], ![0, 2, 6, 3, 7, 5], ![0, 8, 1, 3, 4, 5], ![0, 8, 9, 1, 3, 4], ![0, 8, 9, 10, 1, 3], ![0, 8, 9, 10, 11, 1], ![0, 8, 9, 6, 3, 4], ![0, 8, 6, 3, 4, 5], ![0, 8, 6, 3, 7, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4716, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨110, 0⟩, ⟨47, 0⟩, ⟨157, 0⟩, ⟨0, 0⟩], ⟨225372, 0⟩⟩, [0], [3, 4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 912⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 47⟩], ⟨1860, 0⟩⟩, [1, 2], [3, 4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨112686, 0⟩⟩, [3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩], ⟨17004, 0⟩⟩, [3], [8, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 30828⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨7572, 0⟩⟩, [4], [7]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩], ⟨0, 1860⟩⟩, [4, 5, 6, 7], [8, 9]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 30828⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨9396, 0⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩], ⟨0, 5508⟩⟩, [8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 1], [2, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3], [4, 4, 4, 4, 5, 5], [6, 6, 7, 8, 8], [9, 10, 8, 8], [10, 8, 8], [8, 8], [11], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0682 w150MassD6Chunk0682_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0682 w150MassD6Chunk0682_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0683 w150MassD6Chunk0683_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0683 w150MassD6Chunk0683_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0683 w150MassD6Chunk0683_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0683 w150MassD6Chunk0683_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0683 w150MassD6Chunk0683_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0683 w150MassD6Chunk0683_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0683 w150MassD6Chunk0683_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0684 w150MassD6Chunk0684_checked ⟨0, by decide⟩],
    161390602950985728260060282036102158317286351912078858490117679636529741911668499775617468156609074662294943489092222976⟩,
  ⟨⟨⟨![4815, 5291, 5546, 5818, 7214, 7316], 10⟩, [⟨![456, 558, 558, 558, 735, 735], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![507, 507, 558, 558, 735, 735], 1⟩, ⟨![2484, 2688, 2688, 2892, 3624, 3624], 5⟩, ⟨![456, 524, 524, 592, 752, 752], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0684 w150MassD6Chunk0684_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158317286351912078858490014835601697163610985938049504738631734802884267980939264524288⟩]

theorem w150D6Packet0391_fast : w150D6Packet0391.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0391_checked : w150D6Packet0391.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0391_fast

theorem w150D6Packet0391_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0391) 32651735040000000000000 3645885227760 = true := by decide +kernel

def w150D6Packet0392 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6792, 7217, 7608, 8322, 9984, 10477], 14⟩, [⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![507, 507, 558, 558, 735, 735], 1⟩, ⟨![2484, 2688, 2688, 2892, 3624, 3624], 5⟩, ⟨![456, 524, 524, 592, 752, 752], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 7, 1, 2, 3, 5], ![0, 7, 8, 1, 3, 5], ![0, 7, 8, 9, 1, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨1344, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4944⟩⟩, [0], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 3144⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 6060⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3828⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 1, 1], [2, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0684 w150MassD6Chunk0684_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0684 w150MassD6Chunk0684_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0684 w150MassD6Chunk0684_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0685 w150MassD6Chunk0685_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0685 w150MassD6Chunk0685_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158317286351912078858490014835601697166533989212711310575039065782690606352117539012608⟩]

theorem w150D6Packet0392_fast : w150D6Packet0392.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0392_checked : w150D6Packet0392.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0392_fast

theorem w150D6Packet0392_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0392) 32651735040000000000000 2235763626480 = true := by decide +kernel


end Goldbach.DS7.Finite
