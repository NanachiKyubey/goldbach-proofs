import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part125
import Goldbach.DoubleSieve7Data150MassD6Part126
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0431 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6707, 7081, 7336, 7795, 9859, 11622], 14⟩, [⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![524, 524, 524, 524, 718, 786], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![1014, 1014, 1065, 1065, 1470, 1572], 2⟩, ⟨![490, 524, 524, 524, 752, 786], 1⟩, ⟨![456, 524, 524, 524, 752, 820], 1⟩, ⟨![456, 456, 558, 558, 684, 888], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 524, 524, 524, 676, 896], 1⟩, ⟨![456, 456, 558, 558, 676, 896], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![524, 524, 524, 524, 676, 828], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 3, 4], ![0, 1, 6, 7, 8, 3], ![0, 9, 2, 3, 4, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 3, 4], ![0, 9, 6, 7, 8, 3], ![0, 9, 10, 2, 3, 4], ![0, 9, 10, 7, 3, 4], ![0, 9, 10, 7, 8, 3], ![0, 9, 10, 11, 2, 3], ![0, 9, 10, 11, 8, 3], ![0, 9, 10, 11, 2, 12]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1014⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩], ⟨0, 149802⟩⟩, [0], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [1, 5], [2, 3, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩], ⟨0, 98088⟩⟩, [1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [2, 6, 9], [3, 7, 10]⟩,
      ⟨⟨![⟨0, 114⟩, ⟨0, 110⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩], ⟨0, 17508⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨0, 110⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 102⟩], ⟨0, 40224⟩⟩, [4], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨0, 4⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 51⟩], ⟨0, 8484⟩⟩, [5, 6, 7], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨7572, 0⟩⟩, [8, 11], [9, 10, 12]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 102⟩], ⟨0, 40224⟩⟩, [8], [11, 12, 13]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 51⟩], ⟨0, 8484⟩⟩, [9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 34⟩], ⟨0, 13408⟩⟩, [11], [13]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 2828⟩⟩, [12], [13]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 6, 6, 6, 6, 6, 6], [2, 2, 7, 7, 7, 7, 7, 7], [4, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7], [8, 8, 9, 9, 9], [4, 10, 10, 10], [10, 10, 10], [8, 11], [12], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0748 w150MassD6Chunk0748_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0748 w150MassD6Chunk0748_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0748 w150MassD6Chunk0748_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0748 w150MassD6Chunk0748_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0748 w150MassD6Chunk0748_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0748 w150MassD6Chunk0748_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0749 w150MassD6Chunk0749_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0749 w150MassD6Chunk0749_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0749 w150MassD6Chunk0749_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0749 w150MassD6Chunk0749_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0749 w150MassD6Chunk0749_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0749 w150MassD6Chunk0749_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0749 w150MassD6Chunk0749_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0750 w150MassD6Chunk0750_checked ⟨0, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903463498097085746158398258855265356313050099290602718787272704⟩]

theorem w150D6Packet0431_fast : w150D6Packet0431.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0431_checked : w150D6Packet0431.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0431_fast

theorem w150D6Packet0431_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0431) 32651735040000000000000 3787159519800 = true := by decide +kernel

def w150D6Packet0432 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6809, 6979, 7234, 7693, 9961, 11724], 14⟩, [⟨![507, 507, 507, 507, 676, 896], 1⟩, ⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![524, 524, 524, 524, 718, 786], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![1014, 1014, 1065, 1065, 1470, 1572], 2⟩, ⟨![490, 524, 524, 524, 752, 786], 1⟩, ⟨![456, 524, 524, 524, 752, 820], 1⟩, ⟨![456, 456, 558, 558, 684, 888], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 524, 524, 524, 676, 896], 1⟩, ⟨![456, 456, 558, 558, 676, 896], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![524, 524, 524, 524, 676, 828], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 8, 3], ![0, 1, 6, 7, 3, 4], ![0, 9, 2, 3, 4, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 8, 3], ![0, 9, 6, 7, 3, 4], ![0, 9, 10, 11, 2, 3], ![0, 9, 10, 11, 8, 3], ![0, 9, 10, 11, 2, 12], ![0, 9, 10, 7, 8, 3], ![0, 9, 10, 7, 3, 4], ![0, 9, 10, 2, 3, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1014⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨59, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩, ⟨0, 51⟩], ⟨29406, 0⟩⟩, [0], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [1, 5], [2, 3, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨110, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩, ⟨0, 51⟩], ⟨81120, 0⟩⟩, [1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨2028, 0⟩⟩, [2, 6, 11], [3, 7, 12]⟩,
      ⟨⟨![⟨0, 114⟩, ⟨0, 224⟩, ⟨0, 59⟩, ⟨0, 59⟩, ⟨51, 0⟩], ⟨0, 196716⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨0, 47⟩, ⟨118, 0⟩, ⟨118, 0⟩, ⟨0, 102⟩], ⟨58812, 0⟩⟩, [4], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨53, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩, ⟨0, 51⟩], ⟨81120, 0⟩⟩, [5, 6, 7], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 59⟩, ⟨0, 59⟩, ⟨0, 59⟩, ⟨51, 0⟩], ⟨0, 85176⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 34⟩], ⟨19604, 0⟩⟩, [8], [10]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 57⟩, ⟨0, 55⟩, ⟨0, 59⟩, ⟨51, 0⟩], ⟨0, 81120⟩⟩, [8, 9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨0, 63⟩, ⟨0, 8⟩, ⟨0, 118⟩, ⟨102, 0⟩], ⟨0, 58812⟩⟩, [8, 9, 10], [13]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨0, 17⟩], ⟨27040, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩, ⟨0, 51⟩], ⟨85176, 0⟩⟩, [11, 12], [13]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 6, 6, 6, 6, 6, 6], [2, 2, 7, 7, 7, 7, 7, 7], [4, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7], [8, 9, 10, 10, 11], [12, 10, 10, 11], [10, 10, 11], [4, 13], [13], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0750 w150MassD6Chunk0750_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0750 w150MassD6Chunk0750_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0750 w150MassD6Chunk0750_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0750 w150MassD6Chunk0750_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0750 w150MassD6Chunk0750_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0750 w150MassD6Chunk0750_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0750 w150MassD6Chunk0750_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0751 w150MassD6Chunk0751_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0751 w150MassD6Chunk0751_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0751 w150MassD6Chunk0751_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0751 w150MassD6Chunk0751_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0751 w150MassD6Chunk0751_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0751 w150MassD6Chunk0751_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0751 w150MassD6Chunk0751_checked ⟨6, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903488606504027292881453602012958186978714508707876975297953792⟩]

theorem w150D6Packet0432_fast : w150D6Packet0432.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0432_checked : w150D6Packet0432.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0432_fast

theorem w150D6Packet0432_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0432) 32651735040000000000000 2997660563100 = true := by decide +kernel

def w150D6Packet0433 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6319, 6523, 6880, 7339, 9039, 10700], 13⟩, [⟨![507, 507, 558, 558, 676, 794], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![524, 524, 524, 524, 718, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![1014, 1014, 1065, 1065, 1470, 1572], 2⟩, ⟨![456, 456, 558, 558, 684, 888], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 456, 558, 558, 676, 896], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![524, 524, 524, 524, 676, 828], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 6, 4, 5], ![0, 1, 3, 6, 7, 4], ![0, 8, 2, 3, 4, 5], ![0, 8, 3, 6, 4, 5], ![0, 8, 3, 6, 7, 4], ![0, 8, 9, 2, 3, 4], ![0, 8, 9, 10, 2, 3], ![0, 8, 9, 10, 2, 11], ![0, 8, 9, 3, 7, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1014⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 51⟩, ⟨0, 59⟩, ⟨0, 59⟩, ⟨0, 51⟩], ⟨0, 156090⟩⟩, [0], [3, 4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨558, 0⟩⟩, [1, 4], [2, 5]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 59⟩, ⟨0, 59⟩, ⟨0, 51⟩], ⟨0, 104376⟩⟩, [1, 2], [3, 4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨59, 0⟩, ⟨59, 0⟩, ⟨51, 0⟩], ⟨100320, 0⟩⟩, [3, 6], [4, 5, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 59⟩, ⟨0, 4⟩, ⟨0, 51⟩], ⟨0, 69630⟩⟩, [3], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 59⟩, ⟨0, 55⟩, ⟨0, 51⟩], ⟨0, 98088⟩⟩, [4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨8, 0⟩, ⟨0, 63⟩, ⟨0, 63⟩, ⟨0, 102⟩], ⟨0, 139260⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 34⟩], ⟨0, 46420⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨57, 0⟩, ⟨57, 0⟩, ⟨51, 0⟩], ⟨98088, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 1], [2, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5], [2, 6, 6, 6, 6], [6, 6, 6, 6], [7, 7, 4], [8, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0752 w150MassD6Chunk0752_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0752 w150MassD6Chunk0752_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0752 w150MassD6Chunk0752_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0752 w150MassD6Chunk0752_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0752 w150MassD6Chunk0752_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0752 w150MassD6Chunk0752_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0752 w150MassD6Chunk0752_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0753 w150MassD6Chunk0753_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0753 w150MassD6Chunk0753_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0753 w150MassD6Chunk0753_checked ⟨2, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903061763586020998589512768332180065662419548542438495555158016⟩,
  ⟨⟨⟨![2872, 3025, 3059, 3586, 4240, 4818], 6⟩, [⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0753 w150MassD6Chunk0753_checked ⟨3, by decide⟩],
    161390602950985728260060282036102158317049209713320834921800217728753445620910051479454072464733151182508408370718834688⟩]

theorem w150D6Packet0433_fast : w150D6Packet0433.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0433_checked : w150D6Packet0433.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0433_fast

theorem w150D6Packet0433_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0433) 32651735040000000000000 1926052724700 = true := by decide +kernel


end Goldbach.DS7.Finite
