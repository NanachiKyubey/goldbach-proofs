import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part083
import Goldbach.DoubleSieve7Data150MassD6Part084
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0302 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5568, 5632, 5728, 5920, 7992, 12360], 12⟩, [⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![456, 456, 456, 456, 672, 1104], 1⟩, ⟨![456, 456, 456, 546, 672, 1014], 1⟩, ⟨![456, 456, 501, 501, 672, 1014], 1⟩, ⟨![957, 957, 957, 957, 1344, 2028], 2⟩, ⟨![456, 486, 486, 486, 672, 1014], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![456, 456, 507, 507, 660, 1014], 1⟩, ⟨![963, 963, 963, 963, 1320, 2028], 2⟩, ⟨![456, 490, 490, 490, 660, 1014], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 6252⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 6252⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 6252⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 3300⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0497 w150MassD6Chunk0497_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0497 w150MassD6Chunk0497_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0497 w150MassD6Chunk0497_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0498 w150MassD6Chunk0498_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0498 w150MassD6Chunk0498_checked ⟨1, by decide⟩],
    161390602950985728260060282036149901347537049807054480995526544594336960814152486910103253788480900835987884753884807168⟩]

theorem w150D6Packet0302_fast : w150D6Packet0302.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0302_checked : w150D6Packet0302.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0302_fast

theorem w150D6Packet0302_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0302) 32651735040000000000000 96298275600 = true := by decide +kernel

def w150D6Packet0303 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7572, 9024, 9576, 9852, 10776, 10800], 16⟩, [⟨![456, 600, 600, 600, 672, 672], 1⟩, ⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![546, 570, 570, 570, 672, 672], 1⟩, ⟨![550, 566, 566, 566, 676, 676], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩, ⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![456, 566, 566, 660, 676, 676], 1⟩, ⟨![456, 568, 568, 660, 672, 676], 1⟩, ⟨![1368, 1792, 1792, 1792, 2028, 2028], 3⟩, ⟨![1368, 1796, 1796, 1796, 2016, 2028], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 9, 7, 5], ![0, 10, 8, 6, 4, 5], ![0, 10, 8, 6, 7, 5], ![0, 10, 8, 9, 7, 5], ![0, 10, 11, 9, 7, 5]], [
      ⟨⟨![⟨0, 48⟩, ⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 45⟩], ⟨0, 134928⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 45⟩, ⟨0, 47⟩, ⟨0, 46⟩, ⟨0, 45⟩], ⟨0, 134928⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 15⟩], ⟨0, 44976⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 46⟩], ⟨0, 83256⟩⟩, [1, 3, 6], [2, 4, 7]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 45⟩, ⟨0, 47⟩, ⟨0, 46⟩, ⟨0, 92⟩], ⟨0, 166512⟩⟩, [3, 4, 6, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 48⟩, ⟨0, 92⟩], ⟨0, 166512⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [3, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [3, 4, 5], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0498 w150MassD6Chunk0498_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0498 w150MassD6Chunk0498_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0498 w150MassD6Chunk0498_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0498 w150MassD6Chunk0498_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0498 w150MassD6Chunk0498_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0498 w150MassD6Chunk0498_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0499 w150MassD6Chunk0499_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0499 w150MassD6Chunk0499_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0499 w150MassD6Chunk0499_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0499 w150MassD6Chunk0499_checked ⟨3, by decide⟩],
    161390602950985728260060282036118072661325749482143655435559467515755245791194040756585538712894044561278665354821763072⟩]

theorem w150D6Packet0303_fast : w150D6Packet0303.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0303_checked : w150D6Packet0303.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0303_fast

theorem w150D6Packet0303_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0303) 32651735040000000000000 37385856000 = true := by decide +kernel

def w150D6Packet0304 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8242, 8488, 8980, 10314, 10776, 10800], 16⟩, [⟨![532, 532, 532, 660, 672, 672], 1⟩, ⟨![558, 558, 558, 582, 672, 672], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![476, 558, 558, 660, 672, 676], 1⟩, ⟨![472, 558, 558, 660, 676, 676], 1⟩, ⟨![480, 558, 558, 660, 672, 672], 1⟩, ⟨![558, 558, 558, 574, 676, 676], 1⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![1588, 1588, 1588, 1980, 2028, 2028], 3⟩, ⟨![1592, 1592, 1592, 1980, 2016, 2028], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 11, 9, 4, 5], ![0, 10, 8, 3, 4, 5], ![0, 10, 8, 3, 6, 5], ![0, 10, 8, 9, 4, 5]], [
      ⟨⟨![⟨39, 0⟩, ⟨43, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨82, 0⟩], ⟨147600, 0⟩⟩, [0, 3, 7], [1, 4, 8]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨43, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩], ⟨118704, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 41⟩, ⟨0, 39⟩], ⟨0, 118704⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 39128⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 41⟩, ⟨0, 82⟩], ⟨0, 147600⟩⟩, [3, 4, 7, 8], [5, 9]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨39, 0⟩, ⟨82, 0⟩], ⟨146280, 0⟩⟩, [6], [7, 8, 9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 5], [0, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0499 w150MassD6Chunk0499_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0499 w150MassD6Chunk0499_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0499 w150MassD6Chunk0499_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0499 w150MassD6Chunk0499_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0499 w150MassD6Chunk0499_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0500 w150MassD6Chunk0500_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0500 w150MassD6Chunk0500_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0500 w150MassD6Chunk0500_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0500 w150MassD6Chunk0500_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0500 w150MassD6Chunk0500_checked ⟨4, by decide⟩],
    161390602950985728260060282036118072661325749482143871062476658886595012700645373887248568275860039035726257353719283712⟩]

theorem w150D6Packet0304_fast : w150D6Packet0304.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0304_checked : w150D6Packet0304.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0304_fast

theorem w150D6Packet0304_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0304) 32651735040000000000000 26497152000 = true := by decide +kernel


end Goldbach.DS7.Finite
