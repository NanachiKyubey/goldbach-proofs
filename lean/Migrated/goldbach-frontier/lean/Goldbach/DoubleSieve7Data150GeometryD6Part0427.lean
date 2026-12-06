import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part125
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0427 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3348, 3356, 3360, 3368, 4064, 4104], 6⟩, [⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨6, by decide⟩],
    161390602950985728260060282036102158317286351911191761608945089213312488969587970536735906054655230001435215779048980480⟩,
  ⟨⟨⟨![2770, 3093, 3195, 3246, 4546, 4750], 6⟩, [⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 524, 524, 524, 786, 786], 1⟩, ⟨![456, 524, 524, 524, 752, 820], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩, ⟨![490, 524, 524, 524, 752, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨7, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903463498097082823110347882081155754614222918520299057624121344⟩,
  ⟨⟨⟨![2821, 3042, 3144, 3195, 4648, 4750], 6⟩, [⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 524, 524, 524, 786, 786], 1⟩, ⟨![456, 524, 524, 524, 752, 820], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩, ⟨![490, 524, 524, 524, 752, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨8, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903488606504024369833403225238848585279887327937573314134802432⟩]

theorem w150D6Packet0427_fast : w150D6Packet0427.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0427_checked : w150D6Packet0427.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0427_fast

theorem w150D6Packet0427_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0427) 32651735040000000000000 138013786800 = true := by decide +kernel

def w150D6Packet0428 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3733, 4039, 4141, 4549, 5914, 6424], 8⟩, [⟨![456, 507, 507, 609, 735, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 524, 524, 524, 752, 820], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩, ⟨![490, 524, 524, 524, 752, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 1, 6, 7, 3, 5], ![0, 1, 6, 2, 3, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3372⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3600⟩⟩, [0], [3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2256⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 228⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 1, 1], [2, 3, 3], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0746 w150MassD6Chunk0746_checked ⟨0, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903463498097085746113622543886992161945202724858670235898609664⟩,
  ⟨⟨⟨![3328, 3481, 3583, 3889, 5281, 5638], 7⟩, [⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 524, 524, 524, 752, 820], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩, ⟨![490, 524, 524, 524, 752, 786], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3828, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0746 w150MassD6Chunk0746_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0746 w150MassD6Chunk0746_checked ⟨2, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903488606504027292836677887044684992610867134275944492409290752⟩,
  ⟨⟨⟨![2787, 2889, 2991, 3603, 4512, 4818], 6⟩, [⟨![456, 507, 507, 609, 735, 786], 1⟩, ⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0746 w150MassD6Chunk0746_checked ⟨3, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903463498097085745399998697534012379872384768662597854795137024⟩]

theorem w150D6Packet0428_fast : w150D6Packet0428.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0428_checked : w150D6Packet0428.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0428_fast

theorem w150D6Packet0428_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0428) 32651735040000000000000 2691196957800 = true := by decide +kernel


end Goldbach.DS7.Finite
