import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part124
import Goldbach.DoubleSieve7Data150MassD6Part125
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0424 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5106, 5122, 6070, 6134, 6776, 6792], 10⟩, [⟨![558, 558, 558, 574, 676, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 4, 7, 8], ![0, 1, 6, 4, 5, 8], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 54684⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩], ⟨80040, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 89160⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨89160, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0743 w150MassD6Chunk0743_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0743 w150MassD6Chunk0743_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0743 w150MassD6Chunk0743_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0743 w150MassD6Chunk0743_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0743 w150MassD6Chunk0743_checked ⟨8, by decide⟩],
    161390602950985728260060282036102158317286351912075185141334281378104137719201030233328395026652374149868014015703154688⟩]

theorem w150D6Packet0424_fast : w150D6Packet0424.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0424_checked : w150D6Packet0424.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0424_fast

theorem w150D6Packet0424_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0424) 32651735040000000000000 858931200 = true := by decide +kernel

def w150D6Packet0425 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5636, 5652, 6660, 6676, 7452, 7524], 11⟩, [⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![558, 558, 562, 562, 676, 684], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 5, 6], ![0, 1, 2, 4, 7, 6], ![0, 1, 8, 3, 4, 5], ![0, 9, 8, 3, 4, 5], ![0, 9, 10, 3, 4, 5]], [
      ⟨⟨![⟨0, 49⟩, ⟨49, 0⟩, ⟨0, 47⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨0, 49⟩, ⟨47, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 37116⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 89568⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0, 1, 2, 3], [5]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨49, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 146484⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 2, 3], [4, 1, 2, 3], [1, 2, 3], [2, 3], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0744 w150MassD6Chunk0744_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0744 w150MassD6Chunk0744_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0744 w150MassD6Chunk0744_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0744 w150MassD6Chunk0744_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0744 w150MassD6Chunk0744_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨0, by decide⟩],
    161390602950985728260060282036102158317286351912075185141334281378104137719959255570078433519707063086150580126412177408⟩,
  ⟨⟨⟨![3340, 3348, 3360, 3368, 4064, 4120], 6⟩, [⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![558, 558, 562, 562, 676, 684], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158317286351912075185141334281378104137719959429794649648003093039480496018879695290368⟩]

theorem w150D6Packet0425_fast : w150D6Packet0425.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0425_checked : w150D6Packet0425.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0425_fast

theorem w150D6Packet0425_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0425) 32651735040000000000000 903168000 = true := by decide +kernel

def w150D6Packet0426 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3336, 3368, 3376, 3384, 4064, 4072], 6⟩, [⟨![550, 566, 566, 566, 676, 676], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨2, by decide⟩],
    161390602950985728260060282036102158317286351911191761608945089213312486046539920159961796452956402820664912117885829120⟩,
  ⟨⟨⟨![3344, 3360, 3368, 3384, 4064, 4080], 6⟩, [⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨3, by decide⟩],
    161390602950985728260060282036102158317286351911191761608945089213312488969543194821767632860287382627003283296160317440⟩,
  ⟨⟨⟨![3348, 3356, 3364, 3396, 4064, 4072], 6⟩, [⟨![558, 558, 558, 574, 676, 676], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317286351911191761608945089213312488968829570975414653078214564670807210915056844800⟩,
  ⟨⟨⟨![3348, 3356, 3368, 3376, 4064, 4088], 6⟩, [⟨![558, 558, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0745 w150MassD6Chunk0745_checked ⟨5, by decide⟩],
    161390602950985728260060282036102158317286351911191761608945089213312488969587796312164691571269253607089777025765867520⟩]

theorem w150D6Packet0426_fast : w150D6Packet0426.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0426_checked : w150D6Packet0426.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0426_fast

theorem w150D6Packet0426_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0426) 32651735040000000000000 25804800 = true := by decide +kernel


end Goldbach.DS7.Finite
