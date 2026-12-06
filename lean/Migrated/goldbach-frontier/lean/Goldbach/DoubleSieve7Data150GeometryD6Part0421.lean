import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part124
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0421 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5940, 6336, 7080, 7548, 8136, 8160], 12⟩, [⟨![558, 558, 558, 574, 676, 676], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![464, 558, 558, 660, 676, 684], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩, ⟨![472, 558, 558, 660, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 6, 4], ![0, 1, 8, 9, 2, 7], ![0, 1, 8, 2, 3, 6], ![0, 1, 8, 2, 7, 6], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 3, 6, 4], ![0, 10, 1, 8, 3, 6], ![0, 10, 11, 1, 4, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨45, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨89160, 0⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨89160, 0⟩⟩, [0, 1, 4], [2, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨38940, 0⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 8]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩], ⟨80040, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 38940⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨47, 0⟩, ⟨43, 0⟩], ⟨80040, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3], [1, 3, 3, 3, 3], [3, 3, 3, 3], [0, 2, 5], [2, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0740 w150MassD6Chunk0740_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0740 w150MassD6Chunk0740_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0740 w150MassD6Chunk0740_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0741 w150MassD6Chunk0741_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0741 w150MassD6Chunk0741_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0741 w150MassD6Chunk0741_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0741 w150MassD6Chunk0741_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0741 w150MassD6Chunk0741_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0741 w150MassD6Chunk0741_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0741 w150MassD6Chunk0741_checked ⟨6, by decide⟩],
    161390602950985728260060282036102158317286351912078636014507676659997855097132168746054620581138459343145595277815054336⟩]

theorem w150D6Packet0421_fast : w150D6Packet0421.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0421_checked : w150D6Packet0421.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0421_fast

theorem w150D6Packet0421_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0421) 32651735040000000000000 19943424000 = true := by decide +kernel

def w150D6Packet0422 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5062, 5094, 6082, 6114, 6776, 6872], 10⟩, [⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 3, 7, 8, 9], ![0, 6, 3, 4, 8, 9], ![0, 6, 3, 4, 5, 9], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨49, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨91800, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 109776⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0741 w150MassD6Chunk0741_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0741 w150MassD6Chunk0741_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0742 w150MassD6Chunk0742_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0742 w150MassD6Chunk0742_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0742 w150MassD6Chunk0742_checked ⟨2, by decide⟩],
    161390602950985728260060282036102158317286351912078636014507676659997855097890394082804659074193148279428161388524077056⟩,
  ⟨⟨⟨![3332, 3348, 3356, 3372, 4064, 4128], 6⟩, [⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0742 w150MassD6Chunk0742_checked ⟨3, by decide⟩],
    161390602950985728260060282036102158317286351912078636014507676659997855097890568307375873557579124673773600141807190016⟩]

theorem w150D6Packet0422_fast : w150D6Packet0422.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0422_checked : w150D6Packet0422.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0422_fast

theorem w150D6Packet0422_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0422) 32651735040000000000000 903168000 = true := by decide +kernel

def w150D6Packet0423 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5070, 5134, 6106, 6122, 6776, 6792], 10⟩, [⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![550, 566, 566, 566, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 6, 7, 8], ![0, 1, 3, 4, 7, 8], ![0, 1, 3, 4, 8, 5], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩, ⟨98, 0⟩], ⟨173760, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨86832, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 94⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 139284⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 94⟩, ⟨0, 0⟩, ⟨0, 98⟩], ⟨0, 173760⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0742 w150MassD6Chunk0742_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0742 w150MassD6Chunk0742_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0742 w150MassD6Chunk0742_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0742 w150MassD6Chunk0742_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0742 w150MassD6Chunk0742_checked ⟨8, by decide⟩],
    161390602950985728260060282036102158317286351912075185141334281378104134796911379417875538401394212299725715218532139008⟩,
  ⟨⟨⟨![5086, 5118, 6090, 6122, 6776, 6808], 10⟩, [⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 3, 7, 8, 9], ![0, 6, 3, 4, 8, 9], ![0, 6, 3, 4, 9, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 4⟩, ⟨47, 0⟩], ⟨81960, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 54684⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 96⟩], ⟨0, 170160⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 89160⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0742 w150MassD6Chunk0742_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0743 w150MassD6Chunk0743_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0743 w150MassD6Chunk0743_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0743 w150MassD6Chunk0743_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0743 w150MassD6Chunk0743_checked ⟨3, by decide⟩],
    161390602950985728260060282036102158317286351912075185141334281378104137719914654079681374808725192106064086396806627328⟩]

theorem w150D6Packet0423_fast : w150D6Packet0423.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0423_checked : w150D6Packet0423.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0423_fast

theorem w150D6Packet0423_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0423) 32651735040000000000000 1762099200 = true := by decide +kernel


end Goldbach.DS7.Finite
