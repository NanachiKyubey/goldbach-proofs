import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part113
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0381 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3311, 3481, 3583, 4059, 5332, 5434], 7⟩, [⟨![456, 524, 524, 592, 752, 752], 1⟩, ⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 4, 5]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0676 w150MassD6Chunk0676_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0676 w150MassD6Chunk0676_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317286351912078858490130936875394878580683495626129244255025193900710803944297725952⟩,
  ⟨⟨⟨![2906, 2957, 3059, 3365, 4631, 4682], 6⟩, [⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0676 w150MassD6Chunk0676_checked ⟨5, by decide⟩],
    161390602950985728260060282036102158317286351912078858490130961983801820127406550969286937085690858310128078200808407040⟩,
  ⟨⟨⟨![3447, 3583, 3736, 3787, 5179, 5468], 7⟩, [⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![1014, 1014, 1065, 1065, 1470, 1572], 2⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![490, 524, 524, 524, 752, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0676 w150MassD6Chunk0676_checked ⟨6, by decide⟩],
    161390602950985728260060282036102158317286351912078858490130936875394878581441720962879282748079882836993370055006748672⟩]

theorem w150D6Packet0381_fast : w150D6Packet0381.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0381_checked : w150D6Packet0381.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0381_fast

theorem w150D6Packet0381_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0381) 32651735040000000000000 759055552200 = true := by decide +kernel

def w150D6Packet0382 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3498, 3532, 3685, 3736, 5281, 5468], 7⟩, [⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![1014, 1014, 1065, 1065, 1470, 1572], 2⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![490, 524, 524, 524, 752, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0676 w150MassD6Chunk0676_checked ⟨7, by decide⟩],
    161390602950985728260060282036102158317286351912078858490130961983801820128164776306036975578745547246410644311517429760⟩,
  ⟨⟨⟨![2855, 3127, 3280, 3348, 4444, 4546], 6⟩, [⟨![456, 558, 558, 558, 735, 735], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 558, 558, 735, 735], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![456, 524, 524, 592, 752, 752], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0676 w150MassD6Chunk0676_checked ⟨8, by decide⟩],
    161390602950985728260060282036102158317286351912078858490130535140883810910824959320153302339116401499820340923894595584⟩,
  ⟨⟨⟨![3852, 4073, 4260, 4549, 5897, 6169], 8⟩, [⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 558, 558, 735, 735], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![456, 524, 524, 592, 752, 752], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 5], ![0, 6, 7, 1, 3, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 684⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3828⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0677 w150MassD6Chunk0677_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0677 w150MassD6Chunk0677_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0677 w150MassD6Chunk0677_checked ⟨2, by decide⟩],
    161390602950985728260060282036102158317286351912078858490130535140883813833828233981959138746447381306158712102169083904⟩]

theorem w150D6Packet0382_fast : w150D6Packet0382.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0382_checked : w150D6Packet0382.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0382_fast

theorem w150D6Packet0382_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0382) 32651735040000000000000 1000573227900 = true := by decide +kernel


end Goldbach.DS7.Finite
