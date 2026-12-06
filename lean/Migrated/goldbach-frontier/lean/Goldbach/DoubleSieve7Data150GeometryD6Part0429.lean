import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part125
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0429 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2838, 2889, 2991, 3501, 4563, 4818], 6⟩, [⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![456, 507, 507, 558, 786, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0746 w150MassD6Chunk0746_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903488606504027292123054040691705210538049178079872111305818112⟩,
  ⟨⟨⟨![4291, 4495, 4750, 5005, 6547, 7312], 9⟩, [⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 558, 558, 684, 888], 1⟩, ⟨![456, 524, 524, 524, 752, 820], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![490, 524, 524, 524, 752, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![1014, 1014, 1065, 1065, 1470, 1572], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 7, 3, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1014, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0746 w150MassD6Chunk0746_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0747 w150MassD6Chunk0747_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0747 w150MassD6Chunk0747_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903463498097085746158224034284050872927073704945163965504159744⟩,
  ⟨⟨⟨![4342, 4444, 4699, 4954, 6649, 7312], 9⟩, [⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![456, 456, 558, 558, 684, 888], 1⟩, ⟨![456, 524, 524, 524, 752, 820], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![490, 524, 524, 524, 752, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![1014, 1014, 1065, 1065, 1470, 1572], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 7, 3, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1014, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0747 w150MassD6Chunk0747_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0747 w150MassD6Chunk0747_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0747 w150MassD6Chunk0747_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903488606504027292881279377441743703592738114362438222014840832⟩]

theorem w150D6Packet0429_fast : w150D6Packet0429.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0429_checked : w150D6Packet0429.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0429_fast

theorem w150D6Packet0429_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0429) 32651735040000000000000 3829780286100 = true := by decide +kernel

def w150D6Packet0430 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2821, 2974, 3110, 3535, 4342, 4818], 6⟩, [⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0747 w150MassD6Chunk0747_checked ⟨5, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903061763586020998544737053363906871294572174110506012666494976⟩,
  ⟨⟨⟨![2821, 2872, 3008, 3637, 4444, 4818], 6⟩, [⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0747 w150MassD6Chunk0747_checked ⟨6, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903061763586020997831113207010927089221754217914433631563022336⟩,
  ⟨⟨⟨![4342, 4444, 4784, 5107, 6445, 7278], 9⟩, [⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 456, 558, 558, 684, 888], 1⟩, ⟨![1014, 1014, 1065, 1065, 1470, 1572], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 6, 7, 1, 2, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3372⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0748 w150MassD6Chunk0748_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0748 w150MassD6Chunk0748_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0748 w150MassD6Chunk0748_checked ⟨2, by decide⟩],
    161390602950985728260060282036102158317049209713320834921903061763586020998589338543760965582276443154196999742272045056⟩]

theorem w150D6Packet0430_fast : w150D6Packet0430.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0430_checked : w150D6Packet0430.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0430_fast

theorem w150D6Packet0430_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0430) 32651735040000000000000 2794704533100 = true := by decide +kernel


end Goldbach.DS7.Finite
