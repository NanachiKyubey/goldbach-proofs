import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part129
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0445 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4821, 5295, 5612, 5628, 6776, 7868], 10⟩, [⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![503, 503, 566, 566, 676, 786], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 562, 562, 676, 786], 1⟩, ⟨![507, 507, 558, 566, 676, 786], 1⟩, ⟨![505, 505, 562, 562, 676, 790], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 84600⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 98⟩], ⟨0, 119076⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 98⟩, ⟨0, 90⟩, ⟨0, 141⟩, ⟨0, 47⟩, ⟨0, 98⟩], ⟨0, 266844⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 43⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨8928, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0771 w150MassD6Chunk0771_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0771 w150MassD6Chunk0771_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0771 w150MassD6Chunk0771_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0771 w150MassD6Chunk0771_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0771 w150MassD6Chunk0771_checked ⟨8, by decide⟩],
    161390602950985728260060282036102158317049209713320828181800695436739425031996545518204733465608738903501519481756188672⟩]

theorem w150D6Packet0445_fast : w150D6Packet0445.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0445_checked : w150D6Packet0445.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0445_fast

theorem w150D6Packet0445_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0445) 32651735040000000000000 109209600 = true := by decide +kernel

def w150D6Packet0446 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6783, 7437, 7812, 7860, 9480, 11028], 14⟩, [⟨![464, 558, 558, 558, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 562, 562, 676, 786], 1⟩, ⟨![507, 507, 558, 566, 676, 786], 1⟩, ⟨![505, 505, 562, 562, 676, 790], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![511, 511, 558, 558, 676, 786], 1⟩, ⟨![511, 511, 550, 566, 676, 786], 1⟩, ⟨![507, 507, 558, 558, 676, 794], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 4], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 2, 4, 5], ![0, 9, 10, 11, 2, 5], ![0, 12, 1, 2, 4, 5], ![0, 12, 1, 7, 4, 5], ![0, 12, 1, 7, 8, 4], ![0, 12, 10, 2, 4, 5], ![0, 12, 10, 11, 2, 5], ![0, 12, 13, 1, 2, 4], ![0, 12, 13, 1, 8, 4], ![0, 12, 13, 10, 2, 4]], [
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 4⟩], ⟨50124, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 84600⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3372⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 98⟩, ⟨0, 90⟩, ⟨0, 141⟩, ⟨0, 47⟩, ⟨0, 98⟩], ⟨0, 266844⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 43⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨8928, 0⟩⟩, [2, 8], [3, 9]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 73884⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6744⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨63612, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 98088⟩⟩, [7, 8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [7, 8, 9], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 59⟩, ⟨0, 153⟩, ⟨0, 102⟩], ⟨0, 196176⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨69630, 0⟩⟩, [10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨43, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨56916, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91392⟩⟩, [12, 13], [14]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 5, 5, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 8, 8, 9, 9, 9], [4, 8, 8, 9, 9, 9], [8, 8, 9, 9, 9], [10, 11, 11, 11], [11, 11, 11], [12, 13], [13], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0771 w150MassD6Chunk0771_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0771 w150MassD6Chunk0771_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨12, by decide⟩],
    161390602950985728260060282036102158317049209713320828181800695436739425031996719742775947948994715297846958235039301632⟩]

theorem w150D6Packet0446_fast : w150D6Packet0446.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0446_checked : w150D6Packet0446.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0446_fast

theorem w150D6Packet0446_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0446) 32651735040000000000000 757094400 = true := by decide +kernel

def w150D6Packet0447 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5114, 5499, 5695, 6915, 7535, 8842], 11⟩, [⟨![456, 511, 511, 660, 676, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![456, 507, 507, 660, 684, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 5], ![0, 7, 8, 1, 2, 3], ![0, 7, 8, 9, 2, 3], ![0, 7, 8, 9, 10, 3], ![0, 7, 6, 1, 2, 3]], [
      ⟨⟨![⟨0, 55⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 63⟩, ⟨0, 55⟩], ⟨0, 107928⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 99000⟩⟩, [0], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 55⟩], ⟨0, 46548⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 30828⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩], ⟨42084, 0⟩⟩, [2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 1, 1, 1], [2, 2, 2, 2], [3, 3, 4], [5, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0772 w150MassD6Chunk0772_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0773 w150MassD6Chunk0773_checked ⟨0, by decide⟩],
    161390602950985728260060282036102158317049209713320834918496353109756961614395777417600642153947501827290986301339205632⟩,
  ⟨⟨⟨![2787, 2889, 2991, 3858, 4257, 4818], 6⟩, [⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![456, 507, 507, 660, 684, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0773 w150MassD6Chunk0773_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158317049209713320834918496353109756961613682153571247662371874683871094913920235732992⟩]

theorem w150D6Packet0447_fast : w150D6Packet0447.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0447_checked : w150D6Packet0447.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0447_fast

theorem w150D6Packet0447_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0447) 32651735040000000000000 1658539782000 = true := by decide +kernel


end Goldbach.DS7.Finite
