import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part129
import Goldbach.DoubleSieve7Data150MassD6Part130
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0448 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6541, 7047, 7401, 8609, 9496, 11306], 14⟩, [⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 4, 7, 8, 9], ![0, 6, 4, 7, 10, 9], ![0, 6, 4, 5, 10, 9], ![0, 6, 2, 3, 4, 5], ![0, 6, 11, 4, 8, 9], ![0, 6, 11, 4, 5, 9], ![0, 6, 11, 3, 4, 5], ![0, 4, 7, 8, 12, 13], ![0, 4, 7, 8, 9, 13], ![0, 4, 7, 10, 9, 13], ![0, 4, 5, 10, 9, 13]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 98⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 164772⟩⟩, [0], [1, 2, 3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨43, 0⟩, ⟨0, 4⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨78312, 0⟩⟩, [0], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨30828, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 56916⟩⟩, [1, 2, 5, 8, 9, 10], [3, 6, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 88656⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 87744⟩⟩, [1, 2, 3], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨99000, 0⟩⟩, [1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨111000, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91392⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 64524⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 68172⟩⟩, [8, 9], [10]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [2, 3, 4, 5, 5, 5, 6, 6, 6, 6], [3, 4, 5, 5, 5, 6, 6, 6, 6], [4, 5, 5, 5, 6, 6, 6, 6], [7, 7, 7, 6, 6, 6, 6], [3, 8, 6, 6, 6, 6], [8, 6, 6, 6, 6], [6, 6, 6, 6], [9, 10, 3], [10, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0773 w150MassD6Chunk0773_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0773 w150MassD6Chunk0773_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0773 w150MassD6Chunk0773_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0773 w150MassD6Chunk0773_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0773 w150MassD6Chunk0773_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0773 w150MassD6Chunk0773_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0774 w150MassD6Chunk0774_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0774 w150MassD6Chunk0774_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0774 w150MassD6Chunk0774_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0774 w150MassD6Chunk0774_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0774 w150MassD6Chunk0774_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0774 w150MassD6Chunk0774_checked ⟨5, by decide⟩],
    161390602950985728260060282036102158317049209713320834918496353109756961614440378907997700864929372807377480030944755712⟩]

theorem w150D6Packet0448_fast : w150D6Packet0448.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0448_checked : w150D6Packet0448.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0448_fast

theorem w150D6Packet0448_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0448) 32651735040000000000000 141283814400 = true := by decide +kernel

def w150D6Packet0449 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6612, 7196, 7228, 8452, 9488, 11424], 14⟩, [⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![511, 511, 511, 605, 676, 786], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 2, 6, 8, 7], ![0, 1, 9, 3, 4, 5], ![0, 1, 9, 3, 6, 5], ![0, 1, 9, 10, 4, 5], ![0, 11, 1, 10, 4, 5], ![0, 11, 1, 2, 4, 5], ![0, 11, 1, 2, 5, 7], ![0, 11, 12, 1, 2, 7], ![0, 13, 1, 2, 8, 7], ![0, 13, 12, 1, 2, 7]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 51⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 3648⟩⟩, [0, 4], [1, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91392⟩⟩, [0, 1, 8], [2, 3, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨56916, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 87744⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 88656⟩⟩, [0, 1, 2, 3, 4, 5, 6], [11, 12]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 111000⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨51, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 30828⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 56916⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91392⟩⟩, [7, 8, 9], [10]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 102⟩, ⟨0, 102⟩], ⟨0, 200568⟩⟩, [7, 8, 9, 10], [11, 12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [11], [12]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4], [1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4], [5, 2, 2, 2, 3, 3, 3, 3, 4, 4], [2, 2, 2, 3, 3, 3, 3, 4, 4], [0, 6, 3, 3, 3, 3, 4, 4], [6, 3, 3, 3, 3, 4, 4], [3, 3, 3, 3, 4, 4], [7, 7, 8, 9, 9], [1, 8, 9, 9], [8, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0774 w150MassD6Chunk0774_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0775 w150MassD6Chunk0775_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0775 w150MassD6Chunk0775_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0775 w150MassD6Chunk0775_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0775 w150MassD6Chunk0775_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0775 w150MassD6Chunk0775_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0775 w150MassD6Chunk0775_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0775 w150MassD6Chunk0775_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317049209713320834918496353109756961614440553132568915348315349201722918784227868672⟩]

theorem w150D6Packet0449_fast : w150D6Packet0449.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0449_checked : w150D6Packet0449.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0449_fast

theorem w150D6Packet0449_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0449) 32651735040000000000000 11941171200 = true := by decide +kernel

def w150D6Packet0450 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2748, 3324, 3364, 3380, 4064, 4720], 6⟩, [⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨5, by decide⟩],
    161390602950985728260060282036102158317049209713320828178509686322097012947686607153090032455643267172234359755058970624⟩,
  ⟨⟨⟨![3684, 4440, 4464, 4496, 5416, 6300], 8⟩, [⟨![464, 558, 558, 558, 676, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 4, 5], ![0, 6, 7, 1, 2, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3372⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨8, by decide⟩],
    161390602950985728260060282036102158317049209713320828178509686322097012947686781377661246939029243566579798508342083584⟩,
  ⟨⟨⟨![2740, 3332, 3368, 3376, 4064, 4720], 6⟩, [⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 558, 562, 562, 676, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨9, by decide⟩],
    161390602950985728260060282036102158317049209713320612498936349116978655611565910996044643358487886847654510926176976896⟩]

theorem w150D6Packet0450_fast : w150D6Packet0450.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0450_checked : w150D6Packet0450.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0450_fast

theorem w150D6Packet0450_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0450) 32651735040000000000000 31334400 = true := by decide +kernel


end Goldbach.DS7.Finite
