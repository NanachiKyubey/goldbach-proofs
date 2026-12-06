import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part130
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0451 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4572, 5580, 5600, 5608, 6768, 7872], 10⟩, [⟨![1368, 1682, 1682, 1682, 2028, 2358], 3⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![456, 558, 562, 562, 676, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![464, 558, 558, 558, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 4, 5], ![0, 6, 7, 1, 2, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5628⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨12, by decide⟩],
    161390602950985728260060282036102158317049209713320612498936349116978655611566085220615857841873863241999949679460089856⟩]

theorem w150D6Packet0451_fast : w150D6Packet0451.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0451_checked : w150D6Packet0451.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0451_fast

theorem w150D6Packet0451_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0451) 32651735040000000000000 7987200 = true := by decide +kernel

def w150D6Packet0452 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5645, 5818, 6100, 7779, 8144, 9714], 12⟩, [⟨![456, 511, 511, 660, 676, 786], 1⟩, ⟨![464, 464, 464, 660, 676, 872], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![456, 507, 507, 660, 684, 786], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![464, 507, 507, 660, 676, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 9, 1, 2, 3, 4], ![0, 9, 1, 2, 6, 4], ![0, 9, 1, 8, 3, 4], ![0, 9, 10, 2, 3, 4], ![0, 9, 10, 2, 6, 4], ![0, 9, 10, 11, 6, 4]], [
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩], ⟨64524, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 4⟩], ⟨0, 59244⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 99000⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩], ⟨64524, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨8, 0⟩, ⟨51, 0⟩], ⟨39756, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 87744⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 43⟩, ⟨0, 51⟩], ⟨0, 82464⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [4, 5, 6, 6, 6], [5, 6, 6, 6], [6, 6, 6], [4, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0776 w150MassD6Chunk0776_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0777 w150MassD6Chunk0777_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0777 w150MassD6Chunk0777_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0777 w150MassD6Chunk0777_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0777 w150MassD6Chunk0777_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0777 w150MassD6Chunk0777_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0777 w150MassD6Chunk0777_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0777 w150MassD6Chunk0777_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0777 w150MassD6Chunk0777_checked ⟨7, by decide⟩],
    161390602950985728260060282036102158317049209713320834865840207275478368265436763575765425994499954127016430674183716864⟩]

theorem w150D6Packet0452_fast : w150D6Packet0452.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0452_checked : w150D6Packet0452.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0452_fast

theorem w150D6Packet0452_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0452) 32651735040000000000000 60018624000 = true := by decide +kernel

def w150D6Packet0453 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5708, 5802, 5990, 7826, 8254, 9620], 12⟩, [⟨![1478, 1478, 1478, 1980, 2028, 2358], 3⟩, ⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![456, 507, 507, 660, 684, 786], 1⟩, ⟨![464, 464, 464, 660, 676, 872], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![464, 507, 507, 660, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 12⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 55⟩], ⟨0, 51012⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 8⟩, ⟨0, 51⟩], ⟨0, 39756⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0777 w150MassD6Chunk0777_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0777 w150MassD6Chunk0777_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0777 w150MassD6Chunk0777_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0778 w150MassD6Chunk0778_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0778 w150MassD6Chunk0778_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158317049209713320834865840207275478368264723139729412446212427136170820358293080244224⟩]

theorem w150D6Packet0453_fast : w150D6Packet0453.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0453_checked : w150D6Packet0453.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0453_fast

theorem w150D6Packet0453_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0453) 32651735040000000000000 532840386000 = true := by decide +kernel

def w150D6Packet0454 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5688, 5712, 6120, 7728, 8136, 9816], 12⟩, [⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![464, 464, 464, 660, 676, 872], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 1, 2, 3, 4], ![0, 10, 1, 8, 3, 4], ![0, 10, 1, 8, 9, 4], ![0, 10, 11, 2, 3, 4]], [
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨99000, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩], ⟨64524, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 4⟩], ⟨0, 59244⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 99000⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 55⟩], ⟨0, 93720⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨51, 0⟩], ⟨39756, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 87744⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5280, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 6], [7, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0778 w150MassD6Chunk0778_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0778 w150MassD6Chunk0778_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0778 w150MassD6Chunk0778_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0778 w150MassD6Chunk0778_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0778 w150MassD6Chunk0778_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0778 w150MassD6Chunk0778_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0778 w150MassD6Chunk0778_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0778 w150MassD6Chunk0778_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0778 w150MassD6Chunk0778_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0779 w150MassD6Chunk0779_checked ⟨0, by decide⟩],
    161390602950985728260060282036102158317049209713320834865840207275478368265481365066162484705481825107102924403789266944⟩]

theorem w150D6Packet0454_fast : w150D6Packet0454.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0454_checked : w150D6Packet0454.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0454_fast

theorem w150D6Packet0454_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0454) 32651735040000000000000 10626969600 = true := by decide +kernel


end Goldbach.DS7.Finite
