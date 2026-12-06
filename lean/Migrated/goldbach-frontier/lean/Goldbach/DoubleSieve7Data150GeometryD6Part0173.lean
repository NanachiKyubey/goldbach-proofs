import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part041
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0173 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5390, 5509, 5611, 5917, 6240, 10933], 11⟩, [⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3144⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771454766428921513490637284959490745661192691115416593891328⟩,
  ⟨⟨⟨![6438, 6489, 6591, 7016, 7271, 12995], 13⟩, [⟨![490, 490, 490, 558, 558, 1014], 1⟩, ⟨![1014, 1014, 1014, 1065, 1065, 2028], 2⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩, ⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 4, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3144, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3144, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0242 w150MassD6Chunk0242_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771454766434767520039960896632305465649244709359973528764416⟩,
  ⟨⟨⟨![3498, 3532, 3651, 3702, 3753, 7064], 7⟩, [⟨![507, 507, 524, 524, 524, 1014], 1⟩, ⟨![490, 524, 524, 524, 524, 1014], 1⟩, ⟨![1014, 1014, 1014, 1065, 1065, 2028], 2⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0242 w150MassD6Chunk0242_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771454766434769036490634396713332211315344755709465688276992⟩]

theorem w150D6Packet0173_fast : w150D6Packet0173.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0173_checked : w150D6Packet0173.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0173_fast

theorem w150D6Packet0173_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0173) 32651735040000000000000 377227607760 = true := by decide +kernel

def w150D6Packet0174 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4883, 5053, 5359, 5410, 5682, 9613], 10⟩, [⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0242 w150MassD6Chunk0242_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317746346359393838685646116340501624251911866980197809575165952⟩,
  ⟨⟨⟨![7908, 7976, 8316, 8571, 9166, 15663], 16⟩, [⟨![490, 490, 524, 524, 592, 980], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩, ⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3144⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3144⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0242 w150MassD6Chunk0242_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0242 w150MassD6Chunk0242_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0242 w150MassD6Chunk0242_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771454766335385408701459498194454917576276397472066085847040⟩,
  ⟨⟨⟨![4934, 5036, 5393, 5444, 5648, 9545], 10⟩, [⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0242 w150MassD6Chunk0242_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317344611848329091116760625817416333601281316232033586343051264⟩]

theorem w150D6Packet0174_fast : w150D6Packet0174.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0174_checked : w150D6Packet0174.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0174_fast

theorem w150D6Packet0174_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0174) 32651735040000000000000 607244441760 = true := by decide +kernel


end Goldbach.DS7.Finite
