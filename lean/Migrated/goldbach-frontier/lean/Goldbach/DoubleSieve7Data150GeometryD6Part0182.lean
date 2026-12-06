import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part042
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0182 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5288, 5339, 5441, 6104, 6478, 10950], 11⟩, [⟨![490, 490, 490, 558, 558, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![490, 490, 490, 524, 592, 1014], 1⟩, ⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3144, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0247 w150MassD6Chunk0247_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0247 w150MassD6Chunk0247_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771847085293183515661534042755062079649228434500512131317760⟩,
  ⟨⟨⟨![6707, 6826, 7013, 7557, 8373, 13924], 14⟩, [⟨![963, 963, 1014, 1014, 1218, 2028], 2⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![490, 490, 490, 524, 592, 1014], 1⟩, ⟨![490, 490, 524, 524, 592, 980], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 7, 5], ![0, 8, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6288⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0247 w150MassD6Chunk0247_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0247 w150MassD6Chunk0247_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0247 w150MassD6Chunk0247_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0248 w150MassD6Chunk0248_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771847085193801404323032644317211531576260122612604688400384⟩]

theorem w150D6Packet0182_fast : w150D6Packet0182.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0182_checked : w150D6Packet0182.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0182_fast

theorem w150D6Packet0182_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0182) 32651735040000000000000 1062677773080 = true := by decide +kernel

def w150D6Packet0183 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7248, 7367, 7452, 7996, 9050, 14887], 15⟩, [⟨![490, 490, 490, 490, 626, 1014], 1⟩, ⟨![507, 507, 507, 507, 609, 963], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![490, 490, 524, 524, 592, 980], 1⟩, ⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![963, 963, 1014, 1014, 1218, 2028], 2⟩, ⟨![490, 490, 490, 524, 592, 1014], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 2, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6288⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6288, 0⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [1, 2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0248 w150MassD6Chunk0248_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0248 w150MassD6Chunk0248_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0248 w150MassD6Chunk0248_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0248 w150MassD6Chunk0248_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0248 w150MassD6Chunk0248_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771847061248558578293519232468039232357401495052675549495296⟩,
  ⟨⟨⟨![2770, 2821, 2923, 3501, 3603, 5982], 6⟩, [⟨![456, 456, 456, 609, 609, 1014], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![490, 490, 490, 558, 558, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0248 w150MassD6Chunk0248_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771847085293274859513867224187448572011233916808965727977472⟩,
  ⟨⟨⟨![4764, 4934, 5342, 5546, 5920, 9494], 10⟩, [⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0249 w150MassD6Chunk0249_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317746346356400637660466260573304283849357896972098095479259136⟩]

theorem w150D6Packet0183_fast : w150D6Packet0183.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0183_checked : w150D6Packet0183.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0183_fast

theorem w150D6Packet0183_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0183) 32651735040000000000000 2111554536120 = true := by decide +kernel

def w150D6Packet0184 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4798, 4866, 5308, 5512, 5954, 9562], 10⟩, [⟨![490, 490, 524, 524, 592, 980], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0249 w150MassD6Chunk0249_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771454763342184383521603730997114515022306389372351989940224⟩,
  ⟨⟨⟨![4815, 4917, 5376, 5580, 5886, 9426], 10⟩, [⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0249 w150MassD6Chunk0249_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317344611845335890091580770050218993198727346223933872247144448⟩,
  ⟨⟨⟨![4832, 5002, 5308, 5512, 5954, 9392], 10⟩, [⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0249 w150MassD6Chunk0249_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317746346332455394834436747161455111550139038344538166340354048⟩]

theorem w150D6Packet0184_fast : w150D6Packet0184.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0184_checked : w150D6Packet0184.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0184_fast

theorem w150D6Packet0184_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0184) 32651735040000000000000 2318569686720 = true := by decide +kernel


end Goldbach.DS7.Finite
