import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part040
import Goldbach.DoubleSieve7Data150MassD6Part041
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0170 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4596, 4620, 5136, 6048, 6576, 9024], 10⟩, [⟨![456, 456, 564, 564, 660, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![462, 462, 558, 558, 660, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![468, 468, 558, 558, 648, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 3, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 0⟩], ⟨0, 10500⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩], ⟨24900, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 8580⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 8580⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨12, by decide⟩],
    161390602950985728260060282036213558721886430821784628761361357438765554836522034496002498758089905085898880584240857088⟩,
  ⟨⟨⟨![3228, 3240, 3270, 4554, 4596, 6312], 7⟩, [⟨![462, 462, 462, 654, 660, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![468, 468, 468, 648, 648, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨14, by decide⟩],
    161390602950985728260060282036213558721886430821784628761258513403932979458887348922092664351528484094296782942293196800⟩]

theorem w150D6Packet0170_fast : w150D6Packet0170.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0170_checked : w150D6Packet0170.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0170_fast

theorem w150D6Packet0170_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0170) 32651735040000000000000 2211494400 = true := by decide +kernel

def w150D6Packet0171 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2754, 2772, 2784, 3930, 3948, 5412], 6⟩, [⟨![456, 462, 462, 660, 660, 900], 1⟩, ⟨![462, 462, 462, 654, 660, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721886430821784628757967504289290567374577410556977963341563012363029623215595978752⟩,
  ⟨⟨⟨![2758, 2764, 2776, 3942, 3948, 5412], 6⟩, [⟨![460, 460, 460, 660, 660, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 462, 462, 660, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![462, 462, 462, 654, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558721886430821784628705311358455011974025618396715142747182115464662755067588440489984⟩,
  ⟨⟨⟨![4206, 4682, 4784, 4835, 4937, 8956], 9⟩, [⟨![912, 1065, 1065, 1065, 1065, 2028], 2⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩, ⟨![456, 524, 524, 524, 558, 1014], 1⟩, ⟨![490, 524, 524, 524, 524, 1014], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 4716⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317746346359487376217682986833226461910120238458998702922006528⟩]

theorem w150D6Packet0171_fast : w150D6Packet0171.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0171_checked : w150D6Packet0171.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0171_fast

theorem w150D6Packet0171_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0171) 32651735040000000000000 345062575800 = true := by decide +kernel

def w150D6Packet0172 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3345, 3566, 3668, 3719, 3872, 7030], 7⟩, [⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![456, 524, 524, 524, 558, 1014], 1⟩, ⟨![490, 524, 524, 524, 524, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3144, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771454766428922940738329990919292575784647876272959432687616⟩,
  ⟨⟨⟨![3447, 3532, 3634, 3736, 3787, 7064], 7⟩, [⟨![1014, 1014, 1014, 1065, 1065, 2028], 2⟩, ⟨![490, 524, 524, 524, 524, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771454766434768947287653602592107295772699894517516367560704⟩,
  ⟨⟨⟨![2855, 3076, 3178, 3280, 3348, 5863], 6⟩, [⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨8, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317746346359487374790435294127266660079996783273841160083210240⟩]

theorem w150D6Packet0172_fast : w150D6Packet0172.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0172_checked : w150D6Packet0172.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0172_fast

theorem w150D6Packet0172_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0172) 32651735040000000000000 448532826300 = true := by decide +kernel


end Goldbach.DS7.Finite
