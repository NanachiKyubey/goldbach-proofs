import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part041
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0177 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5305, 5475, 5577, 5866, 6359, 11018], 11⟩, [⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![490, 490, 490, 524, 592, 1014], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3600⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0243 w150MassD6Chunk0243_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0243 w150MassD6Chunk0243_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771847085287383181038377021798441224812198800100319444336640⟩,
  ⟨⟨⟨![4883, 4934, 5036, 5393, 5716, 10038], 10⟩, [⟨![490, 490, 490, 558, 558, 1014], 1⟩, ⟨![490, 490, 490, 524, 592, 1014], 1⟩, ⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0243 w150MassD6Chunk0243_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771847085293229187587700633471255944800250818344876379209728⟩,
  ⟨⟨⟨![6302, 6421, 6608, 6846, 7611, 13012], 13⟩, [⟨![963, 963, 1014, 1014, 1218, 2028], 2⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![490, 490, 490, 524, 592, 1014], 1⟩, ⟨![490, 490, 524, 524, 592, 980], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 7, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0243 w150MassD6Chunk0243_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0243 w150MassD6Chunk0243_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0243 w150MassD6Chunk0243_checked ⟨9, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771847085193847076249199235033405396727282506456968936292352⟩]

theorem w150D6Packet0177_fast : w150D6Packet0177.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0177_checked : w150D6Packet0177.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0177_fast

theorem w150D6Packet0177_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0177) 32651735040000000000000 269119695780 = true := by decide +kernel

def w150D6Packet0178 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6843, 6962, 7047, 7285, 8288, 13975], 14⟩, [⟨![490, 490, 490, 490, 626, 1014], 1⟩, ⟨![507, 507, 507, 507, 609, 963], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![490, 490, 524, 524, 592, 980], 1⟩, ⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![963, 963, 1014, 1014, 1218, 2028], 2⟩, ⟨![490, 490, 490, 524, 592, 1014], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 7, 8, 5], ![0, 6, 2, 7, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0243 w150MassD6Chunk0243_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0243 w150MassD6Chunk0243_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0243 w150MassD6Chunk0243_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0243 w150MassD6Chunk0243_checked ⟨13, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771847061248604250219685823184233097508423878897039797387264⟩,
  ⟨⟨⟨![2787, 3008, 3110, 3416, 3484, 5795], 6⟩, [⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0244 w150MassD6Chunk0244_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317746346359487329118509127536550466214845760889996795835318272⟩,
  ⟨⟨⟨![4815, 4934, 5036, 5546, 5818, 9851], 10⟩, [⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0244 w150MassD6Chunk0244_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771454766428875841564470694243296880510170307271052345999360⟩]

theorem w150D6Packet0178_fast : w150D6Packet0178.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0178_checked : w150D6Packet0178.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0178_fast

theorem w150D6Packet0178_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0178) 32651735040000000000000 1235190398580 = true := by decide +kernel


end Goldbach.DS7.Finite
