import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part042
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0185 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5373, 5441, 5781, 5985, 6597, 10423], 11⟩, [⟨![507, 507, 507, 507, 609, 963], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩, ⟨![490, 490, 524, 524, 592, 980], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3144⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0249 w150MassD6Chunk0249_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0250 w150MassD6Chunk0250_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771454739396941557492090319147942215803447761812422851035136⟩,
  ⟨⟨⟨![4883, 4985, 5342, 5546, 5920, 9324], 10⟩, [⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0250 w150MassD6Chunk0250_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317344611821390647265551256638369820899508487596373943108239360⟩,
  ⟨⟨⟨![4645, 4764, 5104, 5410, 6209, 9868], 10⟩, [⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 507, 507, 660, 1014], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![490, 490, 524, 524, 592, 980], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![963, 963, 1014, 1014, 1218, 2028], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4260⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4260⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2130⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0250 w150MassD6Chunk0250_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0250 w150MassD6Chunk0250_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0250 w150MassD6Chunk0250_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0250 w150MassD6Chunk0250_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771847082200646051069343467836064994173312498357254840385536⟩]

theorem w150D6Packet0185_fast : w150D6Packet0185.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0185_checked : w150D6Packet0185.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0185_fast

theorem w150D6Packet0185_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0185) 32651735040000000000000 3222535844340 = true := by decide +kernel

def w150D6Packet0186 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5186, 5305, 5543, 5849, 6886, 10831], 11⟩, [⟨![490, 490, 490, 490, 626, 1014], 1⟩, ⟨![507, 507, 507, 507, 609, 963], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![490, 490, 524, 524, 592, 980], 1⟩, ⟨![456, 456, 507, 507, 660, 1014], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![963, 963, 1014, 1014, 1218, 2028], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 7404⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 7404⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3702⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0251 w150MassD6Chunk0251_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0251 w150MassD6Chunk0251_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0251 w150MassD6Chunk0251_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0251 w150MassD6Chunk0251_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0251 w150MassD6Chunk0251_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771847058255403225039830055986892694954453870797325701480448⟩,
  ⟨⟨⟨![2787, 2889, 3280, 3484, 3586, 5574], 6⟩, [⟨![456, 456, 592, 592, 592, 912], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0251 w150MassD6Chunk0251_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558721827145272095122869304489107491263967887245073311489692378549722273671529564733440⟩,
  ⟨⟨⟨![2804, 3042, 3144, 3348, 3722, 5540], 6⟩, [⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 524, 524, 524, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0252 w150MassD6Chunk0252_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317746345566207624401492317982281597974984446535168605248552960⟩]

theorem w150D6Packet0186_fast : w150D6Packet0186.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0186_checked : w150D6Packet0186.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0186_fast

theorem w150D6Packet0186_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0186) 32651735040000000000000 4128802170300 = true := by decide +kernel


end Goldbach.DS7.Finite
