import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part038
import Goldbach.DoubleSieve7Data150MassD6Part039
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0158 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5724, 6084, 6336, 7092, 7128, 10836], 12⟩, [⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![507, 507, 558, 558, 570, 900], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![504, 504, 564, 564, 564, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![510, 510, 552, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 4, 5, 9], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 6, 7, 5], ![0, 10, 11, 6, 7, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩], ⟨0, 4464⟩⟩, [0, 3, 6], [1, 4, 7]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨0, 0⟩], ⟨41436, 0⟩⟩, [0, 1, 6, 7], [2, 8]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 0⟩], ⟨0, 41436⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨23580, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩], ⟨4464, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨1, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨23580, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [0, 1, 5], [1, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0226 w150MassD6Chunk0226_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0226 w150MassD6Chunk0226_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0226 w150MassD6Chunk0226_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0226 w150MassD6Chunk0226_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0227 w150MassD6Chunk0227_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0227 w150MassD6Chunk0227_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0227 w150MassD6Chunk0227_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0227 w150MassD6Chunk0227_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0227 w150MassD6Chunk0227_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0227 w150MassD6Chunk0227_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558721886430821784628761258513416959191556247404218138614082306112155056065480853815296⟩]

theorem w150D6Packet0158_fast : w150D6Packet0158.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0158_checked : w150D6Packet0158.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0158_fast

theorem w150D6Packet0158_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0158) 32651735040000000000000 31562784000 = true := by decide +kernel

def w150D6Packet0159 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4857, 5307, 5580, 5604, 5628, 9024], 10⟩, [⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![513, 513, 558, 558, 558, 900], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![504, 504, 564, 564, 564, 900], 1⟩, ⟨![510, 510, 552, 564, 564, 900], 1⟩, ⟨![507, 507, 558, 558, 570, 900], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 2, 4, 5]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 23580⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 31⟩, ⟨0, 16⟩, ⟨0, 0⟩], ⟨0, 41436⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩], ⟨0, 4464⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨14, 0⟩, ⟨0, 1⟩, ⟨0, 17⟩], ⟨0, 4464⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0227 w150MassD6Chunk0227_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0227 w150MassD6Chunk0227_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0227 w150MassD6Chunk0227_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0227 w150MassD6Chunk0227_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0227 w150MassD6Chunk0227_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558721886430821784622021271846629299242889493632463230945673020006519912945204968030208⟩,
  ⟨⟨⟨![4688, 5068, 5260, 5644, 6280, 9060], 10⟩, [⟨![456, 528, 528, 528, 660, 900], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![456, 524, 524, 524, 660, 912], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 6], ![0, 1, 2, 7, 3, 5], ![0, 1, 8, 2, 4, 6], ![0, 9, 1, 7, 3, 5]], [
      ⟨⟨![⟨20, 0⟩, ⟨15, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47268, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 15⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 15⟩], ⟨0, 45036⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨45900, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 5⟩], ⟨0, 15012⟩⟩, [0, 1, 2, 3], [4]⟩]⟩,
    [[0, 1, 2, 3], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0227 w150MassD6Chunk0227_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0228 w150MassD6Chunk0228_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0228 w150MassD6Chunk0228_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0228 w150MassD6Chunk0228_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0228 w150MassD6Chunk0228_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558721886430821784628761374614689890655833222366550131089566763186729547220127624200192⟩]

theorem w150D6Packet0159_fast : w150D6Packet0159.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0159_checked : w150D6Packet0159.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0159_fast

theorem w150D6Packet0159_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0159) 32651735040000000000000 1028231366400 = true := by decide +kernel

def w150D6Packet0160 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5700, 6018, 6336, 6876, 7422, 10848], 12⟩, [⟨![468, 468, 558, 558, 648, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 6], ![0, 1, 2, 7, 3, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 2, 4, 5], ![0, 1, 8, 9, 2, 7], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 4, 6], ![0, 10, 2, 7, 3, 5], ![0, 10, 11, 2, 4, 6]], [
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩], ⟨18972, 0⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 15⟩], ⟨0, 16740⟩⟩, [0, 1, 6, 7], [2, 8]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨0, 0⟩], ⟨26928, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 23580⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨15, 0⟩], ⟨16740, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨2, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨2, 0⟩], ⟨29160, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨22320, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 5, 3, 3, 3, 3], [5, 3, 3, 3, 3], [3, 3, 3, 3], [0, 1, 6], [1, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0228 w150MassD6Chunk0228_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0229 w150MassD6Chunk0229_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0229 w150MassD6Chunk0229_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0229 w150MassD6Chunk0229_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0229 w150MassD6Chunk0229_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0229 w150MassD6Chunk0229_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0230 w150MassD6Chunk0230_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0230 w150MassD6Chunk0230_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0230 w150MassD6Chunk0230_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0230 w150MassD6Chunk0230_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558721886430821784628761374212955379591085653481059608004276112556178799055904392085504⟩]

theorem w150D6Packet0160_fast : w150D6Packet0160.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0160_checked : w150D6Packet0160.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0160_fast

theorem w150D6Packet0160_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0160) 32651735040000000000000 317727360000 = true := by decide +kernel


end Goldbach.DS7.Finite
