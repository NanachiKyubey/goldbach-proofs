import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part040
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0167 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4837, 4961, 5147, 5519, 6476, 9060], 10⟩, [⟨![510, 510, 510, 510, 660, 900], 1⟩, ⟨![456, 524, 524, 524, 660, 912], 1⟩, ⟨![524, 524, 524, 524, 604, 900], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![468, 468, 552, 552, 660, 900], 1⟩, ⟨![468, 524, 524, 524, 660, 900], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![507, 507, 507, 507, 660, 912], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 3, 4], ![0, 1, 6, 7, 8, 2], ![0, 1, 6, 7, 2, 3], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨0, 14⟩, ⟨0, 20⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 45900⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 7⟩], ⟨0, 21960⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 18⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 45900⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨18, 0⟩, ⟨18, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨45900, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0236 w150MassD6Chunk0236_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0236 w150MassD6Chunk0236_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0236 w150MassD6Chunk0236_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0236 w150MassD6Chunk0236_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0237 w150MassD6Chunk0237_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721886430821784628761374639786037633053018311026422006180226377670014581406666063872⟩]

theorem w150D6Packet0167_fast : w150D6Packet0167.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0167_checked : w150D6Packet0167.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0167_fast

theorem w150D6Packet0167_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0167) 32651735040000000000000 457245907200 = true := by decide +kernel

def w150D6Packet0168 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6704, 6740, 7232, 8120, 8968, 12636], 14⟩, [⟨![462, 462, 558, 558, 660, 900], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![524, 524, 524, 524, 604, 900], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![468, 468, 552, 552, 660, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![468, 468, 558, 558, 648, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 4, 7], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 4, 7], ![0, 1, 8, 4, 7, 9], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 4, 5], ![0, 10, 2, 6, 4, 7], ![0, 10, 11, 12, 2, 6], ![0, 10, 11, 2, 6, 7], ![0, 13, 1, 2, 3, 5], ![0, 13, 1, 2, 6, 5], ![0, 13, 1, 8, 6, 5], ![0, 13, 10, 2, 3, 5], ![0, 13, 10, 2, 6, 5], ![0, 13, 10, 12, 2, 6]], [
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨17, 0⟩], ⟨0, 4404⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨17, 0⟩], ⟨0, 4404⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨1, 0⟩, ⟨15, 0⟩, ⟨16, 0⟩, ⟨0, 0⟩], ⟨25152, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3, 4, 5], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨17, 0⟩], ⟨0, 4404⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨17, 0⟩], ⟨0, 4404⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨45900, 0⟩⟩, [6, 14], [7, 8, 15]⟩,
      ⟨⟨![⟨208, 0⟩, ⟨13, 0⟩, ⟨240, 0⟩, ⟨253, 0⟩, ⟨0, 0⟩], ⟨377196, 0⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨256, 0⟩, ⟨16, 0⟩, ⟨240, 0⟩, ⟨256, 0⟩, ⟨45, 0⟩], ⟨432132, 0⟩⟩, [6, 7, 8], [10]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 15⟩], ⟨0, 18312⟩⟩, [6, 7, 8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨2, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨45900, 0⟩⟩, [7, 14, 15], [8, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨13, 0⟩], ⟨0, 9276⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨5, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨3348, 0⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩], ⟨42552, 0⟩⟩, [11, 12, 13], [14, 15, 16]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 5, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [5, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [6, 6, 7, 8, 9, 9, 9, 9, 9, 9], [10, 7, 8, 9, 9, 9, 9, 9, 9], [7, 8, 9, 9, 9, 9, 9, 9], [11, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9], [12, 13, 14, 14, 14], [13, 14, 14, 14], [14, 14, 14], [6, 10], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0237 w150MassD6Chunk0237_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0237 w150MassD6Chunk0237_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0237 w150MassD6Chunk0237_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0237 w150MassD6Chunk0237_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0237 w150MassD6Chunk0237_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0237 w150MassD6Chunk0237_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0238 w150MassD6Chunk0238_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0238 w150MassD6Chunk0238_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0238 w150MassD6Chunk0238_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0238 w150MassD6Chunk0238_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0238 w150MassD6Chunk0238_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0238 w150MassD6Chunk0238_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0239 w150MassD6Chunk0239_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0239 w150MassD6Chunk0239_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0239 w150MassD6Chunk0239_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0239 w150MassD6Chunk0239_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0239 w150MassD6Chunk0239_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558721886430821784628761374212943119626758726370192741228058910082709849142926923268096⟩]

theorem w150D6Packet0168_fast : w150D6Packet0168.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0168_checked : w150D6Packet0168.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0168_fast

theorem w150D6Packet0168_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0168) 32651735040000000000000 42755558400 = true := by decide +kernel

def w150D6Packet0169 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5848, 5872, 5902, 7174, 7580, 10824], 12⟩, [⟨![462, 462, 462, 654, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![524, 524, 524, 524, 604, 900], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![468, 468, 468, 648, 648, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 3, 7, 8], ![0, 1, 6, 3, 9, 7], ![0, 1, 6, 3, 5, 8], ![0, 10, 2, 3, 4, 5], ![0, 11, 1, 2, 4, 5], ![0, 11, 1, 6, 4, 5], ![0, 11, 1, 6, 5, 8], ![0, 11, 10, 2, 4, 5]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨16, 0⟩, ⟨0, 14⟩, ⟨17, 0⟩], ⟨0, 4404⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨32, 0⟩, ⟨1, 0⟩, ⟨31, 0⟩, ⟨0, 0⟩], ⟨50304, 0⟩⟩, [0, 1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3, 4], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 30⟩, ⟨16, 0⟩, ⟨0, 14⟩, ⟨17, 0⟩], ⟨0, 4404⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨17, 0⟩], ⟨0, 4404⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 3⟩, ⟨14, 0⟩, ⟨0, 17⟩], ⟨4404, 0⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 17⟩], ⟨4404, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 31⟩], ⟨0, 36168⟩⟩, [5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨2, 0⟩, ⟨16, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨3348, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩], ⟨42552, 0⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨16, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨3348, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 0, 0, 1, 2, 2, 2, 2], [3, 3, 3, 1, 2, 2, 2, 2], [4, 5, 1, 2, 2, 2, 2], [6, 1, 2, 2, 2, 2], [1, 2, 2, 2, 2], [7, 7, 7, 7], [8, 8, 9], [10, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0239 w150MassD6Chunk0239_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0239 w150MassD6Chunk0239_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0239 w150MassD6Chunk0239_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558721886430821784628761271368908287051381091684618831393652348661718247045284975607808⟩,
  ⟨⟨⟨![3136, 3148, 3160, 3172, 3572, 5412], 6⟩, [⟨![528, 528, 528, 528, 588, 900], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![524, 524, 524, 524, 604, 900], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558721886430821784622021284702120627102714337912863923725243062556083103925009089822720⟩]

theorem w150D6Packet0169_fast : w150D6Packet0169.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0169_checked : w150D6Packet0169.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0169_fast

theorem w150D6Packet0169_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0169) 32651735040000000000000 2846016000 = true := by decide +kernel


end Goldbach.DS7.Finite
