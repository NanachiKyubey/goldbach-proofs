import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part139
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0493 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5694, 5811, 6045, 7968, 8016, 9666], 12⟩, [⟨![498, 498, 498, 660, 660, 786], 1⟩, ⟨![456, 507, 507, 672, 672, 786], 1⟩, ⟨![468, 468, 468, 660, 672, 864], 1⟩, ⟨![480, 480, 480, 660, 660, 840], 1⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![480, 507, 507, 660, 660, 786], 1⟩, ⟨![468, 507, 507, 660, 672, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![456, 456, 558, 672, 672, 786], 1⟩, ⟨![456, 456, 456, 672, 672, 888], 1⟩, ⟨![490, 490, 490, 672, 672, 786], 1⟩, ⟨![494, 494, 494, 660, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 5, 6], ![0, 1, 2, 4, 7, 6], ![0, 1, 8, 9, 2, 3], ![0, 1, 8, 2, 3, 4], ![0, 1, 8, 2, 4, 7], ![0, 10, 11, 2, 7, 6], ![0, 10, 1, 2, 7, 6], ![0, 10, 1, 8, 9, 2], ![0, 10, 1, 8, 2, 7]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨15, 0⟩], ⟨5628, 0⟩⟩, [0, 4, 8], [1, 2, 5, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨11220, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨5, 0⟩], ⟨5616, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨15, 0⟩], ⟨16848, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨11, 0⟩, ⟨0, 15⟩], ⟨0, 5628⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨11, 0⟩, ⟨0, 15⟩], ⟨0, 5628⟩⟩, [7], [8, 9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [4, 4, 2, 2, 2, 2], [0, 2, 2, 2, 2], [2, 2, 2, 2], [5, 5, 5], [6, 6], [0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0830 w150MassD6Chunk0830_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0830 w150MassD6Chunk0830_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0830 w150MassD6Chunk0830_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0830 w150MassD6Chunk0830_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0830 w150MassD6Chunk0830_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0830 w150MassD6Chunk0830_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0830 w150MassD6Chunk0830_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0830 w150MassD6Chunk0830_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0831 w150MassD6Chunk0831_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0831 w150MassD6Chunk0831_checked ⟨1, by decide⟩],
    161390602950985728260058146049113980437662154209261582009547699371605655402429738068678908534483098841983538535044481024⟩]

theorem w150D6Packet0493_fast : w150D6Packet0493.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0493_checked : w150D6Packet0493.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0493_fast

theorem w150D6Packet0493_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0493) 32651735040000000000000 53677728000 = true := by decide +kernel

def w150D6Packet0494 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6456, 6528, 7206, 9264, 9336, 11610], 14⟩, [⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 456, 558, 672, 672, 786], 1⟩, ⟨![456, 456, 456, 672, 672, 888], 1⟩, ⟨![468, 468, 468, 660, 672, 864], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![480, 480, 480, 660, 660, 840], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 456, 570, 660, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 3, 4, 7, 8], ![0, 1, 3, 4, 5, 7], ![0, 1, 3, 9, 7, 8], ![0, 1, 3, 9, 10, 8], ![0, 1, 3, 6, 5, 7], ![0, 1, 3, 6, 9, 7], ![0, 11, 2, 3, 4, 5], ![0, 11, 2, 3, 6, 5], ![0, 11, 12, 2, 6, 5], ![0, 13, 1, 2, 3, 4], ![0, 13, 1, 3, 4, 8], ![0, 13, 1, 3, 10, 8], ![0, 13, 11, 2, 3, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 2, 3], [1, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨21, 0⟩], ⟨15360, 0⟩⟩, [0, 1], [2, 3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 17⟩], ⟨0, 4716⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨11556, 0⟩⟩, [2, 3, 12], [4, 5, 13]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 11⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨15, 0⟩], ⟨5628, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨11, 0⟩, ⟨0, 15⟩], ⟨0, 5628⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨21, 0⟩], ⟨15360, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 38⟩], ⟨0, 30048⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 38⟩], ⟨0, 37800⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨15024, 0⟩⟩, [8, 9, 10], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨11556, 0⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 22776⟩⟩, [11, 12, 13], [14]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3], [4, 5, 5, 0, 0, 2, 2, 2, 3, 3, 3, 3], [5, 5, 0, 0, 2, 2, 2, 3, 3, 3, 3], [6, 7, 7, 2, 2, 2, 3, 3, 3, 3], [7, 7, 2, 2, 2, 3, 3, 3, 3], [8, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [9, 10, 11, 11, 11, 11], [10, 11, 11, 11, 11], [11, 11, 11, 11], [12, 12, 13], [5, 13], [13], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0831 w150MassD6Chunk0831_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0831 w150MassD6Chunk0831_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0831 w150MassD6Chunk0831_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0831 w150MassD6Chunk0831_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0831 w150MassD6Chunk0831_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0831 w150MassD6Chunk0831_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0831 w150MassD6Chunk0831_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0831 w150MassD6Chunk0831_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0831 w150MassD6Chunk0831_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0832 w150MassD6Chunk0832_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0832 w150MassD6Chunk0832_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0832 w150MassD6Chunk0832_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0832 w150MassD6Chunk0832_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0832 w150MassD6Chunk0832_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0832 w150MassD6Chunk0832_checked ⟨5, by decide⟩],
    161390602950985728260058146049113980437662154209261582009547699371605655403187963405428947027537787778266104645753503744⟩]

theorem w150D6Packet0494_fast : w150D6Packet0494.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0494_checked : w150D6Packet0494.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0494_fast

theorem w150D6Packet0494_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0494) 32651735040000000000000 28273536000 = true := by decide +kernel

def w150D6Packet0495 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5512, 5554, 5602, 7938, 7986, 10608], 12⟩, [⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 456, 672, 672, 888], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![468, 468, 468, 660, 672, 864], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![480, 480, 480, 660, 660, 840], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 456, 456, 666, 666, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![460, 460, 460, 660, 660, 900], 1⟩, ⟨![456, 462, 462, 660, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 8, 1, 7, 6, 5], ![0, 8, 9, 7, 6, 5], ![0, 8, 9, 10, 6, 5], ![0, 8, 9, 10, 11, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1800⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1800⟩⟩, [0, 1, 2], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 3120⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 3120⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5400⟩⟩, [5], [6]⟩]⟩,
    [[0, 1, 2, 2, 2, 2], [1, 2, 2, 2, 2], [2, 2, 2, 2], [3, 3, 3], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0832 w150MassD6Chunk0832_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0832 w150MassD6Chunk0832_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0832 w150MassD6Chunk0832_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0832 w150MassD6Chunk0832_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0832 w150MassD6Chunk0832_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0832 w150MassD6Chunk0832_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0832 w150MassD6Chunk0832_checked ⟨12, by decide⟩],
    161390602950985728260058146049113980437662154209261582009547699371605655403188137630000161510923764172611543399036616704⟩,
  ⟨⟨⟨![2740, 2746, 2758, 3966, 3978, 5412], 6⟩, [⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 456, 666, 666, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![460, 460, 460, 660, 660, 900], 1⟩, ⟨![456, 462, 462, 660, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0832 w150MassD6Chunk0832_checked ⟨13, by decide⟩],
    161390602950985728260058146049113980437543583109882570225433962682956758985546389165702545573347359606587440354285322240⟩]

theorem w150D6Packet0495_fast : w150D6Packet0495.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0495_checked : w150D6Packet0495.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0495_fast

theorem w150D6Packet0495_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0495) 32651735040000000000000 1679616000 = true := by decide +kernel


end Goldbach.DS7.Finite
