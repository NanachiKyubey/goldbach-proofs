import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part039
import Goldbach.DoubleSieve7Data150MassD6Part040
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0164 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4608, 5082, 5130, 6054, 6102, 9024], 10⟩, [⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 5, 9]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 23580⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 0⟩], ⟨0, 41436⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 15⟩], ⟨0, 58176⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩], ⟨0, 12276⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558721886430821784628761258513416192943785814459788959440568730957563246695919762014208⟩,
  ⟨⟨⟨![2772, 3324, 3348, 3360, 3384, 5412], 6⟩, [⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558721886430821784622021271846628532995119060688034051772159444851928103575643876229120⟩]

theorem w150D6Packet0164_fast : w150D6Packet0164.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0164_checked : w150D6Packet0164.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0164_fast

theorem w150D6Packet0164_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0164) 32651735040000000000000 4255027200 = true := by decide +kernel

def w150D6Packet0165 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4584, 5088, 5112, 6084, 6108, 9024], 10⟩, [⟨![456, 462, 462, 660, 660, 900], 1⟩, ⟨![456, 558, 558, 564, 564, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 33⟩, ⟨0, 1⟩, ⟨0, 32⟩, ⟨0, 0⟩], ⟨0, 37284⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 0⟩], ⟨0, 37284⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨17, 0⟩], ⟨8616, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨17, 0⟩], ⟨2232, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558721886430821784628757967504301550531701504521423844739558765485831979536193064796160⟩,
  ⟨⟨⟨![2760, 3336, 3348, 3366, 3378, 5412], 6⟩, [⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![456, 558, 558, 564, 564, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨11, by decide⟩],
    161390602950985728260060282036213558721886430821784622017980837513890583034750749668937071149479380196836415917179011072⟩,
  ⟨⟨⟨![2748, 3345, 3357, 3363, 3375, 5412], 6⟩, [⟨![456, 561, 561, 561, 561, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨12, by decide⟩],
    161390602950985728260060282036213558721886430821784406338407500308772225698630053511891682052323999872256567088297017344⟩]

theorem w150D6Packet0165_fast : w150D6Packet0165.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0165_checked : w150D6Packet0165.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0165_fast

theorem w150D6Packet0165_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0165) 32651735040000000000000 2225491200 = true := by decide +kernel

def w150D6Packet0166 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5704, 5936, 6212, 6764, 7736, 10848], 12⟩, [⟨![456, 528, 528, 528, 660, 900], 1⟩, ⟨![456, 524, 524, 524, 660, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![524, 524, 524, 524, 604, 900], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![468, 468, 552, 552, 660, 900], 1⟩, ⟨![468, 524, 524, 524, 660, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 5, 6, 7], ![0, 1, 5, 6, 7, 8], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 3, 5, 6], ![0, 9, 2, 5, 6, 7], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 3, 5, 6], ![0, 9, 10, 11, 4, 5]], [
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨17604, 0⟩⟩, [0, 4, 7], [1, 5, 8]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩], ⟨17604, 0⟩⟩, [0, 1, 4, 5], [2, 6]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨17, 0⟩], ⟨17604, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨9432, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨17, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨0, 0⟩], ⟨28296, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨28296, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [0, 1, 4, 4, 4], [1, 4, 4, 4], [4, 4, 4], [0, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0235 w150MassD6Chunk0235_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0235 w150MassD6Chunk0235_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0235 w150MassD6Chunk0235_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0235 w150MassD6Chunk0235_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0235 w150MassD6Chunk0235_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0235 w150MassD6Chunk0235_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0235 w150MassD6Chunk0235_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0236 w150MassD6Chunk0236_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0236 w150MassD6Chunk0236_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0236 w150MassD6Chunk0236_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558721886430821784628761374614677630691506295255683264313349560713260597307150155382784⟩]

theorem w150D6Packet0166_fast : w150D6Packet0166.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0166_checked : w150D6Packet0166.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0166_fast

theorem w150D6Packet0166_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0166) 32651735040000000000000 225379584000 = true := by decide +kernel


end Goldbach.DS7.Finite
