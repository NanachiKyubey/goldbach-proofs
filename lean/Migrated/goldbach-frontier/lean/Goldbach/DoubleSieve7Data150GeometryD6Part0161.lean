import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part039
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0161 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5780, 6170, 6206, 6950, 7258, 10836], 12⟩, [⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 3, 7, 5], ![0, 1, 8, 2, 4, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 4, 5, 9], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 4], ![0, 10, 2, 3, 7, 5], ![0, 10, 11, 3, 7, 5]], [
      ⟨⟨![⟨17, 0⟩, ⟨30, 0⟩, ⟨1, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩], ⟨42552, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 17⟩], ⟨0, 42552⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 30⟩, ⟨0, 1⟩, ⟨0, 14⟩, ⟨0, 15⟩], ⟨0, 40320⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨23580, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2232⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨16, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5580, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨18972, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨26928, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 5, 3, 3, 3, 3], [5, 3, 3, 3, 3], [3, 3, 3, 3], [6, 7, 8], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0230 w150MassD6Chunk0230_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0231 w150MassD6Chunk0231_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0231 w150MassD6Chunk0231_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0231 w150MassD6Chunk0231_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0231 w150MassD6Chunk0231_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0231 w150MassD6Chunk0231_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0232 w150MassD6Chunk0232_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0232 w150MassD6Chunk0232_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0232 w150MassD6Chunk0232_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0232 w150MassD6Chunk0232_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558721886430821784628761271368920547015708018795485698169869551135187196958262444425216⟩]

theorem w150D6Packet0161_fast : w150D6Packet0161.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0161_checked : w150D6Packet0161.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0161_fast

theorem w150D6Packet0161_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0161) 32651735040000000000000 40684032000 = true := by decide +kernel

def w150D6Packet0162 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4928, 5396, 5420, 5444, 5788, 9024], 10⟩, [⟨![528, 528, 528, 528, 588, 900], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 7, 8, 9], ![0, 6, 2, 8, 4, 5], ![0, 6, 2, 8, 9, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 8976⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 14⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨18972, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0232 w150MassD6Chunk0232_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0232 w150MassD6Chunk0232_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0232 w150MassD6Chunk0232_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0232 w150MassD6Chunk0232_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0232 w150MassD6Chunk0232_checked ⟨8, by decide⟩],
    161390602950985728260060282036213558721886430821784622021284702132887067041265023730790501460265029552053837986558640128⟩]

theorem w150D6Packet0162_fast : w150D6Packet0162.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0162_checked : w150D6Packet0162.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0162_fast

theorem w150D6Packet0162_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0162) 32651735040000000000000 1381017600 = true := by decide +kernel

def w150D6Packet0163 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5508, 5910, 6348, 7080, 7518, 10836], 12⟩, [⟨![456, 456, 564, 564, 660, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![468, 468, 558, 558, 648, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 3, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 6, 4, 5], ![0, 9, 2, 6, 5, 7], ![0, 9, 10, 2, 3, 5], ![0, 9, 10, 2, 5, 7], ![0, 9, 10, 11, 5, 7]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩], ⟨0, 37740⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨21000, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 0⟩], ⟨0, 10500⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨8160, 0⟩⟩, [1, 5, 7], [2, 6, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 15⟩], ⟨0, 16740⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩], ⟨24900, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨8160, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5], [3, 5, 5, 5], [5, 5, 5], [3, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0232 w150MassD6Chunk0232_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0233 w150MassD6Chunk0233_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0233 w150MassD6Chunk0233_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0233 w150MassD6Chunk0233_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0233 w150MassD6Chunk0233_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0233 w150MassD6Chunk0233_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0233 w150MassD6Chunk0233_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0233 w150MassD6Chunk0233_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0233 w150MassD6Chunk0233_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0233 w150MassD6Chunk0233_checked ⟨8, by decide⟩],
    161390602950985728260060282036213558721886430821784628761361357451025519163449145362869274975292378554848793561709674496⟩]

theorem w150D6Packet0163_fast : w150D6Packet0163.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0163_checked : w150D6Packet0163.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0163_fast

theorem w150D6Packet0163_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0163) 32651735040000000000000 65225088000 = true := by decide +kernel


end Goldbach.DS7.Finite
