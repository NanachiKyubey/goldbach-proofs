import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part037
import Goldbach.DoubleSieve7Data150MassD6Part038
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0154 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5876, 6140, 6320, 6896, 7120, 10848], 12⟩, [⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![507, 507, 558, 558, 570, 900], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![510, 510, 552, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 7, 4, 5, 8], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 3, 6, 5], ![0, 9, 2, 7, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 3, 6, 5], ![0, 9, 10, 11, 6, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [0, 4, 7], [1, 5, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨18972, 0⟩⟩, [0, 1, 4, 5], [2, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨16, 0⟩, ⟨3, 0⟩, ⟨17, 0⟩], ⟨22320, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨23580, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨26928, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨26928, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [0, 1, 4, 4, 4], [1, 4, 4, 4], [4, 4, 4], [0, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0221 w150MassD6Chunk0221_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0221 w150MassD6Chunk0221_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0221 w150MassD6Chunk0221_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0221 w150MassD6Chunk0221_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0222 w150MassD6Chunk0222_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0222 w150MassD6Chunk0222_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0222 w150MassD6Chunk0222_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0222 w150MassD6Chunk0222_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0222 w150MassD6Chunk0222_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0222 w150MassD6Chunk0222_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558721886430821784628761271368921313263478451739914877343383126289779006327823536226304⟩]

theorem w150D6Packet0154_fast : w150D6Packet0154.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0154_checked : w150D6Packet0154.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0154_fast

theorem w150D6Packet0154_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0154) 32651735040000000000000 148692672000 = true := by decide +kernel

def w150D6Packet0155 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5993, 6347, 6560, 6596, 6868, 10836], 12⟩, [⟨![528, 528, 528, 528, 588, 900], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![507, 507, 558, 558, 570, 900], 1⟩, ⟨![510, 510, 552, 564, 564, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![513, 513, 558, 558, 558, 900], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 7, 4, 5], ![0, 9, 10, 11, 6, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 3, 6, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 3, 6, 5], ![0, 9, 2, 7, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨2, 0⟩], ⟨2232, 0⟩⟩, [0, 5, 7], [1, 6, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨1, 0⟩, ⟨0, 14⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [0, 1, 7, 8], [2, 9]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨18, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨26928, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 8976⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 2⟩], ⟨0, 2232⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 14⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [4, 5, 6], [7, 8, 9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5], [0, 5, 5, 5], [5, 5, 5], [0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0222 w150MassD6Chunk0222_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0222 w150MassD6Chunk0222_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0223 w150MassD6Chunk0223_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0223 w150MassD6Chunk0223_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0223 w150MassD6Chunk0223_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0223 w150MassD6Chunk0223_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0223 w150MassD6Chunk0223_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0223 w150MassD6Chunk0223_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0223 w150MassD6Chunk0223_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0223 w150MassD6Chunk0223_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558721886430821784622021284702133653314811697968159969674973840184143863207547650441216⟩]

theorem w150D6Packet0155_fast : w150D6Packet0155.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0155_checked : w150D6Packet0155.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0155_fast

theorem w150D6Packet0155_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0155) 32651735040000000000000 10171008000 = true := by decide +kernel

def w150D6Packet0156 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4659, 4857, 5478, 5874, 6072, 9060], 10⟩, [⟨![456, 456, 596, 596, 596, 900], 1⟩, ⟨![456, 456, 592, 592, 592, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![456, 456, 564, 564, 660, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![504, 504, 564, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 5, 9], ![0, 6, 7, 3, 4, 5]], [
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨19, 0⟩], ⟨47724, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨47724, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47724, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47724⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0223 w150MassD6Chunk0223_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0223 w150MassD6Chunk0223_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0223 w150MassD6Chunk0223_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0224 w150MassD6Chunk0224_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0224 w150MassD6Chunk0224_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558721886430821784628761361357451815712176708119305460297661166752005285723051940380672⟩]

theorem w150D6Packet0156_fast : w150D6Packet0156.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0156_checked : w150D6Packet0156.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0156_fast

theorem w150D6Packet0156_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0156) 32651735040000000000000 866124316800 = true := by decide +kernel

def w150D6Packet0157 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5658, 5934, 6444, 6996, 7320, 10848], 12⟩, [⟨![468, 468, 558, 558, 648, 900], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![504, 504, 564, 564, 564, 900], 1⟩, ⟨![507, 507, 558, 558, 570, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![456, 456, 564, 564, 660, 900], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 5, 7], ![0, 1, 8, 9, 2, 3], ![0, 10, 11, 3, 4, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 4, 5], ![0, 10, 2, 6, 5, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨17856, 0⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩], ⟨23580, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 13⟩], ⟨0, 23580⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩], ⟨41436, 0⟩⟩, [1, 8], [2, 9]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨28044, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨13, 0⟩], ⟨41436, 0⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩], ⟨41436, 0⟩⟩, [7], [8, 9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [0, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [5, 5, 5], [6, 6], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0224 w150MassD6Chunk0224_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0224 w150MassD6Chunk0224_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0224 w150MassD6Chunk0224_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0225 w150MassD6Chunk0225_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0225 w150MassD6Chunk0225_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0225 w150MassD6Chunk0225_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0225 w150MassD6Chunk0225_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0225 w150MassD6Chunk0225_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0225 w150MassD6Chunk0225_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0226 w150MassD6Chunk0226_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721886430821784628761361357451791766933882089792048448488867533146658163122801475584⟩]

theorem w150D6Packet0157_fast : w150D6Packet0157.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0157_checked : w150D6Packet0157.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0157_fast

theorem w150D6Packet0157_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0157) 32651735040000000000000 254601792000 = true := by decide +kernel


end Goldbach.DS7.Finite
