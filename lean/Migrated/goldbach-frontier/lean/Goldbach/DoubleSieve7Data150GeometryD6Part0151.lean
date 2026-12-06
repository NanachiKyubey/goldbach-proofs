import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part037
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0151 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7276, 7468, 7564, 7628, 7756, 12708], 14⟩, [⟨![540, 540, 540, 540, 540, 900], 1⟩, ⟨![2688, 2688, 2688, 2688, 2688, 4560], 5⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![524, 524, 524, 558, 558, 912], 1⟩, ⟨![528, 528, 528, 528, 588, 900], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![513, 513, 558, 558, 558, 900], 1⟩, ⟨![528, 528, 528, 558, 558, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 3, 7, 8, 9], ![0, 6, 3, 8, 5, 9], ![0, 6, 3, 8, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨9180, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 45900⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 23⟩, ⟨0, 17⟩], ⟨0, 45900⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 19⟩, ⟨0, 11⟩, ⟨0, 23⟩, ⟨0, 17⟩], ⟨0, 45900⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨20, by decide⟩],
    161390602950985728260060282036213558721886430821784622021284702133656308012723148015736872314242738113871307261746348032⟩,
  ⟨⟨⟨![4961, 5147, 5240, 5734, 5858, 9060], 10⟩, [⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![510, 510, 552, 564, 564, 900], 1⟩, ⟨![524, 524, 524, 564, 564, 900], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![524, 524, 524, 558, 558, 912], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 44328⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 7⟩, ⟨0, 10⟩], ⟨0, 22164⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 9⟩, ⟨0, 8⟩, ⟨0, 7⟩, ⟨0, 10⟩], ⟨0, 22164⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 10⟩, ⟨0, 7⟩, ⟨0, 10⟩], ⟨0, 22164⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0219 w150MassD6Chunk0219_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0219 w150MassD6Chunk0219_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0219 w150MassD6Chunk0219_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0219 w150MassD6Chunk0219_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0219 w150MassD6Chunk0219_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558721886430821784628761271368921316256633804993604053824529663692726630583173384241152⟩]

theorem w150D6Packet0151_fast : w150D6Packet0151.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0151_checked : w150D6Packet0151.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0151_fast

theorem w150D6Packet0151_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0151) 32651735040000000000000 279982033920 = true := by decide +kernel

def w150D6Packet0152 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6074, 6350, 6488, 6628, 6812, 10848], 12⟩, [⟨![528, 528, 528, 528, 588, 900], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![510, 510, 552, 564, 564, 900], 1⟩, ⟨![524, 524, 524, 564, 564, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![524, 524, 524, 558, 558, 912], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![513, 513, 558, 558, 558, 900], 1⟩, ⟨![528, 528, 528, 558, 558, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 11, 8, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 7⟩, ⟨0, 10⟩], ⟨0, 11160⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨7860, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 7⟩, ⟨0, 10⟩], ⟨0, 11160⟩⟩, [1, 4], [2, 3, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 7⟩, ⟨0, 10⟩], ⟨0, 11160⟩⟩, [2, 5, 7], [3, 6, 8]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨15, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩], ⟨23580, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨11, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩], ⟨23580, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 2, 4, 4, 4], [3, 4, 4, 4], [4, 4, 4], [3, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0219 w150MassD6Chunk0219_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0219 w150MassD6Chunk0219_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0220 w150MassD6Chunk0220_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0220 w150MassD6Chunk0220_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0220 w150MassD6Chunk0220_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0220 w150MassD6Chunk0220_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0220 w150MassD6Chunk0220_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0220 w150MassD6Chunk0220_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0220 w150MassD6Chunk0220_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0220 w150MassD6Chunk0220_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558721886430821784622021284702133656307967051221849146156120377587091487462897498456064⟩]

theorem w150D6Packet0152_fast : w150D6Packet0152.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0152_checked : w150D6Packet0152.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0152_fast

theorem w150D6Packet0152_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0152) 32651735040000000000000 28172448000 = true := by decide +kernel

def w150D6Packet0153 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4830, 5010, 5340, 5700, 6060, 9060], 10⟩, [⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![468, 468, 558, 558, 648, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![507, 507, 558, 558, 570, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 3, 4], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 42756⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 17⟩], ⟨0, 42756⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 39408⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 39408⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0220 w150MassD6Chunk0220_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0220 w150MassD6Chunk0220_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0220 w150MassD6Chunk0220_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0220 w150MassD6Chunk0220_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0221 w150MassD6Chunk0221_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721886430821784628761374212956145838856086425488787177789687710770608425465483886592⟩]

theorem w150D6Packet0153_fast : w150D6Packet0153.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0153_checked : w150D6Packet0153.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0153_fast

theorem w150D6Packet0153_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0153) 32651735040000000000000 611522524800 = true := by decide +kernel


end Goldbach.DS7.Finite
