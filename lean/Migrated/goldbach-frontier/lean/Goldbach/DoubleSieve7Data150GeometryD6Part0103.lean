import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part024
import Goldbach.DoubleSieve7Data150MassD6Part025
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0103 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3135, 3225, 3270, 3300, 3360, 5310], 6⟩, [⟨![540, 540, 540, 540, 540, 900], 1⟩, ⟨![528, 528, 528, 528, 588, 900], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![513, 513, 558, 558, 558, 900], 1⟩, ⟨![528, 528, 528, 558, 558, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨14, by decide⟩],
    161390602950985728260060282036213558722005001921163633805398438822305204430364896480034488251819142679895410306497642496⟩,
  ⟨⟨⟨![3018, 3102, 3144, 3468, 3524, 5344], 6⟩, [⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![510, 510, 552, 564, 564, 900], 1⟩, ⟨![524, 524, 524, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨15, by decide⟩],
    161390602950985728260060282036213558722005001921163640545385105609965153051446742068351440467240097292654686218135535616⟩,
  ⟨⟨⟨![5145, 5319, 5406, 5580, 5696, 8854], 10⟩, [⟨![528, 528, 528, 528, 588, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![510, 510, 552, 564, 564, 900], 1⟩, ⟨![524, 524, 524, 564, 564, 900], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![513, 513, 558, 558, 558, 900], 1⟩, ⟨![528, 528, 528, 558, 558, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨7860, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 7⟩, ⟨0, 10⟩], ⟨0, 11160⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 7⟩, ⟨0, 10⟩], ⟨0, 11160⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 7⟩, ⟨0, 10⟩], ⟨0, 11160⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558722005001921163633805398438822305204384692970313443772057953991657511565942249750528⟩]

theorem w150D6Packet0103_fast : w150D6Packet0103.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0103_checked : w150D6Packet0103.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0103_fast

theorem w150D6Packet0103_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0103) 32651735040000000000000 354294000000 = true := by decide +kernel

def w150D6Packet0104 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2938, 3016, 3244, 3400, 3641, 5361], 6⟩, [⟨![468, 468, 558, 558, 648, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![507, 507, 558, 558, 570, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722005001921163640545487949644794735273728173953084793727264115336632528510235181056⟩,
  ⟨⟨⟨![4964, 5126, 5306, 5746, 5953, 8905], 10⟩, [⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![507, 507, 558, 558, 570, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![510, 510, 552, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 3, 4], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨23580, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨26928, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨8, by decide⟩],
    161390602950985728260060282036213558722005001921163640545385105609962159896093488379174959320702694345030430868287520768⟩]

theorem w150D6Packet0104_fast : w150D6Packet0104.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0104_checked : w150D6Packet0104.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0104_fast

theorem w150D6Packet0104_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0104) 32651735040000000000000 619885807200 = true := by decide +kernel

def w150D6Packet0105 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6095, 6347, 6560, 6664, 6919, 10615], 12⟩, [⟨![528, 528, 528, 528, 588, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![510, 510, 552, 564, 564, 900], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![507, 507, 558, 558, 570, 900], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![513, 513, 558, 558, 558, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 11, 8, 5]], [
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨31, 0⟩, ⟨3, 0⟩, ⟨13, 0⟩], ⟨41436, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨8976, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 2⟩], ⟨0, 2232⟩⟩, [1, 4], [2, 3, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 2⟩], ⟨0, 2232⟩⟩, [2, 5, 7], [3, 6, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 14⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨1, 0⟩, ⟨0, 14⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 2, 4, 4, 4], [3, 4, 4, 4], [4, 4, 4], [3, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0145 w150MassD6Chunk0145_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0146 w150MassD6Chunk0146_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0146 w150MassD6Chunk0146_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0146 w150MassD6Chunk0146_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0146 w150MassD6Chunk0146_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0146 w150MassD6Chunk0146_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558722005001921163633805398438822302211229339716624267290911416588709887310592401735680⟩]

theorem w150D6Packet0105_fast : w150D6Packet0105.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0105_checked : w150D6Packet0105.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0105_fast

theorem w150D6Packet0105_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0105) 32651735040000000000000 265849192800 = true := by decide +kernel


end Goldbach.DS7.Finite
