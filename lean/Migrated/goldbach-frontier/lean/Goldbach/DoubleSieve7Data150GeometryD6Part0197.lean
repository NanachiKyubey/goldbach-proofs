import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part044
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0197 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4815, 4866, 4934, 5036, 5240, 11109], 10⟩, [⟨![2484, 2484, 2484, 2484, 2484, 5580], 5⟩, ⟨![456, 456, 456, 558, 558, 1116], 1⟩, ⟨![456, 456, 524, 524, 524, 1116], 1⟩, ⟨![456, 507, 507, 507, 507, 1116], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![507, 507, 507, 507, 507, 1065], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0259 w150MassD6Chunk0259_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674923069217639201621405971711103097258050801358837121024⟩,
  ⟨⟨⟨![3277, 3311, 3362, 3464, 4586, 7200], 7⟩, [⟨![963, 963, 963, 963, 1320, 2028], 2⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![456, 456, 507, 507, 660, 1014], 1⟩, ⟨![456, 490, 490, 490, 660, 1014], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![490, 490, 490, 490, 626, 1014], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0259 w150MassD6Chunk0259_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337661869819201454547417935633177523225251605489025953038336⟩,
  ⟨⟨⟨![8604, 8703, 8835, 9033, 9429, 20196], 18⟩, [⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![456, 456, 456, 456, 648, 1128], 1⟩, ⟨![456, 456, 456, 552, 552, 1128], 1⟩, ⟨![456, 456, 520, 520, 520, 1128], 1⟩, ⟨![2472, 2472, 2472, 2472, 2472, 5640], 5⟩, ⟨![456, 504, 504, 504, 504, 1128], 1⟩, ⟨![456, 456, 456, 558, 558, 1116], 1⟩, ⟨![456, 456, 524, 524, 524, 1116], 1⟩, ⟨![2484, 2484, 2484, 2484, 2484, 5580], 5⟩, ⟨![456, 507, 507, 507, 507, 1116], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨18, 0⟩, ⟨16, 0⟩], ⟨42024, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨19, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩], ⟨42024, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨20, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩], ⟨42024, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨9936, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0259 w150MassD6Chunk0259_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0259 w150MassD6Chunk0259_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0260 w150MassD6Chunk0260_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0260 w150MassD6Chunk0260_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0260 w150MassD6Chunk0260_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558721782681109827993450275120588841957165433983052734945752626719704067331996000452608⟩]

theorem w150D6Packet0197_fast : w150D6Packet0197.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0197_checked : w150D6Packet0197.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0197_fast

theorem w150D6Packet0197_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0197) 32651735040000000000000 746679017880 = true := by decide +kernel

def w150D6Packet0198 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6600, 6678, 6782, 6938, 7250, 16152], 14⟩, [⟨![456, 456, 456, 456, 648, 1128], 1⟩, ⟨![456, 456, 456, 456, 576, 1200], 1⟩, ⟨![456, 456, 456, 516, 516, 1200], 1⟩, ⟨![456, 456, 496, 496, 496, 1200], 1⟩, ⟨![480, 480, 480, 480, 480, 1200], 1⟩, ⟨![456, 486, 486, 486, 486, 1200], 1⟩, ⟨![456, 456, 456, 552, 552, 1128], 1⟩, ⟨![456, 456, 520, 520, 520, 1128], 1⟩, ⟨![2472, 2472, 2472, 2472, 2472, 5640], 5⟩, ⟨![456, 504, 504, 504, 504, 1128], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨11, 0⟩, ⟨5, 0⟩], ⟨19200, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨14, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨19200, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨17, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨19200, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨17, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨12360, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0260 w150MassD6Chunk0260_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0260 w150MassD6Chunk0260_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0261 w150MassD6Chunk0261_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0261 w150MassD6Chunk0261_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0261 w150MassD6Chunk0261_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558721775270416116805213768012045801401139331373773716344756528194418690825555703496704⟩,
  ⟨⟨⟨![2760, 2790, 2830, 2890, 3010, 7320], 6⟩, [⟨![456, 456, 456, 456, 456, 1320], 1⟩, ⟨![456, 456, 456, 456, 576, 1200], 1⟩, ⟨![456, 456, 456, 516, 516, 1200], 1⟩, ⟨![456, 456, 496, 496, 496, 1200], 1⟩, ⟨![480, 480, 480, 480, 480, 1200], 1⟩, ⟨![456, 486, 486, 486, 486, 1200], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0261 w150MassD6Chunk0261_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558721771565069261211095514457774281123126280069134207044258478931776002572335555018752⟩]

theorem w150D6Packet0198_fast : w150D6Packet0198.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0198_checked : w150D6Packet0198.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0198_fast

theorem w150D6Packet0198_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0198) 32651735040000000000000 978447237120 = true := by decide +kernel


end Goldbach.DS7.Finite
