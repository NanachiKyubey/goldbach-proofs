import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part043
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0189 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5863, 6016, 6118, 6424, 6475, 12304], 12⟩, [⟨![1014, 1014, 1014, 1065, 1065, 2028], 2⟩, ⟨![456, 524, 524, 524, 524, 1048], 1⟩, ⟨![490, 524, 524, 524, 524, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![2484, 2484, 2484, 2688, 2688, 5172], 5⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3600⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0253 w150MassD6Chunk0253_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0253 w150MassD6Chunk0253_checked ⟨9, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337282604210664536850537528188122901671558388491755179737088⟩,
  ⟨⟨⟨![5407, 5458, 5560, 5934, 5985, 11256], 11⟩, [⟨![490, 490, 490, 558, 558, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![1014, 1014, 1014, 1065, 1065, 2028], 2⟩, ⟨![2484, 2484, 2484, 2688, 2688, 5172], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0254 w150MassD6Chunk0254_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337282604210663109602844822228321071548103203334212340940800⟩,
  ⟨⟨⟨![6404, 6506, 6659, 6914, 6965, 13352], 13⟩, [⟨![507, 507, 524, 524, 524, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 524, 524, 524, 524, 1048], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![490, 524, 524, 524, 524, 1014], 1⟩, ⟨![1014, 1014, 1014, 1065, 1065, 2028], 2⟩, ⟨![2484, 2484, 2484, 2688, 2688, 5172], 5⟩, ⟨![490, 490, 524, 524, 524, 1048], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 7, 1, 2, 3, 6]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0254 w150MassD6Chunk0254_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0254 w150MassD6Chunk0254_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0254 w150MassD6Chunk0254_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337282604210664626053518322309347817214203249683704500453376⟩]

theorem w150D6Packet0189_fast : w150D6Packet0189.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0189_checked : w150D6Packet0189.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0189_fast

theorem w150D6Packet0189_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0189) 32651735040000000000000 158711615460 = true := by decide +kernel

def w150D6Packet0190 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9041, 9143, 9194, 9449, 9500, 18473], 18⟩, [⟨![2586, 2586, 2586, 2586, 2586, 5070], 5⟩, ⟨![456, 524, 524, 524, 524, 1048], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![507, 507, 524, 524, 524, 1014], 1⟩, ⟨![1014, 1014, 1014, 1065, 1065, 2028], 2⟩, ⟨![2484, 2484, 2484, 2688, 2688, 5172], 5⟩, ⟨![490, 490, 524, 524, 524, 1048], 1⟩, ⟨![490, 524, 524, 524, 524, 1014], 1⟩, ⟨![507, 507, 507, 507, 507, 1065], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 4], ![0, 8, 1, 2, 6, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0, 1, 2], [3]⟩]⟩,
    [[0, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0254 w150MassD6Chunk0254_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0254 w150MassD6Chunk0254_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0254 w150MassD6Chunk0254_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0254 w150MassD6Chunk0254_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337282604210664626401967465711870250142272120910679128408064⟩,
  ⟨⟨⟨![3243, 3481, 3583, 3634, 4025, 7234], 7⟩, [⟨![456, 524, 524, 524, 558, 1014], 1⟩, ⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![456, 524, 524, 524, 524, 1048], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3144⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0254 w150MassD6Chunk0254_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0254 w150MassD6Chunk0254_checked ⟨9, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674923063280197848953653354258660834512479232101095309312⟩,
  ⟨⟨⟨![4815, 4934, 5036, 5291, 5546, 10378], 10⟩, [⟨![2484, 2484, 2484, 2688, 2688, 5172], 5⟩, ⟨![456, 524, 524, 524, 524, 1048], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0254 w150MassD6Chunk0254_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337674923069126204398277265027073380822564497476658030182400⟩]

theorem w150D6Packet0190_fast : w150D6Packet0190.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0190_checked : w150D6Packet0190.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0190_fast

theorem w150D6Packet0190_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0190) 32651735040000000000000 848762117460 = true := by decide +kernel


end Goldbach.DS7.Finite
