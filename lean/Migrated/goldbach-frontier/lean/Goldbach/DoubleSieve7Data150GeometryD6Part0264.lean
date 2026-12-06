import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part071
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0264Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8536, 8848, 10468, 10500, 11324, 11524], 17⟩, [⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 5], ![0, 6, 7, 1, 2, 3], ![0, 6, 7, 8, 1, 3], ![0, 6, 7, 8, 9, 3], ![0, 7, 10, 8, 1, 3], ![0, 7, 10, 8, 9, 3], ![0, 7, 10, 9, 11, 3], ![0, 7, 10, 9, 12, 11], ![0, 7, 10, 8, 9, 12], ![0, 7, 10, 8, 13, 12], ![0, 7, 10, 1, 2, 3], ![0, 7, 10, 14, 2, 3], ![0, 7, 10, 14, 11, 3], ![0, 7, 15, 10, 14, 11], ![0, 7, 15, 10, 13, 12], ![0, 7, 15, 10, 12, 11], ![0, 6, 16, 15, 13, 12], ![0, 6, 7, 8, 9, 12], ![0, 6, 7, 8, 13, 12], ![0, 6, 7, 15, 13, 12]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 6060⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 5400⟩⟩, [0], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 45⟩, ⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 0⟩], ⟨0, 81684⟩⟩, [0], [17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 129⟩, ⟨0, 129⟩, ⟨0, 12⟩, ⟨0, 43⟩], ⟨0, 183360⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 4080⟩⟩, [1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨46, 0⟩], ⟨33708, 0⟩⟩, [1, 2, 3, 4, 5, 6], [9, 10, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨135, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨123, 0⟩, ⟨92, 0⟩], ⟨211380, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 123⟩, ⟨123, 0⟩, ⟨92, 0⟩], ⟨67416, 0⟩⟩, [3, 5], [4, 6]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 7428⟩⟩, [5, 6, 11], [7, 8, 12, 13]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 41⟩, ⟨0, 45⟩], ⟨0, 128940⟩⟩, [5, 6, 7, 8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 7428⟩⟩, [5, 6, 7, 8, 9, 10], [14, 15, 16]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨24, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨42516, 0⟩⟩, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], [17, 18, 19, 20]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨41136, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨24, 0⟩, ⟨46, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨68184, 0⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨69, 0⟩, ⟨0, 69⟩, ⟨46, 0⟩], ⟨33708, 0⟩⟩, [9, 18], [10, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨15, 0⟩], ⟨8760, 0⟩⟩, [11, 12, 13], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩, ⟨41, 0⟩, ⟨30, 0⟩], ⟨17520, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨24, 0⟩, ⟨24, 0⟩, ⟨22, 0⟩, ⟨23, 0⟩], ⟨68184, 0⟩⟩, [14], [15, 16]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 24⟩, ⟨0, 46⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 68184⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 72⟩, ⟨0, 69⟩, ⟨0, 0⟩, ⟨0, 115⟩], ⟨0, 158460⟩⟩, [17], [18, 19, 20]⟩,
      ⟨⟨![⟨0, 66⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 69⟩, ⟨46, 0⟩], ⟨0, 43296⟩⟩, [18, 19], [20]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [7, 8, 8, 5, 5, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11], [8, 8, 5, 5, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11], [12, 13, 13, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11], [13, 13, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11], [14, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11], [9, 9, 9, 10, 10, 10, 11, 11, 11, 11], [8, 8, 15, 15, 15, 11, 11, 11, 11], [16, 15, 15, 15, 11, 11, 11, 11], [15, 15, 15, 11, 11, 11, 11], [17, 17, 11, 11, 11, 11], [18, 11, 11, 11, 11], [11, 11, 11, 11], [19, 19, 19], [14, 20], [20], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0425 w150MassD6Chunk0425_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0425 w150MassD6Chunk0425_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0425 w150MassD6Chunk0425_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0425 w150MassD6Chunk0425_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0425 w150MassD6Chunk0425_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0425 w150MassD6Chunk0425_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0425 w150MassD6Chunk0425_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0425 w150MassD6Chunk0425_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0425 w150MassD6Chunk0425_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0425 w150MassD6Chunk0425_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0425 w150MassD6Chunk0425_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0426 w150MassD6Chunk0426_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0426 w150MassD6Chunk0426_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0426 w150MassD6Chunk0426_checked ⟨2, by decide⟩],
    161390602950985728260060282036149901347981691429722101837156376178753778587387924798749822943175955611438918422583312384⟩

theorem w150D6Packet0264_misc : w150D6Packet0264Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0264_vertices01 : sliceAll w150D6Packet0264Packet.geometry.vertices (fastVertexTest w150D6Packet0264Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0264_vertices02 : sliceAll w150D6Packet0264Packet.geometry.vertices (fastVertexTest w150D6Packet0264Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0264_vertices03 : sliceAll w150D6Packet0264Packet.geometry.vertices (fastVertexTest w150D6Packet0264Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0264_vertices04 : sliceAll w150D6Packet0264Packet.geometry.vertices (fastVertexTest w150D6Packet0264Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0264_vertices05 : sliceAll w150D6Packet0264Packet.geometry.vertices (fastVertexTest w150D6Packet0264Packet witness150Geometry) 16 1 = true := by
  decide +kernel

theorem w150D6Packet0264_vertices_all : sliceLedger w150D6Packet0264Packet.geometry.vertices (fastVertexTest w150D6Packet0264Packet witness150Geometry) 0 [4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0264_vertices01, w150D6Packet0264_vertices02, w150D6Packet0264_vertices03, w150D6Packet0264_vertices04, w150D6Packet0264_vertices05] <;> decide

theorem w150D6Packet0264_vertices_all_standard : sliceLedger w150D6Packet0264Packet.geometry.vertices (w150D6Packet0264Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 1] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0264_vertices_all

theorem w150D6Packet0264_planes01 : sliceAll w150D6Packet0264Packet.geometry.planes (fun G => G.check w150D6Packet0264Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0264_planes02 : sliceAll w150D6Packet0264Packet.geometry.planes (fun G => G.check w150D6Packet0264Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0264_planes03 : sliceAll w150D6Packet0264Packet.geometry.planes (fun G => G.check w150D6Packet0264Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0264_planes04 : sliceAll w150D6Packet0264Packet.geometry.planes (fun G => G.check w150D6Packet0264Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0264_planes05 : sliceAll w150D6Packet0264Packet.geometry.planes (fun G => G.check w150D6Packet0264Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0264_planes06 : sliceAll w150D6Packet0264Packet.geometry.planes (fun G => G.check w150D6Packet0264Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0264_planes07 : sliceAll w150D6Packet0264Packet.geometry.planes (fun G => G.check w150D6Packet0264Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0264_planes_all : sliceLedger w150D6Packet0264Packet.geometry.planes (fun G => G.check w150D6Packet0264Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0264_planes01, w150D6Packet0264_planes02, w150D6Packet0264_planes03, w150D6Packet0264_planes04, w150D6Packet0264_planes05, w150D6Packet0264_planes06, w150D6Packet0264_planes07] <;> decide

theorem w150D6Packet0264_pairs01 : sliceAll (List.range w150D6Packet0264Packet.geometry.faces.length) w150D6Packet0264Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0264_pairs02 : sliceAll (List.range w150D6Packet0264Packet.geometry.faces.length) w150D6Packet0264Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0264_pairs03 : sliceAll (List.range w150D6Packet0264Packet.geometry.faces.length) w150D6Packet0264Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0264_pairs04 : sliceAll (List.range w150D6Packet0264Packet.geometry.faces.length) w150D6Packet0264Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0264_pairs05 : sliceAll (List.range w150D6Packet0264Packet.geometry.faces.length) w150D6Packet0264Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0264_pairs06 : sliceAll (List.range w150D6Packet0264Packet.geometry.faces.length) w150D6Packet0264Packet.pairTests 20 1 = true := by
  decide +kernel

theorem w150D6Packet0264_pairs_all : sliceLedger (List.range w150D6Packet0264Packet.geometry.faces.length) w150D6Packet0264Packet.pairTests 0 [4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0264_pairs01, w150D6Packet0264_pairs02, w150D6Packet0264_pairs03, w150D6Packet0264_pairs04, w150D6Packet0264_pairs05, w150D6Packet0264_pairs06] <;> decide

theorem w150D6Packet0264_volumes01 : sliceAll (List.finRange w150D6Packet0264Packet.masses.length) (w150D6Packet0264Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0264_volumes02 : sliceAll (List.finRange w150D6Packet0264Packet.masses.length) (w150D6Packet0264Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0264_volumes03 : sliceAll (List.finRange w150D6Packet0264Packet.masses.length) (w150D6Packet0264Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0264_volumes04 : sliceAll (List.finRange w150D6Packet0264Packet.masses.length) (w150D6Packet0264Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0264_volumes05 : sliceAll (List.finRange w150D6Packet0264Packet.masses.length) (w150D6Packet0264Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0264_volumes06 : sliceAll (List.finRange w150D6Packet0264Packet.masses.length) (w150D6Packet0264Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0264_volumes07 : sliceAll (List.finRange w150D6Packet0264Packet.masses.length) (w150D6Packet0264Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0264_volumes_all : sliceLedger (List.finRange w150D6Packet0264Packet.masses.length) (w150D6Packet0264Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0264_volumes01, w150D6Packet0264_volumes02, w150D6Packet0264_volumes03, w150D6Packet0264_volumes04, w150D6Packet0264_volumes05, w150D6Packet0264_volumes06, w150D6Packet0264_volumes07] <;> decide

def w150D6Packet0264 : List (ChamberPacket 5) := [w150D6Packet0264Packet]

theorem w150D6Packet0264_checked : w150D6Packet0264.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0264_misc w150D6Packet0264_vertices_all_standard w150D6Packet0264_planes_all w150D6Packet0264_pairs_all w150D6Packet0264_volumes_all, rfl⟩

theorem w150D6Packet0264_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0264) 32651735040000000000000 4906598400 = true := by decide +kernel


end Goldbach.DS7.Finite
