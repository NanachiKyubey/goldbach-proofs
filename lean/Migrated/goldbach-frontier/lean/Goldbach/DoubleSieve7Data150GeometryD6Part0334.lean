import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part096
import Goldbach.DoubleSieve7Data150MassD6Part097
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0334Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8810, 9066, 9578, 11682, 12136, 13528], 18⟩, [⟨![494, 494, 494, 660, 672, 786], 1⟩, ⟨![507, 507, 507, 621, 672, 786], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![464, 554, 554, 660, 676, 692], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![464, 507, 507, 660, 676, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![468, 552, 552, 660, 672, 696], 1⟩, ⟨![468, 507, 507, 660, 672, 786], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![524, 524, 524, 660, 676, 692], 1⟩, ⟨![524, 524, 524, 660, 672, 696], 1⟩, ⟨![1478, 1478, 1478, 1980, 2028, 2358], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 5, 10], ![0, 1, 8, 11, 7, 5], ![0, 1, 8, 11, 5, 10], ![0, 1, 3, 9, 4, 5], ![0, 1, 3, 9, 5, 10], ![0, 1, 3, 12, 9, 10], ![0, 13, 14, 12, 9, 10], ![0, 13, 3, 9, 4, 5], ![0, 13, 3, 9, 5, 10], ![0, 13, 3, 12, 9, 10], ![0, 15, 13, 3, 4, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 2, 6, 4, 5], ![0, 15, 2, 6, 7, 5]], [
      ⟨⟨![⟨0, 184⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 90⟩, ⟨0, 90⟩], ⟨0, 253260⟩⟩, [0, 17], [1, 2, 18, 19]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 45⟩], ⟨0, 34524⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨0, 45⟩], ⟨0, 17388⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨58, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨101436, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩], ⟨12388, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 92⟩, ⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 126630⟩⟩, [1, 3, 18], [2, 4, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 25956⟩⟩, [3, 4, 7], [5, 6, 8]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 45⟩], ⟨0, 34524⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨58, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨28, 0⟩, ⟨45, 0⟩], ⟨90216, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 30240⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 58⟩, ⟨2, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 45⟩], ⟨0, 90216⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨140, 0⟩, ⟨73, 0⟩, ⟨39, 0⟩, ⟨84, 0⟩, ⟨0, 630⟩], ⟨0, 243432⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨58, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨28, 0⟩, ⟨0, 210⟩], ⟨0, 81144⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 58⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 45⟩, ⟨630, 0⟩], ⟨352164, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨27276, 0⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨43, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 630⟩], ⟨0, 381864⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨58, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 630⟩], ⟨0, 381864⟩⟩, [13, 14], [15]⟩,
      ⟨⟨![⟨0, 184⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 141⟩, ⟨0, 90⟩], ⟨0, 286920⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 6, 6, 7, 7, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [6, 6, 7, 7, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [9, 10, 10, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [10, 10, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [6, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [11, 12, 3, 3, 3, 3, 4, 4, 4, 4], [12, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4], [13, 13, 13, 14, 14, 14, 14], [15, 16, 14, 14, 14, 14], [16, 14, 14, 14, 14], [14, 14, 14, 14], [17, 17, 17], [0, 0], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0574 w150MassD6Chunk0574_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0575 w150MassD6Chunk0575_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0575 w150MassD6Chunk0575_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0575 w150MassD6Chunk0575_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0575 w150MassD6Chunk0575_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0575 w150MassD6Chunk0575_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0575 w150MassD6Chunk0575_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0575 w150MassD6Chunk0575_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0575 w150MassD6Chunk0575_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0576 w150MassD6Chunk0576_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0576 w150MassD6Chunk0576_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0576 w150MassD6Chunk0576_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0576 w150MassD6Chunk0576_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0576 w150MassD6Chunk0576_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0576 w150MassD6Chunk0576_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0577 w150MassD6Chunk0577_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0577 w150MassD6Chunk0577_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0577 w150MassD6Chunk0577_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0577 w150MassD6Chunk0577_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0577 w150MassD6Chunk0577_checked ⟨4, by decide⟩],
    161390602950985728260060282036118072660851465084627830666008378919659375696832151784965772934840526406772965450599890944⟩

theorem w150D6Packet0334_misc : w150D6Packet0334Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0334_vertices01 : sliceAll w150D6Packet0334Packet.geometry.vertices (fastVertexTest w150D6Packet0334Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0334_vertices02 : sliceAll w150D6Packet0334Packet.geometry.vertices (fastVertexTest w150D6Packet0334Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0334_vertices03 : sliceAll w150D6Packet0334Packet.geometry.vertices (fastVertexTest w150D6Packet0334Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0334_vertices04 : sliceAll w150D6Packet0334Packet.geometry.vertices (fastVertexTest w150D6Packet0334Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0334_vertices_all : sliceLedger w150D6Packet0334Packet.geometry.vertices (fastVertexTest w150D6Packet0334Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0334_vertices01, w150D6Packet0334_vertices02, w150D6Packet0334_vertices03, w150D6Packet0334_vertices04] <;> decide

theorem w150D6Packet0334_vertices_all_standard : sliceLedger w150D6Packet0334Packet.geometry.vertices (w150D6Packet0334Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0334_vertices_all

theorem w150D6Packet0334_planes01 : sliceAll w150D6Packet0334Packet.geometry.planes (fun G => G.check w150D6Packet0334Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0334_planes02 : sliceAll w150D6Packet0334Packet.geometry.planes (fun G => G.check w150D6Packet0334Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0334_planes03 : sliceAll w150D6Packet0334Packet.geometry.planes (fun G => G.check w150D6Packet0334Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0334_planes04 : sliceAll w150D6Packet0334Packet.geometry.planes (fun G => G.check w150D6Packet0334Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0334_planes05 : sliceAll w150D6Packet0334Packet.geometry.planes (fun G => G.check w150D6Packet0334Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0334_planes06 : sliceAll w150D6Packet0334Packet.geometry.planes (fun G => G.check w150D6Packet0334Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0334_planes_all : sliceLedger w150D6Packet0334Packet.geometry.planes (fun G => G.check w150D6Packet0334Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0334_planes01, w150D6Packet0334_planes02, w150D6Packet0334_planes03, w150D6Packet0334_planes04, w150D6Packet0334_planes05, w150D6Packet0334_planes06] <;> decide

theorem w150D6Packet0334_pairs01 : sliceAll (List.range w150D6Packet0334Packet.geometry.faces.length) w150D6Packet0334Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0334_pairs02 : sliceAll (List.range w150D6Packet0334Packet.geometry.faces.length) w150D6Packet0334Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0334_pairs03 : sliceAll (List.range w150D6Packet0334Packet.geometry.faces.length) w150D6Packet0334Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0334_pairs04 : sliceAll (List.range w150D6Packet0334Packet.geometry.faces.length) w150D6Packet0334Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0334_pairs05 : sliceAll (List.range w150D6Packet0334Packet.geometry.faces.length) w150D6Packet0334Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0334_pairs_all : sliceLedger (List.range w150D6Packet0334Packet.geometry.faces.length) w150D6Packet0334Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0334_pairs01, w150D6Packet0334_pairs02, w150D6Packet0334_pairs03, w150D6Packet0334_pairs04, w150D6Packet0334_pairs05] <;> decide

theorem w150D6Packet0334_volumes01 : sliceAll (List.finRange w150D6Packet0334Packet.masses.length) (w150D6Packet0334Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0334_volumes02 : sliceAll (List.finRange w150D6Packet0334Packet.masses.length) (w150D6Packet0334Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0334_volumes03 : sliceAll (List.finRange w150D6Packet0334Packet.masses.length) (w150D6Packet0334Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0334_volumes04 : sliceAll (List.finRange w150D6Packet0334Packet.masses.length) (w150D6Packet0334Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0334_volumes05 : sliceAll (List.finRange w150D6Packet0334Packet.masses.length) (w150D6Packet0334Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0334_volumes06 : sliceAll (List.finRange w150D6Packet0334Packet.masses.length) (w150D6Packet0334Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0334_volumes07 : sliceAll (List.finRange w150D6Packet0334Packet.masses.length) (w150D6Packet0334Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0334_volumes_all : sliceLedger (List.finRange w150D6Packet0334Packet.masses.length) (w150D6Packet0334Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0334_volumes01, w150D6Packet0334_volumes02, w150D6Packet0334_volumes03, w150D6Packet0334_volumes04, w150D6Packet0334_volumes05, w150D6Packet0334_volumes06, w150D6Packet0334_volumes07] <;> decide

def w150D6Packet0334 : List (ChamberPacket 5) := [w150D6Packet0334Packet]

theorem w150D6Packet0334_checked : w150D6Packet0334.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0334_misc w150D6Packet0334_vertices_all_standard w150D6Packet0334_planes_all w150D6Packet0334_pairs_all w150D6Packet0334_volumes_all, rfl⟩

theorem w150D6Packet0334_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0334) 32651735040000000000000 425337607200 = true := by decide +kernel


end Goldbach.DS7.Finite
