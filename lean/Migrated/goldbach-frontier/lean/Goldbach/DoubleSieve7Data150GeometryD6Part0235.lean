import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part056
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0235Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7744, 8044, 9130, 9662, 10656, 12364], 16⟩, [⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![501, 501, 570, 570, 672, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 6, 3, 4, 5], ![0, 13, 6, 7, 4, 5], ![0, 13, 6, 7, 8, 5], ![0, 13, 14, 7, 4, 5], ![0, 13, 14, 7, 8, 5], ![0, 13, 14, 11, 4, 5], ![0, 13, 14, 11, 12, 5], ![0, 13, 14, 15, 8, 5], ![0, 13, 14, 15, 12, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 10, 11, 12, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 7⟩], ⟨3840, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨15024, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨50124, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 13044⟩⟩, [1, 8], [2, 3, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 13044⟩⟩, [2, 9, 11], [3, 10, 12]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩, ⟨32, 0⟩], ⟨65148, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 5592⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 24900⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 24900⟩⟩, [6, 13, 18], [7, 14, 19]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34296⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨16, 0⟩], ⟨10308, 0⟩⟩, [8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 912⟩⟩, [11, 12, 15], [13, 14, 16]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34296⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩], ⟨11220, 0⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 11220⟩⟩, [13, 14], [15, 16]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 9, 9, 9, 9, 9, 9, 10, 10, 10], [4, 9, 9, 9, 9, 9, 9, 10, 10, 10], [9, 9, 9, 9, 9, 9, 10, 10, 10], [4, 11, 11, 12, 12, 13, 13, 13], [11, 11, 12, 12, 13, 13, 13], [8, 14, 14, 13, 13, 13], [14, 14, 13, 13, 13], [11, 13, 13, 13], [13, 13, 13], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0332 w150MassD6Chunk0332_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0332 w150MassD6Chunk0332_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0332 w150MassD6Chunk0332_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0332 w150MassD6Chunk0332_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0332 w150MassD6Chunk0332_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0332 w150MassD6Chunk0332_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0332 w150MassD6Chunk0332_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0332 w150MassD6Chunk0332_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0332 w150MassD6Chunk0332_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0332 w150MassD6Chunk0332_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0332 w150MassD6Chunk0332_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨7, by decide⟩],
    161390602950985728260060282036149901347981691429725775185836930402346810324510359582581918291829396982406049051195736064⟩

theorem w150D6Packet0235_misc : w150D6Packet0235Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0235_vertices01 : sliceAll w150D6Packet0235Packet.geometry.vertices (fastVertexTest w150D6Packet0235Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0235_vertices02 : sliceAll w150D6Packet0235Packet.geometry.vertices (fastVertexTest w150D6Packet0235Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0235_vertices03 : sliceAll w150D6Packet0235Packet.geometry.vertices (fastVertexTest w150D6Packet0235Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0235_vertices04 : sliceAll w150D6Packet0235Packet.geometry.vertices (fastVertexTest w150D6Packet0235Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0235_vertices_all : sliceLedger w150D6Packet0235Packet.geometry.vertices (fastVertexTest w150D6Packet0235Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0235_vertices01, w150D6Packet0235_vertices02, w150D6Packet0235_vertices03, w150D6Packet0235_vertices04] <;> decide

theorem w150D6Packet0235_vertices_all_standard : sliceLedger w150D6Packet0235Packet.geometry.vertices (w150D6Packet0235Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0235_vertices_all

theorem w150D6Packet0235_planes01 : sliceAll w150D6Packet0235Packet.geometry.planes (fun G => G.check w150D6Packet0235Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0235_planes02 : sliceAll w150D6Packet0235Packet.geometry.planes (fun G => G.check w150D6Packet0235Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0235_planes03 : sliceAll w150D6Packet0235Packet.geometry.planes (fun G => G.check w150D6Packet0235Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0235_planes04 : sliceAll w150D6Packet0235Packet.geometry.planes (fun G => G.check w150D6Packet0235Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0235_planes05 : sliceAll w150D6Packet0235Packet.geometry.planes (fun G => G.check w150D6Packet0235Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0235_planes_all : sliceLedger w150D6Packet0235Packet.geometry.planes (fun G => G.check w150D6Packet0235Packet.geometry) 0 [3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0235_planes01, w150D6Packet0235_planes02, w150D6Packet0235_planes03, w150D6Packet0235_planes04, w150D6Packet0235_planes05] <;> decide

theorem w150D6Packet0235_pairs01 : sliceAll (List.range w150D6Packet0235Packet.geometry.faces.length) w150D6Packet0235Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0235_pairs02 : sliceAll (List.range w150D6Packet0235Packet.geometry.faces.length) w150D6Packet0235Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0235_pairs03 : sliceAll (List.range w150D6Packet0235Packet.geometry.faces.length) w150D6Packet0235Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0235_pairs04 : sliceAll (List.range w150D6Packet0235Packet.geometry.faces.length) w150D6Packet0235Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0235_pairs05 : sliceAll (List.range w150D6Packet0235Packet.geometry.faces.length) w150D6Packet0235Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0235_pairs_all : sliceLedger (List.range w150D6Packet0235Packet.geometry.faces.length) w150D6Packet0235Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0235_pairs01, w150D6Packet0235_pairs02, w150D6Packet0235_pairs03, w150D6Packet0235_pairs04, w150D6Packet0235_pairs05] <;> decide

theorem w150D6Packet0235_volumes01 : sliceAll (List.finRange w150D6Packet0235Packet.masses.length) (w150D6Packet0235Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0235_volumes02 : sliceAll (List.finRange w150D6Packet0235Packet.masses.length) (w150D6Packet0235Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0235_volumes03 : sliceAll (List.finRange w150D6Packet0235Packet.masses.length) (w150D6Packet0235Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0235_volumes04 : sliceAll (List.finRange w150D6Packet0235Packet.masses.length) (w150D6Packet0235Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0235_volumes05 : sliceAll (List.finRange w150D6Packet0235Packet.masses.length) (w150D6Packet0235Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0235_volumes06 : sliceAll (List.finRange w150D6Packet0235Packet.masses.length) (w150D6Packet0235Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0235_volumes07 : sliceAll (List.finRange w150D6Packet0235Packet.masses.length) (w150D6Packet0235Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0235_volumes_all : sliceLedger (List.finRange w150D6Packet0235Packet.masses.length) (w150D6Packet0235Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0235_volumes01, w150D6Packet0235_volumes02, w150D6Packet0235_volumes03, w150D6Packet0235_volumes04, w150D6Packet0235_volumes05, w150D6Packet0235_volumes06, w150D6Packet0235_volumes07] <;> decide

def w150D6Packet0235 : List (ChamberPacket 5) := [w150D6Packet0235Packet]

theorem w150D6Packet0235_checked : w150D6Packet0235.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0235_misc w150D6Packet0235_vertices_all_standard w150D6Packet0235_planes_all w150D6Packet0235_pairs_all w150D6Packet0235_volumes_all, rfl⟩

theorem w150D6Packet0235_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0235) 32651735040000000000000 633463092000 = true := by decide +kernel


end Goldbach.DS7.Finite
