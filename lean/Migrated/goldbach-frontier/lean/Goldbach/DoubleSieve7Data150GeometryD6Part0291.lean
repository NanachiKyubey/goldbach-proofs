import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part081
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0291Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7590, 7884, 8184, 10410, 10656, 12876], 16⟩, [⟨![456, 519, 519, 660, 660, 786], 1⟩, ⟨![480, 480, 480, 660, 660, 840], 1⟩, ⟨![468, 468, 468, 660, 672, 864], 1⟩, ⟨![507, 507, 507, 621, 672, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![468, 507, 507, 660, 672, 786], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![480, 507, 507, 660, 660, 786], 1⟩, ⟨![456, 513, 513, 660, 672, 786], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 2, 3, 4], ![0, 9, 10, 11, 3, 4], ![0, 9, 10, 11, 12, 4], ![0, 10, 1, 2, 3, 4], ![0, 10, 1, 6, 3, 4], ![0, 10, 1, 6, 7, 4], ![0, 10, 13, 6, 3, 4], ![0, 10, 13, 6, 7, 4], ![0, 10, 13, 11, 3, 4], ![0, 10, 13, 11, 12, 4], ![0, 10, 13, 14, 7, 4], ![0, 10, 13, 14, 12, 4], ![0, 10, 15, 1, 6, 7], ![0, 10, 15, 13, 6, 7], ![0, 10, 15, 13, 14, 7]], [
      ⟨⟨![⟨13, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨13, 0⟩, ⟨0, 5⟩], ⟨15360, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨0, 5⟩], ⟨20640, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨21, 0⟩, ⟨0, 5⟩], ⟨20640, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 22776⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 15936⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17148⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 14508⟩⟩, [6, 13], [7, 14]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 10⟩, ⟨2, 0⟩, ⟨0, 25⟩, ⟨0, 34⟩], ⟨0, 49020⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 169⟩, ⟨0, 94⟩, ⟨26, 0⟩, ⟨0, 289⟩, ⟨0, 289⟩], ⟨0, 493836⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 34⟩], ⟨0, 46380⟩⟩, [8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 10⟩, ⟨2, 0⟩, ⟨0, 21⟩, ⟨0, 34⟩], ⟨0, 46380⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 56⟩, ⟨4, 0⟩, ⟨0, 26⟩, ⟨0, 221⟩], ⟨0, 201864⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩], ⟨0, 1212⟩⟩, [11, 12, 15], [13, 14, 16]⟩,
      ⟨⟨![⟨0, 169⟩, ⟨0, 94⟩, ⟨26, 0⟩, ⟨0, 169⟩, ⟨0, 289⟩], ⟨0, 414636⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩], ⟨0, 15528⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 13296⟩⟩, [13, 14], [15, 16]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 15324⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 9⟩, ⟨0, 0⟩], ⟨0, 10044⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11], [12, 10, 10, 10, 10, 10, 10, 11, 11, 11], [10, 10, 10, 10, 10, 10, 11, 11, 11], [13, 14, 14, 15, 15, 16, 16, 16], [14, 14, 15, 15, 16, 16, 16], [8, 17, 17, 16, 16, 16], [17, 17, 16, 16, 16], [14, 16, 16, 16], [16, 16, 16], [18, 18], [19], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨6, by decide⟩],
    161390602950985728260060282036149901347744549230967751561662302076128012055913308956639710536281697438729633878234890240⟩

theorem w150D6Packet0291_misc : w150D6Packet0291Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0291_vertices01 : sliceAll w150D6Packet0291Packet.geometry.vertices (fastVertexTest w150D6Packet0291Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0291_vertices02 : sliceAll w150D6Packet0291Packet.geometry.vertices (fastVertexTest w150D6Packet0291Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0291_vertices03 : sliceAll w150D6Packet0291Packet.geometry.vertices (fastVertexTest w150D6Packet0291Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0291_vertices04 : sliceAll w150D6Packet0291Packet.geometry.vertices (fastVertexTest w150D6Packet0291Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0291_vertices_all : sliceLedger w150D6Packet0291Packet.geometry.vertices (fastVertexTest w150D6Packet0291Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0291_vertices01, w150D6Packet0291_vertices02, w150D6Packet0291_vertices03, w150D6Packet0291_vertices04] <;> decide

theorem w150D6Packet0291_vertices_all_standard : sliceLedger w150D6Packet0291Packet.geometry.vertices (w150D6Packet0291Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0291_vertices_all

theorem w150D6Packet0291_planes01 : sliceAll w150D6Packet0291Packet.geometry.planes (fun G => G.check w150D6Packet0291Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0291_planes02 : sliceAll w150D6Packet0291Packet.geometry.planes (fun G => G.check w150D6Packet0291Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0291_planes03 : sliceAll w150D6Packet0291Packet.geometry.planes (fun G => G.check w150D6Packet0291Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0291_planes04 : sliceAll w150D6Packet0291Packet.geometry.planes (fun G => G.check w150D6Packet0291Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0291_planes05 : sliceAll w150D6Packet0291Packet.geometry.planes (fun G => G.check w150D6Packet0291Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0291_planes06 : sliceAll w150D6Packet0291Packet.geometry.planes (fun G => G.check w150D6Packet0291Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0291_planes07 : sliceAll w150D6Packet0291Packet.geometry.planes (fun G => G.check w150D6Packet0291Packet.geometry) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0291_planes_all : sliceLedger w150D6Packet0291Packet.geometry.planes (fun G => G.check w150D6Packet0291Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0291_planes01, w150D6Packet0291_planes02, w150D6Packet0291_planes03, w150D6Packet0291_planes04, w150D6Packet0291_planes05, w150D6Packet0291_planes06, w150D6Packet0291_planes07] <;> decide

theorem w150D6Packet0291_pairs01 : sliceAll (List.range w150D6Packet0291Packet.geometry.faces.length) w150D6Packet0291Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0291_pairs02 : sliceAll (List.range w150D6Packet0291Packet.geometry.faces.length) w150D6Packet0291Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0291_pairs03 : sliceAll (List.range w150D6Packet0291Packet.geometry.faces.length) w150D6Packet0291Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0291_pairs04 : sliceAll (List.range w150D6Packet0291Packet.geometry.faces.length) w150D6Packet0291Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0291_pairs05 : sliceAll (List.range w150D6Packet0291Packet.geometry.faces.length) w150D6Packet0291Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0291_pairs_all : sliceLedger (List.range w150D6Packet0291Packet.geometry.faces.length) w150D6Packet0291Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0291_pairs01, w150D6Packet0291_pairs02, w150D6Packet0291_pairs03, w150D6Packet0291_pairs04, w150D6Packet0291_pairs05] <;> decide

theorem w150D6Packet0291_volumes01 : sliceAll (List.finRange w150D6Packet0291Packet.masses.length) (w150D6Packet0291Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0291_volumes02 : sliceAll (List.finRange w150D6Packet0291Packet.masses.length) (w150D6Packet0291Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0291_volumes03 : sliceAll (List.finRange w150D6Packet0291Packet.masses.length) (w150D6Packet0291Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0291_volumes04 : sliceAll (List.finRange w150D6Packet0291Packet.masses.length) (w150D6Packet0291Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0291_volumes05 : sliceAll (List.finRange w150D6Packet0291Packet.masses.length) (w150D6Packet0291Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0291_volumes06 : sliceAll (List.finRange w150D6Packet0291Packet.masses.length) (w150D6Packet0291Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0291_volumes07 : sliceAll (List.finRange w150D6Packet0291Packet.masses.length) (w150D6Packet0291Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0291_volumes_all : sliceLedger (List.finRange w150D6Packet0291Packet.masses.length) (w150D6Packet0291Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0291_volumes01, w150D6Packet0291_volumes02, w150D6Packet0291_volumes03, w150D6Packet0291_volumes04, w150D6Packet0291_volumes05, w150D6Packet0291_volumes06, w150D6Packet0291_volumes07] <;> decide

def w150D6Packet0291 : List (ChamberPacket 5) := [w150D6Packet0291Packet]

theorem w150D6Packet0291_checked : w150D6Packet0291.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0291_misc w150D6Packet0291_vertices_all_standard w150D6Packet0291_planes_all w150D6Packet0291_pairs_all w150D6Packet0291_volumes_all, rfl⟩

theorem w150D6Packet0291_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0291) 32651735040000000000000 202918608000 = true := by decide +kernel


end Goldbach.DS7.Finite
