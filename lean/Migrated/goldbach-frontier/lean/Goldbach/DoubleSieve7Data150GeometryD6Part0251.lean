import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part064
import Goldbach.DoubleSieve7Data150MassD6Part065
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0251Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7894, 8110, 8542, 10394, 10656, 12004], 16⟩, [⟨![498, 498, 498, 660, 660, 786], 1⟩, ⟨![494, 494, 494, 660, 672, 786], 1⟩, ⟨![524, 524, 524, 660, 672, 696], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![468, 552, 552, 660, 672, 696], 1⟩, ⟨![507, 507, 507, 621, 672, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![468, 507, 507, 660, 672, 786], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![480, 546, 546, 660, 660, 708], 1⟩, ⟨![480, 507, 507, 660, 660, 786], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![524, 524, 524, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 13, 8, 5], ![0, 9, 10, 13, 12, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 14, 3, 4, 5], ![0, 9, 14, 11, 4, 5], ![0, 9, 14, 11, 12, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 14, 3, 4, 5], ![0, 15, 14, 11, 4, 5], ![0, 15, 14, 11, 12, 5]], [
      ⟨⟨![⟨0, 58⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 45⟩, ⟨0, 28⟩], ⟨0, 90012⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 5⟩], ⟨0, 5616⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 5592⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 58⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 78792⟩⟩, [1, 10], [2, 3, 11, 12]⟩,
      ⟨⟨![⟨0, 29⟩, ⟨1, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 39396⟩⟩, [2, 4, 11], [3, 5, 12]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩], ⟨0, 4272⟩⟩, [4, 5, 8], [6, 7, 9]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 14208⟩⟩, [4, 5], [8, 9]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩], ⟨14208, 0⟩⟩, [4, 5, 6, 7, 8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨22, 0⟩, ⟨39, 0⟩], ⟨73128, 0⟩⟩, [4, 5, 6, 7, 8, 9], [13, 14, 15]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨28116, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨0, 4620⟩⟩, [6, 14, 18], [7, 15, 19]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨4, 0⟩, ⟨0, 22⟩, ⟨0, 22⟩, ⟨0, 39⟩], ⟨0, 73128⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨0, 11⟩], ⟨5664, 0⟩⟩, [10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩], ⟨0, 9240⟩⟩, [13, 17], [14, 15, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 14⟩], ⟨0, 11220⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 5, 5, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 9], [5, 5, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 9], [10, 11, 11, 7, 7, 7, 8, 8, 8, 9, 9, 9, 9], [11, 11, 7, 7, 7, 8, 8, 8, 9, 9, 9, 9], [5, 7, 7, 7, 8, 8, 8, 9, 9, 9, 9], [7, 7, 7, 8, 8, 8, 9, 9, 9, 9], [3, 3, 12, 12, 12, 9, 9, 9, 9], [4, 12, 12, 12, 9, 9, 9, 9], [12, 12, 12, 9, 9, 9, 9], [13, 13, 9, 9, 9, 9], [10, 9, 9, 9, 9], [9, 9, 9, 9], [14, 14, 14], [13, 13], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0384 w150MassD6Chunk0384_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0385 w150MassD6Chunk0385_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0385 w150MassD6Chunk0385_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0385 w150MassD6Chunk0385_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0385 w150MassD6Chunk0385_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0385 w150MassD6Chunk0385_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0385 w150MassD6Chunk0385_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0385 w150MassD6Chunk0385_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0385 w150MassD6Chunk0385_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0385 w150MassD6Chunk0385_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0385 w150MassD6Chunk0385_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0385 w150MassD6Chunk0385_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0386 w150MassD6Chunk0386_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0386 w150MassD6Chunk0386_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0386 w150MassD6Chunk0386_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0386 w150MassD6Chunk0386_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0386 w150MassD6Chunk0386_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0386 w150MassD6Chunk0386_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0386 w150MassD6Chunk0386_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0386 w150MassD6Chunk0386_checked ⟨7, by decide⟩],
    161390602950985728260060282036149901347981691429725775129889775453425804890483182038881962629361688614581767586634006528⟩

theorem w150D6Packet0251_misc : w150D6Packet0251Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0251_vertices01 : sliceAll w150D6Packet0251Packet.geometry.vertices (fastVertexTest w150D6Packet0251Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0251_vertices02 : sliceAll w150D6Packet0251Packet.geometry.vertices (fastVertexTest w150D6Packet0251Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0251_vertices03 : sliceAll w150D6Packet0251Packet.geometry.vertices (fastVertexTest w150D6Packet0251Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0251_vertices04 : sliceAll w150D6Packet0251Packet.geometry.vertices (fastVertexTest w150D6Packet0251Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0251_vertices_all : sliceLedger w150D6Packet0251Packet.geometry.vertices (fastVertexTest w150D6Packet0251Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0251_vertices01, w150D6Packet0251_vertices02, w150D6Packet0251_vertices03, w150D6Packet0251_vertices04] <;> decide

theorem w150D6Packet0251_vertices_all_standard : sliceLedger w150D6Packet0251Packet.geometry.vertices (w150D6Packet0251Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0251_vertices_all

theorem w150D6Packet0251_planes01 : sliceAll w150D6Packet0251Packet.geometry.planes (fun G => G.check w150D6Packet0251Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0251_planes02 : sliceAll w150D6Packet0251Packet.geometry.planes (fun G => G.check w150D6Packet0251Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0251_planes03 : sliceAll w150D6Packet0251Packet.geometry.planes (fun G => G.check w150D6Packet0251Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0251_planes04 : sliceAll w150D6Packet0251Packet.geometry.planes (fun G => G.check w150D6Packet0251Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0251_planes05 : sliceAll w150D6Packet0251Packet.geometry.planes (fun G => G.check w150D6Packet0251Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0251_planes_all : sliceLedger w150D6Packet0251Packet.geometry.planes (fun G => G.check w150D6Packet0251Packet.geometry) 0 [3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0251_planes01, w150D6Packet0251_planes02, w150D6Packet0251_planes03, w150D6Packet0251_planes04, w150D6Packet0251_planes05] <;> decide

theorem w150D6Packet0251_pairs01 : sliceAll (List.range w150D6Packet0251Packet.geometry.faces.length) w150D6Packet0251Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0251_pairs02 : sliceAll (List.range w150D6Packet0251Packet.geometry.faces.length) w150D6Packet0251Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0251_pairs03 : sliceAll (List.range w150D6Packet0251Packet.geometry.faces.length) w150D6Packet0251Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0251_pairs04 : sliceAll (List.range w150D6Packet0251Packet.geometry.faces.length) w150D6Packet0251Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0251_pairs05 : sliceAll (List.range w150D6Packet0251Packet.geometry.faces.length) w150D6Packet0251Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0251_pairs_all : sliceLedger (List.range w150D6Packet0251Packet.geometry.faces.length) w150D6Packet0251Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0251_pairs01, w150D6Packet0251_pairs02, w150D6Packet0251_pairs03, w150D6Packet0251_pairs04, w150D6Packet0251_pairs05] <;> decide

theorem w150D6Packet0251_volumes01 : sliceAll (List.finRange w150D6Packet0251Packet.masses.length) (w150D6Packet0251Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0251_volumes02 : sliceAll (List.finRange w150D6Packet0251Packet.masses.length) (w150D6Packet0251Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0251_volumes03 : sliceAll (List.finRange w150D6Packet0251Packet.masses.length) (w150D6Packet0251Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0251_volumes04 : sliceAll (List.finRange w150D6Packet0251Packet.masses.length) (w150D6Packet0251Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0251_volumes05 : sliceAll (List.finRange w150D6Packet0251Packet.masses.length) (w150D6Packet0251Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0251_volumes06 : sliceAll (List.finRange w150D6Packet0251Packet.masses.length) (w150D6Packet0251Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0251_volumes07 : sliceAll (List.finRange w150D6Packet0251Packet.masses.length) (w150D6Packet0251Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0251_volumes_all : sliceLedger (List.finRange w150D6Packet0251Packet.masses.length) (w150D6Packet0251Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0251_volumes01, w150D6Packet0251_volumes02, w150D6Packet0251_volumes03, w150D6Packet0251_volumes04, w150D6Packet0251_volumes05, w150D6Packet0251_volumes06, w150D6Packet0251_volumes07] <;> decide

def w150D6Packet0251 : List (ChamberPacket 5) := [w150D6Packet0251Packet]

theorem w150D6Packet0251_checked : w150D6Packet0251.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0251_misc w150D6Packet0251_vertices_all_standard w150D6Packet0251_planes_all w150D6Packet0251_pairs_all w150D6Packet0251_volumes_all, rfl⟩

theorem w150D6Packet0251_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0251) 32651735040000000000000 735751317600 = true := by decide +kernel


end Goldbach.DS7.Finite
