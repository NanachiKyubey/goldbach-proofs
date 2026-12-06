import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD7Part011
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D7Packet0087Packet : ChamberPacket 6 :=
  ⟨⟨⟨![11507, 11773, 11859, 12073, 12206, 12472, 18110], 25⟩, [⟨![456, 456, 456, 456, 456, 644, 676], 1⟩, ⟨![456, 456, 456, 456, 456, 534, 786], 1⟩, ⟨![469, 469, 469, 469, 469, 469, 786], 1⟩, ⟨![2280, 2358, 2358, 2358, 2358, 2358, 3930], 5⟩, ⟨![912, 912, 951, 951, 951, 951, 1572], 2⟩, ⟨![456, 456, 456, 482, 482, 482, 786], 1⟩, ⟨![456, 456, 456, 456, 495, 495, 786], 1⟩, ⟨![1462, 1462, 1462, 1462, 1462, 1462, 2028], 3⟩, ⟨![2280, 2468, 2468, 2468, 2468, 2468, 3380], 5⟩, ⟨![456, 456, 503, 503, 503, 503, 676], 1⟩, ⟨![1368, 1368, 1368, 1556, 1556, 1556, 2028], 3⟩, ⟨![456, 456, 456, 456, 550, 550, 676], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 2, 3, 4, 5, 6], ![0, 7, 8, 3, 4, 5, 6], ![0, 7, 8, 9, 4, 5, 6], ![0, 7, 8, 9, 10, 5, 6], ![0, 7, 8, 9, 10, 11, 6]], [
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨94, 0⟩, ⟨94, 0⟩, ⟨149, 0⟩, ⟨39, 0⟩], ⟨264516, 0⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 236⟩, ⟨94, 0⟩, ⟨94, 0⟩, ⟨94, 0⟩, ⟨149, 0⟩, ⟨39, 0⟩], ⟨114036, 0⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 181⟩, ⟨94, 0⟩, ⟨94, 0⟩, ⟨149, 0⟩, ⟨39, 0⟩], ⟨114036, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨0, 126⟩, ⟨94, 0⟩, ⟨149, 0⟩, ⟨39, 0⟩], ⟨114036, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨0, 71⟩, ⟨149, 0⟩, ⟨39, 0⟩], ⟨114036, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 0, 0, 0], [1, 1, 1, 1], [2, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0062 w150MassD7Chunk0062_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0063 w150MassD7Chunk0063_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0063 w150MassD7Chunk0063_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0064 w150MassD7Chunk0064_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0064 w150MassD7Chunk0064_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0065 w150MassD7Chunk0065_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146036502267207370201846436577656399194813108970472719672381453594028164714946927887986116201376571836384509620653633451892846279479521308459772769891817634136064⟩

theorem w150D7Packet0087_misc : w150D7Packet0087Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D7Packet0087_vertices01 : sliceAll w150D7Packet0087Packet.geometry.vertices (fastVertexTest w150D7Packet0087Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D7Packet0087_vertices02 : sliceAll w150D7Packet0087Packet.geometry.vertices (fastVertexTest w150D7Packet0087Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D7Packet0087_vertices03 : sliceAll w150D7Packet0087Packet.geometry.vertices (fastVertexTest w150D7Packet0087Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D7Packet0087_vertices_all : sliceLedger w150D7Packet0087Packet.geometry.vertices (fastVertexTest w150D7Packet0087Packet witness150Geometry) 0 [4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0087_vertices01, w150D7Packet0087_vertices02, w150D7Packet0087_vertices03] <;> decide

theorem w150D7Packet0087_vertices_all_standard : sliceLedger w150D7Packet0087Packet.geometry.vertices (w150D7Packet0087Packet.vertexTest witness150Geometry) 0 [4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D7Packet0087_vertices_all

theorem w150D7Packet0087_planes01 : sliceAll w150D7Packet0087Packet.geometry.planes (fun G => G.check w150D7Packet0087Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D7Packet0087_planes02 : sliceAll w150D7Packet0087Packet.geometry.planes (fun G => G.check w150D7Packet0087Packet.geometry) 3 2 = true := by
  decide +kernel

theorem w150D7Packet0087_planes_all : sliceLedger w150D7Packet0087Packet.geometry.planes (fun G => G.check w150D7Packet0087Packet.geometry) 0 [3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0087_planes01, w150D7Packet0087_planes02] <;> decide

theorem w150D7Packet0087_pairs01 : sliceAll (List.range w150D7Packet0087Packet.geometry.faces.length) w150D7Packet0087Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D7Packet0087_pairs02 : sliceAll (List.range w150D7Packet0087Packet.geometry.faces.length) w150D7Packet0087Packet.pairTests 4 2 = true := by
  decide +kernel

theorem w150D7Packet0087_pairs_all : sliceLedger (List.range w150D7Packet0087Packet.geometry.faces.length) w150D7Packet0087Packet.pairTests 0 [4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0087_pairs01, w150D7Packet0087_pairs02] <;> decide

theorem w150D7Packet0087_volumes01 : sliceAll (List.finRange w150D7Packet0087Packet.masses.length) (w150D7Packet0087Packet.massTest witness150Geometry [3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D7Packet0087_volumes02 : sliceAll (List.finRange w150D7Packet0087Packet.masses.length) (w150D7Packet0087Packet.massTest witness150Geometry [3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D7Packet0087_volumes_all : sliceLedger (List.finRange w150D7Packet0087Packet.masses.length) (w150D7Packet0087Packet.massTest witness150Geometry [3, 4, 5]) 0 [3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0087_volumes01, w150D7Packet0087_volumes02] <;> decide

def w150D7Packet0087 : List (ChamberPacket 6) := [w150D7Packet0087Packet]

theorem w150D7Packet0087_checked : w150D7Packet0087.all (fun row => row.check witness150Geometry [3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D7Packet0087_misc w150D7Packet0087_vertices_all_standard w150D7Packet0087_planes_all w150D7Packet0087_pairs_all w150D7Packet0087_volumes_all, rfl⟩

theorem w150D7Packet0087_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0087) 431982454579200000000000000000 16815600413727500 = true := by decide +kernel


end Goldbach.DS7.Finite
