import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD7Part010
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D7Packet0085Packet : ChamberPacket 6 :=
  ⟨⟨⟨![9186, 9582, 9681, 9813, 10011, 10407, 13320], 20⟩, [⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![456, 456, 456, 456, 456, 648, 672], 1⟩, ⟨![488, 488, 488, 488, 488, 488, 672], 1⟩, ⟨![2280, 2472, 2472, 2472, 2472, 2472, 3360], 5⟩, ⟨![456, 456, 504, 504, 504, 504, 672], 1⟩, ⟨![456, 456, 456, 520, 520, 520, 672], 1⟩, ⟨![456, 456, 456, 456, 552, 552, 672], 1⟩, ⟨![490, 490, 490, 490, 490, 490, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2484, 2484, 3300], 5⟩, ⟨![456, 456, 507, 507, 507, 507, 660], 1⟩, ⟨![456, 456, 456, 524, 524, 524, 660], 1⟩, ⟨![456, 456, 456, 456, 558, 558, 660], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 2, 3, 4, 5, 6], ![0, 7, 8, 3, 4, 5, 6], ![0, 7, 8, 9, 4, 5, 6], ![0, 7, 8, 9, 10, 5, 6], ![0, 7, 8, 9, 10, 11, 6]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨18, 0⟩, ⟨16, 0⟩], ⟨49776, 0⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨18, 0⟩, ⟨16, 0⟩], ⟨47040, 0⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨12, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨18, 0⟩, ⟨16, 0⟩], ⟨47040, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨16, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨18, 0⟩, ⟨16, 0⟩], ⟨47040, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨7, 0⟩, ⟨9, 0⟩, ⟨8, 0⟩], ⟨23520, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 0, 0, 0], [1, 1, 1, 1], [2, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0056 w150MassD7Chunk0056_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0057 w150MassD7Chunk0057_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0057 w150MassD7Chunk0057_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0058 w150MassD7Chunk0058_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0058 w150MassD7Chunk0058_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0059 w150MassD7Chunk0059_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146201257411050504835006002196834352632027575417676159002206920717048617751348471633237057632752446745703964732127028992485737207191514507911274546570804395507712⟩

theorem w150D7Packet0085_misc : w150D7Packet0085Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D7Packet0085_vertices01 : sliceAll w150D7Packet0085Packet.geometry.vertices (fastVertexTest w150D7Packet0085Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D7Packet0085_vertices02 : sliceAll w150D7Packet0085Packet.geometry.vertices (fastVertexTest w150D7Packet0085Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D7Packet0085_vertices03 : sliceAll w150D7Packet0085Packet.geometry.vertices (fastVertexTest w150D7Packet0085Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D7Packet0085_vertices_all : sliceLedger w150D7Packet0085Packet.geometry.vertices (fastVertexTest w150D7Packet0085Packet witness150Geometry) 0 [4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0085_vertices01, w150D7Packet0085_vertices02, w150D7Packet0085_vertices03] <;> decide

theorem w150D7Packet0085_vertices_all_standard : sliceLedger w150D7Packet0085Packet.geometry.vertices (w150D7Packet0085Packet.vertexTest witness150Geometry) 0 [4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D7Packet0085_vertices_all

theorem w150D7Packet0085_planes01 : sliceAll w150D7Packet0085Packet.geometry.planes (fun G => G.check w150D7Packet0085Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D7Packet0085_planes02 : sliceAll w150D7Packet0085Packet.geometry.planes (fun G => G.check w150D7Packet0085Packet.geometry) 3 2 = true := by
  decide +kernel

theorem w150D7Packet0085_planes_all : sliceLedger w150D7Packet0085Packet.geometry.planes (fun G => G.check w150D7Packet0085Packet.geometry) 0 [3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0085_planes01, w150D7Packet0085_planes02] <;> decide

theorem w150D7Packet0085_pairs01 : sliceAll (List.range w150D7Packet0085Packet.geometry.faces.length) w150D7Packet0085Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D7Packet0085_pairs02 : sliceAll (List.range w150D7Packet0085Packet.geometry.faces.length) w150D7Packet0085Packet.pairTests 4 2 = true := by
  decide +kernel

theorem w150D7Packet0085_pairs_all : sliceLedger (List.range w150D7Packet0085Packet.geometry.faces.length) w150D7Packet0085Packet.pairTests 0 [4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0085_pairs01, w150D7Packet0085_pairs02] <;> decide

theorem w150D7Packet0085_volumes01 : sliceAll (List.finRange w150D7Packet0085Packet.masses.length) (w150D7Packet0085Packet.massTest witness150Geometry [3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D7Packet0085_volumes02 : sliceAll (List.finRange w150D7Packet0085Packet.masses.length) (w150D7Packet0085Packet.massTest witness150Geometry [3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D7Packet0085_volumes_all : sliceLedger (List.finRange w150D7Packet0085Packet.masses.length) (w150D7Packet0085Packet.massTest witness150Geometry [3, 4, 5]) 0 [3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D7Packet0085_volumes01, w150D7Packet0085_volumes02] <;> decide

def w150D7Packet0085 : List (ChamberPacket 6) := [w150D7Packet0085Packet]

theorem w150D7Packet0085_checked : w150D7Packet0085.all (fun row => row.check witness150Geometry [3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D7Packet0085_misc w150D7Packet0085_vertices_all_standard w150D7Packet0085_planes_all w150D7Packet0085_pairs_all w150D7Packet0085_volumes_all, rfl⟩

theorem w150D7Packet0085_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0085) 431982454579200000000000000000 8413413424416000 = true := by decide +kernel


end Goldbach.DS7.Finite
