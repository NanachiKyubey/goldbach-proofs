import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part34EInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk170_misc : geometryD7Chunk170Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk170_vertices01 : sliceAll geometryD7Chunk170Packet.geometry.vertices (geometryD7Chunk170Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk170_vertices02 : sliceAll geometryD7Chunk170Packet.geometry.vertices (geometryD7Chunk170Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk170_vertices03 : sliceAll geometryD7Chunk170Packet.geometry.vertices (geometryD7Chunk170Packet.vertexTest compactGrid) 14 6 = true := by
  decide +kernel

theorem geometryD7Chunk170_vertices_all : sliceLedger geometryD7Chunk170Packet.geometry.vertices (geometryD7Chunk170Packet.vertexTest compactGrid) 0 [7, 7, 6] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk170_vertices01, geometryD7Chunk170_vertices02, geometryD7Chunk170_vertices03] <;> decide

theorem geometryD7Chunk170_planes01 : sliceAll geometryD7Chunk170Packet.geometry.planes (fun G => G.check geometryD7Chunk170Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk170_planes02 : sliceAll geometryD7Chunk170Packet.geometry.planes (fun G => G.check geometryD7Chunk170Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk170_planes03 : sliceAll geometryD7Chunk170Packet.geometry.planes (fun G => G.check geometryD7Chunk170Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk170_planes04 : sliceAll geometryD7Chunk170Packet.geometry.planes (fun G => G.check geometryD7Chunk170Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk170_planes05 : sliceAll geometryD7Chunk170Packet.geometry.planes (fun G => G.check geometryD7Chunk170Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD7Chunk170_planes06 : sliceAll geometryD7Chunk170Packet.geometry.planes (fun G => G.check geometryD7Chunk170Packet.geometry) 20 3 = true := by
  decide +kernel

theorem geometryD7Chunk170_planes_all : sliceLedger geometryD7Chunk170Packet.geometry.planes (fun G => G.check geometryD7Chunk170Packet.geometry) 0 [4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk170_planes01, geometryD7Chunk170_planes02, geometryD7Chunk170_planes03, geometryD7Chunk170_planes04, geometryD7Chunk170_planes05, geometryD7Chunk170_planes06] <;> decide

theorem geometryD7Chunk170_pairs01 : sliceAll (List.range geometryD7Chunk170Packet.geometry.faces.length) geometryD7Chunk170Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk170_pairs02 : sliceAll (List.range geometryD7Chunk170Packet.geometry.faces.length) geometryD7Chunk170Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk170_pairs03 : sliceAll (List.range geometryD7Chunk170Packet.geometry.faces.length) geometryD7Chunk170Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk170_pairs04 : sliceAll (List.range geometryD7Chunk170Packet.geometry.faces.length) geometryD7Chunk170Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD7Chunk170_pairs05 : sliceAll (List.range geometryD7Chunk170Packet.geometry.faces.length) geometryD7Chunk170Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD7Chunk170_pairs06 : sliceAll (List.range geometryD7Chunk170Packet.geometry.faces.length) geometryD7Chunk170Packet.pairTests 25 2 = true := by
  decide +kernel

theorem geometryD7Chunk170_pairs_all : sliceLedger (List.range geometryD7Chunk170Packet.geometry.faces.length) geometryD7Chunk170Packet.pairTests 0 [5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk170_pairs01, geometryD7Chunk170_pairs02, geometryD7Chunk170_pairs03, geometryD7Chunk170_pairs04, geometryD7Chunk170_pairs05, geometryD7Chunk170_pairs06] <;> decide

end Goldbach.DS6.Finite
