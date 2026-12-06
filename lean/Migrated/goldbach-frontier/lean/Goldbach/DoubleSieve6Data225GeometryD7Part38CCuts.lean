import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part38CInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk188_misc : geometryD7Chunk188Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk188_vertices01 : sliceAll geometryD7Chunk188Packet.geometry.vertices (geometryD7Chunk188Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk188_vertices02 : sliceAll geometryD7Chunk188Packet.geometry.vertices (geometryD7Chunk188Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk188_vertices03 : sliceAll geometryD7Chunk188Packet.geometry.vertices (geometryD7Chunk188Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

theorem geometryD7Chunk188_vertices_all : sliceLedger geometryD7Chunk188Packet.geometry.vertices (geometryD7Chunk188Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk188_vertices01, geometryD7Chunk188_vertices02, geometryD7Chunk188_vertices03] <;> decide

theorem geometryD7Chunk188_planes01 : sliceAll geometryD7Chunk188Packet.geometry.planes (fun G => G.check geometryD7Chunk188Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk188_planes02 : sliceAll geometryD7Chunk188Packet.geometry.planes (fun G => G.check geometryD7Chunk188Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk188_planes03 : sliceAll geometryD7Chunk188Packet.geometry.planes (fun G => G.check geometryD7Chunk188Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk188_planes04 : sliceAll geometryD7Chunk188Packet.geometry.planes (fun G => G.check geometryD7Chunk188Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk188_planes05 : sliceAll geometryD7Chunk188Packet.geometry.planes (fun G => G.check geometryD7Chunk188Packet.geometry) 16 2 = true := by
  decide +kernel

theorem geometryD7Chunk188_planes_all : sliceLedger geometryD7Chunk188Packet.geometry.planes (fun G => G.check geometryD7Chunk188Packet.geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk188_planes01, geometryD7Chunk188_planes02, geometryD7Chunk188_planes03, geometryD7Chunk188_planes04, geometryD7Chunk188_planes05] <;> decide

theorem geometryD7Chunk188_pairs01 : sliceAll (List.range geometryD7Chunk188Packet.geometry.faces.length) geometryD7Chunk188Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk188_pairs02 : sliceAll (List.range geometryD7Chunk188Packet.geometry.faces.length) geometryD7Chunk188Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk188_pairs03 : sliceAll (List.range geometryD7Chunk188Packet.geometry.faces.length) geometryD7Chunk188Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk188_pairs04 : sliceAll (List.range geometryD7Chunk188Packet.geometry.faces.length) geometryD7Chunk188Packet.pairTests 15 4 = true := by
  decide +kernel

theorem geometryD7Chunk188_pairs_all : sliceLedger (List.range geometryD7Chunk188Packet.geometry.faces.length) geometryD7Chunk188Packet.pairTests 0 [5, 5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk188_pairs01, geometryD7Chunk188_pairs02, geometryD7Chunk188_pairs03, geometryD7Chunk188_pairs04] <;> decide

end Goldbach.DS6.Finite
