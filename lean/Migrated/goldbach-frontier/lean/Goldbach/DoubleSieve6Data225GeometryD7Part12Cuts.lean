import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part12Input

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk056_misc : geometryD7Chunk056Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk056_vertices01 : sliceAll geometryD7Chunk056Packet.geometry.vertices (geometryD7Chunk056Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk056_vertices02 : sliceAll geometryD7Chunk056Packet.geometry.vertices (geometryD7Chunk056Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk056_vertices03 : sliceAll geometryD7Chunk056Packet.geometry.vertices (geometryD7Chunk056Packet.vertexTest compactGrid) 14 3 = true := by
  decide +kernel

theorem geometryD7Chunk056_vertices_all : sliceLedger geometryD7Chunk056Packet.geometry.vertices (geometryD7Chunk056Packet.vertexTest compactGrid) 0 [7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk056_vertices01, geometryD7Chunk056_vertices02, geometryD7Chunk056_vertices03] <;> decide

theorem geometryD7Chunk056_planes01 : sliceAll geometryD7Chunk056Packet.geometry.planes (fun G => G.check geometryD7Chunk056Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk056_planes02 : sliceAll geometryD7Chunk056Packet.geometry.planes (fun G => G.check geometryD7Chunk056Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk056_planes03 : sliceAll geometryD7Chunk056Packet.geometry.planes (fun G => G.check geometryD7Chunk056Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk056_planes04 : sliceAll geometryD7Chunk056Packet.geometry.planes (fun G => G.check geometryD7Chunk056Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk056_planes_all : sliceLedger geometryD7Chunk056Packet.geometry.planes (fun G => G.check geometryD7Chunk056Packet.geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk056_planes01, geometryD7Chunk056_planes02, geometryD7Chunk056_planes03, geometryD7Chunk056_planes04] <;> decide

theorem geometryD7Chunk056_pairs01 : sliceAll (List.range geometryD7Chunk056Packet.geometry.faces.length) geometryD7Chunk056Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk056_pairs02 : sliceAll (List.range geometryD7Chunk056Packet.geometry.faces.length) geometryD7Chunk056Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk056_pairs03 : sliceAll (List.range geometryD7Chunk056Packet.geometry.faces.length) geometryD7Chunk056Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk056_pairs_all : sliceLedger (List.range geometryD7Chunk056Packet.geometry.faces.length) geometryD7Chunk056Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk056_pairs01, geometryD7Chunk056_pairs02, geometryD7Chunk056_pairs03] <;> decide

end Goldbach.DS6.Finite
