import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part18DInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk089_misc : geometryD7Chunk089Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk089_vertices01 : sliceAll geometryD7Chunk089Packet.geometry.vertices (geometryD7Chunk089Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk089_vertices02 : sliceAll geometryD7Chunk089Packet.geometry.vertices (geometryD7Chunk089Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk089_vertices03 : sliceAll geometryD7Chunk089Packet.geometry.vertices (geometryD7Chunk089Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

theorem geometryD7Chunk089_vertices_all : sliceLedger geometryD7Chunk089Packet.geometry.vertices (geometryD7Chunk089Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk089_vertices01, geometryD7Chunk089_vertices02, geometryD7Chunk089_vertices03] <;> decide

theorem geometryD7Chunk089_planes01 : sliceAll geometryD7Chunk089Packet.geometry.planes (fun G => G.check geometryD7Chunk089Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk089_planes02 : sliceAll geometryD7Chunk089Packet.geometry.planes (fun G => G.check geometryD7Chunk089Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk089_planes03 : sliceAll geometryD7Chunk089Packet.geometry.planes (fun G => G.check geometryD7Chunk089Packet.geometry) 8 3 = true := by
  decide +kernel

theorem geometryD7Chunk089_planes_all : sliceLedger geometryD7Chunk089Packet.geometry.planes (fun G => G.check geometryD7Chunk089Packet.geometry) 0 [4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk089_planes01, geometryD7Chunk089_planes02, geometryD7Chunk089_planes03] <;> decide

theorem geometryD7Chunk089_pairs01 : sliceAll (List.range geometryD7Chunk089Packet.geometry.faces.length) geometryD7Chunk089Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk089_pairs02 : sliceAll (List.range geometryD7Chunk089Packet.geometry.faces.length) geometryD7Chunk089Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk089_pairs03 : sliceAll (List.range geometryD7Chunk089Packet.geometry.faces.length) geometryD7Chunk089Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk089_pairs_all : sliceLedger (List.range geometryD7Chunk089Packet.geometry.faces.length) geometryD7Chunk089Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk089_pairs01, geometryD7Chunk089_pairs02, geometryD7Chunk089_pairs03] <;> decide

end Goldbach.DS6.Finite
