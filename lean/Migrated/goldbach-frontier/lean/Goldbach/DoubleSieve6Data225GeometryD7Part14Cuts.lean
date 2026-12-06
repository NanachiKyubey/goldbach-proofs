import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part14Input

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk066_misc : geometryD7Chunk066Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk066_vertices01 : sliceAll geometryD7Chunk066Packet.geometry.vertices (geometryD7Chunk066Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk066_vertices02 : sliceAll geometryD7Chunk066Packet.geometry.vertices (geometryD7Chunk066Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk066_vertices03 : sliceAll geometryD7Chunk066Packet.geometry.vertices (geometryD7Chunk066Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

theorem geometryD7Chunk066_vertices_all : sliceLedger geometryD7Chunk066Packet.geometry.vertices (geometryD7Chunk066Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk066_vertices01, geometryD7Chunk066_vertices02, geometryD7Chunk066_vertices03] <;> decide

theorem geometryD7Chunk066_planes01 : sliceAll geometryD7Chunk066Packet.geometry.planes (fun G => G.check geometryD7Chunk066Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk066_planes02 : sliceAll geometryD7Chunk066Packet.geometry.planes (fun G => G.check geometryD7Chunk066Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk066_planes03 : sliceAll geometryD7Chunk066Packet.geometry.planes (fun G => G.check geometryD7Chunk066Packet.geometry) 8 3 = true := by
  decide +kernel

theorem geometryD7Chunk066_planes_all : sliceLedger geometryD7Chunk066Packet.geometry.planes (fun G => G.check geometryD7Chunk066Packet.geometry) 0 [4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk066_planes01, geometryD7Chunk066_planes02, geometryD7Chunk066_planes03] <;> decide

theorem geometryD7Chunk066_pairs01 : sliceAll (List.range geometryD7Chunk066Packet.geometry.faces.length) geometryD7Chunk066Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk066_pairs02 : sliceAll (List.range geometryD7Chunk066Packet.geometry.faces.length) geometryD7Chunk066Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk066_pairs03 : sliceAll (List.range geometryD7Chunk066Packet.geometry.faces.length) geometryD7Chunk066Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk066_pairs_all : sliceLedger (List.range geometryD7Chunk066Packet.geometry.faces.length) geometryD7Chunk066Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk066_pairs01, geometryD7Chunk066_pairs02, geometryD7Chunk066_pairs03] <;> decide

end Goldbach.DS6.Finite
