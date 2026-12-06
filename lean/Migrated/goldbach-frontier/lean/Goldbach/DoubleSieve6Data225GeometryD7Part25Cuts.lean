import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part25Input

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk121_misc : geometryD7Chunk121Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk121_vertices01 : sliceAll geometryD7Chunk121Packet.geometry.vertices (geometryD7Chunk121Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk121_vertices02 : sliceAll geometryD7Chunk121Packet.geometry.vertices (geometryD7Chunk121Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk121_vertices03 : sliceAll geometryD7Chunk121Packet.geometry.vertices (geometryD7Chunk121Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

theorem geometryD7Chunk121_vertices_all : sliceLedger geometryD7Chunk121Packet.geometry.vertices (geometryD7Chunk121Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk121_vertices01, geometryD7Chunk121_vertices02, geometryD7Chunk121_vertices03] <;> decide

theorem geometryD7Chunk121_planes01 : sliceAll geometryD7Chunk121Packet.geometry.planes (fun G => G.check geometryD7Chunk121Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk121_planes02 : sliceAll geometryD7Chunk121Packet.geometry.planes (fun G => G.check geometryD7Chunk121Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk121_planes03 : sliceAll geometryD7Chunk121Packet.geometry.planes (fun G => G.check geometryD7Chunk121Packet.geometry) 8 1 = true := by
  decide +kernel

theorem geometryD7Chunk121_planes_all : sliceLedger geometryD7Chunk121Packet.geometry.planes (fun G => G.check geometryD7Chunk121Packet.geometry) 0 [4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk121_planes01, geometryD7Chunk121_planes02, geometryD7Chunk121_planes03] <;> decide

theorem geometryD7Chunk121_pairs01 : sliceAll (List.range geometryD7Chunk121Packet.geometry.faces.length) geometryD7Chunk121Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk121_pairs02 : sliceAll (List.range geometryD7Chunk121Packet.geometry.faces.length) geometryD7Chunk121Packet.pairTests 5 4 = true := by
  decide +kernel

theorem geometryD7Chunk121_pairs_all : sliceLedger (List.range geometryD7Chunk121Packet.geometry.faces.length) geometryD7Chunk121Packet.pairTests 0 [5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk121_pairs01, geometryD7Chunk121_pairs02] <;> decide

end Goldbach.DS6.Finite
