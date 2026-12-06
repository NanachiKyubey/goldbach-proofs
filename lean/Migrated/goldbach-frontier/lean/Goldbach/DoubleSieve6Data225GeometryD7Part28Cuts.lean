import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part28Input

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk136_misc : geometryD7Chunk136Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk136_vertices01 : sliceAll geometryD7Chunk136Packet.geometry.vertices (geometryD7Chunk136Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk136_vertices02 : sliceAll geometryD7Chunk136Packet.geometry.vertices (geometryD7Chunk136Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk136_vertices_all : sliceLedger geometryD7Chunk136Packet.geometry.vertices (geometryD7Chunk136Packet.vertexTest compactGrid) 0 [7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk136_vertices01, geometryD7Chunk136_vertices02] <;> decide

theorem geometryD7Chunk136_planes01 : sliceAll geometryD7Chunk136Packet.geometry.planes (fun G => G.check geometryD7Chunk136Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk136_planes02 : sliceAll geometryD7Chunk136Packet.geometry.planes (fun G => G.check geometryD7Chunk136Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk136_planes_all : sliceLedger geometryD7Chunk136Packet.geometry.planes (fun G => G.check geometryD7Chunk136Packet.geometry) 0 [4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk136_planes01, geometryD7Chunk136_planes02] <;> decide

theorem geometryD7Chunk136_pairs01 : sliceAll (List.range geometryD7Chunk136Packet.geometry.faces.length) geometryD7Chunk136Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk136_pairs02 : sliceAll (List.range geometryD7Chunk136Packet.geometry.faces.length) geometryD7Chunk136Packet.pairTests 5 3 = true := by
  decide +kernel

theorem geometryD7Chunk136_pairs_all : sliceLedger (List.range geometryD7Chunk136Packet.geometry.faces.length) geometryD7Chunk136Packet.pairTests 0 [5, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk136_pairs01, geometryD7Chunk136_pairs02] <;> decide

end Goldbach.DS6.Finite
