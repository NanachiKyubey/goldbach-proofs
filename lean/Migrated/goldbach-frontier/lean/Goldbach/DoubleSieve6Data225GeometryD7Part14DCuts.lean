import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part14DInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk070_misc : geometryD7Chunk070Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk070_vertices01 : sliceAll geometryD7Chunk070Packet.geometry.vertices (geometryD7Chunk070Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk070_vertices02 : sliceAll geometryD7Chunk070Packet.geometry.vertices (geometryD7Chunk070Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk070_vertices03 : sliceAll geometryD7Chunk070Packet.geometry.vertices (geometryD7Chunk070Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

theorem geometryD7Chunk070_vertices_all : sliceLedger geometryD7Chunk070Packet.geometry.vertices (geometryD7Chunk070Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk070_vertices01, geometryD7Chunk070_vertices02, geometryD7Chunk070_vertices03] <;> decide

theorem geometryD7Chunk070_planes01 : sliceAll geometryD7Chunk070Packet.geometry.planes (fun G => G.check geometryD7Chunk070Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk070_planes02 : sliceAll geometryD7Chunk070Packet.geometry.planes (fun G => G.check geometryD7Chunk070Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk070_planes_all : sliceLedger geometryD7Chunk070Packet.geometry.planes (fun G => G.check geometryD7Chunk070Packet.geometry) 0 [4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk070_planes01, geometryD7Chunk070_planes02] <;> decide

theorem geometryD7Chunk070_pairs01 : sliceAll (List.range geometryD7Chunk070Packet.geometry.faces.length) geometryD7Chunk070Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk070_pairs02 : sliceAll (List.range geometryD7Chunk070Packet.geometry.faces.length) geometryD7Chunk070Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk070_pairs03 : sliceAll (List.range geometryD7Chunk070Packet.geometry.faces.length) geometryD7Chunk070Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk070_pairs_all : sliceLedger (List.range geometryD7Chunk070Packet.geometry.faces.length) geometryD7Chunk070Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk070_pairs01, geometryD7Chunk070_pairs02, geometryD7Chunk070_pairs03] <;> decide

end Goldbach.DS6.Finite
