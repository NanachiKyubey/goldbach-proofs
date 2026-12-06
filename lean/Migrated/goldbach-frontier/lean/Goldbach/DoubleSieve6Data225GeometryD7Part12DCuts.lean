import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part12DInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk059_misc : geometryD7Chunk059Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk059_vertices01 : sliceAll geometryD7Chunk059Packet.geometry.vertices (geometryD7Chunk059Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk059_vertices02 : sliceAll geometryD7Chunk059Packet.geometry.vertices (geometryD7Chunk059Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk059_vertices03 : sliceAll geometryD7Chunk059Packet.geometry.vertices (geometryD7Chunk059Packet.vertexTest compactGrid) 14 3 = true := by
  decide +kernel

theorem geometryD7Chunk059_vertices_all : sliceLedger geometryD7Chunk059Packet.geometry.vertices (geometryD7Chunk059Packet.vertexTest compactGrid) 0 [7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk059_vertices01, geometryD7Chunk059_vertices02, geometryD7Chunk059_vertices03] <;> decide

theorem geometryD7Chunk059_planes01 : sliceAll geometryD7Chunk059Packet.geometry.planes (fun G => G.check geometryD7Chunk059Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk059_planes02 : sliceAll geometryD7Chunk059Packet.geometry.planes (fun G => G.check geometryD7Chunk059Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk059_planes03 : sliceAll geometryD7Chunk059Packet.geometry.planes (fun G => G.check geometryD7Chunk059Packet.geometry) 8 3 = true := by
  decide +kernel

theorem geometryD7Chunk059_planes_all : sliceLedger geometryD7Chunk059Packet.geometry.planes (fun G => G.check geometryD7Chunk059Packet.geometry) 0 [4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk059_planes01, geometryD7Chunk059_planes02, geometryD7Chunk059_planes03] <;> decide

theorem geometryD7Chunk059_pairs01 : sliceAll (List.range geometryD7Chunk059Packet.geometry.faces.length) geometryD7Chunk059Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk059_pairs02 : sliceAll (List.range geometryD7Chunk059Packet.geometry.faces.length) geometryD7Chunk059Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk059_pairs03 : sliceAll (List.range geometryD7Chunk059Packet.geometry.faces.length) geometryD7Chunk059Packet.pairTests 10 1 = true := by
  decide +kernel

theorem geometryD7Chunk059_pairs_all : sliceLedger (List.range geometryD7Chunk059Packet.geometry.faces.length) geometryD7Chunk059Packet.pairTests 0 [5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk059_pairs01, geometryD7Chunk059_pairs02, geometryD7Chunk059_pairs03] <;> decide

end Goldbach.DS6.Finite
