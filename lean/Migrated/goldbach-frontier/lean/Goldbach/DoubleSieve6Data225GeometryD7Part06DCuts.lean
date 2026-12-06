import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part06DInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk029_misc : geometryD7Chunk029Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk029_vertices01 : sliceAll geometryD7Chunk029Packet.geometry.vertices (geometryD7Chunk029Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk029_vertices02 : sliceAll geometryD7Chunk029Packet.geometry.vertices (geometryD7Chunk029Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk029_vertices03 : sliceAll geometryD7Chunk029Packet.geometry.vertices (geometryD7Chunk029Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

theorem geometryD7Chunk029_vertices_all : sliceLedger geometryD7Chunk029Packet.geometry.vertices (geometryD7Chunk029Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk029_vertices01, geometryD7Chunk029_vertices02, geometryD7Chunk029_vertices03] <;> decide

theorem geometryD7Chunk029_planes01 : sliceAll geometryD7Chunk029Packet.geometry.planes (fun G => G.check geometryD7Chunk029Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk029_planes02 : sliceAll geometryD7Chunk029Packet.geometry.planes (fun G => G.check geometryD7Chunk029Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk029_planes03 : sliceAll geometryD7Chunk029Packet.geometry.planes (fun G => G.check geometryD7Chunk029Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk029_planes04 : sliceAll geometryD7Chunk029Packet.geometry.planes (fun G => G.check geometryD7Chunk029Packet.geometry) 12 2 = true := by
  decide +kernel

theorem geometryD7Chunk029_planes_all : sliceLedger geometryD7Chunk029Packet.geometry.planes (fun G => G.check geometryD7Chunk029Packet.geometry) 0 [4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk029_planes01, geometryD7Chunk029_planes02, geometryD7Chunk029_planes03, geometryD7Chunk029_planes04] <;> decide

theorem geometryD7Chunk029_pairs01 : sliceAll (List.range geometryD7Chunk029Packet.geometry.faces.length) geometryD7Chunk029Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk029_pairs02 : sliceAll (List.range geometryD7Chunk029Packet.geometry.faces.length) geometryD7Chunk029Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk029_pairs03 : sliceAll (List.range geometryD7Chunk029Packet.geometry.faces.length) geometryD7Chunk029Packet.pairTests 10 2 = true := by
  decide +kernel

theorem geometryD7Chunk029_pairs_all : sliceLedger (List.range geometryD7Chunk029Packet.geometry.faces.length) geometryD7Chunk029Packet.pairTests 0 [5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk029_pairs01, geometryD7Chunk029_pairs02, geometryD7Chunk029_pairs03] <;> decide

end Goldbach.DS6.Finite
