import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part37BInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk184_misc : geometryD7Chunk184Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk184_vertices01 : sliceAll geometryD7Chunk184Packet.geometry.vertices (geometryD7Chunk184Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk184_vertices02 : sliceAll geometryD7Chunk184Packet.geometry.vertices (geometryD7Chunk184Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk184_vertices03 : sliceAll geometryD7Chunk184Packet.geometry.vertices (geometryD7Chunk184Packet.vertexTest compactGrid) 14 3 = true := by
  decide +kernel

theorem geometryD7Chunk184_vertices_all : sliceLedger geometryD7Chunk184Packet.geometry.vertices (geometryD7Chunk184Packet.vertexTest compactGrid) 0 [7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk184_vertices01, geometryD7Chunk184_vertices02, geometryD7Chunk184_vertices03] <;> decide

theorem geometryD7Chunk184_planes01 : sliceAll geometryD7Chunk184Packet.geometry.planes (fun G => G.check geometryD7Chunk184Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk184_planes02 : sliceAll geometryD7Chunk184Packet.geometry.planes (fun G => G.check geometryD7Chunk184Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk184_planes03 : sliceAll geometryD7Chunk184Packet.geometry.planes (fun G => G.check geometryD7Chunk184Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk184_planes04 : sliceAll geometryD7Chunk184Packet.geometry.planes (fun G => G.check geometryD7Chunk184Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk184_planes05 : sliceAll geometryD7Chunk184Packet.geometry.planes (fun G => G.check geometryD7Chunk184Packet.geometry) 16 1 = true := by
  decide +kernel

theorem geometryD7Chunk184_planes_all : sliceLedger geometryD7Chunk184Packet.geometry.planes (fun G => G.check geometryD7Chunk184Packet.geometry) 0 [4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk184_planes01, geometryD7Chunk184_planes02, geometryD7Chunk184_planes03, geometryD7Chunk184_planes04, geometryD7Chunk184_planes05] <;> decide

theorem geometryD7Chunk184_pairs01 : sliceAll (List.range geometryD7Chunk184Packet.geometry.faces.length) geometryD7Chunk184Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk184_pairs02 : sliceAll (List.range geometryD7Chunk184Packet.geometry.faces.length) geometryD7Chunk184Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk184_pairs03 : sliceAll (List.range geometryD7Chunk184Packet.geometry.faces.length) geometryD7Chunk184Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk184_pairs04 : sliceAll (List.range geometryD7Chunk184Packet.geometry.faces.length) geometryD7Chunk184Packet.pairTests 15 3 = true := by
  decide +kernel

theorem geometryD7Chunk184_pairs_all : sliceLedger (List.range geometryD7Chunk184Packet.geometry.faces.length) geometryD7Chunk184Packet.pairTests 0 [5, 5, 5, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk184_pairs01, geometryD7Chunk184_pairs02, geometryD7Chunk184_pairs03, geometryD7Chunk184_pairs04] <;> decide

end Goldbach.DS6.Finite
