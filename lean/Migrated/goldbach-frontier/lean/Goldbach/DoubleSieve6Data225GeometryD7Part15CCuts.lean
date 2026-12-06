import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part15CInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk073_misc : geometryD7Chunk073Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk073_vertices01 : sliceAll geometryD7Chunk073Packet.geometry.vertices (geometryD7Chunk073Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk073_vertices02 : sliceAll geometryD7Chunk073Packet.geometry.vertices (geometryD7Chunk073Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk073_vertices03 : sliceAll geometryD7Chunk073Packet.geometry.vertices (geometryD7Chunk073Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

theorem geometryD7Chunk073_vertices_all : sliceLedger geometryD7Chunk073Packet.geometry.vertices (geometryD7Chunk073Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk073_vertices01, geometryD7Chunk073_vertices02, geometryD7Chunk073_vertices03] <;> decide

theorem geometryD7Chunk073_planes01 : sliceAll geometryD7Chunk073Packet.geometry.planes (fun G => G.check geometryD7Chunk073Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk073_planes02 : sliceAll geometryD7Chunk073Packet.geometry.planes (fun G => G.check geometryD7Chunk073Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk073_planes03 : sliceAll geometryD7Chunk073Packet.geometry.planes (fun G => G.check geometryD7Chunk073Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk073_planes04 : sliceAll geometryD7Chunk073Packet.geometry.planes (fun G => G.check geometryD7Chunk073Packet.geometry) 12 3 = true := by
  decide +kernel

theorem geometryD7Chunk073_planes_all : sliceLedger geometryD7Chunk073Packet.geometry.planes (fun G => G.check geometryD7Chunk073Packet.geometry) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk073_planes01, geometryD7Chunk073_planes02, geometryD7Chunk073_planes03, geometryD7Chunk073_planes04] <;> decide

theorem geometryD7Chunk073_pairs01 : sliceAll (List.range geometryD7Chunk073Packet.geometry.faces.length) geometryD7Chunk073Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk073_pairs02 : sliceAll (List.range geometryD7Chunk073Packet.geometry.faces.length) geometryD7Chunk073Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk073_pairs03 : sliceAll (List.range geometryD7Chunk073Packet.geometry.faces.length) geometryD7Chunk073Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk073_pairs04 : sliceAll (List.range geometryD7Chunk073Packet.geometry.faces.length) geometryD7Chunk073Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD7Chunk073_pairs_all : sliceLedger (List.range geometryD7Chunk073Packet.geometry.faces.length) geometryD7Chunk073Packet.pairTests 0 [5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk073_pairs01, geometryD7Chunk073_pairs02, geometryD7Chunk073_pairs03, geometryD7Chunk073_pairs04] <;> decide

end Goldbach.DS6.Finite
