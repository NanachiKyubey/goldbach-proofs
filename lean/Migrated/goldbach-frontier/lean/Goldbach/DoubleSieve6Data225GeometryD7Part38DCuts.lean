import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part38DInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk189_misc : geometryD7Chunk189Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk189_vertices01 : sliceAll geometryD7Chunk189Packet.geometry.vertices (geometryD7Chunk189Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk189_vertices02 : sliceAll geometryD7Chunk189Packet.geometry.vertices (geometryD7Chunk189Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk189_vertices03 : sliceAll geometryD7Chunk189Packet.geometry.vertices (geometryD7Chunk189Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

theorem geometryD7Chunk189_vertices_all : sliceLedger geometryD7Chunk189Packet.geometry.vertices (geometryD7Chunk189Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk189_vertices01, geometryD7Chunk189_vertices02, geometryD7Chunk189_vertices03] <;> decide

theorem geometryD7Chunk189_planes01 : sliceAll geometryD7Chunk189Packet.geometry.planes (fun G => G.check geometryD7Chunk189Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk189_planes02 : sliceAll geometryD7Chunk189Packet.geometry.planes (fun G => G.check geometryD7Chunk189Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk189_planes03 : sliceAll geometryD7Chunk189Packet.geometry.planes (fun G => G.check geometryD7Chunk189Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk189_planes04 : sliceAll geometryD7Chunk189Packet.geometry.planes (fun G => G.check geometryD7Chunk189Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk189_planes05 : sliceAll geometryD7Chunk189Packet.geometry.planes (fun G => G.check geometryD7Chunk189Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD7Chunk189_planes_all : sliceLedger geometryD7Chunk189Packet.geometry.planes (fun G => G.check geometryD7Chunk189Packet.geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk189_planes01, geometryD7Chunk189_planes02, geometryD7Chunk189_planes03, geometryD7Chunk189_planes04, geometryD7Chunk189_planes05] <;> decide

theorem geometryD7Chunk189_pairs01 : sliceAll (List.range geometryD7Chunk189Packet.geometry.faces.length) geometryD7Chunk189Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk189_pairs02 : sliceAll (List.range geometryD7Chunk189Packet.geometry.faces.length) geometryD7Chunk189Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk189_pairs03 : sliceAll (List.range geometryD7Chunk189Packet.geometry.faces.length) geometryD7Chunk189Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk189_pairs04 : sliceAll (List.range geometryD7Chunk189Packet.geometry.faces.length) geometryD7Chunk189Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD7Chunk189_pairs05 : sliceAll (List.range geometryD7Chunk189Packet.geometry.faces.length) geometryD7Chunk189Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD7Chunk189_pairs06 : sliceAll (List.range geometryD7Chunk189Packet.geometry.faces.length) geometryD7Chunk189Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD7Chunk189_pairs_all : sliceLedger (List.range geometryD7Chunk189Packet.geometry.faces.length) geometryD7Chunk189Packet.pairTests 0 [5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk189_pairs01, geometryD7Chunk189_pairs02, geometryD7Chunk189_pairs03, geometryD7Chunk189_pairs04, geometryD7Chunk189_pairs05, geometryD7Chunk189_pairs06] <;> decide

end Goldbach.DS6.Finite
