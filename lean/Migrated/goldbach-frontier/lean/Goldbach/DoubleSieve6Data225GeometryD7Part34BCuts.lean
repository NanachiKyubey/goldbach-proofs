import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part34BInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk167_misc : geometryD7Chunk167Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk167_vertices01 : sliceAll geometryD7Chunk167Packet.geometry.vertices (geometryD7Chunk167Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk167_vertices02 : sliceAll geometryD7Chunk167Packet.geometry.vertices (geometryD7Chunk167Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk167_vertices03 : sliceAll geometryD7Chunk167Packet.geometry.vertices (geometryD7Chunk167Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

theorem geometryD7Chunk167_vertices_all : sliceLedger geometryD7Chunk167Packet.geometry.vertices (geometryD7Chunk167Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk167_vertices01, geometryD7Chunk167_vertices02, geometryD7Chunk167_vertices03] <;> decide

theorem geometryD7Chunk167_planes01 : sliceAll geometryD7Chunk167Packet.geometry.planes (fun G => G.check geometryD7Chunk167Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk167_planes02 : sliceAll geometryD7Chunk167Packet.geometry.planes (fun G => G.check geometryD7Chunk167Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk167_planes03 : sliceAll geometryD7Chunk167Packet.geometry.planes (fun G => G.check geometryD7Chunk167Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk167_planes04 : sliceAll geometryD7Chunk167Packet.geometry.planes (fun G => G.check geometryD7Chunk167Packet.geometry) 12 2 = true := by
  decide +kernel

theorem geometryD7Chunk167_planes_all : sliceLedger geometryD7Chunk167Packet.geometry.planes (fun G => G.check geometryD7Chunk167Packet.geometry) 0 [4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk167_planes01, geometryD7Chunk167_planes02, geometryD7Chunk167_planes03, geometryD7Chunk167_planes04] <;> decide

theorem geometryD7Chunk167_pairs01 : sliceAll (List.range geometryD7Chunk167Packet.geometry.faces.length) geometryD7Chunk167Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk167_pairs02 : sliceAll (List.range geometryD7Chunk167Packet.geometry.faces.length) geometryD7Chunk167Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk167_pairs03 : sliceAll (List.range geometryD7Chunk167Packet.geometry.faces.length) geometryD7Chunk167Packet.pairTests 10 4 = true := by
  decide +kernel

theorem geometryD7Chunk167_pairs_all : sliceLedger (List.range geometryD7Chunk167Packet.geometry.faces.length) geometryD7Chunk167Packet.pairTests 0 [5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk167_pairs01, geometryD7Chunk167_pairs02, geometryD7Chunk167_pairs03] <;> decide

end Goldbach.DS6.Finite
