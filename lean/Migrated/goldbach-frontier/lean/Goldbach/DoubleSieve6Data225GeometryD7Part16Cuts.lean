import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part16Input

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk076_misc : geometryD7Chunk076Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk076_vertices01 : sliceAll geometryD7Chunk076Packet.geometry.vertices (geometryD7Chunk076Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk076_vertices02 : sliceAll geometryD7Chunk076Packet.geometry.vertices (geometryD7Chunk076Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk076_vertices03 : sliceAll geometryD7Chunk076Packet.geometry.vertices (geometryD7Chunk076Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

theorem geometryD7Chunk076_vertices_all : sliceLedger geometryD7Chunk076Packet.geometry.vertices (geometryD7Chunk076Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk076_vertices01, geometryD7Chunk076_vertices02, geometryD7Chunk076_vertices03] <;> decide

theorem geometryD7Chunk076_planes01 : sliceAll geometryD7Chunk076Packet.geometry.planes (fun G => G.check geometryD7Chunk076Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk076_planes02 : sliceAll geometryD7Chunk076Packet.geometry.planes (fun G => G.check geometryD7Chunk076Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk076_planes03 : sliceAll geometryD7Chunk076Packet.geometry.planes (fun G => G.check geometryD7Chunk076Packet.geometry) 8 3 = true := by
  decide +kernel

theorem geometryD7Chunk076_planes_all : sliceLedger geometryD7Chunk076Packet.geometry.planes (fun G => G.check geometryD7Chunk076Packet.geometry) 0 [4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk076_planes01, geometryD7Chunk076_planes02, geometryD7Chunk076_planes03] <;> decide

theorem geometryD7Chunk076_pairs01 : sliceAll (List.range geometryD7Chunk076Packet.geometry.faces.length) geometryD7Chunk076Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk076_pairs02 : sliceAll (List.range geometryD7Chunk076Packet.geometry.faces.length) geometryD7Chunk076Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk076_pairs03 : sliceAll (List.range geometryD7Chunk076Packet.geometry.faces.length) geometryD7Chunk076Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk076_pairs_all : sliceLedger (List.range geometryD7Chunk076Packet.geometry.faces.length) geometryD7Chunk076Packet.pairTests 0 [5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk076_pairs01, geometryD7Chunk076_pairs02, geometryD7Chunk076_pairs03] <;> decide

end Goldbach.DS6.Finite
