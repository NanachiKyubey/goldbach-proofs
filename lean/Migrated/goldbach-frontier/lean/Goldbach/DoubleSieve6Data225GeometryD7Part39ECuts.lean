import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part39EInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk195_misc : geometryD7Chunk195Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk195_vertices01 : sliceAll geometryD7Chunk195Packet.geometry.vertices (geometryD7Chunk195Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk195_vertices02 : sliceAll geometryD7Chunk195Packet.geometry.vertices (geometryD7Chunk195Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk195_vertices_all : sliceLedger geometryD7Chunk195Packet.geometry.vertices (geometryD7Chunk195Packet.vertexTest compactGrid) 0 [7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk195_vertices01, geometryD7Chunk195_vertices02] <;> decide

theorem geometryD7Chunk195_planes01 : sliceAll geometryD7Chunk195Packet.geometry.planes (fun G => G.check geometryD7Chunk195Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk195_planes02 : sliceAll geometryD7Chunk195Packet.geometry.planes (fun G => G.check geometryD7Chunk195Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk195_planes03 : sliceAll geometryD7Chunk195Packet.geometry.planes (fun G => G.check geometryD7Chunk195Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk195_planes_all : sliceLedger geometryD7Chunk195Packet.geometry.planes (fun G => G.check geometryD7Chunk195Packet.geometry) 0 [4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk195_planes01, geometryD7Chunk195_planes02, geometryD7Chunk195_planes03] <;> decide

theorem geometryD7Chunk195_pairs01 : sliceAll (List.range geometryD7Chunk195Packet.geometry.faces.length) geometryD7Chunk195Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk195_pairs02 : sliceAll (List.range geometryD7Chunk195Packet.geometry.faces.length) geometryD7Chunk195Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk195_pairs03 : sliceAll (List.range geometryD7Chunk195Packet.geometry.faces.length) geometryD7Chunk195Packet.pairTests 10 2 = true := by
  decide +kernel

theorem geometryD7Chunk195_pairs_all : sliceLedger (List.range geometryD7Chunk195Packet.geometry.faces.length) geometryD7Chunk195Packet.pairTests 0 [5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk195_pairs01, geometryD7Chunk195_pairs02, geometryD7Chunk195_pairs03] <;> decide

end Goldbach.DS6.Finite
