import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part32Input

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk156_misc : geometryD7Chunk156Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk156_vertices01 : sliceAll geometryD7Chunk156Packet.geometry.vertices (geometryD7Chunk156Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk156_vertices02 : sliceAll geometryD7Chunk156Packet.geometry.vertices (geometryD7Chunk156Packet.vertexTest compactGrid) 7 6 = true := by
  decide +kernel

theorem geometryD7Chunk156_vertices_all : sliceLedger geometryD7Chunk156Packet.geometry.vertices (geometryD7Chunk156Packet.vertexTest compactGrid) 0 [7, 6] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk156_vertices01, geometryD7Chunk156_vertices02] <;> decide

theorem geometryD7Chunk156_planes01 : sliceAll geometryD7Chunk156Packet.geometry.planes (fun G => G.check geometryD7Chunk156Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk156_planes02 : sliceAll geometryD7Chunk156Packet.geometry.planes (fun G => G.check geometryD7Chunk156Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk156_planes03 : sliceAll geometryD7Chunk156Packet.geometry.planes (fun G => G.check geometryD7Chunk156Packet.geometry) 8 2 = true := by
  decide +kernel

theorem geometryD7Chunk156_planes_all : sliceLedger geometryD7Chunk156Packet.geometry.planes (fun G => G.check geometryD7Chunk156Packet.geometry) 0 [4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk156_planes01, geometryD7Chunk156_planes02, geometryD7Chunk156_planes03] <;> decide

theorem geometryD7Chunk156_pairs01 : sliceAll (List.range geometryD7Chunk156Packet.geometry.faces.length) geometryD7Chunk156Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk156_pairs02 : sliceAll (List.range geometryD7Chunk156Packet.geometry.faces.length) geometryD7Chunk156Packet.pairTests 5 4 = true := by
  decide +kernel

theorem geometryD7Chunk156_pairs_all : sliceLedger (List.range geometryD7Chunk156Packet.geometry.faces.length) geometryD7Chunk156Packet.pairTests 0 [5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk156_pairs01, geometryD7Chunk156_pairs02] <;> decide

end Goldbach.DS6.Finite
