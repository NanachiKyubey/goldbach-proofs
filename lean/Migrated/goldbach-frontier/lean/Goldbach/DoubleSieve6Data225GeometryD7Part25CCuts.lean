import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part25CInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk124_misc : geometryD7Chunk124Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk124_vertices01 : sliceAll geometryD7Chunk124Packet.geometry.vertices (geometryD7Chunk124Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk124_vertices02 : sliceAll geometryD7Chunk124Packet.geometry.vertices (geometryD7Chunk124Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk124_vertices03 : sliceAll geometryD7Chunk124Packet.geometry.vertices (geometryD7Chunk124Packet.vertexTest compactGrid) 14 1 = true := by
  decide +kernel

theorem geometryD7Chunk124_vertices_all : sliceLedger geometryD7Chunk124Packet.geometry.vertices (geometryD7Chunk124Packet.vertexTest compactGrid) 0 [7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk124_vertices01, geometryD7Chunk124_vertices02, geometryD7Chunk124_vertices03] <;> decide

theorem geometryD7Chunk124_planes01 : sliceAll geometryD7Chunk124Packet.geometry.planes (fun G => G.check geometryD7Chunk124Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk124_planes02 : sliceAll geometryD7Chunk124Packet.geometry.planes (fun G => G.check geometryD7Chunk124Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk124_planes03 : sliceAll geometryD7Chunk124Packet.geometry.planes (fun G => G.check geometryD7Chunk124Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk124_planes_all : sliceLedger geometryD7Chunk124Packet.geometry.planes (fun G => G.check geometryD7Chunk124Packet.geometry) 0 [4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk124_planes01, geometryD7Chunk124_planes02, geometryD7Chunk124_planes03] <;> decide

theorem geometryD7Chunk124_pairs01 : sliceAll (List.range geometryD7Chunk124Packet.geometry.faces.length) geometryD7Chunk124Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk124_pairs02 : sliceAll (List.range geometryD7Chunk124Packet.geometry.faces.length) geometryD7Chunk124Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk124_pairs03 : sliceAll (List.range geometryD7Chunk124Packet.geometry.faces.length) geometryD7Chunk124Packet.pairTests 10 1 = true := by
  decide +kernel

theorem geometryD7Chunk124_pairs_all : sliceLedger (List.range geometryD7Chunk124Packet.geometry.faces.length) geometryD7Chunk124Packet.pairTests 0 [5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk124_pairs01, geometryD7Chunk124_pairs02, geometryD7Chunk124_pairs03] <;> decide

end Goldbach.DS6.Finite
