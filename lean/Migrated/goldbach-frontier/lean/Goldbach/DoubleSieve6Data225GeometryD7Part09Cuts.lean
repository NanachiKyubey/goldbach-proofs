import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part09Input

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk041_misc : geometryD7Chunk041Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk041_vertices01 : sliceAll geometryD7Chunk041Packet.geometry.vertices (geometryD7Chunk041Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk041_vertices02 : sliceAll geometryD7Chunk041Packet.geometry.vertices (geometryD7Chunk041Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk041_vertices_all : sliceLedger geometryD7Chunk041Packet.geometry.vertices (geometryD7Chunk041Packet.vertexTest compactGrid) 0 [7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk041_vertices01, geometryD7Chunk041_vertices02] <;> decide

theorem geometryD7Chunk041_planes01 : sliceAll geometryD7Chunk041Packet.geometry.planes (fun G => G.check geometryD7Chunk041Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk041_planes02 : sliceAll geometryD7Chunk041Packet.geometry.planes (fun G => G.check geometryD7Chunk041Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk041_planes03 : sliceAll geometryD7Chunk041Packet.geometry.planes (fun G => G.check geometryD7Chunk041Packet.geometry) 8 2 = true := by
  decide +kernel

theorem geometryD7Chunk041_planes_all : sliceLedger geometryD7Chunk041Packet.geometry.planes (fun G => G.check geometryD7Chunk041Packet.geometry) 0 [4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk041_planes01, geometryD7Chunk041_planes02, geometryD7Chunk041_planes03] <;> decide

theorem geometryD7Chunk041_pairs01 : sliceAll (List.range geometryD7Chunk041Packet.geometry.faces.length) geometryD7Chunk041Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk041_pairs02 : sliceAll (List.range geometryD7Chunk041Packet.geometry.faces.length) geometryD7Chunk041Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk041_pairs03 : sliceAll (List.range geometryD7Chunk041Packet.geometry.faces.length) geometryD7Chunk041Packet.pairTests 10 2 = true := by
  decide +kernel

theorem geometryD7Chunk041_pairs_all : sliceLedger (List.range geometryD7Chunk041Packet.geometry.faces.length) geometryD7Chunk041Packet.pairTests 0 [5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk041_pairs01, geometryD7Chunk041_pairs02, geometryD7Chunk041_pairs03] <;> decide

end Goldbach.DS6.Finite
