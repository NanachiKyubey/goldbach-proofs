import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part31BInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk152_misc : geometryD7Chunk152Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk152_vertices01 : sliceAll geometryD7Chunk152Packet.geometry.vertices (geometryD7Chunk152Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk152_vertices02 : sliceAll geometryD7Chunk152Packet.geometry.vertices (geometryD7Chunk152Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk152_vertices_all : sliceLedger geometryD7Chunk152Packet.geometry.vertices (geometryD7Chunk152Packet.vertexTest compactGrid) 0 [7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk152_vertices01, geometryD7Chunk152_vertices02] <;> decide

theorem geometryD7Chunk152_planes01 : sliceAll geometryD7Chunk152Packet.geometry.planes (fun G => G.check geometryD7Chunk152Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk152_planes02 : sliceAll geometryD7Chunk152Packet.geometry.planes (fun G => G.check geometryD7Chunk152Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk152_planes03 : sliceAll geometryD7Chunk152Packet.geometry.planes (fun G => G.check geometryD7Chunk152Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk152_planes_all : sliceLedger geometryD7Chunk152Packet.geometry.planes (fun G => G.check geometryD7Chunk152Packet.geometry) 0 [4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk152_planes01, geometryD7Chunk152_planes02, geometryD7Chunk152_planes03] <;> decide

theorem geometryD7Chunk152_pairs01 : sliceAll (List.range geometryD7Chunk152Packet.geometry.faces.length) geometryD7Chunk152Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk152_pairs02 : sliceAll (List.range geometryD7Chunk152Packet.geometry.faces.length) geometryD7Chunk152Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk152_pairs_all : sliceLedger (List.range geometryD7Chunk152Packet.geometry.faces.length) geometryD7Chunk152Packet.pairTests 0 [5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk152_pairs01, geometryD7Chunk152_pairs02] <;> decide

end Goldbach.DS6.Finite
