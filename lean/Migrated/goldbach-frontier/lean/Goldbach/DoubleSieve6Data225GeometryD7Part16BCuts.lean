import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part16BInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk077_misc : geometryD7Chunk077Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk077_vertices01 : sliceAll geometryD7Chunk077Packet.geometry.vertices (geometryD7Chunk077Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk077_vertices02 : sliceAll geometryD7Chunk077Packet.geometry.vertices (geometryD7Chunk077Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk077_vertices03 : sliceAll geometryD7Chunk077Packet.geometry.vertices (geometryD7Chunk077Packet.vertexTest compactGrid) 14 2 = true := by
  decide +kernel

theorem geometryD7Chunk077_vertices_all : sliceLedger geometryD7Chunk077Packet.geometry.vertices (geometryD7Chunk077Packet.vertexTest compactGrid) 0 [7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk077_vertices01, geometryD7Chunk077_vertices02, geometryD7Chunk077_vertices03] <;> decide

theorem geometryD7Chunk077_planes01 : sliceAll geometryD7Chunk077Packet.geometry.planes (fun G => G.check geometryD7Chunk077Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk077_planes02 : sliceAll geometryD7Chunk077Packet.geometry.planes (fun G => G.check geometryD7Chunk077Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk077_planes03 : sliceAll geometryD7Chunk077Packet.geometry.planes (fun G => G.check geometryD7Chunk077Packet.geometry) 8 1 = true := by
  decide +kernel

theorem geometryD7Chunk077_planes_all : sliceLedger geometryD7Chunk077Packet.geometry.planes (fun G => G.check geometryD7Chunk077Packet.geometry) 0 [4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk077_planes01, geometryD7Chunk077_planes02, geometryD7Chunk077_planes03] <;> decide

theorem geometryD7Chunk077_pairs01 : sliceAll (List.range geometryD7Chunk077Packet.geometry.faces.length) geometryD7Chunk077Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk077_pairs02 : sliceAll (List.range geometryD7Chunk077Packet.geometry.faces.length) geometryD7Chunk077Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk077_pairs03 : sliceAll (List.range geometryD7Chunk077Packet.geometry.faces.length) geometryD7Chunk077Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk077_pairs04 : sliceAll (List.range geometryD7Chunk077Packet.geometry.faces.length) geometryD7Chunk077Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD7Chunk077_pairs_all : sliceLedger (List.range geometryD7Chunk077Packet.geometry.faces.length) geometryD7Chunk077Packet.pairTests 0 [5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk077_pairs01, geometryD7Chunk077_pairs02, geometryD7Chunk077_pairs03, geometryD7Chunk077_pairs04] <;> decide

end Goldbach.DS6.Finite
