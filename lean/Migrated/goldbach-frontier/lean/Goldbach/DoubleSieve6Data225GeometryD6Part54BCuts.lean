import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part54BInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk267_misc : geometryD6Chunk267Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD6Chunk267_vertices01 : sliceAll geometryD6Chunk267Packet.geometry.vertices (geometryD6Chunk267Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD6Chunk267_vertices02 : sliceAll geometryD6Chunk267Packet.geometry.vertices (geometryD6Chunk267Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD6Chunk267_vertices03 : sliceAll geometryD6Chunk267Packet.geometry.vertices (geometryD6Chunk267Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

theorem geometryD6Chunk267_vertices_all : sliceLedger geometryD6Chunk267Packet.geometry.vertices (geometryD6Chunk267Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk267_vertices01, geometryD6Chunk267_vertices02, geometryD6Chunk267_vertices03] <;> decide

theorem geometryD6Chunk267_planes01 : sliceAll geometryD6Chunk267Packet.geometry.planes (fun G => G.check geometryD6Chunk267Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk267_planes02 : sliceAll geometryD6Chunk267Packet.geometry.planes (fun G => G.check geometryD6Chunk267Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk267_planes03 : sliceAll geometryD6Chunk267Packet.geometry.planes (fun G => G.check geometryD6Chunk267Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk267_planes04 : sliceAll geometryD6Chunk267Packet.geometry.planes (fun G => G.check geometryD6Chunk267Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk267_planes05 : sliceAll geometryD6Chunk267Packet.geometry.planes (fun G => G.check geometryD6Chunk267Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD6Chunk267_planes06 : sliceAll geometryD6Chunk267Packet.geometry.planes (fun G => G.check geometryD6Chunk267Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD6Chunk267_planes07 : sliceAll geometryD6Chunk267Packet.geometry.planes (fun G => G.check geometryD6Chunk267Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD6Chunk267_planes08 : sliceAll geometryD6Chunk267Packet.geometry.planes (fun G => G.check geometryD6Chunk267Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD6Chunk267_planes09 : sliceAll geometryD6Chunk267Packet.geometry.planes (fun G => G.check geometryD6Chunk267Packet.geometry) 32 3 = true := by
  decide +kernel

theorem geometryD6Chunk267_planes_all : sliceLedger geometryD6Chunk267Packet.geometry.planes (fun G => G.check geometryD6Chunk267Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk267_planes01, geometryD6Chunk267_planes02, geometryD6Chunk267_planes03, geometryD6Chunk267_planes04, geometryD6Chunk267_planes05, geometryD6Chunk267_planes06, geometryD6Chunk267_planes07, geometryD6Chunk267_planes08, geometryD6Chunk267_planes09] <;> decide

theorem geometryD6Chunk267_pairs01 : sliceAll (List.range geometryD6Chunk267Packet.geometry.faces.length) geometryD6Chunk267Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD6Chunk267_pairs02 : sliceAll (List.range geometryD6Chunk267Packet.geometry.faces.length) geometryD6Chunk267Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD6Chunk267_pairs03 : sliceAll (List.range geometryD6Chunk267Packet.geometry.faces.length) geometryD6Chunk267Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD6Chunk267_pairs04 : sliceAll (List.range geometryD6Chunk267Packet.geometry.faces.length) geometryD6Chunk267Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD6Chunk267_pairs05 : sliceAll (List.range geometryD6Chunk267Packet.geometry.faces.length) geometryD6Chunk267Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD6Chunk267_pairs06 : sliceAll (List.range geometryD6Chunk267Packet.geometry.faces.length) geometryD6Chunk267Packet.pairTests 25 4 = true := by
  decide +kernel

theorem geometryD6Chunk267_pairs_all : sliceLedger (List.range geometryD6Chunk267Packet.geometry.faces.length) geometryD6Chunk267Packet.pairTests 0 [5, 5, 5, 5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk267_pairs01, geometryD6Chunk267_pairs02, geometryD6Chunk267_pairs03, geometryD6Chunk267_pairs04, geometryD6Chunk267_pairs05, geometryD6Chunk267_pairs06] <;> decide

end Goldbach.DS6.Finite
