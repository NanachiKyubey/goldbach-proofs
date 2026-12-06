import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part15DInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk075_misc : geometryD6Chunk075Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD6Chunk075_vertices01 : sliceAll geometryD6Chunk075Packet.geometry.vertices (geometryD6Chunk075Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD6Chunk075_vertices02 : sliceAll geometryD6Chunk075Packet.geometry.vertices (geometryD6Chunk075Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD6Chunk075_vertices03 : sliceAll geometryD6Chunk075Packet.geometry.vertices (geometryD6Chunk075Packet.vertexTest compactGrid) 14 5 = true := by
  decide +kernel

theorem geometryD6Chunk075_vertices_all : sliceLedger geometryD6Chunk075Packet.geometry.vertices (geometryD6Chunk075Packet.vertexTest compactGrid) 0 [7, 7, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk075_vertices01, geometryD6Chunk075_vertices02, geometryD6Chunk075_vertices03] <;> decide

theorem geometryD6Chunk075_planes01 : sliceAll geometryD6Chunk075Packet.geometry.planes (fun G => G.check geometryD6Chunk075Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk075_planes02 : sliceAll geometryD6Chunk075Packet.geometry.planes (fun G => G.check geometryD6Chunk075Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk075_planes03 : sliceAll geometryD6Chunk075Packet.geometry.planes (fun G => G.check geometryD6Chunk075Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk075_planes04 : sliceAll geometryD6Chunk075Packet.geometry.planes (fun G => G.check geometryD6Chunk075Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk075_planes05 : sliceAll geometryD6Chunk075Packet.geometry.planes (fun G => G.check geometryD6Chunk075Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD6Chunk075_planes06 : sliceAll geometryD6Chunk075Packet.geometry.planes (fun G => G.check geometryD6Chunk075Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD6Chunk075_planes07 : sliceAll geometryD6Chunk075Packet.geometry.planes (fun G => G.check geometryD6Chunk075Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD6Chunk075_planes08 : sliceAll geometryD6Chunk075Packet.geometry.planes (fun G => G.check geometryD6Chunk075Packet.geometry) 28 2 = true := by
  decide +kernel

theorem geometryD6Chunk075_planes_all : sliceLedger geometryD6Chunk075Packet.geometry.planes (fun G => G.check geometryD6Chunk075Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk075_planes01, geometryD6Chunk075_planes02, geometryD6Chunk075_planes03, geometryD6Chunk075_planes04, geometryD6Chunk075_planes05, geometryD6Chunk075_planes06, geometryD6Chunk075_planes07, geometryD6Chunk075_planes08] <;> decide

theorem geometryD6Chunk075_pairs01 : sliceAll (List.range geometryD6Chunk075Packet.geometry.faces.length) geometryD6Chunk075Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD6Chunk075_pairs02 : sliceAll (List.range geometryD6Chunk075Packet.geometry.faces.length) geometryD6Chunk075Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD6Chunk075_pairs03 : sliceAll (List.range geometryD6Chunk075Packet.geometry.faces.length) geometryD6Chunk075Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD6Chunk075_pairs04 : sliceAll (List.range geometryD6Chunk075Packet.geometry.faces.length) geometryD6Chunk075Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD6Chunk075_pairs05 : sliceAll (List.range geometryD6Chunk075Packet.geometry.faces.length) geometryD6Chunk075Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD6Chunk075_pairs06 : sliceAll (List.range geometryD6Chunk075Packet.geometry.faces.length) geometryD6Chunk075Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD6Chunk075_pairs07 : sliceAll (List.range geometryD6Chunk075Packet.geometry.faces.length) geometryD6Chunk075Packet.pairTests 30 4 = true := by
  decide +kernel

theorem geometryD6Chunk075_pairs_all : sliceLedger (List.range geometryD6Chunk075Packet.geometry.faces.length) geometryD6Chunk075Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk075_pairs01, geometryD6Chunk075_pairs02, geometryD6Chunk075_pairs03, geometryD6Chunk075_pairs04, geometryD6Chunk075_pairs05, geometryD6Chunk075_pairs06, geometryD6Chunk075_pairs07] <;> decide

end Goldbach.DS6.Finite
