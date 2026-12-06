import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part50CInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk250_misc : geometryD6Chunk250Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD6Chunk250_vertices01 : sliceAll geometryD6Chunk250Packet.geometry.vertices (geometryD6Chunk250Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD6Chunk250_vertices02 : sliceAll geometryD6Chunk250Packet.geometry.vertices (geometryD6Chunk250Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD6Chunk250_vertices03 : sliceAll geometryD6Chunk250Packet.geometry.vertices (geometryD6Chunk250Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

theorem geometryD6Chunk250_vertices_all : sliceLedger geometryD6Chunk250Packet.geometry.vertices (geometryD6Chunk250Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk250_vertices01, geometryD6Chunk250_vertices02, geometryD6Chunk250_vertices03] <;> decide

theorem geometryD6Chunk250_planes01 : sliceAll geometryD6Chunk250Packet.geometry.planes (fun G => G.check geometryD6Chunk250Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk250_planes02 : sliceAll geometryD6Chunk250Packet.geometry.planes (fun G => G.check geometryD6Chunk250Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk250_planes03 : sliceAll geometryD6Chunk250Packet.geometry.planes (fun G => G.check geometryD6Chunk250Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk250_planes04 : sliceAll geometryD6Chunk250Packet.geometry.planes (fun G => G.check geometryD6Chunk250Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk250_planes05 : sliceAll geometryD6Chunk250Packet.geometry.planes (fun G => G.check geometryD6Chunk250Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD6Chunk250_planes06 : sliceAll geometryD6Chunk250Packet.geometry.planes (fun G => G.check geometryD6Chunk250Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD6Chunk250_planes07 : sliceAll geometryD6Chunk250Packet.geometry.planes (fun G => G.check geometryD6Chunk250Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD6Chunk250_planes08 : sliceAll geometryD6Chunk250Packet.geometry.planes (fun G => G.check geometryD6Chunk250Packet.geometry) 28 1 = true := by
  decide +kernel

theorem geometryD6Chunk250_planes_all : sliceLedger geometryD6Chunk250Packet.geometry.planes (fun G => G.check geometryD6Chunk250Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk250_planes01, geometryD6Chunk250_planes02, geometryD6Chunk250_planes03, geometryD6Chunk250_planes04, geometryD6Chunk250_planes05, geometryD6Chunk250_planes06, geometryD6Chunk250_planes07, geometryD6Chunk250_planes08] <;> decide

theorem geometryD6Chunk250_pairs01 : sliceAll (List.range geometryD6Chunk250Packet.geometry.faces.length) geometryD6Chunk250Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD6Chunk250_pairs02 : sliceAll (List.range geometryD6Chunk250Packet.geometry.faces.length) geometryD6Chunk250Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD6Chunk250_pairs03 : sliceAll (List.range geometryD6Chunk250Packet.geometry.faces.length) geometryD6Chunk250Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD6Chunk250_pairs04 : sliceAll (List.range geometryD6Chunk250Packet.geometry.faces.length) geometryD6Chunk250Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD6Chunk250_pairs05 : sliceAll (List.range geometryD6Chunk250Packet.geometry.faces.length) geometryD6Chunk250Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD6Chunk250_pairs06 : sliceAll (List.range geometryD6Chunk250Packet.geometry.faces.length) geometryD6Chunk250Packet.pairTests 25 2 = true := by
  decide +kernel

theorem geometryD6Chunk250_pairs_all : sliceLedger (List.range geometryD6Chunk250Packet.geometry.faces.length) geometryD6Chunk250Packet.pairTests 0 [5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk250_pairs01, geometryD6Chunk250_pairs02, geometryD6Chunk250_pairs03, geometryD6Chunk250_pairs04, geometryD6Chunk250_pairs05, geometryD6Chunk250_pairs06] <;> decide

end Goldbach.DS6.Finite
