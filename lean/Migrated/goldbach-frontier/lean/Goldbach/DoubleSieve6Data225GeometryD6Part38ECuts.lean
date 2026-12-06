import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part38EInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk190_misc : geometryD6Chunk190Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD6Chunk190_vertices01 : sliceAll geometryD6Chunk190Packet.geometry.vertices (geometryD6Chunk190Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD6Chunk190_vertices02 : sliceAll geometryD6Chunk190Packet.geometry.vertices (geometryD6Chunk190Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD6Chunk190_vertices03 : sliceAll geometryD6Chunk190Packet.geometry.vertices (geometryD6Chunk190Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

theorem geometryD6Chunk190_vertices04 : sliceAll geometryD6Chunk190Packet.geometry.vertices (geometryD6Chunk190Packet.vertexTest compactGrid) 21 1 = true := by
  decide +kernel

theorem geometryD6Chunk190_vertices_all : sliceLedger geometryD6Chunk190Packet.geometry.vertices (geometryD6Chunk190Packet.vertexTest compactGrid) 0 [7, 7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk190_vertices01, geometryD6Chunk190_vertices02, geometryD6Chunk190_vertices03, geometryD6Chunk190_vertices04] <;> decide

theorem geometryD6Chunk190_planes01 : sliceAll geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk190_planes02 : sliceAll geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk190_planes03 : sliceAll geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk190_planes04 : sliceAll geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk190_planes05 : sliceAll geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD6Chunk190_planes06 : sliceAll geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD6Chunk190_planes07 : sliceAll geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD6Chunk190_planes08 : sliceAll geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD6Chunk190_planes09 : sliceAll geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 32 4 = true := by
  decide +kernel

theorem geometryD6Chunk190_planes10 : sliceAll geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 36 4 = true := by
  decide +kernel

theorem geometryD6Chunk190_planes11 : sliceAll geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 40 4 = true := by
  decide +kernel

theorem geometryD6Chunk190_planes12 : sliceAll geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 44 4 = true := by
  decide +kernel

theorem geometryD6Chunk190_planes_all : sliceLedger geometryD6Chunk190Packet.geometry.planes (fun G => G.check geometryD6Chunk190Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk190_planes01, geometryD6Chunk190_planes02, geometryD6Chunk190_planes03, geometryD6Chunk190_planes04, geometryD6Chunk190_planes05, geometryD6Chunk190_planes06, geometryD6Chunk190_planes07, geometryD6Chunk190_planes08, geometryD6Chunk190_planes09, geometryD6Chunk190_planes10, geometryD6Chunk190_planes11, geometryD6Chunk190_planes12] <;> decide

theorem geometryD6Chunk190_pairs01 : sliceAll (List.range geometryD6Chunk190Packet.geometry.faces.length) geometryD6Chunk190Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD6Chunk190_pairs02 : sliceAll (List.range geometryD6Chunk190Packet.geometry.faces.length) geometryD6Chunk190Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD6Chunk190_pairs03 : sliceAll (List.range geometryD6Chunk190Packet.geometry.faces.length) geometryD6Chunk190Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD6Chunk190_pairs04 : sliceAll (List.range geometryD6Chunk190Packet.geometry.faces.length) geometryD6Chunk190Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD6Chunk190_pairs05 : sliceAll (List.range geometryD6Chunk190Packet.geometry.faces.length) geometryD6Chunk190Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD6Chunk190_pairs06 : sliceAll (List.range geometryD6Chunk190Packet.geometry.faces.length) geometryD6Chunk190Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD6Chunk190_pairs07 : sliceAll (List.range geometryD6Chunk190Packet.geometry.faces.length) geometryD6Chunk190Packet.pairTests 30 5 = true := by
  decide +kernel

theorem geometryD6Chunk190_pairs08 : sliceAll (List.range geometryD6Chunk190Packet.geometry.faces.length) geometryD6Chunk190Packet.pairTests 35 5 = true := by
  decide +kernel

theorem geometryD6Chunk190_pairs09 : sliceAll (List.range geometryD6Chunk190Packet.geometry.faces.length) geometryD6Chunk190Packet.pairTests 40 5 = true := by
  decide +kernel

theorem geometryD6Chunk190_pairs10 : sliceAll (List.range geometryD6Chunk190Packet.geometry.faces.length) geometryD6Chunk190Packet.pairTests 45 5 = true := by
  decide +kernel

theorem geometryD6Chunk190_pairs11 : sliceAll (List.range geometryD6Chunk190Packet.geometry.faces.length) geometryD6Chunk190Packet.pairTests 50 5 = true := by
  decide +kernel

theorem geometryD6Chunk190_pairs_all : sliceLedger (List.range geometryD6Chunk190Packet.geometry.faces.length) geometryD6Chunk190Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk190_pairs01, geometryD6Chunk190_pairs02, geometryD6Chunk190_pairs03, geometryD6Chunk190_pairs04, geometryD6Chunk190_pairs05, geometryD6Chunk190_pairs06, geometryD6Chunk190_pairs07, geometryD6Chunk190_pairs08, geometryD6Chunk190_pairs09, geometryD6Chunk190_pairs10, geometryD6Chunk190_pairs11] <;> decide

end Goldbach.DS6.Finite
