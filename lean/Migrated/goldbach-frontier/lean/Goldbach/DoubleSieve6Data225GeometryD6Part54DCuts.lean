import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part54DInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk269_misc : geometryD6Chunk269Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD6Chunk269_vertices01 : sliceAll geometryD6Chunk269Packet.geometry.vertices (geometryD6Chunk269Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD6Chunk269_vertices02 : sliceAll geometryD6Chunk269Packet.geometry.vertices (geometryD6Chunk269Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD6Chunk269_vertices03 : sliceAll geometryD6Chunk269Packet.geometry.vertices (geometryD6Chunk269Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

theorem geometryD6Chunk269_vertices04 : sliceAll geometryD6Chunk269Packet.geometry.vertices (geometryD6Chunk269Packet.vertexTest compactGrid) 21 1 = true := by
  decide +kernel

theorem geometryD6Chunk269_vertices_all : sliceLedger geometryD6Chunk269Packet.geometry.vertices (geometryD6Chunk269Packet.vertexTest compactGrid) 0 [7, 7, 7, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk269_vertices01, geometryD6Chunk269_vertices02, geometryD6Chunk269_vertices03, geometryD6Chunk269_vertices04] <;> decide

theorem geometryD6Chunk269_planes01 : sliceAll geometryD6Chunk269Packet.geometry.planes (fun G => G.check geometryD6Chunk269Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk269_planes02 : sliceAll geometryD6Chunk269Packet.geometry.planes (fun G => G.check geometryD6Chunk269Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk269_planes03 : sliceAll geometryD6Chunk269Packet.geometry.planes (fun G => G.check geometryD6Chunk269Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk269_planes04 : sliceAll geometryD6Chunk269Packet.geometry.planes (fun G => G.check geometryD6Chunk269Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk269_planes05 : sliceAll geometryD6Chunk269Packet.geometry.planes (fun G => G.check geometryD6Chunk269Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD6Chunk269_planes06 : sliceAll geometryD6Chunk269Packet.geometry.planes (fun G => G.check geometryD6Chunk269Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD6Chunk269_planes07 : sliceAll geometryD6Chunk269Packet.geometry.planes (fun G => G.check geometryD6Chunk269Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD6Chunk269_planes08 : sliceAll geometryD6Chunk269Packet.geometry.planes (fun G => G.check geometryD6Chunk269Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD6Chunk269_planes09 : sliceAll geometryD6Chunk269Packet.geometry.planes (fun G => G.check geometryD6Chunk269Packet.geometry) 32 4 = true := by
  decide +kernel

theorem geometryD6Chunk269_planes10 : sliceAll geometryD6Chunk269Packet.geometry.planes (fun G => G.check geometryD6Chunk269Packet.geometry) 36 4 = true := by
  decide +kernel

theorem geometryD6Chunk269_planes11 : sliceAll geometryD6Chunk269Packet.geometry.planes (fun G => G.check geometryD6Chunk269Packet.geometry) 40 3 = true := by
  decide +kernel

theorem geometryD6Chunk269_planes_all : sliceLedger geometryD6Chunk269Packet.geometry.planes (fun G => G.check geometryD6Chunk269Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk269_planes01, geometryD6Chunk269_planes02, geometryD6Chunk269_planes03, geometryD6Chunk269_planes04, geometryD6Chunk269_planes05, geometryD6Chunk269_planes06, geometryD6Chunk269_planes07, geometryD6Chunk269_planes08, geometryD6Chunk269_planes09, geometryD6Chunk269_planes10, geometryD6Chunk269_planes11] <;> decide

theorem geometryD6Chunk269_pairs01 : sliceAll (List.range geometryD6Chunk269Packet.geometry.faces.length) geometryD6Chunk269Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD6Chunk269_pairs02 : sliceAll (List.range geometryD6Chunk269Packet.geometry.faces.length) geometryD6Chunk269Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD6Chunk269_pairs03 : sliceAll (List.range geometryD6Chunk269Packet.geometry.faces.length) geometryD6Chunk269Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD6Chunk269_pairs04 : sliceAll (List.range geometryD6Chunk269Packet.geometry.faces.length) geometryD6Chunk269Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD6Chunk269_pairs05 : sliceAll (List.range geometryD6Chunk269Packet.geometry.faces.length) geometryD6Chunk269Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD6Chunk269_pairs06 : sliceAll (List.range geometryD6Chunk269Packet.geometry.faces.length) geometryD6Chunk269Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD6Chunk269_pairs07 : sliceAll (List.range geometryD6Chunk269Packet.geometry.faces.length) geometryD6Chunk269Packet.pairTests 30 5 = true := by
  decide +kernel

theorem geometryD6Chunk269_pairs08 : sliceAll (List.range geometryD6Chunk269Packet.geometry.faces.length) geometryD6Chunk269Packet.pairTests 35 2 = true := by
  decide +kernel

theorem geometryD6Chunk269_pairs_all : sliceLedger (List.range geometryD6Chunk269Packet.geometry.faces.length) geometryD6Chunk269Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk269_pairs01, geometryD6Chunk269_pairs02, geometryD6Chunk269_pairs03, geometryD6Chunk269_pairs04, geometryD6Chunk269_pairs05, geometryD6Chunk269_pairs06, geometryD6Chunk269_pairs07, geometryD6Chunk269_pairs08] <;> decide

end Goldbach.DS6.Finite
