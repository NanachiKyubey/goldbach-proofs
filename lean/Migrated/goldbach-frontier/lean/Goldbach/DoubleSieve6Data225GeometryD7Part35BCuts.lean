import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part35BInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk172_misc : geometryD7Chunk172Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk172_vertices01 : sliceAll geometryD7Chunk172Packet.geometry.vertices (geometryD7Chunk172Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk172_vertices02 : sliceAll geometryD7Chunk172Packet.geometry.vertices (geometryD7Chunk172Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk172_vertices03 : sliceAll geometryD7Chunk172Packet.geometry.vertices (geometryD7Chunk172Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

theorem geometryD7Chunk172_vertices04 : sliceAll geometryD7Chunk172Packet.geometry.vertices (geometryD7Chunk172Packet.vertexTest compactGrid) 21 2 = true := by
  decide +kernel

theorem geometryD7Chunk172_vertices_all : sliceLedger geometryD7Chunk172Packet.geometry.vertices (geometryD7Chunk172Packet.vertexTest compactGrid) 0 [7, 7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk172_vertices01, geometryD7Chunk172_vertices02, geometryD7Chunk172_vertices03, geometryD7Chunk172_vertices04] <;> decide

theorem geometryD7Chunk172_planes01 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk172_planes02 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk172_planes03 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk172_planes04 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk172_planes05 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD7Chunk172_planes06 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD7Chunk172_planes07 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD7Chunk172_planes08 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD7Chunk172_planes09 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 32 4 = true := by
  decide +kernel

theorem geometryD7Chunk172_planes10 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 36 4 = true := by
  decide +kernel

theorem geometryD7Chunk172_planes11 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 40 4 = true := by
  decide +kernel

theorem geometryD7Chunk172_planes12 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 44 4 = true := by
  decide +kernel

theorem geometryD7Chunk172_planes13 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 48 4 = true := by
  decide +kernel

theorem geometryD7Chunk172_planes14 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 52 4 = true := by
  decide +kernel

theorem geometryD7Chunk172_planes15 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 56 4 = true := by
  decide +kernel

theorem geometryD7Chunk172_planes16 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 60 4 = true := by
  decide +kernel

theorem geometryD7Chunk172_planes17 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 64 4 = true := by
  decide +kernel

theorem geometryD7Chunk172_planes18 : sliceAll geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 68 1 = true := by
  decide +kernel

theorem geometryD7Chunk172_planes_all : sliceLedger geometryD7Chunk172Packet.geometry.planes (fun G => G.check geometryD7Chunk172Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk172_planes01, geometryD7Chunk172_planes02, geometryD7Chunk172_planes03, geometryD7Chunk172_planes04, geometryD7Chunk172_planes05, geometryD7Chunk172_planes06, geometryD7Chunk172_planes07, geometryD7Chunk172_planes08, geometryD7Chunk172_planes09, geometryD7Chunk172_planes10, geometryD7Chunk172_planes11, geometryD7Chunk172_planes12, geometryD7Chunk172_planes13, geometryD7Chunk172_planes14, geometryD7Chunk172_planes15, geometryD7Chunk172_planes16, geometryD7Chunk172_planes17, geometryD7Chunk172_planes18] <;> decide

theorem geometryD7Chunk172_pairs01 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk172_pairs02 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk172_pairs03 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk172_pairs04 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD7Chunk172_pairs05 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD7Chunk172_pairs06 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD7Chunk172_pairs07 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 30 5 = true := by
  decide +kernel

theorem geometryD7Chunk172_pairs08 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 35 5 = true := by
  decide +kernel

theorem geometryD7Chunk172_pairs09 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 40 5 = true := by
  decide +kernel

theorem geometryD7Chunk172_pairs10 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 45 5 = true := by
  decide +kernel

theorem geometryD7Chunk172_pairs11 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 50 5 = true := by
  decide +kernel

theorem geometryD7Chunk172_pairs12 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 55 5 = true := by
  decide +kernel

theorem geometryD7Chunk172_pairs13 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 60 5 = true := by
  decide +kernel

theorem geometryD7Chunk172_pairs14 : sliceAll (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 65 2 = true := by
  decide +kernel

theorem geometryD7Chunk172_pairs_all : sliceLedger (List.range geometryD7Chunk172Packet.geometry.faces.length) geometryD7Chunk172Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk172_pairs01, geometryD7Chunk172_pairs02, geometryD7Chunk172_pairs03, geometryD7Chunk172_pairs04, geometryD7Chunk172_pairs05, geometryD7Chunk172_pairs06, geometryD7Chunk172_pairs07, geometryD7Chunk172_pairs08, geometryD7Chunk172_pairs09, geometryD7Chunk172_pairs10, geometryD7Chunk172_pairs11, geometryD7Chunk172_pairs12, geometryD7Chunk172_pairs13, geometryD7Chunk172_pairs14] <;> decide

end Goldbach.DS6.Finite
