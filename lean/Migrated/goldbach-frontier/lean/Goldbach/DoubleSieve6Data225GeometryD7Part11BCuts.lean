import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part11BInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk052_misc : geometryD7Chunk052Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk052_vertices01 : sliceAll geometryD7Chunk052Packet.geometry.vertices (geometryD7Chunk052Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk052_vertices02 : sliceAll geometryD7Chunk052Packet.geometry.vertices (geometryD7Chunk052Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk052_vertices03 : sliceAll geometryD7Chunk052Packet.geometry.vertices (geometryD7Chunk052Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

theorem geometryD7Chunk052_vertices04 : sliceAll geometryD7Chunk052Packet.geometry.vertices (geometryD7Chunk052Packet.vertexTest compactGrid) 21 2 = true := by
  decide +kernel

theorem geometryD7Chunk052_vertices_all : sliceLedger geometryD7Chunk052Packet.geometry.vertices (geometryD7Chunk052Packet.vertexTest compactGrid) 0 [7, 7, 7, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk052_vertices01, geometryD7Chunk052_vertices02, geometryD7Chunk052_vertices03, geometryD7Chunk052_vertices04] <;> decide

theorem geometryD7Chunk052_planes01 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk052_planes02 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk052_planes03 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk052_planes04 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk052_planes05 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD7Chunk052_planes06 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD7Chunk052_planes07 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD7Chunk052_planes08 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD7Chunk052_planes09 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 32 4 = true := by
  decide +kernel

theorem geometryD7Chunk052_planes10 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 36 4 = true := by
  decide +kernel

theorem geometryD7Chunk052_planes11 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 40 4 = true := by
  decide +kernel

theorem geometryD7Chunk052_planes12 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 44 4 = true := by
  decide +kernel

theorem geometryD7Chunk052_planes13 : sliceAll geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 48 2 = true := by
  decide +kernel

theorem geometryD7Chunk052_planes_all : sliceLedger geometryD7Chunk052Packet.geometry.planes (fun G => G.check geometryD7Chunk052Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk052_planes01, geometryD7Chunk052_planes02, geometryD7Chunk052_planes03, geometryD7Chunk052_planes04, geometryD7Chunk052_planes05, geometryD7Chunk052_planes06, geometryD7Chunk052_planes07, geometryD7Chunk052_planes08, geometryD7Chunk052_planes09, geometryD7Chunk052_planes10, geometryD7Chunk052_planes11, geometryD7Chunk052_planes12, geometryD7Chunk052_planes13] <;> decide

theorem geometryD7Chunk052_pairs01 : sliceAll (List.range geometryD7Chunk052Packet.geometry.faces.length) geometryD7Chunk052Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk052_pairs02 : sliceAll (List.range geometryD7Chunk052Packet.geometry.faces.length) geometryD7Chunk052Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk052_pairs03 : sliceAll (List.range geometryD7Chunk052Packet.geometry.faces.length) geometryD7Chunk052Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk052_pairs04 : sliceAll (List.range geometryD7Chunk052Packet.geometry.faces.length) geometryD7Chunk052Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD7Chunk052_pairs05 : sliceAll (List.range geometryD7Chunk052Packet.geometry.faces.length) geometryD7Chunk052Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD7Chunk052_pairs06 : sliceAll (List.range geometryD7Chunk052Packet.geometry.faces.length) geometryD7Chunk052Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD7Chunk052_pairs07 : sliceAll (List.range geometryD7Chunk052Packet.geometry.faces.length) geometryD7Chunk052Packet.pairTests 30 5 = true := by
  decide +kernel

theorem geometryD7Chunk052_pairs08 : sliceAll (List.range geometryD7Chunk052Packet.geometry.faces.length) geometryD7Chunk052Packet.pairTests 35 5 = true := by
  decide +kernel

theorem geometryD7Chunk052_pairs09 : sliceAll (List.range geometryD7Chunk052Packet.geometry.faces.length) geometryD7Chunk052Packet.pairTests 40 5 = true := by
  decide +kernel

theorem geometryD7Chunk052_pairs10 : sliceAll (List.range geometryD7Chunk052Packet.geometry.faces.length) geometryD7Chunk052Packet.pairTests 45 5 = true := by
  decide +kernel

theorem geometryD7Chunk052_pairs11 : sliceAll (List.range geometryD7Chunk052Packet.geometry.faces.length) geometryD7Chunk052Packet.pairTests 50 3 = true := by
  decide +kernel

theorem geometryD7Chunk052_pairs_all : sliceLedger (List.range geometryD7Chunk052Packet.geometry.faces.length) geometryD7Chunk052Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk052_pairs01, geometryD7Chunk052_pairs02, geometryD7Chunk052_pairs03, geometryD7Chunk052_pairs04, geometryD7Chunk052_pairs05, geometryD7Chunk052_pairs06, geometryD7Chunk052_pairs07, geometryD7Chunk052_pairs08, geometryD7Chunk052_pairs09, geometryD7Chunk052_pairs10, geometryD7Chunk052_pairs11] <;> decide

end Goldbach.DS6.Finite
