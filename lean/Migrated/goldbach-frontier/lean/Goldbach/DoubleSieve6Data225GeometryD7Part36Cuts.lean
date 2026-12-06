import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part36Input

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk176_misc : geometryD7Chunk176Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk176_vertices01 : sliceAll geometryD7Chunk176Packet.geometry.vertices (geometryD7Chunk176Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk176_vertices02 : sliceAll geometryD7Chunk176Packet.geometry.vertices (geometryD7Chunk176Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk176_vertices03 : sliceAll geometryD7Chunk176Packet.geometry.vertices (geometryD7Chunk176Packet.vertexTest compactGrid) 14 5 = true := by
  decide +kernel

theorem geometryD7Chunk176_vertices_all : sliceLedger geometryD7Chunk176Packet.geometry.vertices (geometryD7Chunk176Packet.vertexTest compactGrid) 0 [7, 7, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk176_vertices01, geometryD7Chunk176_vertices02, geometryD7Chunk176_vertices03] <;> decide

theorem geometryD7Chunk176_planes01 : sliceAll geometryD7Chunk176Packet.geometry.planes (fun G => G.check geometryD7Chunk176Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk176_planes02 : sliceAll geometryD7Chunk176Packet.geometry.planes (fun G => G.check geometryD7Chunk176Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk176_planes03 : sliceAll geometryD7Chunk176Packet.geometry.planes (fun G => G.check geometryD7Chunk176Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk176_planes04 : sliceAll geometryD7Chunk176Packet.geometry.planes (fun G => G.check geometryD7Chunk176Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk176_planes05 : sliceAll geometryD7Chunk176Packet.geometry.planes (fun G => G.check geometryD7Chunk176Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD7Chunk176_planes06 : sliceAll geometryD7Chunk176Packet.geometry.planes (fun G => G.check geometryD7Chunk176Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD7Chunk176_planes07 : sliceAll geometryD7Chunk176Packet.geometry.planes (fun G => G.check geometryD7Chunk176Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD7Chunk176_planes08 : sliceAll geometryD7Chunk176Packet.geometry.planes (fun G => G.check geometryD7Chunk176Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD7Chunk176_planes09 : sliceAll geometryD7Chunk176Packet.geometry.planes (fun G => G.check geometryD7Chunk176Packet.geometry) 32 4 = true := by
  decide +kernel

theorem geometryD7Chunk176_planes10 : sliceAll geometryD7Chunk176Packet.geometry.planes (fun G => G.check geometryD7Chunk176Packet.geometry) 36 4 = true := by
  decide +kernel

theorem geometryD7Chunk176_planes11 : sliceAll geometryD7Chunk176Packet.geometry.planes (fun G => G.check geometryD7Chunk176Packet.geometry) 40 4 = true := by
  decide +kernel

theorem geometryD7Chunk176_planes_all : sliceLedger geometryD7Chunk176Packet.geometry.planes (fun G => G.check geometryD7Chunk176Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk176_planes01, geometryD7Chunk176_planes02, geometryD7Chunk176_planes03, geometryD7Chunk176_planes04, geometryD7Chunk176_planes05, geometryD7Chunk176_planes06, geometryD7Chunk176_planes07, geometryD7Chunk176_planes08, geometryD7Chunk176_planes09, geometryD7Chunk176_planes10, geometryD7Chunk176_planes11] <;> decide

theorem geometryD7Chunk176_pairs01 : sliceAll (List.range geometryD7Chunk176Packet.geometry.faces.length) geometryD7Chunk176Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk176_pairs02 : sliceAll (List.range geometryD7Chunk176Packet.geometry.faces.length) geometryD7Chunk176Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk176_pairs03 : sliceAll (List.range geometryD7Chunk176Packet.geometry.faces.length) geometryD7Chunk176Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk176_pairs04 : sliceAll (List.range geometryD7Chunk176Packet.geometry.faces.length) geometryD7Chunk176Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD7Chunk176_pairs05 : sliceAll (List.range geometryD7Chunk176Packet.geometry.faces.length) geometryD7Chunk176Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD7Chunk176_pairs06 : sliceAll (List.range geometryD7Chunk176Packet.geometry.faces.length) geometryD7Chunk176Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD7Chunk176_pairs07 : sliceAll (List.range geometryD7Chunk176Packet.geometry.faces.length) geometryD7Chunk176Packet.pairTests 30 5 = true := by
  decide +kernel

theorem geometryD7Chunk176_pairs08 : sliceAll (List.range geometryD7Chunk176Packet.geometry.faces.length) geometryD7Chunk176Packet.pairTests 35 3 = true := by
  decide +kernel

theorem geometryD7Chunk176_pairs_all : sliceLedger (List.range geometryD7Chunk176Packet.geometry.faces.length) geometryD7Chunk176Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk176_pairs01, geometryD7Chunk176_pairs02, geometryD7Chunk176_pairs03, geometryD7Chunk176_pairs04, geometryD7Chunk176_pairs05, geometryD7Chunk176_pairs06, geometryD7Chunk176_pairs07, geometryD7Chunk176_pairs08] <;> decide

end Goldbach.DS6.Finite
