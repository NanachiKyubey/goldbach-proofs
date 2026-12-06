import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part33Input

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk161_misc : geometryD7Chunk161Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk161_vertices01 : sliceAll geometryD7Chunk161Packet.geometry.vertices (geometryD7Chunk161Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk161_vertices02 : sliceAll geometryD7Chunk161Packet.geometry.vertices (geometryD7Chunk161Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk161_vertices03 : sliceAll geometryD7Chunk161Packet.geometry.vertices (geometryD7Chunk161Packet.vertexTest compactGrid) 14 6 = true := by
  decide +kernel

theorem geometryD7Chunk161_vertices_all : sliceLedger geometryD7Chunk161Packet.geometry.vertices (geometryD7Chunk161Packet.vertexTest compactGrid) 0 [7, 7, 6] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk161_vertices01, geometryD7Chunk161_vertices02, geometryD7Chunk161_vertices03] <;> decide

theorem geometryD7Chunk161_planes01 : sliceAll geometryD7Chunk161Packet.geometry.planes (fun G => G.check geometryD7Chunk161Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk161_planes02 : sliceAll geometryD7Chunk161Packet.geometry.planes (fun G => G.check geometryD7Chunk161Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk161_planes03 : sliceAll geometryD7Chunk161Packet.geometry.planes (fun G => G.check geometryD7Chunk161Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk161_planes04 : sliceAll geometryD7Chunk161Packet.geometry.planes (fun G => G.check geometryD7Chunk161Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk161_planes05 : sliceAll geometryD7Chunk161Packet.geometry.planes (fun G => G.check geometryD7Chunk161Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD7Chunk161_planes06 : sliceAll geometryD7Chunk161Packet.geometry.planes (fun G => G.check geometryD7Chunk161Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD7Chunk161_planes07 : sliceAll geometryD7Chunk161Packet.geometry.planes (fun G => G.check geometryD7Chunk161Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD7Chunk161_planes08 : sliceAll geometryD7Chunk161Packet.geometry.planes (fun G => G.check geometryD7Chunk161Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD7Chunk161_planes09 : sliceAll geometryD7Chunk161Packet.geometry.planes (fun G => G.check geometryD7Chunk161Packet.geometry) 32 4 = true := by
  decide +kernel

theorem geometryD7Chunk161_planes10 : sliceAll geometryD7Chunk161Packet.geometry.planes (fun G => G.check geometryD7Chunk161Packet.geometry) 36 4 = true := by
  decide +kernel

theorem geometryD7Chunk161_planes11 : sliceAll geometryD7Chunk161Packet.geometry.planes (fun G => G.check geometryD7Chunk161Packet.geometry) 40 2 = true := by
  decide +kernel

theorem geometryD7Chunk161_planes_all : sliceLedger geometryD7Chunk161Packet.geometry.planes (fun G => G.check geometryD7Chunk161Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk161_planes01, geometryD7Chunk161_planes02, geometryD7Chunk161_planes03, geometryD7Chunk161_planes04, geometryD7Chunk161_planes05, geometryD7Chunk161_planes06, geometryD7Chunk161_planes07, geometryD7Chunk161_planes08, geometryD7Chunk161_planes09, geometryD7Chunk161_planes10, geometryD7Chunk161_planes11] <;> decide

theorem geometryD7Chunk161_pairs01 : sliceAll (List.range geometryD7Chunk161Packet.geometry.faces.length) geometryD7Chunk161Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk161_pairs02 : sliceAll (List.range geometryD7Chunk161Packet.geometry.faces.length) geometryD7Chunk161Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk161_pairs03 : sliceAll (List.range geometryD7Chunk161Packet.geometry.faces.length) geometryD7Chunk161Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk161_pairs04 : sliceAll (List.range geometryD7Chunk161Packet.geometry.faces.length) geometryD7Chunk161Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD7Chunk161_pairs05 : sliceAll (List.range geometryD7Chunk161Packet.geometry.faces.length) geometryD7Chunk161Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD7Chunk161_pairs06 : sliceAll (List.range geometryD7Chunk161Packet.geometry.faces.length) geometryD7Chunk161Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD7Chunk161_pairs07 : sliceAll (List.range geometryD7Chunk161Packet.geometry.faces.length) geometryD7Chunk161Packet.pairTests 30 5 = true := by
  decide +kernel

theorem geometryD7Chunk161_pairs08 : sliceAll (List.range geometryD7Chunk161Packet.geometry.faces.length) geometryD7Chunk161Packet.pairTests 35 5 = true := by
  decide +kernel

theorem geometryD7Chunk161_pairs_all : sliceLedger (List.range geometryD7Chunk161Packet.geometry.faces.length) geometryD7Chunk161Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk161_pairs01, geometryD7Chunk161_pairs02, geometryD7Chunk161_pairs03, geometryD7Chunk161_pairs04, geometryD7Chunk161_pairs05, geometryD7Chunk161_pairs06, geometryD7Chunk161_pairs07, geometryD7Chunk161_pairs08] <;> decide

end Goldbach.DS6.Finite
