import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part27DInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk134_misc : geometryD7Chunk134Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk134_vertices01 : sliceAll geometryD7Chunk134Packet.geometry.vertices (geometryD7Chunk134Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk134_vertices02 : sliceAll geometryD7Chunk134Packet.geometry.vertices (geometryD7Chunk134Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk134_vertices03 : sliceAll geometryD7Chunk134Packet.geometry.vertices (geometryD7Chunk134Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

theorem geometryD7Chunk134_vertices04 : sliceAll geometryD7Chunk134Packet.geometry.vertices (geometryD7Chunk134Packet.vertexTest compactGrid) 21 4 = true := by
  decide +kernel

theorem geometryD7Chunk134_vertices_all : sliceLedger geometryD7Chunk134Packet.geometry.vertices (geometryD7Chunk134Packet.vertexTest compactGrid) 0 [7, 7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk134_vertices01, geometryD7Chunk134_vertices02, geometryD7Chunk134_vertices03, geometryD7Chunk134_vertices04] <;> decide

theorem geometryD7Chunk134_planes01 : sliceAll geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk134_planes02 : sliceAll geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk134_planes03 : sliceAll geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk134_planes04 : sliceAll geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk134_planes05 : sliceAll geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD7Chunk134_planes06 : sliceAll geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD7Chunk134_planes07 : sliceAll geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD7Chunk134_planes08 : sliceAll geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD7Chunk134_planes09 : sliceAll geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 32 4 = true := by
  decide +kernel

theorem geometryD7Chunk134_planes10 : sliceAll geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 36 4 = true := by
  decide +kernel

theorem geometryD7Chunk134_planes11 : sliceAll geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 40 4 = true := by
  decide +kernel

theorem geometryD7Chunk134_planes12 : sliceAll geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 44 3 = true := by
  decide +kernel

theorem geometryD7Chunk134_planes_all : sliceLedger geometryD7Chunk134Packet.geometry.planes (fun G => G.check geometryD7Chunk134Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk134_planes01, geometryD7Chunk134_planes02, geometryD7Chunk134_planes03, geometryD7Chunk134_planes04, geometryD7Chunk134_planes05, geometryD7Chunk134_planes06, geometryD7Chunk134_planes07, geometryD7Chunk134_planes08, geometryD7Chunk134_planes09, geometryD7Chunk134_planes10, geometryD7Chunk134_planes11, geometryD7Chunk134_planes12] <;> decide

theorem geometryD7Chunk134_pairs01 : sliceAll (List.range geometryD7Chunk134Packet.geometry.faces.length) geometryD7Chunk134Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk134_pairs02 : sliceAll (List.range geometryD7Chunk134Packet.geometry.faces.length) geometryD7Chunk134Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk134_pairs03 : sliceAll (List.range geometryD7Chunk134Packet.geometry.faces.length) geometryD7Chunk134Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk134_pairs04 : sliceAll (List.range geometryD7Chunk134Packet.geometry.faces.length) geometryD7Chunk134Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD7Chunk134_pairs05 : sliceAll (List.range geometryD7Chunk134Packet.geometry.faces.length) geometryD7Chunk134Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD7Chunk134_pairs06 : sliceAll (List.range geometryD7Chunk134Packet.geometry.faces.length) geometryD7Chunk134Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD7Chunk134_pairs07 : sliceAll (List.range geometryD7Chunk134Packet.geometry.faces.length) geometryD7Chunk134Packet.pairTests 30 5 = true := by
  decide +kernel

theorem geometryD7Chunk134_pairs08 : sliceAll (List.range geometryD7Chunk134Packet.geometry.faces.length) geometryD7Chunk134Packet.pairTests 35 5 = true := by
  decide +kernel

theorem geometryD7Chunk134_pairs09 : sliceAll (List.range geometryD7Chunk134Packet.geometry.faces.length) geometryD7Chunk134Packet.pairTests 40 5 = true := by
  decide +kernel

theorem geometryD7Chunk134_pairs10 : sliceAll (List.range geometryD7Chunk134Packet.geometry.faces.length) geometryD7Chunk134Packet.pairTests 45 5 = true := by
  decide +kernel

theorem geometryD7Chunk134_pairs11 : sliceAll (List.range geometryD7Chunk134Packet.geometry.faces.length) geometryD7Chunk134Packet.pairTests 50 4 = true := by
  decide +kernel

theorem geometryD7Chunk134_pairs_all : sliceLedger (List.range geometryD7Chunk134Packet.geometry.faces.length) geometryD7Chunk134Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk134_pairs01, geometryD7Chunk134_pairs02, geometryD7Chunk134_pairs03, geometryD7Chunk134_pairs04, geometryD7Chunk134_pairs05, geometryD7Chunk134_pairs06, geometryD7Chunk134_pairs07, geometryD7Chunk134_pairs08, geometryD7Chunk134_pairs09, geometryD7Chunk134_pairs10, geometryD7Chunk134_pairs11] <;> decide

end Goldbach.DS6.Finite
