import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part35EInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk175_misc : geometryD6Chunk175Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD6Chunk175_vertices01 : sliceAll geometryD6Chunk175Packet.geometry.vertices (geometryD6Chunk175Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD6Chunk175_vertices02 : sliceAll geometryD6Chunk175Packet.geometry.vertices (geometryD6Chunk175Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD6Chunk175_vertices03 : sliceAll geometryD6Chunk175Packet.geometry.vertices (geometryD6Chunk175Packet.vertexTest compactGrid) 14 6 = true := by
  decide +kernel

theorem geometryD6Chunk175_vertices_all : sliceLedger geometryD6Chunk175Packet.geometry.vertices (geometryD6Chunk175Packet.vertexTest compactGrid) 0 [7, 7, 6] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk175_vertices01, geometryD6Chunk175_vertices02, geometryD6Chunk175_vertices03] <;> decide

theorem geometryD6Chunk175_planes01 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk175_planes02 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk175_planes03 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk175_planes04 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk175_planes05 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD6Chunk175_planes06 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD6Chunk175_planes07 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD6Chunk175_planes08 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD6Chunk175_planes09 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 32 4 = true := by
  decide +kernel

theorem geometryD6Chunk175_planes10 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 36 4 = true := by
  decide +kernel

theorem geometryD6Chunk175_planes11 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 40 4 = true := by
  decide +kernel

theorem geometryD6Chunk175_planes12 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 44 4 = true := by
  decide +kernel

theorem geometryD6Chunk175_planes13 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 48 4 = true := by
  decide +kernel

theorem geometryD6Chunk175_planes14 : sliceAll geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 52 2 = true := by
  decide +kernel

theorem geometryD6Chunk175_planes_all : sliceLedger geometryD6Chunk175Packet.geometry.planes (fun G => G.check geometryD6Chunk175Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk175_planes01, geometryD6Chunk175_planes02, geometryD6Chunk175_planes03, geometryD6Chunk175_planes04, geometryD6Chunk175_planes05, geometryD6Chunk175_planes06, geometryD6Chunk175_planes07, geometryD6Chunk175_planes08, geometryD6Chunk175_planes09, geometryD6Chunk175_planes10, geometryD6Chunk175_planes11, geometryD6Chunk175_planes12, geometryD6Chunk175_planes13, geometryD6Chunk175_planes14] <;> decide

theorem geometryD6Chunk175_pairs01 : sliceAll (List.range geometryD6Chunk175Packet.geometry.faces.length) geometryD6Chunk175Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD6Chunk175_pairs02 : sliceAll (List.range geometryD6Chunk175Packet.geometry.faces.length) geometryD6Chunk175Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD6Chunk175_pairs03 : sliceAll (List.range geometryD6Chunk175Packet.geometry.faces.length) geometryD6Chunk175Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD6Chunk175_pairs04 : sliceAll (List.range geometryD6Chunk175Packet.geometry.faces.length) geometryD6Chunk175Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD6Chunk175_pairs05 : sliceAll (List.range geometryD6Chunk175Packet.geometry.faces.length) geometryD6Chunk175Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD6Chunk175_pairs06 : sliceAll (List.range geometryD6Chunk175Packet.geometry.faces.length) geometryD6Chunk175Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD6Chunk175_pairs07 : sliceAll (List.range geometryD6Chunk175Packet.geometry.faces.length) geometryD6Chunk175Packet.pairTests 30 5 = true := by
  decide +kernel

theorem geometryD6Chunk175_pairs08 : sliceAll (List.range geometryD6Chunk175Packet.geometry.faces.length) geometryD6Chunk175Packet.pairTests 35 5 = true := by
  decide +kernel

theorem geometryD6Chunk175_pairs09 : sliceAll (List.range geometryD6Chunk175Packet.geometry.faces.length) geometryD6Chunk175Packet.pairTests 40 1 = true := by
  decide +kernel

theorem geometryD6Chunk175_pairs_all : sliceLedger (List.range geometryD6Chunk175Packet.geometry.faces.length) geometryD6Chunk175Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk175_pairs01, geometryD6Chunk175_pairs02, geometryD6Chunk175_pairs03, geometryD6Chunk175_pairs04, geometryD6Chunk175_pairs05, geometryD6Chunk175_pairs06, geometryD6Chunk175_pairs07, geometryD6Chunk175_pairs08, geometryD6Chunk175_pairs09] <;> decide

end Goldbach.DS6.Finite
