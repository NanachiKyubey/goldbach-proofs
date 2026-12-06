import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part40DInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk199_misc : geometryD6Chunk199Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD6Chunk199_vertices01 : sliceAll geometryD6Chunk199Packet.geometry.vertices (geometryD6Chunk199Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD6Chunk199_vertices02 : sliceAll geometryD6Chunk199Packet.geometry.vertices (geometryD6Chunk199Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD6Chunk199_vertices03 : sliceAll geometryD6Chunk199Packet.geometry.vertices (geometryD6Chunk199Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

theorem geometryD6Chunk199_vertices_all : sliceLedger geometryD6Chunk199Packet.geometry.vertices (geometryD6Chunk199Packet.vertexTest compactGrid) 0 [7, 7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk199_vertices01, geometryD6Chunk199_vertices02, geometryD6Chunk199_vertices03] <;> decide

theorem geometryD6Chunk199_planes01 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk199_planes02 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk199_planes03 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk199_planes04 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk199_planes05 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD6Chunk199_planes06 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD6Chunk199_planes07 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD6Chunk199_planes08 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD6Chunk199_planes09 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 32 4 = true := by
  decide +kernel

theorem geometryD6Chunk199_planes10 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 36 4 = true := by
  decide +kernel

theorem geometryD6Chunk199_planes11 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 40 4 = true := by
  decide +kernel

theorem geometryD6Chunk199_planes12 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 44 4 = true := by
  decide +kernel

theorem geometryD6Chunk199_planes13 : sliceAll geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 48 3 = true := by
  decide +kernel

theorem geometryD6Chunk199_planes_all : sliceLedger geometryD6Chunk199Packet.geometry.planes (fun G => G.check geometryD6Chunk199Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk199_planes01, geometryD6Chunk199_planes02, geometryD6Chunk199_planes03, geometryD6Chunk199_planes04, geometryD6Chunk199_planes05, geometryD6Chunk199_planes06, geometryD6Chunk199_planes07, geometryD6Chunk199_planes08, geometryD6Chunk199_planes09, geometryD6Chunk199_planes10, geometryD6Chunk199_planes11, geometryD6Chunk199_planes12, geometryD6Chunk199_planes13] <;> decide

theorem geometryD6Chunk199_pairs01 : sliceAll (List.range geometryD6Chunk199Packet.geometry.faces.length) geometryD6Chunk199Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD6Chunk199_pairs02 : sliceAll (List.range geometryD6Chunk199Packet.geometry.faces.length) geometryD6Chunk199Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD6Chunk199_pairs03 : sliceAll (List.range geometryD6Chunk199Packet.geometry.faces.length) geometryD6Chunk199Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD6Chunk199_pairs04 : sliceAll (List.range geometryD6Chunk199Packet.geometry.faces.length) geometryD6Chunk199Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD6Chunk199_pairs05 : sliceAll (List.range geometryD6Chunk199Packet.geometry.faces.length) geometryD6Chunk199Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD6Chunk199_pairs06 : sliceAll (List.range geometryD6Chunk199Packet.geometry.faces.length) geometryD6Chunk199Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD6Chunk199_pairs07 : sliceAll (List.range geometryD6Chunk199Packet.geometry.faces.length) geometryD6Chunk199Packet.pairTests 30 5 = true := by
  decide +kernel

theorem geometryD6Chunk199_pairs08 : sliceAll (List.range geometryD6Chunk199Packet.geometry.faces.length) geometryD6Chunk199Packet.pairTests 35 5 = true := by
  decide +kernel

theorem geometryD6Chunk199_pairs09 : sliceAll (List.range geometryD6Chunk199Packet.geometry.faces.length) geometryD6Chunk199Packet.pairTests 40 5 = true := by
  decide +kernel

theorem geometryD6Chunk199_pairs_all : sliceLedger (List.range geometryD6Chunk199Packet.geometry.faces.length) geometryD6Chunk199Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk199_pairs01, geometryD6Chunk199_pairs02, geometryD6Chunk199_pairs03, geometryD6Chunk199_pairs04, geometryD6Chunk199_pairs05, geometryD6Chunk199_pairs06, geometryD6Chunk199_pairs07, geometryD6Chunk199_pairs08, geometryD6Chunk199_pairs09] <;> decide

end Goldbach.DS6.Finite
