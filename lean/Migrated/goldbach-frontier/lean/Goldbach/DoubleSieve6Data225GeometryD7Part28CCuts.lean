import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part28CInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk138_misc : geometryD7Chunk138Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk138_vertices01 : sliceAll geometryD7Chunk138Packet.geometry.vertices (geometryD7Chunk138Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk138_vertices02 : sliceAll geometryD7Chunk138Packet.geometry.vertices (geometryD7Chunk138Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk138_vertices03 : sliceAll geometryD7Chunk138Packet.geometry.vertices (geometryD7Chunk138Packet.vertexTest compactGrid) 14 6 = true := by
  decide +kernel

theorem geometryD7Chunk138_vertices_all : sliceLedger geometryD7Chunk138Packet.geometry.vertices (geometryD7Chunk138Packet.vertexTest compactGrid) 0 [7, 7, 6] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk138_vertices01, geometryD7Chunk138_vertices02, geometryD7Chunk138_vertices03] <;> decide

theorem geometryD7Chunk138_planes01 : sliceAll geometryD7Chunk138Packet.geometry.planes (fun G => G.check geometryD7Chunk138Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk138_planes02 : sliceAll geometryD7Chunk138Packet.geometry.planes (fun G => G.check geometryD7Chunk138Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk138_planes03 : sliceAll geometryD7Chunk138Packet.geometry.planes (fun G => G.check geometryD7Chunk138Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk138_planes04 : sliceAll geometryD7Chunk138Packet.geometry.planes (fun G => G.check geometryD7Chunk138Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk138_planes05 : sliceAll geometryD7Chunk138Packet.geometry.planes (fun G => G.check geometryD7Chunk138Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD7Chunk138_planes06 : sliceAll geometryD7Chunk138Packet.geometry.planes (fun G => G.check geometryD7Chunk138Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD7Chunk138_planes07 : sliceAll geometryD7Chunk138Packet.geometry.planes (fun G => G.check geometryD7Chunk138Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD7Chunk138_planes08 : sliceAll geometryD7Chunk138Packet.geometry.planes (fun G => G.check geometryD7Chunk138Packet.geometry) 28 1 = true := by
  decide +kernel

theorem geometryD7Chunk138_planes_all : sliceLedger geometryD7Chunk138Packet.geometry.planes (fun G => G.check geometryD7Chunk138Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk138_planes01, geometryD7Chunk138_planes02, geometryD7Chunk138_planes03, geometryD7Chunk138_planes04, geometryD7Chunk138_planes05, geometryD7Chunk138_planes06, geometryD7Chunk138_planes07, geometryD7Chunk138_planes08] <;> decide

theorem geometryD7Chunk138_pairs01 : sliceAll (List.range geometryD7Chunk138Packet.geometry.faces.length) geometryD7Chunk138Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk138_pairs02 : sliceAll (List.range geometryD7Chunk138Packet.geometry.faces.length) geometryD7Chunk138Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk138_pairs03 : sliceAll (List.range geometryD7Chunk138Packet.geometry.faces.length) geometryD7Chunk138Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk138_pairs04 : sliceAll (List.range geometryD7Chunk138Packet.geometry.faces.length) geometryD7Chunk138Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD7Chunk138_pairs05 : sliceAll (List.range geometryD7Chunk138Packet.geometry.faces.length) geometryD7Chunk138Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD7Chunk138_pairs06 : sliceAll (List.range geometryD7Chunk138Packet.geometry.faces.length) geometryD7Chunk138Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD7Chunk138_pairs07 : sliceAll (List.range geometryD7Chunk138Packet.geometry.faces.length) geometryD7Chunk138Packet.pairTests 30 5 = true := by
  decide +kernel

theorem geometryD7Chunk138_pairs08 : sliceAll (List.range geometryD7Chunk138Packet.geometry.faces.length) geometryD7Chunk138Packet.pairTests 35 5 = true := by
  decide +kernel

theorem geometryD7Chunk138_pairs09 : sliceAll (List.range geometryD7Chunk138Packet.geometry.faces.length) geometryD7Chunk138Packet.pairTests 40 1 = true := by
  decide +kernel

theorem geometryD7Chunk138_pairs_all : sliceLedger (List.range geometryD7Chunk138Packet.geometry.faces.length) geometryD7Chunk138Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk138_pairs01, geometryD7Chunk138_pairs02, geometryD7Chunk138_pairs03, geometryD7Chunk138_pairs04, geometryD7Chunk138_pairs05, geometryD7Chunk138_pairs06, geometryD7Chunk138_pairs07, geometryD7Chunk138_pairs08, geometryD7Chunk138_pairs09] <;> decide

end Goldbach.DS6.Finite
