import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part35DInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk174_misc : geometryD6Chunk174Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD6Chunk174_vertices01 : sliceAll geometryD6Chunk174Packet.geometry.vertices (geometryD6Chunk174Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD6Chunk174_vertices02 : sliceAll geometryD6Chunk174Packet.geometry.vertices (geometryD6Chunk174Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD6Chunk174_vertices03 : sliceAll geometryD6Chunk174Packet.geometry.vertices (geometryD6Chunk174Packet.vertexTest compactGrid) 14 5 = true := by
  decide +kernel

theorem geometryD6Chunk174_vertices_all : sliceLedger geometryD6Chunk174Packet.geometry.vertices (geometryD6Chunk174Packet.vertexTest compactGrid) 0 [7, 7, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk174_vertices01, geometryD6Chunk174_vertices02, geometryD6Chunk174_vertices03] <;> decide

theorem geometryD6Chunk174_planes01 : sliceAll geometryD6Chunk174Packet.geometry.planes (fun G => G.check geometryD6Chunk174Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk174_planes02 : sliceAll geometryD6Chunk174Packet.geometry.planes (fun G => G.check geometryD6Chunk174Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk174_planes03 : sliceAll geometryD6Chunk174Packet.geometry.planes (fun G => G.check geometryD6Chunk174Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk174_planes04 : sliceAll geometryD6Chunk174Packet.geometry.planes (fun G => G.check geometryD6Chunk174Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk174_planes05 : sliceAll geometryD6Chunk174Packet.geometry.planes (fun G => G.check geometryD6Chunk174Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD6Chunk174_planes06 : sliceAll geometryD6Chunk174Packet.geometry.planes (fun G => G.check geometryD6Chunk174Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD6Chunk174_planes07 : sliceAll geometryD6Chunk174Packet.geometry.planes (fun G => G.check geometryD6Chunk174Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD6Chunk174_planes08 : sliceAll geometryD6Chunk174Packet.geometry.planes (fun G => G.check geometryD6Chunk174Packet.geometry) 28 2 = true := by
  decide +kernel

theorem geometryD6Chunk174_planes_all : sliceLedger geometryD6Chunk174Packet.geometry.planes (fun G => G.check geometryD6Chunk174Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk174_planes01, geometryD6Chunk174_planes02, geometryD6Chunk174_planes03, geometryD6Chunk174_planes04, geometryD6Chunk174_planes05, geometryD6Chunk174_planes06, geometryD6Chunk174_planes07, geometryD6Chunk174_planes08] <;> decide

theorem geometryD6Chunk174_pairs01 : sliceAll (List.range geometryD6Chunk174Packet.geometry.faces.length) geometryD6Chunk174Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD6Chunk174_pairs02 : sliceAll (List.range geometryD6Chunk174Packet.geometry.faces.length) geometryD6Chunk174Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD6Chunk174_pairs03 : sliceAll (List.range geometryD6Chunk174Packet.geometry.faces.length) geometryD6Chunk174Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD6Chunk174_pairs04 : sliceAll (List.range geometryD6Chunk174Packet.geometry.faces.length) geometryD6Chunk174Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD6Chunk174_pairs05 : sliceAll (List.range geometryD6Chunk174Packet.geometry.faces.length) geometryD6Chunk174Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD6Chunk174_pairs06 : sliceAll (List.range geometryD6Chunk174Packet.geometry.faces.length) geometryD6Chunk174Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD6Chunk174_pairs07 : sliceAll (List.range geometryD6Chunk174Packet.geometry.faces.length) geometryD6Chunk174Packet.pairTests 30 5 = true := by
  decide +kernel

theorem geometryD6Chunk174_pairs_all : sliceLedger (List.range geometryD6Chunk174Packet.geometry.faces.length) geometryD6Chunk174Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk174_pairs01, geometryD6Chunk174_pairs02, geometryD6Chunk174_pairs03, geometryD6Chunk174_pairs04, geometryD6Chunk174_pairs05, geometryD6Chunk174_pairs06, geometryD6Chunk174_pairs07] <;> decide

end Goldbach.DS6.Finite
