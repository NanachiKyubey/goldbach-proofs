import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part38EInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk190_misc : geometryD7Chunk190Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk190_vertices01 : sliceAll geometryD7Chunk190Packet.geometry.vertices (geometryD7Chunk190Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk190_vertices02 : sliceAll geometryD7Chunk190Packet.geometry.vertices (geometryD7Chunk190Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk190_vertices03 : sliceAll geometryD7Chunk190Packet.geometry.vertices (geometryD7Chunk190Packet.vertexTest compactGrid) 14 3 = true := by
  decide +kernel

theorem geometryD7Chunk190_vertices_all : sliceLedger geometryD7Chunk190Packet.geometry.vertices (geometryD7Chunk190Packet.vertexTest compactGrid) 0 [7, 7, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk190_vertices01, geometryD7Chunk190_vertices02, geometryD7Chunk190_vertices03] <;> decide

theorem geometryD7Chunk190_planes01 : sliceAll geometryD7Chunk190Packet.geometry.planes (fun G => G.check geometryD7Chunk190Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk190_planes02 : sliceAll geometryD7Chunk190Packet.geometry.planes (fun G => G.check geometryD7Chunk190Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk190_planes03 : sliceAll geometryD7Chunk190Packet.geometry.planes (fun G => G.check geometryD7Chunk190Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk190_planes04 : sliceAll geometryD7Chunk190Packet.geometry.planes (fun G => G.check geometryD7Chunk190Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk190_planes05 : sliceAll geometryD7Chunk190Packet.geometry.planes (fun G => G.check geometryD7Chunk190Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD7Chunk190_planes06 : sliceAll geometryD7Chunk190Packet.geometry.planes (fun G => G.check geometryD7Chunk190Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD7Chunk190_planes07 : sliceAll geometryD7Chunk190Packet.geometry.planes (fun G => G.check geometryD7Chunk190Packet.geometry) 24 2 = true := by
  decide +kernel

theorem geometryD7Chunk190_planes_all : sliceLedger geometryD7Chunk190Packet.geometry.planes (fun G => G.check geometryD7Chunk190Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk190_planes01, geometryD7Chunk190_planes02, geometryD7Chunk190_planes03, geometryD7Chunk190_planes04, geometryD7Chunk190_planes05, geometryD7Chunk190_planes06, geometryD7Chunk190_planes07] <;> decide

theorem geometryD7Chunk190_pairs01 : sliceAll (List.range geometryD7Chunk190Packet.geometry.faces.length) geometryD7Chunk190Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk190_pairs02 : sliceAll (List.range geometryD7Chunk190Packet.geometry.faces.length) geometryD7Chunk190Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk190_pairs03 : sliceAll (List.range geometryD7Chunk190Packet.geometry.faces.length) geometryD7Chunk190Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk190_pairs04 : sliceAll (List.range geometryD7Chunk190Packet.geometry.faces.length) geometryD7Chunk190Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD7Chunk190_pairs05 : sliceAll (List.range geometryD7Chunk190Packet.geometry.faces.length) geometryD7Chunk190Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD7Chunk190_pairs_all : sliceLedger (List.range geometryD7Chunk190Packet.geometry.faces.length) geometryD7Chunk190Packet.pairTests 0 [5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk190_pairs01, geometryD7Chunk190_pairs02, geometryD7Chunk190_pairs03, geometryD7Chunk190_pairs04, geometryD7Chunk190_pairs05] <;> decide

end Goldbach.DS6.Finite
