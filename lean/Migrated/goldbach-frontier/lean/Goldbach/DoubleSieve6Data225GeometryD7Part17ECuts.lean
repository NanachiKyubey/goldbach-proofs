import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part17EInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk085_misc : geometryD7Chunk085Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk085_vertices01 : sliceAll geometryD7Chunk085Packet.geometry.vertices (geometryD7Chunk085Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk085_vertices02 : sliceAll geometryD7Chunk085Packet.geometry.vertices (geometryD7Chunk085Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk085_vertices03 : sliceAll geometryD7Chunk085Packet.geometry.vertices (geometryD7Chunk085Packet.vertexTest compactGrid) 14 5 = true := by
  decide +kernel

theorem geometryD7Chunk085_vertices_all : sliceLedger geometryD7Chunk085Packet.geometry.vertices (geometryD7Chunk085Packet.vertexTest compactGrid) 0 [7, 7, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk085_vertices01, geometryD7Chunk085_vertices02, geometryD7Chunk085_vertices03] <;> decide

theorem geometryD7Chunk085_planes01 : sliceAll geometryD7Chunk085Packet.geometry.planes (fun G => G.check geometryD7Chunk085Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk085_planes02 : sliceAll geometryD7Chunk085Packet.geometry.planes (fun G => G.check geometryD7Chunk085Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk085_planes03 : sliceAll geometryD7Chunk085Packet.geometry.planes (fun G => G.check geometryD7Chunk085Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk085_planes04 : sliceAll geometryD7Chunk085Packet.geometry.planes (fun G => G.check geometryD7Chunk085Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk085_planes05 : sliceAll geometryD7Chunk085Packet.geometry.planes (fun G => G.check geometryD7Chunk085Packet.geometry) 16 1 = true := by
  decide +kernel

theorem geometryD7Chunk085_planes_all : sliceLedger geometryD7Chunk085Packet.geometry.planes (fun G => G.check geometryD7Chunk085Packet.geometry) 0 [4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk085_planes01, geometryD7Chunk085_planes02, geometryD7Chunk085_planes03, geometryD7Chunk085_planes04, geometryD7Chunk085_planes05] <;> decide

theorem geometryD7Chunk085_pairs01 : sliceAll (List.range geometryD7Chunk085Packet.geometry.faces.length) geometryD7Chunk085Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk085_pairs02 : sliceAll (List.range geometryD7Chunk085Packet.geometry.faces.length) geometryD7Chunk085Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk085_pairs03 : sliceAll (List.range geometryD7Chunk085Packet.geometry.faces.length) geometryD7Chunk085Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk085_pairs04 : sliceAll (List.range geometryD7Chunk085Packet.geometry.faces.length) geometryD7Chunk085Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD7Chunk085_pairs05 : sliceAll (List.range geometryD7Chunk085Packet.geometry.faces.length) geometryD7Chunk085Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD7Chunk085_pairs06 : sliceAll (List.range geometryD7Chunk085Packet.geometry.faces.length) geometryD7Chunk085Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD7Chunk085_pairs07 : sliceAll (List.range geometryD7Chunk085Packet.geometry.faces.length) geometryD7Chunk085Packet.pairTests 30 5 = true := by
  decide +kernel

theorem geometryD7Chunk085_pairs_all : sliceLedger (List.range geometryD7Chunk085Packet.geometry.faces.length) geometryD7Chunk085Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk085_pairs01, geometryD7Chunk085_pairs02, geometryD7Chunk085_pairs03, geometryD7Chunk085_pairs04, geometryD7Chunk085_pairs05, geometryD7Chunk085_pairs06, geometryD7Chunk085_pairs07] <;> decide

end Goldbach.DS6.Finite
