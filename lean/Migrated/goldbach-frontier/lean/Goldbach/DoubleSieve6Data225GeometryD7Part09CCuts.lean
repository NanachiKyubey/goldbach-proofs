import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part09CInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk043_misc : geometryD7Chunk043Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk043_vertices01 : sliceAll geometryD7Chunk043Packet.geometry.vertices (geometryD7Chunk043Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk043_vertices02 : sliceAll geometryD7Chunk043Packet.geometry.vertices (geometryD7Chunk043Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk043_vertices03 : sliceAll geometryD7Chunk043Packet.geometry.vertices (geometryD7Chunk043Packet.vertexTest compactGrid) 14 4 = true := by
  decide +kernel

theorem geometryD7Chunk043_vertices_all : sliceLedger geometryD7Chunk043Packet.geometry.vertices (geometryD7Chunk043Packet.vertexTest compactGrid) 0 [7, 7, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk043_vertices01, geometryD7Chunk043_vertices02, geometryD7Chunk043_vertices03] <;> decide

theorem geometryD7Chunk043_planes01 : sliceAll geometryD7Chunk043Packet.geometry.planes (fun G => G.check geometryD7Chunk043Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk043_planes02 : sliceAll geometryD7Chunk043Packet.geometry.planes (fun G => G.check geometryD7Chunk043Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk043_planes03 : sliceAll geometryD7Chunk043Packet.geometry.planes (fun G => G.check geometryD7Chunk043Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk043_planes04 : sliceAll geometryD7Chunk043Packet.geometry.planes (fun G => G.check geometryD7Chunk043Packet.geometry) 12 1 = true := by
  decide +kernel

theorem geometryD7Chunk043_planes_all : sliceLedger geometryD7Chunk043Packet.geometry.planes (fun G => G.check geometryD7Chunk043Packet.geometry) 0 [4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk043_planes01, geometryD7Chunk043_planes02, geometryD7Chunk043_planes03, geometryD7Chunk043_planes04] <;> decide

theorem geometryD7Chunk043_pairs01 : sliceAll (List.range geometryD7Chunk043Packet.geometry.faces.length) geometryD7Chunk043Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk043_pairs02 : sliceAll (List.range geometryD7Chunk043Packet.geometry.faces.length) geometryD7Chunk043Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk043_pairs03 : sliceAll (List.range geometryD7Chunk043Packet.geometry.faces.length) geometryD7Chunk043Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk043_pairs04 : sliceAll (List.range geometryD7Chunk043Packet.geometry.faces.length) geometryD7Chunk043Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD7Chunk043_pairs05 : sliceAll (List.range geometryD7Chunk043Packet.geometry.faces.length) geometryD7Chunk043Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD7Chunk043_pairs06 : sliceAll (List.range geometryD7Chunk043Packet.geometry.faces.length) geometryD7Chunk043Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD7Chunk043_pairs_all : sliceLedger (List.range geometryD7Chunk043Packet.geometry.faces.length) geometryD7Chunk043Packet.pairTests 0 [5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk043_pairs01, geometryD7Chunk043_pairs02, geometryD7Chunk043_pairs03, geometryD7Chunk043_pairs04, geometryD7Chunk043_pairs05, geometryD7Chunk043_pairs06] <;> decide

end Goldbach.DS6.Finite
