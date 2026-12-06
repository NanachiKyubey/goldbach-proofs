import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part11CInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk053_misc : geometryD7Chunk053Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD7Chunk053_vertices01 : sliceAll geometryD7Chunk053Packet.geometry.vertices (geometryD7Chunk053Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD7Chunk053_vertices02 : sliceAll geometryD7Chunk053Packet.geometry.vertices (geometryD7Chunk053Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD7Chunk053_vertices03 : sliceAll geometryD7Chunk053Packet.geometry.vertices (geometryD7Chunk053Packet.vertexTest compactGrid) 14 7 = true := by
  decide +kernel

theorem geometryD7Chunk053_vertices_all : sliceLedger geometryD7Chunk053Packet.geometry.vertices (geometryD7Chunk053Packet.vertexTest compactGrid) 0 [7, 7, 7] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk053_vertices01, geometryD7Chunk053_vertices02, geometryD7Chunk053_vertices03] <;> decide

theorem geometryD7Chunk053_planes01 : sliceAll geometryD7Chunk053Packet.geometry.planes (fun G => G.check geometryD7Chunk053Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk053_planes02 : sliceAll geometryD7Chunk053Packet.geometry.planes (fun G => G.check geometryD7Chunk053Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk053_planes03 : sliceAll geometryD7Chunk053Packet.geometry.planes (fun G => G.check geometryD7Chunk053Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk053_planes04 : sliceAll geometryD7Chunk053Packet.geometry.planes (fun G => G.check geometryD7Chunk053Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk053_planes05 : sliceAll geometryD7Chunk053Packet.geometry.planes (fun G => G.check geometryD7Chunk053Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD7Chunk053_planes06 : sliceAll geometryD7Chunk053Packet.geometry.planes (fun G => G.check geometryD7Chunk053Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD7Chunk053_planes07 : sliceAll geometryD7Chunk053Packet.geometry.planes (fun G => G.check geometryD7Chunk053Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD7Chunk053_planes08 : sliceAll geometryD7Chunk053Packet.geometry.planes (fun G => G.check geometryD7Chunk053Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD7Chunk053_planes09 : sliceAll geometryD7Chunk053Packet.geometry.planes (fun G => G.check geometryD7Chunk053Packet.geometry) 32 2 = true := by
  decide +kernel

theorem geometryD7Chunk053_planes_all : sliceLedger geometryD7Chunk053Packet.geometry.planes (fun G => G.check geometryD7Chunk053Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk053_planes01, geometryD7Chunk053_planes02, geometryD7Chunk053_planes03, geometryD7Chunk053_planes04, geometryD7Chunk053_planes05, geometryD7Chunk053_planes06, geometryD7Chunk053_planes07, geometryD7Chunk053_planes08, geometryD7Chunk053_planes09] <;> decide

theorem geometryD7Chunk053_pairs01 : sliceAll (List.range geometryD7Chunk053Packet.geometry.faces.length) geometryD7Chunk053Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD7Chunk053_pairs02 : sliceAll (List.range geometryD7Chunk053Packet.geometry.faces.length) geometryD7Chunk053Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD7Chunk053_pairs03 : sliceAll (List.range geometryD7Chunk053Packet.geometry.faces.length) geometryD7Chunk053Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD7Chunk053_pairs04 : sliceAll (List.range geometryD7Chunk053Packet.geometry.faces.length) geometryD7Chunk053Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD7Chunk053_pairs05 : sliceAll (List.range geometryD7Chunk053Packet.geometry.faces.length) geometryD7Chunk053Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD7Chunk053_pairs06 : sliceAll (List.range geometryD7Chunk053Packet.geometry.faces.length) geometryD7Chunk053Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD7Chunk053_pairs07 : sliceAll (List.range geometryD7Chunk053Packet.geometry.faces.length) geometryD7Chunk053Packet.pairTests 30 5 = true := by
  decide +kernel

theorem geometryD7Chunk053_pairs08 : sliceAll (List.range geometryD7Chunk053Packet.geometry.faces.length) geometryD7Chunk053Packet.pairTests 35 5 = true := by
  decide +kernel

theorem geometryD7Chunk053_pairs09 : sliceAll (List.range geometryD7Chunk053Packet.geometry.faces.length) geometryD7Chunk053Packet.pairTests 40 5 = true := by
  decide +kernel

theorem geometryD7Chunk053_pairs10 : sliceAll (List.range geometryD7Chunk053Packet.geometry.faces.length) geometryD7Chunk053Packet.pairTests 45 5 = true := by
  decide +kernel

theorem geometryD7Chunk053_pairs_all : sliceLedger (List.range geometryD7Chunk053Packet.geometry.faces.length) geometryD7Chunk053Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk053_pairs01, geometryD7Chunk053_pairs02, geometryD7Chunk053_pairs03, geometryD7Chunk053_pairs04, geometryD7Chunk053_pairs05, geometryD7Chunk053_pairs06, geometryD7Chunk053_pairs07, geometryD7Chunk053_pairs08, geometryD7Chunk053_pairs09, geometryD7Chunk053_pairs10] <;> decide

end Goldbach.DS6.Finite
