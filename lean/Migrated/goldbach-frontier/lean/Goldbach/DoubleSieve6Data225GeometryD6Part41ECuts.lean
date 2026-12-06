import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part41EInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk205_misc : geometryD6Chunk205Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD6Chunk205_vertices01 : sliceAll geometryD6Chunk205Packet.geometry.vertices (geometryD6Chunk205Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD6Chunk205_vertices02 : sliceAll geometryD6Chunk205Packet.geometry.vertices (geometryD6Chunk205Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD6Chunk205_vertices03 : sliceAll geometryD6Chunk205Packet.geometry.vertices (geometryD6Chunk205Packet.vertexTest compactGrid) 14 5 = true := by
  decide +kernel

theorem geometryD6Chunk205_vertices_all : sliceLedger geometryD6Chunk205Packet.geometry.vertices (geometryD6Chunk205Packet.vertexTest compactGrid) 0 [7, 7, 5] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk205_vertices01, geometryD6Chunk205_vertices02, geometryD6Chunk205_vertices03] <;> decide

theorem geometryD6Chunk205_planes01 : sliceAll geometryD6Chunk205Packet.geometry.planes (fun G => G.check geometryD6Chunk205Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk205_planes02 : sliceAll geometryD6Chunk205Packet.geometry.planes (fun G => G.check geometryD6Chunk205Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk205_planes03 : sliceAll geometryD6Chunk205Packet.geometry.planes (fun G => G.check geometryD6Chunk205Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk205_planes04 : sliceAll geometryD6Chunk205Packet.geometry.planes (fun G => G.check geometryD6Chunk205Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk205_planes05 : sliceAll geometryD6Chunk205Packet.geometry.planes (fun G => G.check geometryD6Chunk205Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD6Chunk205_planes06 : sliceAll geometryD6Chunk205Packet.geometry.planes (fun G => G.check geometryD6Chunk205Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD6Chunk205_planes07 : sliceAll geometryD6Chunk205Packet.geometry.planes (fun G => G.check geometryD6Chunk205Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD6Chunk205_planes08 : sliceAll geometryD6Chunk205Packet.geometry.planes (fun G => G.check geometryD6Chunk205Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD6Chunk205_planes09 : sliceAll geometryD6Chunk205Packet.geometry.planes (fun G => G.check geometryD6Chunk205Packet.geometry) 32 4 = true := by
  decide +kernel

theorem geometryD6Chunk205_planes10 : sliceAll geometryD6Chunk205Packet.geometry.planes (fun G => G.check geometryD6Chunk205Packet.geometry) 36 4 = true := by
  decide +kernel

theorem geometryD6Chunk205_planes11 : sliceAll geometryD6Chunk205Packet.geometry.planes (fun G => G.check geometryD6Chunk205Packet.geometry) 40 1 = true := by
  decide +kernel

theorem geometryD6Chunk205_planes_all : sliceLedger geometryD6Chunk205Packet.geometry.planes (fun G => G.check geometryD6Chunk205Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk205_planes01, geometryD6Chunk205_planes02, geometryD6Chunk205_planes03, geometryD6Chunk205_planes04, geometryD6Chunk205_planes05, geometryD6Chunk205_planes06, geometryD6Chunk205_planes07, geometryD6Chunk205_planes08, geometryD6Chunk205_planes09, geometryD6Chunk205_planes10, geometryD6Chunk205_planes11] <;> decide

theorem geometryD6Chunk205_pairs01 : sliceAll (List.range geometryD6Chunk205Packet.geometry.faces.length) geometryD6Chunk205Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD6Chunk205_pairs02 : sliceAll (List.range geometryD6Chunk205Packet.geometry.faces.length) geometryD6Chunk205Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD6Chunk205_pairs03 : sliceAll (List.range geometryD6Chunk205Packet.geometry.faces.length) geometryD6Chunk205Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD6Chunk205_pairs04 : sliceAll (List.range geometryD6Chunk205Packet.geometry.faces.length) geometryD6Chunk205Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD6Chunk205_pairs05 : sliceAll (List.range geometryD6Chunk205Packet.geometry.faces.length) geometryD6Chunk205Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD6Chunk205_pairs06 : sliceAll (List.range geometryD6Chunk205Packet.geometry.faces.length) geometryD6Chunk205Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD6Chunk205_pairs07 : sliceAll (List.range geometryD6Chunk205Packet.geometry.faces.length) geometryD6Chunk205Packet.pairTests 30 2 = true := by
  decide +kernel

theorem geometryD6Chunk205_pairs_all : sliceLedger (List.range geometryD6Chunk205Packet.geometry.faces.length) geometryD6Chunk205Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk205_pairs01, geometryD6Chunk205_pairs02, geometryD6Chunk205_pairs03, geometryD6Chunk205_pairs04, geometryD6Chunk205_pairs05, geometryD6Chunk205_pairs06, geometryD6Chunk205_pairs07] <;> decide

end Goldbach.DS6.Finite
