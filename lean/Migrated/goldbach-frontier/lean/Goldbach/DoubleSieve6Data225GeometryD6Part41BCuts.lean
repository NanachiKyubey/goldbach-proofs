import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part41BInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk202_misc : geometryD6Chunk202Packet.miscTest compactGrid = true := by decide +kernel

theorem geometryD6Chunk202_vertices01 : sliceAll geometryD6Chunk202Packet.geometry.vertices (geometryD6Chunk202Packet.vertexTest compactGrid) 0 7 = true := by
  decide +kernel

theorem geometryD6Chunk202_vertices02 : sliceAll geometryD6Chunk202Packet.geometry.vertices (geometryD6Chunk202Packet.vertexTest compactGrid) 7 7 = true := by
  decide +kernel

theorem geometryD6Chunk202_vertices03 : sliceAll geometryD6Chunk202Packet.geometry.vertices (geometryD6Chunk202Packet.vertexTest compactGrid) 14 6 = true := by
  decide +kernel

theorem geometryD6Chunk202_vertices_all : sliceLedger geometryD6Chunk202Packet.geometry.vertices (geometryD6Chunk202Packet.vertexTest compactGrid) 0 [7, 7, 6] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk202_vertices01, geometryD6Chunk202_vertices02, geometryD6Chunk202_vertices03] <;> decide

theorem geometryD6Chunk202_planes01 : sliceAll geometryD6Chunk202Packet.geometry.planes (fun G => G.check geometryD6Chunk202Packet.geometry) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk202_planes02 : sliceAll geometryD6Chunk202Packet.geometry.planes (fun G => G.check geometryD6Chunk202Packet.geometry) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk202_planes03 : sliceAll geometryD6Chunk202Packet.geometry.planes (fun G => G.check geometryD6Chunk202Packet.geometry) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk202_planes04 : sliceAll geometryD6Chunk202Packet.geometry.planes (fun G => G.check geometryD6Chunk202Packet.geometry) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk202_planes05 : sliceAll geometryD6Chunk202Packet.geometry.planes (fun G => G.check geometryD6Chunk202Packet.geometry) 16 4 = true := by
  decide +kernel

theorem geometryD6Chunk202_planes06 : sliceAll geometryD6Chunk202Packet.geometry.planes (fun G => G.check geometryD6Chunk202Packet.geometry) 20 4 = true := by
  decide +kernel

theorem geometryD6Chunk202_planes07 : sliceAll geometryD6Chunk202Packet.geometry.planes (fun G => G.check geometryD6Chunk202Packet.geometry) 24 4 = true := by
  decide +kernel

theorem geometryD6Chunk202_planes08 : sliceAll geometryD6Chunk202Packet.geometry.planes (fun G => G.check geometryD6Chunk202Packet.geometry) 28 4 = true := by
  decide +kernel

theorem geometryD6Chunk202_planes09 : sliceAll geometryD6Chunk202Packet.geometry.planes (fun G => G.check geometryD6Chunk202Packet.geometry) 32 4 = true := by
  decide +kernel

theorem geometryD6Chunk202_planes_all : sliceLedger geometryD6Chunk202Packet.geometry.planes (fun G => G.check geometryD6Chunk202Packet.geometry) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk202_planes01, geometryD6Chunk202_planes02, geometryD6Chunk202_planes03, geometryD6Chunk202_planes04, geometryD6Chunk202_planes05, geometryD6Chunk202_planes06, geometryD6Chunk202_planes07, geometryD6Chunk202_planes08, geometryD6Chunk202_planes09] <;> decide

theorem geometryD6Chunk202_pairs01 : sliceAll (List.range geometryD6Chunk202Packet.geometry.faces.length) geometryD6Chunk202Packet.pairTests 0 5 = true := by
  decide +kernel

theorem geometryD6Chunk202_pairs02 : sliceAll (List.range geometryD6Chunk202Packet.geometry.faces.length) geometryD6Chunk202Packet.pairTests 5 5 = true := by
  decide +kernel

theorem geometryD6Chunk202_pairs03 : sliceAll (List.range geometryD6Chunk202Packet.geometry.faces.length) geometryD6Chunk202Packet.pairTests 10 5 = true := by
  decide +kernel

theorem geometryD6Chunk202_pairs04 : sliceAll (List.range geometryD6Chunk202Packet.geometry.faces.length) geometryD6Chunk202Packet.pairTests 15 5 = true := by
  decide +kernel

theorem geometryD6Chunk202_pairs05 : sliceAll (List.range geometryD6Chunk202Packet.geometry.faces.length) geometryD6Chunk202Packet.pairTests 20 5 = true := by
  decide +kernel

theorem geometryD6Chunk202_pairs06 : sliceAll (List.range geometryD6Chunk202Packet.geometry.faces.length) geometryD6Chunk202Packet.pairTests 25 5 = true := by
  decide +kernel

theorem geometryD6Chunk202_pairs07 : sliceAll (List.range geometryD6Chunk202Packet.geometry.faces.length) geometryD6Chunk202Packet.pairTests 30 2 = true := by
  decide +kernel

theorem geometryD6Chunk202_pairs_all : sliceLedger (List.range geometryD6Chunk202Packet.geometry.faces.length) geometryD6Chunk202Packet.pairTests 0 [5, 5, 5, 5, 5, 5, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk202_pairs01, geometryD6Chunk202_pairs02, geometryD6Chunk202_pairs03, geometryD6Chunk202_pairs04, geometryD6Chunk202_pairs05, geometryD6Chunk202_pairs06, geometryD6Chunk202_pairs07] <;> decide

end Goldbach.DS6.Finite
