import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part38BInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk187_rows01 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk187_rows02 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk187_rows03 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk187_rows04 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk187_rows05 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

theorem geometryD6Chunk187_rows06 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

theorem geometryD6Chunk187_rows07 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

theorem geometryD6Chunk187_rows08 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

theorem geometryD6Chunk187_rows09 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

theorem geometryD6Chunk187_rows10 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

theorem geometryD6Chunk187_rows11 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

theorem geometryD6Chunk187_rows12 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 44 4 = true := by
  decide +kernel

theorem geometryD6Chunk187_rows13 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 48 4 = true := by
  decide +kernel

theorem geometryD6Chunk187_rows14 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 52 4 = true := by
  decide +kernel

theorem geometryD6Chunk187_rows15 : sliceAll (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 56 2 = true := by
  decide +kernel

theorem geometryD6Chunk187_rows_all : sliceLedger (List.finRange geometryD6Chunk187Packet.masses.length) (geometryD6Chunk187Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk187_rows01, geometryD6Chunk187_rows02, geometryD6Chunk187_rows03, geometryD6Chunk187_rows04, geometryD6Chunk187_rows05, geometryD6Chunk187_rows06, geometryD6Chunk187_rows07, geometryD6Chunk187_rows08, geometryD6Chunk187_rows09, geometryD6Chunk187_rows10, geometryD6Chunk187_rows11, geometryD6Chunk187_rows12, geometryD6Chunk187_rows13, geometryD6Chunk187_rows14, geometryD6Chunk187_rows15] <;> decide

end Goldbach.DS6.Finite
