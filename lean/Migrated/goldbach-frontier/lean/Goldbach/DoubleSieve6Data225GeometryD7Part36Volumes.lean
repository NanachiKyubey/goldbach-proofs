import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part36Input

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk176_rows01 : sliceAll (List.finRange geometryD7Chunk176Packet.masses.length) (geometryD7Chunk176Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk176_rows02 : sliceAll (List.finRange geometryD7Chunk176Packet.masses.length) (geometryD7Chunk176Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk176_rows03 : sliceAll (List.finRange geometryD7Chunk176Packet.masses.length) (geometryD7Chunk176Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk176_rows04 : sliceAll (List.finRange geometryD7Chunk176Packet.masses.length) (geometryD7Chunk176Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk176_rows05 : sliceAll (List.finRange geometryD7Chunk176Packet.masses.length) (geometryD7Chunk176Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

theorem geometryD7Chunk176_rows06 : sliceAll (List.finRange geometryD7Chunk176Packet.masses.length) (geometryD7Chunk176Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

theorem geometryD7Chunk176_rows07 : sliceAll (List.finRange geometryD7Chunk176Packet.masses.length) (geometryD7Chunk176Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

theorem geometryD7Chunk176_rows08 : sliceAll (List.finRange geometryD7Chunk176Packet.masses.length) (geometryD7Chunk176Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

theorem geometryD7Chunk176_rows09 : sliceAll (List.finRange geometryD7Chunk176Packet.masses.length) (geometryD7Chunk176Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

theorem geometryD7Chunk176_rows10 : sliceAll (List.finRange geometryD7Chunk176Packet.masses.length) (geometryD7Chunk176Packet.massTest compactGrid [1, 2, 3, 4, 5]) 36 2 = true := by
  decide +kernel

theorem geometryD7Chunk176_rows_all : sliceLedger (List.finRange geometryD7Chunk176Packet.masses.length) (geometryD7Chunk176Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk176_rows01, geometryD7Chunk176_rows02, geometryD7Chunk176_rows03, geometryD7Chunk176_rows04, geometryD7Chunk176_rows05, geometryD7Chunk176_rows06, geometryD7Chunk176_rows07, geometryD7Chunk176_rows08, geometryD7Chunk176_rows09, geometryD7Chunk176_rows10] <;> decide

end Goldbach.DS6.Finite
