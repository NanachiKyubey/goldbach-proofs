import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part41Input

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk201_rows01 : sliceAll (List.finRange geometryD6Chunk201Packet.masses.length) (geometryD6Chunk201Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk201_rows02 : sliceAll (List.finRange geometryD6Chunk201Packet.masses.length) (geometryD6Chunk201Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk201_rows03 : sliceAll (List.finRange geometryD6Chunk201Packet.masses.length) (geometryD6Chunk201Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk201_rows04 : sliceAll (List.finRange geometryD6Chunk201Packet.masses.length) (geometryD6Chunk201Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk201_rows05 : sliceAll (List.finRange geometryD6Chunk201Packet.masses.length) (geometryD6Chunk201Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

theorem geometryD6Chunk201_rows06 : sliceAll (List.finRange geometryD6Chunk201Packet.masses.length) (geometryD6Chunk201Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

theorem geometryD6Chunk201_rows07 : sliceAll (List.finRange geometryD6Chunk201Packet.masses.length) (geometryD6Chunk201Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

theorem geometryD6Chunk201_rows08 : sliceAll (List.finRange geometryD6Chunk201Packet.masses.length) (geometryD6Chunk201Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

theorem geometryD6Chunk201_rows09 : sliceAll (List.finRange geometryD6Chunk201Packet.masses.length) (geometryD6Chunk201Packet.massTest compactGrid [2, 3, 4, 5]) 32 2 = true := by
  decide +kernel

theorem geometryD6Chunk201_rows_all : sliceLedger (List.finRange geometryD6Chunk201Packet.masses.length) (geometryD6Chunk201Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk201_rows01, geometryD6Chunk201_rows02, geometryD6Chunk201_rows03, geometryD6Chunk201_rows04, geometryD6Chunk201_rows05, geometryD6Chunk201_rows06, geometryD6Chunk201_rows07, geometryD6Chunk201_rows08, geometryD6Chunk201_rows09] <;> decide

end Goldbach.DS6.Finite
