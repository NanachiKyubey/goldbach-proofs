import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part32Input

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk156_rows01 : sliceAll (List.finRange geometryD7Chunk156Packet.masses.length) (geometryD7Chunk156Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk156_rows02 : sliceAll (List.finRange geometryD7Chunk156Packet.masses.length) (geometryD7Chunk156Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk156_rows03 : sliceAll (List.finRange geometryD7Chunk156Packet.masses.length) (geometryD7Chunk156Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 1 = true := by
  decide +kernel

theorem geometryD7Chunk156_rows_all : sliceLedger (List.finRange geometryD7Chunk156Packet.masses.length) (geometryD7Chunk156Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk156_rows01, geometryD7Chunk156_rows02, geometryD7Chunk156_rows03] <;> decide

end Goldbach.DS6.Finite
