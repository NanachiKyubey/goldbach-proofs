import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part06CInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk028_rows01 : sliceAll (List.finRange geometryD7Chunk028Packet.masses.length) (geometryD7Chunk028Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk028_rows02 : sliceAll (List.finRange geometryD7Chunk028Packet.masses.length) (geometryD7Chunk028Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk028_rows03 : sliceAll (List.finRange geometryD7Chunk028Packet.masses.length) (geometryD7Chunk028Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk028_rows04 : sliceAll (List.finRange geometryD7Chunk028Packet.masses.length) (geometryD7Chunk028Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem geometryD7Chunk028_rows_all : sliceLedger (List.finRange geometryD7Chunk028Packet.masses.length) (geometryD7Chunk028Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk028_rows01, geometryD7Chunk028_rows02, geometryD7Chunk028_rows03, geometryD7Chunk028_rows04] <;> decide

end Goldbach.DS6.Finite
