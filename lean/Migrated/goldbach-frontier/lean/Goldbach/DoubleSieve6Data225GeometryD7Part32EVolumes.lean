import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part32EInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk160_rows01 : sliceAll (List.finRange geometryD7Chunk160Packet.masses.length) (geometryD7Chunk160Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk160_rows02 : sliceAll (List.finRange geometryD7Chunk160Packet.masses.length) (geometryD7Chunk160Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk160_rows03 : sliceAll (List.finRange geometryD7Chunk160Packet.masses.length) (geometryD7Chunk160Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 2 = true := by
  decide +kernel

theorem geometryD7Chunk160_rows_all : sliceLedger (List.finRange geometryD7Chunk160Packet.masses.length) (geometryD7Chunk160Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk160_rows01, geometryD7Chunk160_rows02, geometryD7Chunk160_rows03] <;> decide

end Goldbach.DS6.Finite
