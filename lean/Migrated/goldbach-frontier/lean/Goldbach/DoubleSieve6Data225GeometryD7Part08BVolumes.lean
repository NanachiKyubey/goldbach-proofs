import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part08BInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk037_rows01 : sliceAll (List.finRange geometryD7Chunk037Packet.masses.length) (geometryD7Chunk037Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk037_rows02 : sliceAll (List.finRange geometryD7Chunk037Packet.masses.length) (geometryD7Chunk037Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk037_rows03 : sliceAll (List.finRange geometryD7Chunk037Packet.masses.length) (geometryD7Chunk037Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk037_rows_all : sliceLedger (List.finRange geometryD7Chunk037Packet.masses.length) (geometryD7Chunk037Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk037_rows01, geometryD7Chunk037_rows02, geometryD7Chunk037_rows03] <;> decide

end Goldbach.DS6.Finite
