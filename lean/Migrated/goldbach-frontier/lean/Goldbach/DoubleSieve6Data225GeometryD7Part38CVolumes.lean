import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part38CInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk188_rows01 : sliceAll (List.finRange geometryD7Chunk188Packet.masses.length) (geometryD7Chunk188Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk188_rows02 : sliceAll (List.finRange geometryD7Chunk188Packet.masses.length) (geometryD7Chunk188Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk188_rows03 : sliceAll (List.finRange geometryD7Chunk188Packet.masses.length) (geometryD7Chunk188Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk188_rows04 : sliceAll (List.finRange geometryD7Chunk188Packet.masses.length) (geometryD7Chunk188Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk188_rows05 : sliceAll (List.finRange geometryD7Chunk188Packet.masses.length) (geometryD7Chunk188Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 3 = true := by
  decide +kernel

theorem geometryD7Chunk188_rows_all : sliceLedger (List.finRange geometryD7Chunk188Packet.masses.length) (geometryD7Chunk188Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk188_rows01, geometryD7Chunk188_rows02, geometryD7Chunk188_rows03, geometryD7Chunk188_rows04, geometryD7Chunk188_rows05] <;> decide

end Goldbach.DS6.Finite
