import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part33BInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk162_rows01 : sliceAll (List.finRange geometryD7Chunk162Packet.masses.length) (geometryD7Chunk162Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk162_rows02 : sliceAll (List.finRange geometryD7Chunk162Packet.masses.length) (geometryD7Chunk162Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk162_rows03 : sliceAll (List.finRange geometryD7Chunk162Packet.masses.length) (geometryD7Chunk162Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk162_rows04 : sliceAll (List.finRange geometryD7Chunk162Packet.masses.length) (geometryD7Chunk162Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk162_rows05 : sliceAll (List.finRange geometryD7Chunk162Packet.masses.length) (geometryD7Chunk162Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

theorem geometryD7Chunk162_rows06 : sliceAll (List.finRange geometryD7Chunk162Packet.masses.length) (geometryD7Chunk162Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

theorem geometryD7Chunk162_rows07 : sliceAll (List.finRange geometryD7Chunk162Packet.masses.length) (geometryD7Chunk162Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

theorem geometryD7Chunk162_rows08 : sliceAll (List.finRange geometryD7Chunk162Packet.masses.length) (geometryD7Chunk162Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 2 = true := by
  decide +kernel

theorem geometryD7Chunk162_rows_all : sliceLedger (List.finRange geometryD7Chunk162Packet.masses.length) (geometryD7Chunk162Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk162_rows01, geometryD7Chunk162_rows02, geometryD7Chunk162_rows03, geometryD7Chunk162_rows04, geometryD7Chunk162_rows05, geometryD7Chunk162_rows06, geometryD7Chunk162_rows07, geometryD7Chunk162_rows08] <;> decide

end Goldbach.DS6.Finite
