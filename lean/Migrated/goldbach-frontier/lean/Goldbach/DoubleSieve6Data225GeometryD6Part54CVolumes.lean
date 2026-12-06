import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part54CInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk268_rows01 : sliceAll (List.finRange geometryD6Chunk268Packet.masses.length) (geometryD6Chunk268Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk268_rows02 : sliceAll (List.finRange geometryD6Chunk268Packet.masses.length) (geometryD6Chunk268Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk268_rows03 : sliceAll (List.finRange geometryD6Chunk268Packet.masses.length) (geometryD6Chunk268Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk268_rows04 : sliceAll (List.finRange geometryD6Chunk268Packet.masses.length) (geometryD6Chunk268Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk268_rows05 : sliceAll (List.finRange geometryD6Chunk268Packet.masses.length) (geometryD6Chunk268Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

theorem geometryD6Chunk268_rows06 : sliceAll (List.finRange geometryD6Chunk268Packet.masses.length) (geometryD6Chunk268Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

theorem geometryD6Chunk268_rows07 : sliceAll (List.finRange geometryD6Chunk268Packet.masses.length) (geometryD6Chunk268Packet.massTest compactGrid [2, 3, 4, 5]) 24 1 = true := by
  decide +kernel

theorem geometryD6Chunk268_rows_all : sliceLedger (List.finRange geometryD6Chunk268Packet.masses.length) (geometryD6Chunk268Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk268_rows01, geometryD6Chunk268_rows02, geometryD6Chunk268_rows03, geometryD6Chunk268_rows04, geometryD6Chunk268_rows05, geometryD6Chunk268_rows06, geometryD6Chunk268_rows07] <;> decide

end Goldbach.DS6.Finite
