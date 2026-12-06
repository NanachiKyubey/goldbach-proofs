import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part40DInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk199_rows01 : sliceAll (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk199_rows02 : sliceAll (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk199_rows03 : sliceAll (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk199_rows04 : sliceAll (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk199_rows05 : sliceAll (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

theorem geometryD6Chunk199_rows06 : sliceAll (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

theorem geometryD6Chunk199_rows07 : sliceAll (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

theorem geometryD6Chunk199_rows08 : sliceAll (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

theorem geometryD6Chunk199_rows09 : sliceAll (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

theorem geometryD6Chunk199_rows10 : sliceAll (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

theorem geometryD6Chunk199_rows11 : sliceAll (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

theorem geometryD6Chunk199_rows12 : sliceAll (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 44 1 = true := by
  decide +kernel

theorem geometryD6Chunk199_rows_all : sliceLedger (List.finRange geometryD6Chunk199Packet.masses.length) (geometryD6Chunk199Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk199_rows01, geometryD6Chunk199_rows02, geometryD6Chunk199_rows03, geometryD6Chunk199_rows04, geometryD6Chunk199_rows05, geometryD6Chunk199_rows06, geometryD6Chunk199_rows07, geometryD6Chunk199_rows08, geometryD6Chunk199_rows09, geometryD6Chunk199_rows10, geometryD6Chunk199_rows11, geometryD6Chunk199_rows12] <;> decide

end Goldbach.DS6.Finite
