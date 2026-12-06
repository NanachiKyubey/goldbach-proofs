import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD6Part41DInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD6Chunk204_rows01 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_rows02 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_rows03 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_rows04 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_rows05 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_rows06 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_rows07 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_rows08 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_rows09 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_rows10 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_rows11 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_rows12 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 44 4 = true := by
  decide +kernel

theorem geometryD6Chunk204_rows13 : sliceAll (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 48 2 = true := by
  decide +kernel

theorem geometryD6Chunk204_rows_all : sliceLedger (List.finRange geometryD6Chunk204Packet.masses.length) (geometryD6Chunk204Packet.massTest compactGrid [2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD6Chunk204_rows01, geometryD6Chunk204_rows02, geometryD6Chunk204_rows03, geometryD6Chunk204_rows04, geometryD6Chunk204_rows05, geometryD6Chunk204_rows06, geometryD6Chunk204_rows07, geometryD6Chunk204_rows08, geometryD6Chunk204_rows09, geometryD6Chunk204_rows10, geometryD6Chunk204_rows11, geometryD6Chunk204_rows12, geometryD6Chunk204_rows13] <;> decide

end Goldbach.DS6.Finite
