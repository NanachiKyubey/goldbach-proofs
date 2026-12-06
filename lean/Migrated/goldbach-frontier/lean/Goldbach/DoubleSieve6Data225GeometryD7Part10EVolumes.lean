import Goldbach.DoubleSieve6ChambersChunks
import Goldbach.DoubleSieve6Data225GeometryD7Part10EInput

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem geometryD7Chunk050_rows01 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_rows02 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 4 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_rows03 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 8 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_rows04 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 12 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_rows05 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 16 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_rows06 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 20 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_rows07 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 24 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_rows08 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 28 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_rows09 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 32 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_rows10 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 36 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_rows11 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 40 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_rows12 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 44 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_rows13 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 48 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_rows14 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 52 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_rows15 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 56 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_rows16 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 60 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_rows17 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 64 4 = true := by
  decide +kernel

theorem geometryD7Chunk050_rows18 : sliceAll (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 68 3 = true := by
  decide +kernel

theorem geometryD7Chunk050_rows_all : sliceLedger (List.finRange geometryD7Chunk050Packet.masses.length) (geometryD7Chunk050Packet.massTest compactGrid [1, 2, 3, 4, 5]) 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, geometryD7Chunk050_rows01, geometryD7Chunk050_rows02, geometryD7Chunk050_rows03, geometryD7Chunk050_rows04, geometryD7Chunk050_rows05, geometryD7Chunk050_rows06, geometryD7Chunk050_rows07, geometryD7Chunk050_rows08, geometryD7Chunk050_rows09, geometryD7Chunk050_rows10, geometryD7Chunk050_rows11, geometryD7Chunk050_rows12, geometryD7Chunk050_rows13, geometryD7Chunk050_rows14, geometryD7Chunk050_rows15, geometryD7Chunk050_rows16, geometryD7Chunk050_rows17, geometryD7Chunk050_rows18] <;> decide

end Goldbach.DS6.Finite
