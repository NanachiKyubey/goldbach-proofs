import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part006
import Goldbach.DoubleSieve7Data150MassD6Part007
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0034Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9528, 11504, 12144, 12464, 12872, 13488], 20⟩, [⟨![456, 604, 604, 604, 660, 672], 1⟩, ⟨![468, 600, 600, 600, 660, 672], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![464, 600, 600, 600, 660, 676], 1⟩, ⟨![1368, 1808, 1808, 1808, 1980, 2028], 3⟩, ⟨![456, 574, 574, 660, 660, 676], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![1540, 1808, 1808, 1808, 1808, 2028], 3⟩, ⟨![456, 576, 576, 660, 660, 672], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![512, 604, 604, 604, 604, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 3, 4, 5], ![0, 9, 8, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 11, 4, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 14, 15, 7, 5], ![0, 13, 14, 15, 12, 5], ![0, 13, 14, 6, 7, 5], ![0, 13, 14, 6, 4, 5], ![0, 13, 14, 11, 12, 5], ![0, 13, 14, 11, 4, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 12, 5], ![0, 13, 10, 11, 4, 5]], [
      ⟨⟨![⟨39, 0⟩, ⟨38, 0⟩, ⟨40, 0⟩, ⟨39, 0⟩, ⟨36, 0⟩], ⟨112212, 0⟩⟩, [0, 8], [1, 2, 9, 10]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 38⟩, ⟨0, 38⟩, ⟨0, 41⟩, ⟨0, 36⟩], ⟨0, 112212⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 8, 9, 10, 11, 13, 14], [4, 5, 6, 7, 12, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨28548, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 12⟩], ⟨0, 37404⟩⟩, [1, 9, 13], [2, 10, 14]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 45⟩], ⟨0, 47484⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨15, 0⟩, ⟨14, 0⟩], ⟨42052, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 47484⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨15828, 0⟩⟩, [6, 15, 18], [7, 16, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨14, 0⟩, ⟨16, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨28548, 0⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 9516⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 42⟩], ⟨0, 126156⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 42⟩, ⟨0, 44⟩, ⟨0, 43⟩, ⟨0, 42⟩], ⟨0, 126156⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 0, 9, 9, 9, 9, 9, 9, 2, 2, 2], [4, 9, 9, 9, 9, 9, 9, 2, 2, 2], [9, 9, 9, 9, 9, 9, 2, 2, 2], [2, 10, 10, 11, 11, 12, 12, 12], [10, 10, 11, 11, 12, 12, 12], [4, 2, 2, 12, 12, 12], [2, 2, 12, 12, 12], [8, 12, 12, 12], [12, 12, 12], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0036 w150MassD6Chunk0036_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0036 w150MassD6Chunk0036_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0036 w150MassD6Chunk0036_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0036 w150MassD6Chunk0036_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0036 w150MassD6Chunk0036_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0036 w150MassD6Chunk0036_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0036 w150MassD6Chunk0036_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0036 w150MassD6Chunk0036_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0036 w150MassD6Chunk0036_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0036 w150MassD6Chunk0036_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0036 w150MassD6Chunk0036_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0037 w150MassD6Chunk0037_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0037 w150MassD6Chunk0037_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0037 w150MassD6Chunk0037_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0037 w150MassD6Chunk0037_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0037 w150MassD6Chunk0037_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0037 w150MassD6Chunk0037_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0037 w150MassD6Chunk0037_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722716428517437488827203644562851062598785603846755261381124698980003190034109825024⟩

theorem w150D6Packet0034_misc : w150D6Packet0034Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0034_vertices01 : sliceAll w150D6Packet0034Packet.geometry.vertices (fastVertexTest w150D6Packet0034Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0034_vertices02 : sliceAll w150D6Packet0034Packet.geometry.vertices (fastVertexTest w150D6Packet0034Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0034_vertices03 : sliceAll w150D6Packet0034Packet.geometry.vertices (fastVertexTest w150D6Packet0034Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0034_vertices04 : sliceAll w150D6Packet0034Packet.geometry.vertices (fastVertexTest w150D6Packet0034Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0034_vertices_all : sliceLedger w150D6Packet0034Packet.geometry.vertices (fastVertexTest w150D6Packet0034Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0034_vertices01, w150D6Packet0034_vertices02, w150D6Packet0034_vertices03, w150D6Packet0034_vertices04] <;> decide

theorem w150D6Packet0034_vertices_all_standard : sliceLedger w150D6Packet0034Packet.geometry.vertices (w150D6Packet0034Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0034_vertices_all

theorem w150D6Packet0034_planes01 : sliceAll w150D6Packet0034Packet.geometry.planes (fun G => G.check w150D6Packet0034Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0034_planes02 : sliceAll w150D6Packet0034Packet.geometry.planes (fun G => G.check w150D6Packet0034Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0034_planes03 : sliceAll w150D6Packet0034Packet.geometry.planes (fun G => G.check w150D6Packet0034Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0034_planes04 : sliceAll w150D6Packet0034Packet.geometry.planes (fun G => G.check w150D6Packet0034Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0034_planes05 : sliceAll w150D6Packet0034Packet.geometry.planes (fun G => G.check w150D6Packet0034Packet.geometry) 12 1 = true := by
  decide +kernel

theorem w150D6Packet0034_planes_all : sliceLedger w150D6Packet0034Packet.geometry.planes (fun G => G.check w150D6Packet0034Packet.geometry) 0 [3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0034_planes01, w150D6Packet0034_planes02, w150D6Packet0034_planes03, w150D6Packet0034_planes04, w150D6Packet0034_planes05] <;> decide

theorem w150D6Packet0034_pairs01 : sliceAll (List.range w150D6Packet0034Packet.geometry.faces.length) w150D6Packet0034Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0034_pairs02 : sliceAll (List.range w150D6Packet0034Packet.geometry.faces.length) w150D6Packet0034Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0034_pairs03 : sliceAll (List.range w150D6Packet0034Packet.geometry.faces.length) w150D6Packet0034Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0034_pairs04 : sliceAll (List.range w150D6Packet0034Packet.geometry.faces.length) w150D6Packet0034Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0034_pairs05 : sliceAll (List.range w150D6Packet0034Packet.geometry.faces.length) w150D6Packet0034Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0034_pairs_all : sliceLedger (List.range w150D6Packet0034Packet.geometry.faces.length) w150D6Packet0034Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0034_pairs01, w150D6Packet0034_pairs02, w150D6Packet0034_pairs03, w150D6Packet0034_pairs04, w150D6Packet0034_pairs05] <;> decide

theorem w150D6Packet0034_volumes01 : sliceAll (List.finRange w150D6Packet0034Packet.masses.length) (w150D6Packet0034Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0034_volumes02 : sliceAll (List.finRange w150D6Packet0034Packet.masses.length) (w150D6Packet0034Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0034_volumes03 : sliceAll (List.finRange w150D6Packet0034Packet.masses.length) (w150D6Packet0034Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0034_volumes04 : sliceAll (List.finRange w150D6Packet0034Packet.masses.length) (w150D6Packet0034Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0034_volumes05 : sliceAll (List.finRange w150D6Packet0034Packet.masses.length) (w150D6Packet0034Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0034_volumes06 : sliceAll (List.finRange w150D6Packet0034Packet.masses.length) (w150D6Packet0034Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0034_volumes07 : sliceAll (List.finRange w150D6Packet0034Packet.masses.length) (w150D6Packet0034Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0034_volumes_all : sliceLedger (List.finRange w150D6Packet0034Packet.masses.length) (w150D6Packet0034Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0034_volumes01, w150D6Packet0034_volumes02, w150D6Packet0034_volumes03, w150D6Packet0034_volumes04, w150D6Packet0034_volumes05, w150D6Packet0034_volumes06, w150D6Packet0034_volumes07] <;> decide

def w150D6Packet0034 : List (ChamberPacket 5) := [w150D6Packet0034Packet]

theorem w150D6Packet0034_checked : w150D6Packet0034.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0034_misc w150D6Packet0034_vertices_all_standard w150D6Packet0034_planes_all w150D6Packet0034_pairs_all w150D6Packet0034_volumes_all, rfl⟩

theorem w150D6Packet0034_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0034) 32651735040000000000000 81892736000 = true := by decide +kernel


end Goldbach.DS7.Finite
