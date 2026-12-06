import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part048
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0217Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10368, 10664, 11256, 12904, 13320, 13488], 20⟩, [⟨![532, 532, 532, 660, 672, 672], 1⟩, ⟨![536, 536, 536, 660, 660, 672], 1⟩, ⟨![1604, 1604, 1604, 1980, 1980, 2028], 3⟩, ⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![488, 558, 558, 660, 660, 676], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![492, 558, 558, 660, 660, 672], 1⟩, ⟨![1592, 1592, 1592, 1980, 2016, 2028], 3⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![476, 558, 558, 660, 672, 676], 1⟩, ⟨![558, 558, 558, 582, 672, 672], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![480, 558, 558, 660, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 3, 4, 5], ![0, 2, 9, 10, 11, 12], ![0, 2, 3, 4, 11, 12], ![0, 2, 3, 4, 5, 12], ![0, 2, 3, 10, 11, 12], ![0, 13, 14, 7, 4, 5], ![0, 13, 14, 7, 8, 5], ![0, 13, 14, 4, 11, 12], ![0, 13, 14, 4, 5, 12], ![0, 13, 14, 15, 8, 5], ![0, 13, 14, 15, 5, 12], ![0, 13, 6, 7, 4, 5], ![0, 13, 6, 7, 8, 5], ![0, 13, 6, 3, 4, 5], ![0, 13, 3, 4, 11, 12], ![0, 13, 3, 4, 5, 12], ![0, 13, 3, 10, 11, 12]], [
      ⟨⟨![⟨33, 0⟩, ⟨36, 0⟩, ⟨36, 0⟩, ⟨33, 0⟩, ⟨35, 0⟩], ⟨101160, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 8112⟩⟩, [0, 1, 2, 3, 8, 9, 12, 14, 15, 16], [4, 5, 6, 7, 10, 11, 13, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩], ⟨11928, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨37, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩], ⟨102480, 0⟩⟩, [1, 8, 14], [2, 9, 15]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 36⟩, ⟨0, 36⟩, ⟨0, 35⟩, ⟨0, 35⟩], ⟨0, 102480⟩⟩, [1, 2, 14, 15], [3, 16]⟩,
      ⟨⟨![⟨117, 0⟩, ⟨126, 0⟩, ⟨126, 0⟩, ⟨117, 0⟩, ⟨82, 0⟩], ⟨328632, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨39128, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨117, 0⟩, ⟨129, 0⟩, ⟨123, 0⟩, ⟨123, 0⟩, ⟨82, 0⟩], ⟨332592, 0⟩⟩, [5, 10, 17], [6, 11, 18]⟩,
      ⟨⟨![⟨0, 117⟩, ⟨0, 126⟩, ⟨0, 126⟩, ⟨0, 123⟩, ⟨0, 82⟩], ⟨0, 332592⟩⟩, [5, 6, 17, 18], [7, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩], ⟨13248, 0⟩⟩, [8, 9], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 13⟩], ⟨0, 13248⟩⟩, [8, 9, 10, 11, 12, 13], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 41⟩, ⟨0, 39⟩], ⟨0, 118704⟩⟩, [8, 9, 10, 11, 12, 13], [17, 18, 19]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨43, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩], ⟨118704, 0⟩⟩, [10, 11], [12, 13]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 1, 1, 9, 9, 10, 10, 10, 11, 11, 11], [1, 1, 9, 9, 10, 10, 10, 11, 11, 11], [7, 12, 12, 10, 10, 10, 11, 11, 11], [12, 12, 10, 10, 10, 11, 11, 11], [1, 10, 10, 10, 11, 11, 11], [10, 10, 10, 11, 11, 11], [3, 4, 1, 1, 1], [4, 1, 1, 1], [1, 1, 1], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0286 w150MassD6Chunk0286_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0286 w150MassD6Chunk0286_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0287 w150MassD6Chunk0287_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0287 w150MassD6Chunk0287_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0287 w150MassD6Chunk0287_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0287 w150MassD6Chunk0287_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0287 w150MassD6Chunk0287_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0287 w150MassD6Chunk0287_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0287 w150MassD6Chunk0287_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0287 w150MassD6Chunk0287_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0287 w150MassD6Chunk0287_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0287 w150MassD6Chunk0287_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0287 w150MassD6Chunk0287_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨6, by decide⟩],
    161390602950985728260060282036149901348455975827241815526358055420361441894296404141164757970381201243535059489753399296⟩

theorem w150D6Packet0217_misc : w150D6Packet0217Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0217_vertices01 : sliceAll w150D6Packet0217Packet.geometry.vertices (fastVertexTest w150D6Packet0217Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0217_vertices02 : sliceAll w150D6Packet0217Packet.geometry.vertices (fastVertexTest w150D6Packet0217Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0217_vertices03 : sliceAll w150D6Packet0217Packet.geometry.vertices (fastVertexTest w150D6Packet0217Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0217_vertices04 : sliceAll w150D6Packet0217Packet.geometry.vertices (fastVertexTest w150D6Packet0217Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0217_vertices_all : sliceLedger w150D6Packet0217Packet.geometry.vertices (fastVertexTest w150D6Packet0217Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0217_vertices01, w150D6Packet0217_vertices02, w150D6Packet0217_vertices03, w150D6Packet0217_vertices04] <;> decide

theorem w150D6Packet0217_vertices_all_standard : sliceLedger w150D6Packet0217Packet.geometry.vertices (w150D6Packet0217Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0217_vertices_all

theorem w150D6Packet0217_planes01 : sliceAll w150D6Packet0217Packet.geometry.planes (fun G => G.check w150D6Packet0217Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0217_planes02 : sliceAll w150D6Packet0217Packet.geometry.planes (fun G => G.check w150D6Packet0217Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0217_planes03 : sliceAll w150D6Packet0217Packet.geometry.planes (fun G => G.check w150D6Packet0217Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0217_planes04 : sliceAll w150D6Packet0217Packet.geometry.planes (fun G => G.check w150D6Packet0217Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0217_planes05 : sliceAll w150D6Packet0217Packet.geometry.planes (fun G => G.check w150D6Packet0217Packet.geometry) 12 1 = true := by
  decide +kernel

theorem w150D6Packet0217_planes_all : sliceLedger w150D6Packet0217Packet.geometry.planes (fun G => G.check w150D6Packet0217Packet.geometry) 0 [3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0217_planes01, w150D6Packet0217_planes02, w150D6Packet0217_planes03, w150D6Packet0217_planes04, w150D6Packet0217_planes05] <;> decide

theorem w150D6Packet0217_pairs01 : sliceAll (List.range w150D6Packet0217Packet.geometry.faces.length) w150D6Packet0217Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0217_pairs02 : sliceAll (List.range w150D6Packet0217Packet.geometry.faces.length) w150D6Packet0217Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0217_pairs03 : sliceAll (List.range w150D6Packet0217Packet.geometry.faces.length) w150D6Packet0217Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0217_pairs04 : sliceAll (List.range w150D6Packet0217Packet.geometry.faces.length) w150D6Packet0217Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0217_pairs05 : sliceAll (List.range w150D6Packet0217Packet.geometry.faces.length) w150D6Packet0217Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0217_pairs_all : sliceLedger (List.range w150D6Packet0217Packet.geometry.faces.length) w150D6Packet0217Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0217_pairs01, w150D6Packet0217_pairs02, w150D6Packet0217_pairs03, w150D6Packet0217_pairs04, w150D6Packet0217_pairs05] <;> decide

theorem w150D6Packet0217_volumes01 : sliceAll (List.finRange w150D6Packet0217Packet.masses.length) (w150D6Packet0217Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0217_volumes02 : sliceAll (List.finRange w150D6Packet0217Packet.masses.length) (w150D6Packet0217Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0217_volumes03 : sliceAll (List.finRange w150D6Packet0217Packet.masses.length) (w150D6Packet0217Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0217_volumes04 : sliceAll (List.finRange w150D6Packet0217Packet.masses.length) (w150D6Packet0217Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0217_volumes05 : sliceAll (List.finRange w150D6Packet0217Packet.masses.length) (w150D6Packet0217Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0217_volumes06 : sliceAll (List.finRange w150D6Packet0217Packet.masses.length) (w150D6Packet0217Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0217_volumes07 : sliceAll (List.finRange w150D6Packet0217Packet.masses.length) (w150D6Packet0217Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0217_volumes_all : sliceLedger (List.finRange w150D6Packet0217Packet.masses.length) (w150D6Packet0217Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0217_volumes01, w150D6Packet0217_volumes02, w150D6Packet0217_volumes03, w150D6Packet0217_volumes04, w150D6Packet0217_volumes05, w150D6Packet0217_volumes06, w150D6Packet0217_volumes07] <;> decide

def w150D6Packet0217 : List (ChamberPacket 5) := [w150D6Packet0217Packet]

theorem w150D6Packet0217_checked : w150D6Packet0217.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0217_misc w150D6Packet0217_vertices_all_standard w150D6Packet0217_planes_all w150D6Packet0217_pairs_all w150D6Packet0217_volumes_all, rfl⟩

theorem w150D6Packet0217_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0217) 32651735040000000000000 117556992000 = true := by decide +kernel


end Goldbach.DS7.Finite
