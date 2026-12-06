import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part083
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0301Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8403, 8599, 8893, 9481, 11988, 17436], 18⟩, [⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![456, 456, 507, 507, 660, 1014], 1⟩, ⟨![456, 456, 501, 501, 672, 1014], 1⟩, ⟨![957, 957, 957, 957, 1344, 2028], 2⟩, ⟨![456, 486, 486, 486, 672, 1014], 1⟩, ⟨![963, 963, 963, 963, 1320, 2028], 2⟩, ⟨![456, 490, 490, 490, 660, 1014], 1⟩, ⟨![456, 456, 456, 546, 672, 1014], 1⟩, ⟨![456, 456, 456, 648, 672, 912], 1⟩, ⟨![456, 456, 552, 552, 672, 912], 1⟩, ⟨![504, 504, 504, 504, 672, 912], 1⟩, ⟨![456, 520, 520, 520, 672, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![507, 507, 507, 507, 660, 912], 1⟩, ⟨![456, 524, 524, 524, 660, 912], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 9, 8, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 10, 11, 12, 5], ![0, 13, 14, 6, 4, 5], ![0, 13, 14, 6, 7, 5], ![0, 13, 14, 15, 7, 5], ![0, 13, 14, 15, 12, 5], ![0, 13, 14, 11, 4, 5], ![0, 13, 14, 11, 12, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 6252⟩⟩, [0, 8], [1, 2, 9, 10]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨6252, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨16596, 0⟩⟩, [0, 1, 2, 3, 8, 9, 10, 14, 15, 16], [4, 5, 6, 7, 11, 12, 13, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 3300⟩⟩, [1, 9, 14], [2, 10, 15]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨32, 0⟩, ⟨49, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨71328, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 17⟩], ⟨0, 11424⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨66, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨71328, 0⟩⟩, [5, 11], [6, 7, 12, 13]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨22, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨13440, 0⟩⟩, [6, 12, 18], [7, 13, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 17⟩], ⟨0, 11424⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3348, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨17, 0⟩], ⟨13248, 0⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 0, 2, 2, 2, 9, 9, 9, 9, 9, 9], [4, 2, 2, 2, 9, 9, 9, 9, 9, 9], [2, 2, 2, 9, 9, 9, 9, 9, 9], [7, 7, 10, 10, 10, 10, 10, 10], [8, 10, 10, 10, 10, 10, 10], [10, 10, 10, 10, 10, 10], [4, 11, 11, 2, 2], [11, 11, 2, 2], [2, 12, 12], [12, 12], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0493 w150MassD6Chunk0493_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0494 w150MassD6Chunk0494_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0494 w150MassD6Chunk0494_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0494 w150MassD6Chunk0494_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0494 w150MassD6Chunk0494_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0494 w150MassD6Chunk0494_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0495 w150MassD6Chunk0495_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0495 w150MassD6Chunk0495_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0495 w150MassD6Chunk0495_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0495 w150MassD6Chunk0495_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0495 w150MassD6Chunk0495_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0496 w150MassD6Chunk0496_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0496 w150MassD6Chunk0496_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0496 w150MassD6Chunk0496_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0496 w150MassD6Chunk0496_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0496 w150MassD6Chunk0496_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0497 w150MassD6Chunk0497_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0497 w150MassD6Chunk0497_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0497 w150MassD6Chunk0497_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0497 w150MassD6Chunk0497_checked ⟨3, by decide⟩],
    161390602950985728260060282036149901347566692581899233941554978766499184918562924026177657772875001977493910515072630784⟩

theorem w150D6Packet0301_misc : w150D6Packet0301Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0301_vertices01 : sliceAll w150D6Packet0301Packet.geometry.vertices (fastVertexTest w150D6Packet0301Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0301_vertices02 : sliceAll w150D6Packet0301Packet.geometry.vertices (fastVertexTest w150D6Packet0301Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0301_vertices03 : sliceAll w150D6Packet0301Packet.geometry.vertices (fastVertexTest w150D6Packet0301Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0301_vertices04 : sliceAll w150D6Packet0301Packet.geometry.vertices (fastVertexTest w150D6Packet0301Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0301_vertices_all : sliceLedger w150D6Packet0301Packet.geometry.vertices (fastVertexTest w150D6Packet0301Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0301_vertices01, w150D6Packet0301_vertices02, w150D6Packet0301_vertices03, w150D6Packet0301_vertices04] <;> decide

theorem w150D6Packet0301_vertices_all_standard : sliceLedger w150D6Packet0301Packet.geometry.vertices (w150D6Packet0301Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0301_vertices_all

theorem w150D6Packet0301_planes01 : sliceAll w150D6Packet0301Packet.geometry.planes (fun G => G.check w150D6Packet0301Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0301_planes02 : sliceAll w150D6Packet0301Packet.geometry.planes (fun G => G.check w150D6Packet0301Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0301_planes03 : sliceAll w150D6Packet0301Packet.geometry.planes (fun G => G.check w150D6Packet0301Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0301_planes04 : sliceAll w150D6Packet0301Packet.geometry.planes (fun G => G.check w150D6Packet0301Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0301_planes05 : sliceAll w150D6Packet0301Packet.geometry.planes (fun G => G.check w150D6Packet0301Packet.geometry) 12 1 = true := by
  decide +kernel

theorem w150D6Packet0301_planes_all : sliceLedger w150D6Packet0301Packet.geometry.planes (fun G => G.check w150D6Packet0301Packet.geometry) 0 [3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0301_planes01, w150D6Packet0301_planes02, w150D6Packet0301_planes03, w150D6Packet0301_planes04, w150D6Packet0301_planes05] <;> decide

theorem w150D6Packet0301_pairs01 : sliceAll (List.range w150D6Packet0301Packet.geometry.faces.length) w150D6Packet0301Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0301_pairs02 : sliceAll (List.range w150D6Packet0301Packet.geometry.faces.length) w150D6Packet0301Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0301_pairs03 : sliceAll (List.range w150D6Packet0301Packet.geometry.faces.length) w150D6Packet0301Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0301_pairs04 : sliceAll (List.range w150D6Packet0301Packet.geometry.faces.length) w150D6Packet0301Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0301_pairs05 : sliceAll (List.range w150D6Packet0301Packet.geometry.faces.length) w150D6Packet0301Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0301_pairs_all : sliceLedger (List.range w150D6Packet0301Packet.geometry.faces.length) w150D6Packet0301Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0301_pairs01, w150D6Packet0301_pairs02, w150D6Packet0301_pairs03, w150D6Packet0301_pairs04, w150D6Packet0301_pairs05] <;> decide

theorem w150D6Packet0301_volumes01 : sliceAll (List.finRange w150D6Packet0301Packet.masses.length) (w150D6Packet0301Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0301_volumes02 : sliceAll (List.finRange w150D6Packet0301Packet.masses.length) (w150D6Packet0301Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0301_volumes03 : sliceAll (List.finRange w150D6Packet0301Packet.masses.length) (w150D6Packet0301Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0301_volumes04 : sliceAll (List.finRange w150D6Packet0301Packet.masses.length) (w150D6Packet0301Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0301_volumes05 : sliceAll (List.finRange w150D6Packet0301Packet.masses.length) (w150D6Packet0301Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0301_volumes06 : sliceAll (List.finRange w150D6Packet0301Packet.masses.length) (w150D6Packet0301Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0301_volumes07 : sliceAll (List.finRange w150D6Packet0301Packet.masses.length) (w150D6Packet0301Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0301_volumes_all : sliceLedger (List.finRange w150D6Packet0301Packet.masses.length) (w150D6Packet0301Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0301_volumes01, w150D6Packet0301_volumes02, w150D6Packet0301_volumes03, w150D6Packet0301_volumes04, w150D6Packet0301_volumes05, w150D6Packet0301_volumes06, w150D6Packet0301_volumes07] <;> decide

def w150D6Packet0301 : List (ChamberPacket 5) := [w150D6Packet0301Packet]

theorem w150D6Packet0301_checked : w150D6Packet0301.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0301_misc w150D6Packet0301_vertices_all_standard w150D6Packet0301_planes_all w150D6Packet0301_pairs_all w150D6Packet0301_volumes_all, rfl⟩

theorem w150D6Packet0301_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0301) 32651735040000000000000 1635950358000 = true := by decide +kernel


end Goldbach.DS7.Finite
