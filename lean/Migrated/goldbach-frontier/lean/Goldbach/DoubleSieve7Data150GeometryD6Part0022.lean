import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part003
import Goldbach.DoubleSieve7Data150MassD6Part004
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0022Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7908, 8760, 10020, 10092, 10164, 10656], 16⟩, [⟨![456, 504, 660, 660, 660, 660], 1⟩, ⟨![508, 608, 608, 608, 608, 660], 1⟩, ⟨![512, 604, 604, 604, 604, 672], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![532, 584, 608, 608, 608, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![516, 600, 600, 600, 624, 660], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 9, 6, 10, 11, 12], ![0, 9, 6, 11, 12, 8], ![0, 9, 6, 11, 7, 8], ![0, 9, 6, 7, 8, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 11, 12, 8, 5], ![0, 9, 11, 12, 13, 5], ![0, 9, 11, 7, 8, 5], ![0, 9, 11, 7, 4, 5], ![0, 9, 11, 4, 13, 5], ![0, 9, 11, 4, 14, 13], ![0, 15, 2, 3, 4, 5], ![0, 15, 9, 3, 4, 5], ![0, 15, 9, 4, 13, 5], ![0, 15, 9, 4, 14, 13]], [
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 25632⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 39180⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2940⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2940⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 19⟩], ⟨0, 56688⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 28⟩], ⟨0, 56688⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [4, 5, 6], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 4⟩, ⟨0, 28⟩], ⟨0, 56688⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨13, 0⟩, ⟨0, 56⟩], ⟨0, 56688⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 15⟩, ⟨0, 56⟩], ⟨0, 56688⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 15⟩, ⟨0, 41⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 56880⟩⟩, [7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 15564⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨5, 0⟩, ⟨10, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨18960, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 12⟩, ⟨0, 11⟩], ⟨0, 50748⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 50748⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨15, 0⟩], ⟨17604, 0⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨1, 0⟩, ⟨15, 0⟩], ⟨1980, 0⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨1980, 0⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [9, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [10, 11, 12, 12, 12, 12, 12, 12, 8, 8, 8, 8], [11, 12, 12, 12, 12, 12, 12, 8, 8, 8, 8], [12, 12, 12, 12, 12, 12, 8, 8, 8, 8], [13, 14, 14, 15, 15, 8, 8, 8, 8], [14, 14, 15, 15, 8, 8, 8, 8], [15, 16, 16, 8, 8, 8, 8], [16, 16, 8, 8, 8, 8], [17, 8, 8, 8, 8], [8, 8, 8, 8], [18, 18, 18], [19, 19], [20], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0019 w150MassD6Chunk0019_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0019 w150MassD6Chunk0019_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0019 w150MassD6Chunk0019_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0019 w150MassD6Chunk0019_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0019 w150MassD6Chunk0019_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0019 w150MassD6Chunk0019_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0019 w150MassD6Chunk0019_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0019 w150MassD6Chunk0019_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0019 w150MassD6Chunk0019_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0019 w150MassD6Chunk0019_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0019 w150MassD6Chunk0019_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0020 w150MassD6Chunk0020_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0020 w150MassD6Chunk0020_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558723664997312466132174283996955869923213029439206574747167802302614643877502852792320⟩

theorem w150D6Packet0022_misc : w150D6Packet0022Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0022_vertices01 : sliceAll w150D6Packet0022Packet.geometry.vertices (fastVertexTest w150D6Packet0022Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0022_vertices02 : sliceAll w150D6Packet0022Packet.geometry.vertices (fastVertexTest w150D6Packet0022Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0022_vertices03 : sliceAll w150D6Packet0022Packet.geometry.vertices (fastVertexTest w150D6Packet0022Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0022_vertices04 : sliceAll w150D6Packet0022Packet.geometry.vertices (fastVertexTest w150D6Packet0022Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0022_vertices_all : sliceLedger w150D6Packet0022Packet.geometry.vertices (fastVertexTest w150D6Packet0022Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0022_vertices01, w150D6Packet0022_vertices02, w150D6Packet0022_vertices03, w150D6Packet0022_vertices04] <;> decide

theorem w150D6Packet0022_vertices_all_standard : sliceLedger w150D6Packet0022Packet.geometry.vertices (w150D6Packet0022Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0022_vertices_all

theorem w150D6Packet0022_planes01 : sliceAll w150D6Packet0022Packet.geometry.planes (fun G => G.check w150D6Packet0022Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0022_planes02 : sliceAll w150D6Packet0022Packet.geometry.planes (fun G => G.check w150D6Packet0022Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0022_planes03 : sliceAll w150D6Packet0022Packet.geometry.planes (fun G => G.check w150D6Packet0022Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0022_planes04 : sliceAll w150D6Packet0022Packet.geometry.planes (fun G => G.check w150D6Packet0022Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0022_planes05 : sliceAll w150D6Packet0022Packet.geometry.planes (fun G => G.check w150D6Packet0022Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0022_planes06 : sliceAll w150D6Packet0022Packet.geometry.planes (fun G => G.check w150D6Packet0022Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0022_planes07 : sliceAll w150D6Packet0022Packet.geometry.planes (fun G => G.check w150D6Packet0022Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0022_planes_all : sliceLedger w150D6Packet0022Packet.geometry.planes (fun G => G.check w150D6Packet0022Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0022_planes01, w150D6Packet0022_planes02, w150D6Packet0022_planes03, w150D6Packet0022_planes04, w150D6Packet0022_planes05, w150D6Packet0022_planes06, w150D6Packet0022_planes07] <;> decide

theorem w150D6Packet0022_pairs01 : sliceAll (List.range w150D6Packet0022Packet.geometry.faces.length) w150D6Packet0022Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0022_pairs02 : sliceAll (List.range w150D6Packet0022Packet.geometry.faces.length) w150D6Packet0022Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0022_pairs03 : sliceAll (List.range w150D6Packet0022Packet.geometry.faces.length) w150D6Packet0022Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0022_pairs04 : sliceAll (List.range w150D6Packet0022Packet.geometry.faces.length) w150D6Packet0022Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0022_pairs05 : sliceAll (List.range w150D6Packet0022Packet.geometry.faces.length) w150D6Packet0022Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0022_pairs_all : sliceLedger (List.range w150D6Packet0022Packet.geometry.faces.length) w150D6Packet0022Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0022_pairs01, w150D6Packet0022_pairs02, w150D6Packet0022_pairs03, w150D6Packet0022_pairs04, w150D6Packet0022_pairs05] <;> decide

theorem w150D6Packet0022_volumes01 : sliceAll (List.finRange w150D6Packet0022Packet.masses.length) (w150D6Packet0022Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0022_volumes02 : sliceAll (List.finRange w150D6Packet0022Packet.masses.length) (w150D6Packet0022Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0022_volumes03 : sliceAll (List.finRange w150D6Packet0022Packet.masses.length) (w150D6Packet0022Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0022_volumes04 : sliceAll (List.finRange w150D6Packet0022Packet.masses.length) (w150D6Packet0022Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0022_volumes05 : sliceAll (List.finRange w150D6Packet0022Packet.masses.length) (w150D6Packet0022Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0022_volumes06 : sliceAll (List.finRange w150D6Packet0022Packet.masses.length) (w150D6Packet0022Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0022_volumes07 : sliceAll (List.finRange w150D6Packet0022Packet.masses.length) (w150D6Packet0022Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0022_volumes_all : sliceLedger (List.finRange w150D6Packet0022Packet.masses.length) (w150D6Packet0022Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0022_volumes01, w150D6Packet0022_volumes02, w150D6Packet0022_volumes03, w150D6Packet0022_volumes04, w150D6Packet0022_volumes05, w150D6Packet0022_volumes06, w150D6Packet0022_volumes07] <;> decide

def w150D6Packet0022 : List (ChamberPacket 5) := [w150D6Packet0022Packet]

theorem w150D6Packet0022_checked : w150D6Packet0022.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0022_misc w150D6Packet0022_vertices_all_standard w150D6Packet0022_planes_all w150D6Packet0022_pairs_all w150D6Packet0022_volumes_all, rfl⟩

theorem w150D6Packet0022_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0022) 32651735040000000000000 33890918400 = true := by decide +kernel


end Goldbach.DS7.Finite
