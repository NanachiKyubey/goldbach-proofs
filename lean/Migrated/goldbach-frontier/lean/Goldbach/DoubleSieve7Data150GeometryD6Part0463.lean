import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part132
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0463Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7656, 8382, 9594, 10608, 10656, 10704], 16⟩, [⟨![504, 504, 612, 660, 660, 660], 1⟩, ⟨![456, 564, 564, 672, 672, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![480, 564, 564, 660, 660, 672], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![504, 558, 558, 660, 660, 660], 1⟩, ⟨![468, 558, 558, 672, 672, 672], 1⟩, ⟨![480, 558, 558, 660, 672, 672], 1⟩, ⟨![492, 558, 558, 660, 660, 672], 1⟩, ⟨![468, 468, 648, 672, 672, 672], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 4, 6, 7], ![0, 1, 3, 4, 5, 7], ![0, 1, 3, 8, 6, 7], ![0, 9, 1, 8, 6, 7], ![0, 9, 10, 1, 6, 7], ![0, 9, 10, 11, 6, 7], ![0, 9, 10, 11, 12, 7], ![0, 13, 1, 2, 4, 5], ![0, 13, 1, 4, 6, 7], ![0, 13, 1, 4, 5, 7], ![0, 13, 10, 1, 6, 7], ![0, 13, 10, 11, 6, 7], ![0, 13, 10, 11, 12, 7], ![0, 13, 14, 4, 6, 7], ![0, 13, 14, 4, 5, 7], ![0, 13, 14, 15, 5, 7], ![0, 13, 14, 15, 12, 7], ![0, 13, 14, 11, 6, 7], ![0, 13, 14, 11, 12, 7]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 6396⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨9, 0⟩, ⟨9, 0⟩], ⟨16200, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 5⟩, ⟨2, 0⟩, ⟨0, 12⟩], ⟨0, 15204⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨6, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨15204, 0⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 10⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 9⟩], ⟨0, 26352⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4716⟩⟩, [5, 8, 9, 10, 11], [6, 7, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [6, 12, 14, 15, 18], [7, 13, 16, 17, 19]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 16⟩, ⟨0, 17⟩, ⟨0, 16⟩, ⟨0, 8⟩], ⟨0, 38844⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 10⟩, ⟨0, 11⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 17244⟩⟩, [8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨10, 0⟩, ⟨11, 0⟩, ⟨10, 0⟩, ⟨0, 4⟩], ⟨17244, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 10⟩, ⟨0, 8⟩, ⟨0, 24⟩, ⟨0, 9⟩], ⟨0, 36252⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 12⟩], ⟨0, 20484⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 12528⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 6⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 7812⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨10, 0⟩, ⟨8, 0⟩, ⟨11, 0⟩, ⟨22, 0⟩], ⟨36252, 0⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 9, 9, 9, 6, 6, 6, 6, 6, 6], [10, 9, 9, 9, 6, 6, 6, 6, 6, 6], [9, 9, 9, 6, 6, 6, 6, 6, 6], [6, 6, 11, 11, 11, 11, 11, 11], [7, 11, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11, 11], [12, 7, 7, 13, 13], [7, 7, 13, 13], [14, 15, 15], [15, 15], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨6, by decide⟩],
    161390602950985728260058146049113980439322149600567524567580009019911899246539748656892474154111276806598012056794824704⟩

theorem w150D6Packet0463_misc : w150D6Packet0463Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0463_vertices01 : sliceAll w150D6Packet0463Packet.geometry.vertices (fastVertexTest w150D6Packet0463Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0463_vertices02 : sliceAll w150D6Packet0463Packet.geometry.vertices (fastVertexTest w150D6Packet0463Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0463_vertices03 : sliceAll w150D6Packet0463Packet.geometry.vertices (fastVertexTest w150D6Packet0463Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0463_vertices04 : sliceAll w150D6Packet0463Packet.geometry.vertices (fastVertexTest w150D6Packet0463Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0463_vertices_all : sliceLedger w150D6Packet0463Packet.geometry.vertices (fastVertexTest w150D6Packet0463Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0463_vertices01, w150D6Packet0463_vertices02, w150D6Packet0463_vertices03, w150D6Packet0463_vertices04] <;> decide

theorem w150D6Packet0463_vertices_all_standard : sliceLedger w150D6Packet0463Packet.geometry.vertices (w150D6Packet0463Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0463_vertices_all

theorem w150D6Packet0463_planes01 : sliceAll w150D6Packet0463Packet.geometry.planes (fun G => G.check w150D6Packet0463Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0463_planes02 : sliceAll w150D6Packet0463Packet.geometry.planes (fun G => G.check w150D6Packet0463Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0463_planes03 : sliceAll w150D6Packet0463Packet.geometry.planes (fun G => G.check w150D6Packet0463Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0463_planes04 : sliceAll w150D6Packet0463Packet.geometry.planes (fun G => G.check w150D6Packet0463Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0463_planes05 : sliceAll w150D6Packet0463Packet.geometry.planes (fun G => G.check w150D6Packet0463Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0463_planes06 : sliceAll w150D6Packet0463Packet.geometry.planes (fun G => G.check w150D6Packet0463Packet.geometry) 15 1 = true := by
  decide +kernel

theorem w150D6Packet0463_planes_all : sliceLedger w150D6Packet0463Packet.geometry.planes (fun G => G.check w150D6Packet0463Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0463_planes01, w150D6Packet0463_planes02, w150D6Packet0463_planes03, w150D6Packet0463_planes04, w150D6Packet0463_planes05, w150D6Packet0463_planes06] <;> decide

theorem w150D6Packet0463_pairs01 : sliceAll (List.range w150D6Packet0463Packet.geometry.faces.length) w150D6Packet0463Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0463_pairs02 : sliceAll (List.range w150D6Packet0463Packet.geometry.faces.length) w150D6Packet0463Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0463_pairs03 : sliceAll (List.range w150D6Packet0463Packet.geometry.faces.length) w150D6Packet0463Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0463_pairs04 : sliceAll (List.range w150D6Packet0463Packet.geometry.faces.length) w150D6Packet0463Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0463_pairs05 : sliceAll (List.range w150D6Packet0463Packet.geometry.faces.length) w150D6Packet0463Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0463_pairs_all : sliceLedger (List.range w150D6Packet0463Packet.geometry.faces.length) w150D6Packet0463Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0463_pairs01, w150D6Packet0463_pairs02, w150D6Packet0463_pairs03, w150D6Packet0463_pairs04, w150D6Packet0463_pairs05] <;> decide

theorem w150D6Packet0463_volumes01 : sliceAll (List.finRange w150D6Packet0463Packet.masses.length) (w150D6Packet0463Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0463_volumes02 : sliceAll (List.finRange w150D6Packet0463Packet.masses.length) (w150D6Packet0463Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0463_volumes03 : sliceAll (List.finRange w150D6Packet0463Packet.masses.length) (w150D6Packet0463Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0463_volumes04 : sliceAll (List.finRange w150D6Packet0463Packet.masses.length) (w150D6Packet0463Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0463_volumes05 : sliceAll (List.finRange w150D6Packet0463Packet.masses.length) (w150D6Packet0463Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0463_volumes06 : sliceAll (List.finRange w150D6Packet0463Packet.masses.length) (w150D6Packet0463Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0463_volumes07 : sliceAll (List.finRange w150D6Packet0463Packet.masses.length) (w150D6Packet0463Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0463_volumes_all : sliceLedger (List.finRange w150D6Packet0463Packet.masses.length) (w150D6Packet0463Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0463_volumes01, w150D6Packet0463_volumes02, w150D6Packet0463_volumes03, w150D6Packet0463_volumes04, w150D6Packet0463_volumes05, w150D6Packet0463_volumes06, w150D6Packet0463_volumes07] <;> decide

def w150D6Packet0463 : List (ChamberPacket 5) := [w150D6Packet0463Packet]

theorem w150D6Packet0463_checked : w150D6Packet0463.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0463_misc w150D6Packet0463_vertices_all_standard w150D6Packet0463_planes_all w150D6Packet0463_pairs_all w150D6Packet0463_volumes_all, rfl⟩

theorem w150D6Packet0463_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0463) 32651735040000000000000 17523993600 = true := by decide +kernel


end Goldbach.DS7.Finite
