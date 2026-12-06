import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part002
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0016Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7632, 9168, 9744, 10032, 10368, 10656], 16⟩, [⟨![456, 608, 608, 608, 660, 660], 1⟩, ⟨![480, 600, 600, 600, 660, 660], 1⟩, ⟨![480, 582, 582, 636, 660, 660], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![516, 600, 600, 600, 624, 660], 1⟩, ⟨![468, 600, 600, 600, 660, 672], 1⟩, ⟨![456, 604, 604, 604, 660, 672], 1⟩, ⟨![456, 576, 576, 660, 660, 672], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![512, 604, 604, 604, 604, 672], 1⟩, ⟨![456, 582, 582, 660, 660, 660], 1⟩, ⟨![456, 504, 660, 660, 660, 660], 1⟩, ⟨![508, 608, 608, 608, 608, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 3, 4, 5], ![0, 9, 8, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 11, 4, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 14, 15, 7, 5], ![0, 13, 14, 15, 12, 5], ![0, 13, 14, 6, 7, 5], ![0, 13, 14, 6, 4, 5], ![0, 13, 14, 11, 12, 5], ![0, 13, 14, 11, 4, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 12, 5], ![0, 13, 10, 11, 4, 5]], [
      ⟨⟨![⟨12, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨12, 0⟩, ⟨9, 0⟩], ⟨33300, 0⟩⟩, [0, 8], [1, 2, 9, 10]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 14⟩, ⟨0, 9⟩], ⟨0, 33300⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 8, 9, 10, 11, 13, 14], [4, 5, 6, 7, 12, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩], ⟨30096, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 11100⟩⟩, [1, 9, 13], [2, 10, 14]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 15372⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨16, 0⟩, ⟨13, 0⟩], ⟨41412, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 15372⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨5124, 0⟩⟩, [6, 15, 18], [7, 16, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨30096, 0⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 10032⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 13⟩], ⟨0, 41412⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 14⟩, ⟨0, 13⟩], ⟨0, 41412⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 0, 9, 9, 9, 9, 9, 9, 2, 2, 2], [4, 9, 9, 9, 9, 9, 9, 2, 2, 2], [9, 9, 9, 9, 9, 9, 2, 2, 2], [2, 10, 10, 11, 11, 12, 12, 12], [10, 10, 11, 11, 12, 12, 12], [4, 2, 2, 12, 12, 12], [2, 2, 12, 12, 12], [8, 12, 12, 12], [12, 12, 12], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0008 w150MassD6Chunk0008_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0008 w150MassD6Chunk0008_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0008 w150MassD6Chunk0008_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0008 w150MassD6Chunk0008_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0008 w150MassD6Chunk0008_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0008 w150MassD6Chunk0008_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0008 w150MassD6Chunk0008_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0009 w150MassD6Chunk0009_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0009 w150MassD6Chunk0009_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0009 w150MassD6Chunk0009_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0009 w150MassD6Chunk0009_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0009 w150MassD6Chunk0009_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0009 w150MassD6Chunk0009_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0009 w150MassD6Chunk0009_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0009 w150MassD6Chunk0009_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0009 w150MassD6Chunk0009_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0009 w150MassD6Chunk0009_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0009 w150MassD6Chunk0009_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558723664997312469583100113538072042233939919591561136188881735935508196014392120180736⟩

theorem w150D6Packet0016_misc : w150D6Packet0016Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0016_vertices01 : sliceAll w150D6Packet0016Packet.geometry.vertices (fastVertexTest w150D6Packet0016Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0016_vertices02 : sliceAll w150D6Packet0016Packet.geometry.vertices (fastVertexTest w150D6Packet0016Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0016_vertices03 : sliceAll w150D6Packet0016Packet.geometry.vertices (fastVertexTest w150D6Packet0016Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0016_vertices04 : sliceAll w150D6Packet0016Packet.geometry.vertices (fastVertexTest w150D6Packet0016Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0016_vertices_all : sliceLedger w150D6Packet0016Packet.geometry.vertices (fastVertexTest w150D6Packet0016Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0016_vertices01, w150D6Packet0016_vertices02, w150D6Packet0016_vertices03, w150D6Packet0016_vertices04] <;> decide

theorem w150D6Packet0016_vertices_all_standard : sliceLedger w150D6Packet0016Packet.geometry.vertices (w150D6Packet0016Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0016_vertices_all

theorem w150D6Packet0016_planes01 : sliceAll w150D6Packet0016Packet.geometry.planes (fun G => G.check w150D6Packet0016Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0016_planes02 : sliceAll w150D6Packet0016Packet.geometry.planes (fun G => G.check w150D6Packet0016Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0016_planes03 : sliceAll w150D6Packet0016Packet.geometry.planes (fun G => G.check w150D6Packet0016Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0016_planes04 : sliceAll w150D6Packet0016Packet.geometry.planes (fun G => G.check w150D6Packet0016Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0016_planes05 : sliceAll w150D6Packet0016Packet.geometry.planes (fun G => G.check w150D6Packet0016Packet.geometry) 12 1 = true := by
  decide +kernel

theorem w150D6Packet0016_planes_all : sliceLedger w150D6Packet0016Packet.geometry.planes (fun G => G.check w150D6Packet0016Packet.geometry) 0 [3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0016_planes01, w150D6Packet0016_planes02, w150D6Packet0016_planes03, w150D6Packet0016_planes04, w150D6Packet0016_planes05] <;> decide

theorem w150D6Packet0016_pairs01 : sliceAll (List.range w150D6Packet0016Packet.geometry.faces.length) w150D6Packet0016Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0016_pairs02 : sliceAll (List.range w150D6Packet0016Packet.geometry.faces.length) w150D6Packet0016Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0016_pairs03 : sliceAll (List.range w150D6Packet0016Packet.geometry.faces.length) w150D6Packet0016Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0016_pairs04 : sliceAll (List.range w150D6Packet0016Packet.geometry.faces.length) w150D6Packet0016Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0016_pairs05 : sliceAll (List.range w150D6Packet0016Packet.geometry.faces.length) w150D6Packet0016Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0016_pairs_all : sliceLedger (List.range w150D6Packet0016Packet.geometry.faces.length) w150D6Packet0016Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0016_pairs01, w150D6Packet0016_pairs02, w150D6Packet0016_pairs03, w150D6Packet0016_pairs04, w150D6Packet0016_pairs05] <;> decide

theorem w150D6Packet0016_volumes01 : sliceAll (List.finRange w150D6Packet0016Packet.masses.length) (w150D6Packet0016Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0016_volumes02 : sliceAll (List.finRange w150D6Packet0016Packet.masses.length) (w150D6Packet0016Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0016_volumes03 : sliceAll (List.finRange w150D6Packet0016Packet.masses.length) (w150D6Packet0016Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0016_volumes04 : sliceAll (List.finRange w150D6Packet0016Packet.masses.length) (w150D6Packet0016Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0016_volumes05 : sliceAll (List.finRange w150D6Packet0016Packet.masses.length) (w150D6Packet0016Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0016_volumes06 : sliceAll (List.finRange w150D6Packet0016Packet.masses.length) (w150D6Packet0016Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0016_volumes07 : sliceAll (List.finRange w150D6Packet0016Packet.masses.length) (w150D6Packet0016Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0016_volumes_all : sliceLedger (List.finRange w150D6Packet0016Packet.masses.length) (w150D6Packet0016Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0016_volumes01, w150D6Packet0016_volumes02, w150D6Packet0016_volumes03, w150D6Packet0016_volumes04, w150D6Packet0016_volumes05, w150D6Packet0016_volumes06, w150D6Packet0016_volumes07] <;> decide

def w150D6Packet0016 : List (ChamberPacket 5) := [w150D6Packet0016Packet]

theorem w150D6Packet0016_checked : w150D6Packet0016.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0016_misc w150D6Packet0016_vertices_all_standard w150D6Packet0016_planes_all w150D6Packet0016_pairs_all w150D6Packet0016_volumes_all, rfl⟩

theorem w150D6Packet0016_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0016) 32651735040000000000000 321211008000 = true := by decide +kernel


end Goldbach.DS7.Finite
