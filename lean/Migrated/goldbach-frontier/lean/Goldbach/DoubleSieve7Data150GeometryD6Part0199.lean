import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part044
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0199Packet : ChamberPacket 5 :=
  ⟨⟨⟨![6948, 8406, 9162, 9540, 9936, 10008], 15⟩, [⟨![456, 608, 608, 608, 660, 660], 1⟩, ⟨![456, 600, 600, 600, 672, 672], 1⟩, ⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![480, 582, 582, 636, 660, 660], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![480, 600, 600, 600, 660, 660], 1⟩, ⟨![468, 600, 600, 600, 660, 672], 1⟩, ⟨![456, 604, 604, 604, 660, 672], 1⟩, ⟨![456, 576, 576, 660, 660, 672], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![456, 582, 582, 660, 660, 660], 1⟩, ⟨![456, 504, 660, 660, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 9, 7, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 10, 1, 2, 3, 5], ![0, 10, 1, 2, 7, 5], ![0, 10, 1, 9, 7, 5], ![0, 10, 11, 2, 3, 5], ![0, 10, 11, 2, 7, 5], ![0, 10, 11, 12, 3, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 12, 3, 5], ![0, 13, 11, 2, 3, 5], ![0, 13, 11, 2, 7, 5], ![0, 13, 11, 12, 3, 5]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 30⟩], ⟨0, 49896⟩⟩, [0, 12], [1, 2, 13, 14]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 19⟩, ⟨0, 30⟩], ⟨0, 49896⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13, 14, 15], [6, 7, 8, 9, 10, 11, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩], ⟨30096, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨12, 0⟩, ⟨24, 0⟩], ⟨43200, 0⟩⟩, [1, 4, 13], [2, 5, 14]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨14, 0⟩, ⟨24, 0⟩], ⟨43200, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨5472, 0⟩⟩, [6, 9, 17], [7, 10, 18]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨5472, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 15372⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨16, 0⟩, ⟨13, 0⟩], ⟨41412, 0⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 15372⟩⟩, [9, 10, 17, 18], [11, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨30096, 0⟩⟩, [12, 13, 14], [15, 16]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 14⟩, ⟨0, 13⟩], ⟨0, 41412⟩⟩, [15, 16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [6, 7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9], [7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9], [8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9], [6, 10, 9, 9, 9, 9, 9, 9, 9, 9], [10, 9, 9, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9, 9, 9], [0, 0, 11, 11, 2, 2, 2], [4, 11, 11, 2, 2, 2], [11, 11, 2, 2, 2], [2, 12, 12, 12], [12, 12, 12], [6, 10], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0261 w150MassD6Chunk0261_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0261 w150MassD6Chunk0261_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0261 w150MassD6Chunk0261_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0261 w150MassD6Chunk0261_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0262 w150MassD6Chunk0262_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0262 w150MassD6Chunk0262_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0262 w150MassD6Chunk0262_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0262 w150MassD6Chunk0262_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0262 w150MassD6Chunk0262_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0262 w150MassD6Chunk0262_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0262 w150MassD6Chunk0262_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0262 w150MassD6Chunk0262_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0262 w150MassD6Chunk0262_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0262 w150MassD6Chunk0262_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0262 w150MassD6Chunk0262_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0263 w150MassD6Chunk0263_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0263 w150MassD6Chunk0263_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0263 w150MassD6Chunk0263_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0263 w150MassD6Chunk0263_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0263 w150MassD6Chunk0263_checked ⟨4, by decide⟩],
    161390602950985728260060282036149901349404544622273694172350745004509375552617531053303809492693611092578410120051949568⟩

theorem w150D6Packet0199_misc : w150D6Packet0199Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0199_vertices01 : sliceAll w150D6Packet0199Packet.geometry.vertices (fastVertexTest w150D6Packet0199Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0199_vertices02 : sliceAll w150D6Packet0199Packet.geometry.vertices (fastVertexTest w150D6Packet0199Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0199_vertices03 : sliceAll w150D6Packet0199Packet.geometry.vertices (fastVertexTest w150D6Packet0199Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0199_vertices04 : sliceAll w150D6Packet0199Packet.geometry.vertices (fastVertexTest w150D6Packet0199Packet witness150Geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0199_vertices_all : sliceLedger w150D6Packet0199Packet.geometry.vertices (fastVertexTest w150D6Packet0199Packet witness150Geometry) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0199_vertices01, w150D6Packet0199_vertices02, w150D6Packet0199_vertices03, w150D6Packet0199_vertices04] <;> decide

theorem w150D6Packet0199_vertices_all_standard : sliceLedger w150D6Packet0199Packet.geometry.vertices (w150D6Packet0199Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0199_vertices_all

theorem w150D6Packet0199_planes01 : sliceAll w150D6Packet0199Packet.geometry.planes (fun G => G.check w150D6Packet0199Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0199_planes02 : sliceAll w150D6Packet0199Packet.geometry.planes (fun G => G.check w150D6Packet0199Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0199_planes03 : sliceAll w150D6Packet0199Packet.geometry.planes (fun G => G.check w150D6Packet0199Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0199_planes04 : sliceAll w150D6Packet0199Packet.geometry.planes (fun G => G.check w150D6Packet0199Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0199_planes05 : sliceAll w150D6Packet0199Packet.geometry.planes (fun G => G.check w150D6Packet0199Packet.geometry) 12 1 = true := by
  decide +kernel

theorem w150D6Packet0199_planes_all : sliceLedger w150D6Packet0199Packet.geometry.planes (fun G => G.check w150D6Packet0199Packet.geometry) 0 [3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0199_planes01, w150D6Packet0199_planes02, w150D6Packet0199_planes03, w150D6Packet0199_planes04, w150D6Packet0199_planes05] <;> decide

theorem w150D6Packet0199_pairs01 : sliceAll (List.range w150D6Packet0199Packet.geometry.faces.length) w150D6Packet0199Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0199_pairs02 : sliceAll (List.range w150D6Packet0199Packet.geometry.faces.length) w150D6Packet0199Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0199_pairs03 : sliceAll (List.range w150D6Packet0199Packet.geometry.faces.length) w150D6Packet0199Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0199_pairs04 : sliceAll (List.range w150D6Packet0199Packet.geometry.faces.length) w150D6Packet0199Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0199_pairs05 : sliceAll (List.range w150D6Packet0199Packet.geometry.faces.length) w150D6Packet0199Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0199_pairs_all : sliceLedger (List.range w150D6Packet0199Packet.geometry.faces.length) w150D6Packet0199Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0199_pairs01, w150D6Packet0199_pairs02, w150D6Packet0199_pairs03, w150D6Packet0199_pairs04, w150D6Packet0199_pairs05] <;> decide

theorem w150D6Packet0199_volumes01 : sliceAll (List.finRange w150D6Packet0199Packet.masses.length) (w150D6Packet0199Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0199_volumes02 : sliceAll (List.finRange w150D6Packet0199Packet.masses.length) (w150D6Packet0199Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0199_volumes03 : sliceAll (List.finRange w150D6Packet0199Packet.masses.length) (w150D6Packet0199Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0199_volumes04 : sliceAll (List.finRange w150D6Packet0199Packet.masses.length) (w150D6Packet0199Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0199_volumes05 : sliceAll (List.finRange w150D6Packet0199Packet.masses.length) (w150D6Packet0199Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0199_volumes06 : sliceAll (List.finRange w150D6Packet0199Packet.masses.length) (w150D6Packet0199Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0199_volumes07 : sliceAll (List.finRange w150D6Packet0199Packet.masses.length) (w150D6Packet0199Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0199_volumes_all : sliceLedger (List.finRange w150D6Packet0199Packet.masses.length) (w150D6Packet0199Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0199_volumes01, w150D6Packet0199_volumes02, w150D6Packet0199_volumes03, w150D6Packet0199_volumes04, w150D6Packet0199_volumes05, w150D6Packet0199_volumes06, w150D6Packet0199_volumes07] <;> decide

def w150D6Packet0199 : List (ChamberPacket 5) := [w150D6Packet0199Packet]

theorem w150D6Packet0199_checked : w150D6Packet0199.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0199_misc w150D6Packet0199_vertices_all_standard w150D6Packet0199_planes_all w150D6Packet0199_pairs_all w150D6Packet0199_volumes_all, rfl⟩

theorem w150D6Packet0199_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0199) 32651735040000000000000 90419328000 = true := by decide +kernel


end Goldbach.DS7.Finite
