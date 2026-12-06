import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part007
import Goldbach.DoubleSieve7Data150MassD6Part008
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0037Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9010, 10148, 10768, 11174, 11564, 12136], 18⟩, [⟨![540, 576, 576, 576, 660, 672], 1⟩, ⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 3], ![0, 1, 8, 2, 6, 7], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 6, 3, 4], ![0, 9, 2, 6, 7, 3], ![0, 9, 13, 10, 11, 4], ![0, 9, 13, 10, 3, 4], ![0, 9, 13, 14, 10, 3], ![0, 9, 13, 14, 7, 3], ![0, 9, 13, 6, 3, 4], ![0, 9, 13, 6, 7, 3], ![0, 15, 9, 13, 6, 7], ![0, 15, 9, 13, 14, 7], ![0, 15, 9, 2, 6, 7], ![0, 15, 8, 2, 6, 7]], [
      ⟨⟨![⟨41, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨49716, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨54180, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨18, 0⟩], ⟨54432, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨49716, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨26, 0⟩, ⟨36, 0⟩], ⟨97704, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 19⟩, ⟨0, 20⟩, ⟨0, 13⟩, ⟨0, 18⟩], ⟨0, 48852⟩⟩, [4, 5, 10], [6, 11]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 13⟩, ⟨0, 18⟩], ⟨0, 47736⟩⟩, [4, 5, 6, 10, 11, 12], [7, 8, 9, 13, 14, 15]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨16488, 0⟩⟩, [4, 5, 6], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 1⟩, ⟨0, 6⟩], ⟨0, 12600⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 95⟩, ⟨0, 95⟩, ⟨0, 13⟩, ⟨0, 78⟩], ⟨0, 172728⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨234, 0⟩, ⟨247, 0⟩, ⟨247, 0⟩, ⟨247, 0⟩, ⟨252, 0⟩], ⟨719496, 0⟩⟩, [7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 91⟩, ⟨0, 99⟩, ⟨0, 13⟩, ⟨0, 78⟩], ⟨0, 172728⟩⟩, [8, 14], [9, 15]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨16488, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 234⟩, ⟨0, 253⟩, ⟨0, 241⟩, ⟨0, 247⟩, ⟨0, 252⟩], ⟨0, 719496⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩], ⟨117816, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 40⟩, ⟨0, 40⟩, ⟨0, 41⟩, ⟨0, 41⟩], ⟨0, 117816⟩⟩, [16, 17], [18]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 40⟩, ⟨0, 40⟩, ⟨0, 41⟩, ⟨0, 38⟩], ⟨0, 115836⟩⟩, [16, 17, 18], [19]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [5, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [10, 10, 11, 11, 11, 11, 11, 11, 9, 9, 9, 9], [12, 11, 11, 11, 11, 11, 11, 9, 9, 9, 9], [11, 11, 11, 11, 11, 11, 9, 9, 9, 9], [6, 13, 13, 7, 7, 9, 9, 9, 9], [13, 13, 7, 7, 9, 9, 9, 9], [7, 14, 14, 9, 9, 9, 9], [14, 14, 9, 9, 9, 9], [12, 9, 9, 9, 9], [9, 9, 9, 9], [15, 16, 17], [16, 17], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0041 w150MassD6Chunk0041_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0041 w150MassD6Chunk0041_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0041 w150MassD6Chunk0041_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0041 w150MassD6Chunk0041_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0041 w150MassD6Chunk0041_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0041 w150MassD6Chunk0041_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0041 w150MassD6Chunk0041_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0041 w150MassD6Chunk0041_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0042 w150MassD6Chunk0042_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0042 w150MassD6Chunk0042_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0042 w150MassD6Chunk0042_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0042 w150MassD6Chunk0042_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0042 w150MassD6Chunk0042_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0042 w150MassD6Chunk0042_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0042 w150MassD6Chunk0042_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0042 w150MassD6Chunk0042_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0042 w150MassD6Chunk0042_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0042 w150MassD6Chunk0042_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0042 w150MassD6Chunk0042_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0043 w150MassD6Chunk0043_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558722716428517437488774547511282775940023188117676498891637009983484430516135768621056⟩

theorem w150D6Packet0037_misc : w150D6Packet0037Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0037_vertices01 : sliceAll w150D6Packet0037Packet.geometry.vertices (fastVertexTest w150D6Packet0037Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0037_vertices02 : sliceAll w150D6Packet0037Packet.geometry.vertices (fastVertexTest w150D6Packet0037Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0037_vertices03 : sliceAll w150D6Packet0037Packet.geometry.vertices (fastVertexTest w150D6Packet0037Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0037_vertices04 : sliceAll w150D6Packet0037Packet.geometry.vertices (fastVertexTest w150D6Packet0037Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0037_vertices_all : sliceLedger w150D6Packet0037Packet.geometry.vertices (fastVertexTest w150D6Packet0037Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0037_vertices01, w150D6Packet0037_vertices02, w150D6Packet0037_vertices03, w150D6Packet0037_vertices04] <;> decide

theorem w150D6Packet0037_vertices_all_standard : sliceLedger w150D6Packet0037Packet.geometry.vertices (w150D6Packet0037Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0037_vertices_all

theorem w150D6Packet0037_planes01 : sliceAll w150D6Packet0037Packet.geometry.planes (fun G => G.check w150D6Packet0037Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0037_planes02 : sliceAll w150D6Packet0037Packet.geometry.planes (fun G => G.check w150D6Packet0037Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0037_planes03 : sliceAll w150D6Packet0037Packet.geometry.planes (fun G => G.check w150D6Packet0037Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0037_planes04 : sliceAll w150D6Packet0037Packet.geometry.planes (fun G => G.check w150D6Packet0037Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0037_planes05 : sliceAll w150D6Packet0037Packet.geometry.planes (fun G => G.check w150D6Packet0037Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0037_planes06 : sliceAll w150D6Packet0037Packet.geometry.planes (fun G => G.check w150D6Packet0037Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0037_planes_all : sliceLedger w150D6Packet0037Packet.geometry.planes (fun G => G.check w150D6Packet0037Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0037_planes01, w150D6Packet0037_planes02, w150D6Packet0037_planes03, w150D6Packet0037_planes04, w150D6Packet0037_planes05, w150D6Packet0037_planes06] <;> decide

theorem w150D6Packet0037_pairs01 : sliceAll (List.range w150D6Packet0037Packet.geometry.faces.length) w150D6Packet0037Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0037_pairs02 : sliceAll (List.range w150D6Packet0037Packet.geometry.faces.length) w150D6Packet0037Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0037_pairs03 : sliceAll (List.range w150D6Packet0037Packet.geometry.faces.length) w150D6Packet0037Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0037_pairs04 : sliceAll (List.range w150D6Packet0037Packet.geometry.faces.length) w150D6Packet0037Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0037_pairs05 : sliceAll (List.range w150D6Packet0037Packet.geometry.faces.length) w150D6Packet0037Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0037_pairs_all : sliceLedger (List.range w150D6Packet0037Packet.geometry.faces.length) w150D6Packet0037Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0037_pairs01, w150D6Packet0037_pairs02, w150D6Packet0037_pairs03, w150D6Packet0037_pairs04, w150D6Packet0037_pairs05] <;> decide

theorem w150D6Packet0037_volumes01 : sliceAll (List.finRange w150D6Packet0037Packet.masses.length) (w150D6Packet0037Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0037_volumes02 : sliceAll (List.finRange w150D6Packet0037Packet.masses.length) (w150D6Packet0037Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0037_volumes03 : sliceAll (List.finRange w150D6Packet0037Packet.masses.length) (w150D6Packet0037Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0037_volumes04 : sliceAll (List.finRange w150D6Packet0037Packet.masses.length) (w150D6Packet0037Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0037_volumes05 : sliceAll (List.finRange w150D6Packet0037Packet.masses.length) (w150D6Packet0037Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0037_volumes06 : sliceAll (List.finRange w150D6Packet0037Packet.masses.length) (w150D6Packet0037Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0037_volumes07 : sliceAll (List.finRange w150D6Packet0037Packet.masses.length) (w150D6Packet0037Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0037_volumes_all : sliceLedger (List.finRange w150D6Packet0037Packet.masses.length) (w150D6Packet0037Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0037_volumes01, w150D6Packet0037_volumes02, w150D6Packet0037_volumes03, w150D6Packet0037_volumes04, w150D6Packet0037_volumes05, w150D6Packet0037_volumes06, w150D6Packet0037_volumes07] <;> decide

def w150D6Packet0037 : List (ChamberPacket 5) := [w150D6Packet0037Packet]

theorem w150D6Packet0037_checked : w150D6Packet0037.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0037_misc w150D6Packet0037_vertices_all_standard w150D6Packet0037_planes_all w150D6Packet0037_pairs_all w150D6Packet0037_volumes_all, rfl⟩

theorem w150D6Packet0037_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0037) 32651735040000000000000 111231744000 = true := by decide +kernel


end Goldbach.DS7.Finite
