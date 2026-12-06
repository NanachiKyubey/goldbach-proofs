import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part048
import Goldbach.DoubleSieve7Data150MassD6Part049
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0218Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7376, 8500, 9820, 10520, 10600, 10784], 16⟩, [⟨![456, 576, 576, 660, 660, 672], 1⟩, ⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![456, 570, 570, 660, 668, 676], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![456, 574, 574, 660, 660, 676], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 3, 8, 4, 5], ![0, 1, 3, 8, 9, 5], ![0, 1, 3, 10, 8, 9], ![0, 1, 6, 3, 9, 5], ![0, 1, 6, 3, 10, 9], ![0, 1, 6, 11, 9, 5], ![0, 1, 6, 11, 7, 5], ![0, 1, 6, 12, 10, 9], ![0, 1, 6, 12, 11, 9], ![0, 13, 14, 3, 4, 5], ![0, 13, 3, 8, 4, 5], ![0, 13, 3, 8, 9, 5], ![0, 13, 3, 10, 8, 9], ![0, 15, 14, 3, 4, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 2, 6, 3, 5], ![0, 15, 2, 6, 7, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨6312, 0⟩⟩, [0, 3, 4, 5, 17], [1, 2, 6, 7, 8, 9, 10, 11, 18, 19]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 44⟩, ⟨0, 46⟩, ⟨0, 44⟩, ⟨0, 45⟩], ⟨0, 132012⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 14⟩, ⟨0, 16⟩, ⟨0, 14⟩, ⟨0, 15⟩], ⟨0, 37332⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨7, 0⟩, ⟨8, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨13716, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨5196, 0⟩⟩, [1, 6, 7, 10, 18], [2, 8, 9, 11, 19]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨20016, 0⟩⟩, [3, 13], [4, 14]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨41, 0⟩, ⟨0, 0⟩], ⟨45756, 0⟩⟩, [3, 4, 13, 14], [5, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 28⟩, ⟨0, 32⟩, ⟨11, 0⟩, ⟨0, 30⟩], ⟨0, 48924⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨27, 0⟩, ⟨25, 0⟩, ⟨26, 0⟩, ⟨26, 0⟩], ⟨82056, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨38, 0⟩, ⟨40, 0⟩, ⟨26, 0⟩, ⟨39, 0⟩], ⟨99684, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨14508, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨45, 0⟩], ⟨49716, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨21, 0⟩, ⟨22, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨62520, 0⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6972, 0⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [6, 7, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 4, 4, 4, 4], [7, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 4, 4, 4, 4], [0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 4, 4, 4, 4], [8, 5, 5, 9, 9, 3, 3, 3, 3, 4, 4, 4, 4], [5, 5, 9, 9, 3, 3, 3, 3, 4, 4, 4, 4], [10, 11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [5, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4], [12, 12, 12, 13, 13, 13, 13], [6, 7, 13, 13, 13, 13], [7, 13, 13, 13, 13], [13, 13, 13, 13], [14, 14, 14], [0, 0], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0288 w150MassD6Chunk0288_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0289 w150MassD6Chunk0289_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0289 w150MassD6Chunk0289_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0289 w150MassD6Chunk0289_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0289 w150MassD6Chunk0289_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0289 w150MassD6Chunk0289_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0289 w150MassD6Chunk0289_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0289 w150MassD6Chunk0289_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0289 w150MassD6Chunk0289_checked ⟨7, by decide⟩],
    161390602950985728260060282036149901348455975827241599846784705661039610862524529497087665832634826864111030134886105088⟩

theorem w150D6Packet0218_misc : w150D6Packet0218Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0218_vertices01 : sliceAll w150D6Packet0218Packet.geometry.vertices (fastVertexTest w150D6Packet0218Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0218_vertices02 : sliceAll w150D6Packet0218Packet.geometry.vertices (fastVertexTest w150D6Packet0218Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0218_vertices03 : sliceAll w150D6Packet0218Packet.geometry.vertices (fastVertexTest w150D6Packet0218Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0218_vertices04 : sliceAll w150D6Packet0218Packet.geometry.vertices (fastVertexTest w150D6Packet0218Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0218_vertices_all : sliceLedger w150D6Packet0218Packet.geometry.vertices (fastVertexTest w150D6Packet0218Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0218_vertices01, w150D6Packet0218_vertices02, w150D6Packet0218_vertices03, w150D6Packet0218_vertices04] <;> decide

theorem w150D6Packet0218_vertices_all_standard : sliceLedger w150D6Packet0218Packet.geometry.vertices (w150D6Packet0218Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0218_vertices_all

theorem w150D6Packet0218_planes01 : sliceAll w150D6Packet0218Packet.geometry.planes (fun G => G.check w150D6Packet0218Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0218_planes02 : sliceAll w150D6Packet0218Packet.geometry.planes (fun G => G.check w150D6Packet0218Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0218_planes03 : sliceAll w150D6Packet0218Packet.geometry.planes (fun G => G.check w150D6Packet0218Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0218_planes04 : sliceAll w150D6Packet0218Packet.geometry.planes (fun G => G.check w150D6Packet0218Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0218_planes05 : sliceAll w150D6Packet0218Packet.geometry.planes (fun G => G.check w150D6Packet0218Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0218_planes_all : sliceLedger w150D6Packet0218Packet.geometry.planes (fun G => G.check w150D6Packet0218Packet.geometry) 0 [3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0218_planes01, w150D6Packet0218_planes02, w150D6Packet0218_planes03, w150D6Packet0218_planes04, w150D6Packet0218_planes05] <;> decide

theorem w150D6Packet0218_pairs01 : sliceAll (List.range w150D6Packet0218Packet.geometry.faces.length) w150D6Packet0218Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0218_pairs02 : sliceAll (List.range w150D6Packet0218Packet.geometry.faces.length) w150D6Packet0218Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0218_pairs03 : sliceAll (List.range w150D6Packet0218Packet.geometry.faces.length) w150D6Packet0218Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0218_pairs04 : sliceAll (List.range w150D6Packet0218Packet.geometry.faces.length) w150D6Packet0218Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0218_pairs05 : sliceAll (List.range w150D6Packet0218Packet.geometry.faces.length) w150D6Packet0218Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0218_pairs_all : sliceLedger (List.range w150D6Packet0218Packet.geometry.faces.length) w150D6Packet0218Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0218_pairs01, w150D6Packet0218_pairs02, w150D6Packet0218_pairs03, w150D6Packet0218_pairs04, w150D6Packet0218_pairs05] <;> decide

theorem w150D6Packet0218_volumes01 : sliceAll (List.finRange w150D6Packet0218Packet.masses.length) (w150D6Packet0218Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0218_volumes02 : sliceAll (List.finRange w150D6Packet0218Packet.masses.length) (w150D6Packet0218Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0218_volumes03 : sliceAll (List.finRange w150D6Packet0218Packet.masses.length) (w150D6Packet0218Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0218_volumes04 : sliceAll (List.finRange w150D6Packet0218Packet.masses.length) (w150D6Packet0218Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0218_volumes05 : sliceAll (List.finRange w150D6Packet0218Packet.masses.length) (w150D6Packet0218Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0218_volumes06 : sliceAll (List.finRange w150D6Packet0218Packet.masses.length) (w150D6Packet0218Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0218_volumes07 : sliceAll (List.finRange w150D6Packet0218Packet.masses.length) (w150D6Packet0218Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0218_volumes_all : sliceLedger (List.finRange w150D6Packet0218Packet.masses.length) (w150D6Packet0218Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0218_volumes01, w150D6Packet0218_volumes02, w150D6Packet0218_volumes03, w150D6Packet0218_volumes04, w150D6Packet0218_volumes05, w150D6Packet0218_volumes06, w150D6Packet0218_volumes07] <;> decide

def w150D6Packet0218 : List (ChamberPacket 5) := [w150D6Packet0218Packet]

theorem w150D6Packet0218_checked : w150D6Packet0218.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0218_misc w150D6Packet0218_vertices_all_standard w150D6Packet0218_planes_all w150D6Packet0218_pairs_all w150D6Packet0218_volumes_all, rfl⟩

theorem w150D6Packet0218_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0218) 32651735040000000000000 3077913600 = true := by decide +kernel


end Goldbach.DS7.Finite
