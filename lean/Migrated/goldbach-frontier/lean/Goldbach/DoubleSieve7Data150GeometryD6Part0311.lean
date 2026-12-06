import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part086
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0311 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5118, 5126, 6134, 6142, 6728, 6752], 10⟩, [⟨![466, 466, 660, 660, 672, 676], 1⟩, ⟨![558, 558, 568, 568, 672, 676], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨91, 0⟩, ⟨0, 0⟩, ⟨92, 0⟩, ⟨92, 0⟩], ⟨164484, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨46, 0⟩, ⟨0, 45⟩, ⟨47, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨0, 46⟩, ⟨45, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 32904⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩], ⟨0, 1320⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨5, by decide⟩],
    161390602950985728260060282036118072661325749482140204509729926399582937987351764554226992117273262454151393373434413056⟩]

theorem w150D6Packet0311_fast : w150D6Packet0311.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0311_checked : w150D6Packet0311.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0311_fast

theorem w150D6Packet0311_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0311) 32651735040000000000000 26380800 = true := by decide +kernel

def w150D6Packet0312 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6660, 6760, 6788, 6816, 8080, 8096], 12⟩, [⟨![546, 570, 570, 570, 672, 672], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![550, 566, 566, 566, 676, 676], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 7, 5, 9], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 8, 3, 5], ![0, 10, 1, 8, 5, 9], ![0, 10, 11, 1, 8, 9]], [
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [3, 4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [3, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [1, 1, 5], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨15, by decide⟩],
    161390602950985728260060282036118072661325749481256780977340734234791286313932429144110355050522602188665725364908064768⟩]

theorem w150D6Packet0312_fast : w150D6Packet0312.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0312_checked : w150D6Packet0312.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0312_fast

theorem w150D6Packet0312_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0312) 32651735040000000000000 30182400 = true := by decide +kernel

def w150D6Packet0313 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6690, 6738, 6774, 6822, 8076, 8100], 12⟩, [⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 7, 5, 9], ![0, 10, 8, 2, 3, 5], ![0, 10, 8, 2, 7, 5], ![0, 10, 8, 7, 5, 9], ![0, 10, 11, 7, 5, 9]], [
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [1, 3, 6], [2, 4, 7]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [3, 4, 6, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [3, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [3, 4, 5], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨25, by decide⟩],
    161390602950985728260060282036118072661325749481256780977340734234791289236935703805916191457853581995004096543182553088⟩]

theorem w150D6Packet0313_fast : w150D6Packet0313.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0313_checked : w150D6Packet0313.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0313_fast

theorem w150D6Packet0313_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0313) 32651735040000000000000 11750400 = true := by decide +kernel

def w150D6Packet0314 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6696, 6724, 6752, 6852, 8080, 8096], 12⟩, [⟨![558, 558, 558, 582, 672, 672], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![562, 562, 562, 562, 676, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![558, 558, 558, 574, 676, 676], 1⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 4, 9, 5], ![0, 10, 11, 4, 9, 5], ![0, 10, 8, 3, 4, 5], ![0, 10, 8, 3, 6, 5], ![0, 10, 8, 4, 9, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨7200, 0⟩⟩, [0, 3, 7], [1, 4, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3486⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4158⟩⟩, [3, 4, 7, 8], [5, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨8316, 0⟩⟩, [6], [7, 8, 9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 5], [0, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0514 w150MassD6Chunk0514_checked ⟨35, by decide⟩],
    161390602950985728260060282036118072661325749481256780977340734234791289236222079959563211675780764038808024162079080448⟩]

theorem w150D6Packet0314_fast : w150D6Packet0314.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0314_checked : w150D6Packet0314.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0314_fast

theorem w150D6Packet0314_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0314) 32651735040000000000000 30182400 = true := by decide +kernel


end Goldbach.DS7.Finite
