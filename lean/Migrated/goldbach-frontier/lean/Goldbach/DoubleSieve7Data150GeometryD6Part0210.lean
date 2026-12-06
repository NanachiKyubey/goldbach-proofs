import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part047
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0210 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5154, 5178, 6162, 6186, 6624, 6696], 10⟩, [⟨![474, 474, 660, 660, 660, 672], 1⟩, ⟨![558, 558, 576, 576, 660, 672], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![480, 480, 648, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 9, 4], ![0, 6, 7, 8, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨27, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨28, 0⟩], ⟨49284, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 13⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨13, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 11220⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 1320⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0279 w150MassD6Chunk0279_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0279 w150MassD6Chunk0279_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0279 w150MassD6Chunk0279_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0279 w150MassD6Chunk0279_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨0, by decide⟩],
    161390602950985728260060282036149901349404544622270243246521216442540538522136782522524109312405661190153019867478884352⟩]

theorem w150D6Packet0210_fast : w150D6Packet0210.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0210_checked : w150D6Packet0210.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0210_fast

theorem w150D6Packet0210_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0210) 32651735040000000000000 1931558400 = true := by decide +kernel

def w150D6Packet0211 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6624, 6816, 6864, 6912, 7968, 8016], 12⟩, [⟨![534, 582, 582, 582, 660, 660], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![546, 570, 570, 570, 672, 672], 1⟩, ⟨![540, 576, 576, 576, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 7, 5, 9], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 8, 3, 5], ![0, 10, 1, 8, 5, 9], ![0, 10, 11, 1, 8, 9]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [3, 4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [3, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [1, 1, 5], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨10, by decide⟩],
    161390602950985728260060282036149901349404544621386819714132024277748886848717447112407472245655000924667351858952536064⟩]

theorem w150D6Packet0211_fast : w150D6Packet0211.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0211_checked : w150D6Packet0211.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0211_fast

theorem w150D6Packet0211_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0211) 32651735040000000000000 1455667200 = true := by decide +kernel

def w150D6Packet0212 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6678, 6774, 6834, 6930, 7956, 8028], 12⟩, [⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 7, 5, 9], ![0, 10, 8, 2, 3, 5], ![0, 10, 8, 2, 7, 5], ![0, 10, 8, 7, 5, 9], ![0, 10, 11, 7, 5, 9]], [
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1140, 0⟩⟩, [1, 3, 6], [2, 4, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [3, 4, 6, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [3, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [3, 4, 5], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨20, by decide⟩],
    161390602950985728260060282036149901349404544621386819714132024277748889771720721774213308652985980731005723037227024384⟩]

theorem w150D6Packet0212_fast : w150D6Packet0212.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0212_checked : w150D6Packet0212.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0212_fast

theorem w150D6Packet0212_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0212) 32651735040000000000000 895795200 = true := by decide +kernel

def w150D6Packet0213 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6696, 6744, 6792, 6984, 7968, 8016], 12⟩, [⟨![558, 558, 558, 606, 660, 660], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![558, 558, 558, 582, 672, 672], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 4, 9, 5], ![0, 10, 11, 4, 9, 5], ![0, 10, 8, 3, 4, 5], ![0, 10, 8, 3, 6, 5], ![0, 10, 8, 4, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [0, 3, 7], [1, 4, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2940, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [3, 4, 7, 8], [5, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4716, 0⟩⟩, [6], [7, 8, 9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 5], [0, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨30, by decide⟩],
    161390602950985728260060282036149901349404544621386819714132024277748889771007097927860328870913162774809650656123551744⟩]

theorem w150D6Packet0213_fast : w150D6Packet0213.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0213_checked : w150D6Packet0213.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0213_fast

theorem w150D6Packet0213_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0213) 32651735040000000000000 1455667200 = true := by decide +kernel


end Goldbach.DS7.Finite
