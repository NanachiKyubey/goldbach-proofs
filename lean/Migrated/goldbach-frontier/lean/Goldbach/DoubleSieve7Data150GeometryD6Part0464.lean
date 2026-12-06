import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part132
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0464 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3720, 3900, 5244, 5292, 5304, 5340], 8⟩, [⟨![456, 504, 660, 660, 660, 660], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 7, 1, 2, 3, 6]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨9, by decide⟩],
    161390602950985728260058146049113980439322149600564073694406601183814708172957431657134545559034197558476250268697624576⟩,
  ⟨⟨⟨![3744, 3852, 5232, 5292, 5328, 5352], 8⟩, [⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 7, 1, 3, 5, 6]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6516⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2916⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨12, by decide⟩],
    161390602950985728260058146049113980439322149600564073694406613738018178946318959328713391974367029763178131997511909376⟩]

theorem w150D6Packet0464_fast : w150D6Packet0464.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0464_checked : w150D6Packet0464.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0464_fast

theorem w150D6Packet0464_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0464) 32651735040000000000000 1231718400 = true := by decide +kernel

def w150D6Packet0465 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4716, 4812, 6516, 6618, 6642, 6696], 10⟩, [⟨![468, 468, 660, 666, 666, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![480, 480, 648, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 6, 5, 7], ![0, 8, 2, 6, 5, 7], ![0, 9, 1, 3, 4, 5], ![0, 9, 1, 3, 6, 5], ![0, 9, 1, 6, 5, 7], ![0, 9, 8, 6, 5, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 6516⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2460⟩⟩, [0, 1, 2], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 204⟩⟩, [3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨1800, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 2256⟩⟩, [4, 5, 6], [7]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3], [2, 3, 3, 3, 3], [4, 4, 4, 4], [5, 6, 7], [6, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨20, by decide⟩],
    161390602950985728260058146049113980439322149600564073694406613738018181869322233990519228381698009569516503175786397696⟩]

theorem w150D6Packet0465_fast : w150D6Packet0465.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0465_checked : w150D6Packet0465.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0465_fast

theorem w150D6Packet0465_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0465) 32651735040000000000000 615859200 = true := by decide +kernel

def w150D6Packet0466 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6186, 6246, 8388, 8622, 8658, 8700], 13⟩, [⟨![462, 462, 660, 672, 672, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![468, 468, 660, 666, 666, 672], 1⟩, ⟨![480, 480, 648, 660, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![504, 504, 612, 660, 660, 660], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![468, 468, 648, 672, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 3, 7, 6], ![0, 1, 2, 8, 7, 6], ![0, 9, 2, 3, 5, 6], ![0, 9, 2, 3, 7, 6], ![0, 9, 2, 8, 7, 6], ![0, 9, 10, 3, 5, 6], ![0, 9, 10, 3, 7, 6], ![0, 9, 10, 11, 5, 6], ![0, 9, 1, 8, 7, 6], ![0, 9, 12, 1, 7, 6], ![0, 9, 12, 10, 7, 6], ![0, 9, 12, 10, 11, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2940, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2940, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨684, 0⟩⟩, [0, 1, 2, 3], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨6540, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨6540, 0⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3600, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 8772⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 1572⟩⟩, [4, 5, 6, 7, 8, 9], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 8772⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 5172⟩⟩, [10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3600⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3600⟩⟩, [12], [13]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [5, 6, 7, 7, 7, 8, 8, 8, 8], [6, 7, 7, 7, 8, 8, 8, 8], [7, 7, 7, 8, 8, 8, 8], [5, 9, 8, 8, 8, 8], [9, 8, 8, 8, 8], [8, 8, 8, 8], [10, 10, 10], [11, 11], [12], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0790 w150MassD6Chunk0790_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨3, by decide⟩],
    161390602950985728260058146049113980439322149600564073694406613738018181868608610144166248599625191613320430794682925056⟩]

theorem w150D6Packet0466_fast : w150D6Packet0466.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0466_checked : w150D6Packet0466.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0466_fast

theorem w150D6Packet0466_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0466) 32651735040000000000000 1763596800 = true := by decide +kernel

def w150D6Packet0467 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2838, 2850, 3948, 3966, 3978, 4020], 6⟩, [⟨![474, 474, 660, 660, 660, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![468, 468, 660, 666, 666, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![480, 480, 648, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0791 w150MassD6Chunk0791_checked ⟨4, by decide⟩],
    161390602950985728260058146049113980439322149600564073694406613738018181869366835480916287092679880549602996905391947776⟩]

theorem w150D6Packet0467_fast : w150D6Packet0467.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0467_checked : w150D6Packet0467.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0467_fast

theorem w150D6Packet0467_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0467) 32651735040000000000000 27993600 = true := by decide +kernel


end Goldbach.DS7.Finite
