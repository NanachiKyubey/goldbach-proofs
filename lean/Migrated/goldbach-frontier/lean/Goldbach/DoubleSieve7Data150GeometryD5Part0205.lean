import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part025
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0205 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6484, 9282, 9346, 9568, 15720], 14⟩, [⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![456, 672, 672, 676, 1124], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![480, 660, 660, 684, 1116], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![480, 660, 660, 676, 1124], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩, ⟨![456, 668, 672, 676, 1128], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![456, 670, 670, 676, 1128], 1⟩, ⟨![476, 660, 660, 676, 1128], 1⟩, ⟨![456, 660, 660, 696, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 4, 5], ![0, 1, 3, 6, 5], ![0, 7, 1, 2, 4], ![0, 7, 1, 4, 5], ![0, 7, 8, 9, 10], ![0, 7, 8, 1, 5], ![0, 7, 8, 10, 5], ![0, 11, 1, 6, 5], ![0, 11, 12, 6, 5], ![0, 11, 12, 10, 5], ![0, 11, 8, 1, 5], ![0, 11, 8, 10, 5], ![0, 11, 8, 9, 10], ![0, 11, 13, 9, 10], ![0, 11, 13, 12, 10]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 8], [3, 4, 5, 6, 7, 11, 12]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 9228⟩⟩, [0, 1, 2], [8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6744⟩⟩, [0, 1, 2], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3600⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 9684⟩⟩, [3, 4], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 3⟩], ⟨0, 7404⟩⟩, [3, 4, 5, 6, 7], [8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3144⟩⟩, [3, 4, 5, 6, 7], [13, 14, 15]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨8316, 0⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 15⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨0, 22668⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 20⟩, ⟨0, 28⟩, ⟨0, 20⟩, ⟨0, 15⟩], ⟨0, 51420⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 5⟩], ⟨0, 17748⟩⟩, [8, 9, 10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 32⟩, ⟨0, 16⟩, ⟨0, 15⟩], ⟨0, 53244⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨40, 0⟩, ⟨15, 0⟩], ⟨42300, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 24⟩, ⟨0, 24⟩, ⟨0, 15⟩], ⟨0, 49596⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 10⟩, ⟨0, 5⟩], ⟨0, 16380⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨1368, 0⟩⟩, [14], [15]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3], [4, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3], [0, 5, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8], [5, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8], [9, 9, 7, 7, 7, 7, 7, 8, 8, 8], [10, 7, 7, 7, 7, 7, 8, 8, 8], [7, 7, 7, 7, 7, 8, 8, 8], [11, 11, 1, 1, 12, 12, 12], [13, 14, 14, 12, 12, 12], [14, 14, 12, 12, 12], [15, 12, 12, 12], [12, 12, 12], [16, 16], [17], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨31, by decide⟩],
    14134775043854947337152168718656823514756295852248895515239018233279283200⟩,
  ⟨⟨⟨![4140, 5966, 5994, 6120, 10180], 9⟩, [⟨![456, 670, 670, 676, 1128], 1⟩, ⟨![456, 668, 672, 676, 1128], 1⟩, ⟨![456, 668, 668, 676, 1132], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![456, 660, 660, 696, 1128], 1⟩, ⟨![476, 660, 660, 676, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨5, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨5, 0⟩], ⟨8340, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨8340, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨6312, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨6312, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨37, by decide⟩],
    14134775043854947337152168718656801736684812912187233859264142600113750016⟩,
  ⟨⟨⟨![3664, 5296, 5344, 5424, 9072], 8⟩, [⟨![456, 660, 672, 676, 1136], 1⟩, ⟨![456, 660, 668, 676, 1140], 1⟩, ⟨![456, 668, 668, 676, 1132], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![456, 668, 672, 676, 1128], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4740, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨2712, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨41, by decide⟩],
    14134775043854947337152168718656801736684812912187384974991592229737332736⟩]

theorem w150D5Packet0205_fast : w150D5Packet0205.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0205_checked : w150D5Packet0205.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0205_fast

theorem w150D5Packet0205_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0205) 96745881600000000 7366656 = true := by decide +kernel

def w150D5Packet0206 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2288, 3308, 3316, 3388, 5700], 5⟩, [⟨![456, 660, 660, 676, 1148], 1⟩, ⟨![456, 660, 668, 676, 1140], 1⟩, ⟨![456, 668, 668, 676, 1132], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨42, by decide⟩],
    14134775043854947337152168718656801736684812912187385565286839638489563136⟩,
  ⟨⟨⟨![7110, 7968, 8016, 9828, 10278], 12⟩, [⟨![660, 660, 660, 810, 810], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![480, 660, 660, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![594, 660, 660, 786, 900], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![660, 672, 672, 798, 798], 1⟩, ⟨![660, 672, 672, 786, 810], 1⟩, ⟨![660, 660, 672, 786, 822], 1⟩, ⟨![660, 660, 672, 804, 804], 1⟩, ⟨![660, 660, 660, 786, 834], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 5, 6, 4], ![0, 7, 1, 3, 4], ![0, 7, 1, 6, 4], ![0, 7, 8, 6, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 3, 4], ![0, 7, 10, 9, 4], ![0, 11, 5, 6, 4], ![0, 11, 8, 6, 4], ![0, 11, 8, 9, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨17, 0⟩, ⟨0, 21⟩, ⟨0, 4⟩], ⟨0, 7200⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨293, 0⟩, ⟨8, 0⟩, ⟨0, 22⟩], ⟨186120, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨15480, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 11⟩], ⟨0, 990⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩], ⟨0, 20730⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨4260, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2130⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [5, 10], [6, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨1470, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 26⟩], ⟨0, 34260⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨11220, 0⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [0, 4, 4, 5, 5, 6, 6, 6], [4, 4, 5, 5, 6, 6, 6], [7, 8, 8, 6, 6, 6], [8, 8, 6, 6, 6], [9, 6, 6, 6], [6, 6, 6], [10, 10], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨54, by decide⟩],
    14134775043854947337152145334631279562454092785237825548811160815545614336⟩,
  ⟨⟨⟨![4212, 5304, 5328, 6732, 7224], 8⟩, [⟨![594, 660, 660, 786, 900], 1⟩, ⟨![480, 660, 660, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 3, 4]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨2, 0⟩, ⟨0, 19⟩], ⟨0, 34932⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 34932⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨19, 0⟩], ⟨47472, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨2, by decide⟩],
    14134775043854947337152145334630931113310365744251239053213150684897083392⟩,
  ⟨⟨⟨![2352, 3312, 3324, 4488, 4524], 5⟩, [⟨![468, 660, 660, 900, 912], 1⟩, ⟨![480, 660, 660, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨3, by decide⟩],
    14134775043854947337152145334630931113310365754154759367496192884056522752⟩]

theorem w150D5Packet0206_fast : w150D5Packet0206.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0206_checked : w150D5Packet0206.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0206_fast

theorem w150D5Packet0206_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0206) 96745881600000000 274808832 = true := by decide +kernel


end Goldbach.DS7.Finite
