import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part002

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0021 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4098, 5310, 9054, 10338], 8⟩, [⟨![612, 660, 1128, 1200], 1⟩, ⟨![456, 672, 1128, 1344], 1⟩, ⟨![600, 672, 1128, 1200], 1⟩, ⟨![600, 660, 1140, 1200], 1⟩, ⟨![456, 660, 1140, 1344], 1⟩, ⟨![456, 666, 1128, 1350], 1⟩, ⟨![456, 660, 1134, 1350], 1⟩, ⟨![462, 660, 1128, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 1, 4], ![0, 5, 6, 4], ![0, 5, 6, 7]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 1⟩], ⟨0, 10320⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 23856⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 27⟩, ⟨0, 27⟩], ⟨0, 49500⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 26⟩, ⟨0, 13⟩], ⟨0, 32436⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 26⟩, ⟨0, 26⟩], ⟨0, 47100⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 1, 1, 2], [1, 1, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨45, by decide⟩],
    22835960701318708560336580656676573853938417664⟩,
  ⟨⟨⟨![1830, 2646, 4518, 5406], 4⟩, [⟨![456, 660, 1128, 1356], 1⟩, ⟨![456, 666, 1128, 1350], 1⟩, ⟨![456, 660, 1134, 1350], 1⟩, ⟨![462, 660, 1128, 1350], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨46, by decide⟩],
    22835960701318708560336580361528668674585591808⟩,
  ⟨⟨⟨![2892, 3996, 7278, 7434], 6⟩, [⟨![456, 660, 1242, 1242], 1⟩, ⟨![456, 672, 1236, 1236], 1⟩, ⟨![528, 672, 1200, 1200], 1⟩, ⟨![456, 672, 1200, 1272], 1⟩, ⟨![540, 660, 1200, 1200], 1⟩, ⟨![456, 660, 1200, 1284], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 2⟩], ⟨0, 7104⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨7, 0⟩, ⟨2, 0⟩], ⟨7560, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨49, by decide⟩],
    22835960701318708540529540028110489446964592640⟩,
  ⟨⟨⟨![3849, 4040, 4048, 9663], 6⟩, [⟨![660, 672, 672, 1596], 1⟩, ⟨![627, 672, 672, 1629], 1⟩, ⟨![619, 676, 676, 1629], 1⟩, ⟨![623, 672, 676, 1629], 1⟩, ⟨![660, 676, 676, 1588], 1⟩, ⟨![660, 672, 676, 1592], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨37, 0⟩], ⟨30192, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 37⟩, ⟨37, 0⟩], ⟨2640, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨52, by decide⟩],
    22835960531177530130855668064265882352578723840⟩,
  ⟨⟨⟨![3567, 4040, 4048, 9945], 6⟩, [⟨![627, 672, 672, 1629], 1⟩, ⟨![570, 672, 672, 1686], 1⟩, ⟨![562, 676, 676, 1686], 1⟩, ⟨![566, 672, 676, 1686], 1⟩, ⟨![619, 676, 676, 1629], 1⟩, ⟨![623, 672, 676, 1629], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨61, 0⟩], ⟨46188, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 53⟩, ⟨61, 0⟩], ⟨7884, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨55, by decide⟩],
    22835960531177530130855668027372394205159620608⟩,
  ⟨⟨⟨![3225, 4040, 4048, 10287], 6⟩, [⟨![570, 672, 672, 1686], 1⟩, ⟨![513, 672, 672, 1743], 1⟩, ⟨![505, 676, 676, 1743], 1⟩, ⟨![509, 672, 676, 1743], 1⟩, ⟨![562, 676, 676, 1686], 1⟩, ⟨![566, 672, 676, 1686], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨61, 0⟩], ⟨45960, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 53⟩, ⟨61, 0⟩], ⟨7656, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨58, by decide⟩],
    22835960531177530130855668008925650131450068992⟩,
  ⟨⟨⟨![2955, 4040, 4048, 10557], 6⟩, [⟨![513, 672, 672, 1743], 1⟩, ⟨![480, 672, 672, 1776], 1⟩, ⟨![472, 676, 676, 1776], 1⟩, ⟨![476, 672, 676, 1776], 1⟩, ⟨![505, 676, 676, 1743], 1⟩, ⟨![509, 672, 676, 1743], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨37, 0⟩], ⟨29604, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 29⟩, ⟨37, 0⟩], ⟨7428, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨61, by decide⟩],
    22835960531177530130855667999702278094595293184⟩,
  ⟨⟨⟨![2796, 4040, 4048, 10716], 6⟩, [⟨![456, 672, 672, 1800], 1⟩, ⟨![480, 672, 672, 1776], 1⟩, ⟨![472, 676, 676, 1776], 1⟩, ⟨![476, 672, 676, 1776], 1⟩, ⟨![456, 676, 676, 1792], 1⟩, ⟨![456, 672, 676, 1796], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨5, 0⟩], ⟨2232, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨5, 0⟩], ⟨0, 456⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨64, by decide⟩],
    22835960531177530130855667995090592076167905280⟩,
  ⟨⟨⟨![3776, 4044, 4532, 9248], 6⟩, [⟨![660, 672, 786, 1482], 1⟩, ⟨![660, 676, 692, 1572], 1⟩, ⟨![570, 672, 786, 1572], 1⟩, ⟨![566, 676, 786, 1572], 1⟩, ⟨![660, 672, 696, 1572], 1⟩, ⟨![660, 676, 786, 1478], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 33156⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨47, 0⟩, ⟨2, 0⟩], ⟨34476, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨67, by decide⟩],
    22835960531177527595554467681594055653809192960⟩]

theorem w150D4Packet0021_checked : w150D4Packet0021.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0021_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0021) 1679616000000 1710240 = true := by decide +kernel

def w150D4Packet0022 : List (ChamberPacket 3) := [
  ⟨⟨⟨![6040, 6740, 7236, 15984], 10⟩, [⟨![660, 676, 676, 1588], 1⟩, ⟨![619, 676, 676, 1629], 1⟩, ⟨![513, 672, 786, 1629], 1⟩, ⟨![509, 676, 786, 1629], 1⟩, ⟨![623, 672, 676, 1629], 1⟩, ⟨![570, 672, 786, 1572], 1⟩, ⟨![566, 676, 786, 1572], 1⟩, ⟨![660, 676, 692, 1572], 1⟩, ⟨![660, 672, 696, 1572], 1⟩, ⟨![660, 672, 676, 1592], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 2, 3], ![0, 5, 6, 3], ![0, 7, 5, 6], ![0, 7, 8, 5], ![0, 9, 4, 2], ![0, 9, 5, 2], ![0, 9, 8, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 2⟩], ⟨0, 38532⟩⟩, [0, 2, 3], [1, 6, 7, 8]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨110, 0⟩, ⟨151, 0⟩], ⟨249036, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2012, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 37⟩, ⟨4, 0⟩], ⟨0, 19668⟩⟩, [0, 1], [6, 7, 8]⟩,
      ⟨⟨![⟨220, 0⟩, ⟨3355, 0⟩, ⟨302, 0⟩], ⟨2617332, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨47, 0⟩], ⟨105252, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩], ⟨0, 29100⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 4716⟩⟩, [4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 0⟩, ⟨147, 0⟩], ⟨171972, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1336, 0⟩⟩, [6], [8]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩], ⟨13344, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3], [1, 1, 2, 2, 3, 3, 3], [4, 5, 5, 0, 0, 0], [5, 5, 0, 0, 0], [6, 7, 7, 7], [7, 7, 7], [8, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨76, by decide⟩],
    22835960531177527595554467607807079359172313088⟩,
  ⟨⟨⟨![4760, 6068, 6630, 14942], 9⟩, [⟨![456, 676, 786, 1682], 1⟩, ⟨![456, 672, 786, 1686], 1⟩, ⟨![562, 676, 676, 1686], 1⟩, ⟨![566, 672, 676, 1686], 1⟩, ⟨![456, 676, 782, 1686], 1⟩, ⟨![623, 672, 676, 1629], 1⟩, ⟨![513, 672, 786, 1629], 1⟩, ⟨![619, 676, 676, 1629], 1⟩, ⟨![509, 676, 786, 1629], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 3], ![0, 5, 6, 1], ![0, 7, 2, 3], ![0, 7, 5, 3], ![0, 7, 6, 8], ![0, 7, 5, 6]], [
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 53⟩], ⟨0, 66738⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1242, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨53, 0⟩], ⟨103918, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1918, 0⟩⟩, [0, 1], [6, 7]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 0⟩, ⟨167, 0⟩], ⟨181422, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩], ⟨35608, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨57, 0⟩, ⟨4, 0⟩], ⟨43500, 0⟩⟩, [2, 3], [6, 7]⟩,
      ⟨⟨![⟨220, 0⟩, ⟨0, 2915⟩, ⟨326, 0⟩], ⟨0, 1613984⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨110, 0⟩, ⟨163, 0⟩], ⟨252638, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 220⟩, ⟨0, 3135⟩, ⟨0, 326⟩], ⟨0, 2475816⟩⟩, [6], [7]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3], [1, 1, 2, 2, 3, 3], [4, 5, 5, 6, 6], [5, 5, 6, 6], [7, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨84, by decide⟩],
    22835960531177527595554467570913591211753209856⟩,
  ⟨⟨⟨![3966, 5392, 5726, 13716], 8⟩, [⟨![456, 672, 786, 1686], 1⟩, ⟨![456, 676, 725, 1743], 1⟩, ⟨![456, 672, 729, 1743], 1⟩, ⟨![509, 672, 676, 1743], 1⟩, ⟨![505, 676, 676, 1743], 1⟩, ⟨![562, 676, 676, 1686], 1⟩, ⟨![566, 672, 676, 1686], 1⟩, ⟨![456, 676, 782, 1686], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 4, 3], ![0, 7, 1, 4], ![0, 7, 5, 4]], [
      ⟨⟨![⟨440, 0⟩, ⟨3233, 0⟩, ⟨212, 0⟩], ⟨2539848, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨110, 0⟩, ⟨53, 0⟩], ⟨165738, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨61, 0⟩, ⟨4, 0⟩], ⟨45960, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 220⟩, ⟨2915, 0⟩, ⟨0, 106⟩], ⟨1775244, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨2, 0⟩], ⟨38532, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨106, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨119778, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨88, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨89, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨90, by decide⟩],
    22835960531177527595554467552466847138043658240⟩,
  ⟨⟨⟨![3786, 5392, 5546, 14076], 8⟩, [⟨![456, 676, 725, 1743], 1⟩, ⟨![456, 676, 692, 1776], 1⟩, ⟨![472, 676, 676, 1776], 1⟩, ⟨![476, 672, 676, 1776], 1⟩, ⟨![456, 672, 696, 1776], 1⟩, ⟨![505, 676, 676, 1743], 1⟩, ⟨![509, 672, 676, 1743], 1⟩, ⟨![456, 672, 729, 1743], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 3836⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨16, 0⟩], ⟨67068, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 29⟩, ⟨4, 0⟩], ⟨0, 14880⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨29, 0⟩, ⟨0, 4⟩], ⟨14880, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨4, 0⟩], ⟨0, 30224⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 20⟩, ⟨0, 20⟩], ⟨0, 52188⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨91, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨92, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨93, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨94, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨95, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨96, by decide⟩],
    22835960531177527595554467543243475101188882432⟩,
  ⟨⟨⟨![2772, 4044, 4092, 10692], 6⟩, [⟨![456, 676, 676, 1792], 1⟩, ⟨![456, 672, 676, 1796], 1⟩, ⟨![456, 672, 696, 1776], 1⟩, ⟨![476, 672, 676, 1776], 1⟩, ⟨![456, 676, 692, 1776], 1⟩, ⟨![472, 676, 676, 1776], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨5, 0⟩, ⟨1, 0⟩], ⟨4512, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 3836⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨97, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨98, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨99, by decide⟩],
    22835960531177527595554467538631789082761494528⟩,
  ⟨⟨⟨![2636, 2700, 3596, 5468], 4⟩, [⟨![660, 676, 900, 1364], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![660, 676, 896, 1368], 1⟩, ⟨![656, 676, 900, 1368], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨100, by decide⟩],
    22835960531177526327903867600938606729603579904⟩,
  ⟨⟨⟨![3344, 4048, 5392, 8816], 6⟩, [⟨![456, 676, 900, 1568], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![660, 676, 896, 1368], 1⟩, ⟨![456, 676, 896, 1572], 1⟩, ⟨![456, 672, 900, 1572], 1⟩, ⟨![656, 676, 900, 1368], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 34932⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨80832, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨101, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨102, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0007 w150MassD4Chunk0007_checked ⟨103, by decide⟩],
    22835960531177526327903867453364654139927166976⟩]

theorem w150D4Packet0022_checked : w150D4Packet0022.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0022_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0022) 1679616000000 2680608 = true := by decide +kernel


end Goldbach.DS7.Finite
