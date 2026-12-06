import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part002

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0033 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4710, 7032, 7662, 9396], 8⟩, [⟨![588, 900, 912, 1200], 1⟩, ⟨![600, 888, 912, 1200], 1⟩, ⟨![660, 888, 912, 1140], 1⟩, ⟨![600, 828, 972, 1200], 1⟩, ⟨![486, 900, 1014, 1200], 1⟩, ⟨![558, 900, 1014, 1128], 1⟩, ⟨![558, 828, 1014, 1200], 1⟩, ⟨![660, 900, 912, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 6], ![0, 7, 2, 3], ![0, 7, 5, 6], ![0, 7, 6, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨19, 0⟩], ⟨32628, 0⟩⟩, [0, 2], [1, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨6, 0⟩, ⟨7, 0⟩], ⟨12372, 0⟩⟩, [0], [2, 3, 4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨14556, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩], ⟨9972, 0⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 12⟩], ⟨0, 26244⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 1, 1], [2, 2, 2], [0, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨56, by decide⟩],
    22835960403571637781813994516444793349633736704⟩,
  ⟨⟨⟨![2520, 3432, 3708, 4740], 4⟩, [⟨![660, 828, 912, 1200], 1⟩, ⟨![600, 888, 912, 1200], 1⟩, ⟨![660, 888, 912, 1140], 1⟩, ⟨![600, 828, 972, 1200], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨57, by decide⟩],
    22835960403571637781813994516444793358221574144⟩,
  ⟨⟨⟨![4956, 6714, 7866, 9264], 8⟩, [⟨![660, 798, 1014, 1128], 1⟩, ⟨![558, 828, 1014, 1200], 1⟩, ⟨![600, 786, 1014, 1200], 1⟩, ⟨![600, 828, 972, 1200], 1⟩, ⟨![660, 786, 1014, 1140], 1⟩, ⟨![660, 888, 912, 1140], 1⟩, ⟨![660, 900, 912, 1128], 1⟩, ⟨![558, 900, 1014, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3], ![0, 6, 1, 3], ![0, 6, 7, 1], ![0, 6, 5, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 8400⟩⟩, [0, 3], [1, 2, 5]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨17, 0⟩, ⟨5, 0⟩], ⟨21936, 0⟩⟩, [0], [3, 4, 5]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 10⟩], ⟨0, 5520⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨27456, 0⟩⟩, [1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨34104, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 29484⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 3, 3, 3], [3, 3, 3], [4, 0], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨63, by decide⟩],
    22835960403571637781813994516444793074755895296⟩,
  ⟨⟨⟨![3840, 4902, 5778, 7080], 6⟩, [⟨![660, 786, 954, 1200], 1⟩, ⟨![660, 828, 912, 1200], 1⟩, ⟨![660, 888, 912, 1140], 1⟩, ⟨![600, 828, 972, 1200], 1⟩, ⟨![660, 786, 1014, 1140], 1⟩, ⟨![600, 786, 1014, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨10, 0⟩, ⟨7, 0⟩, ⟨17, 0⟩], ⟨28320, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩], ⟨12480, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨66, by decide⟩],
    22835960403571637781813994516444793083343732736⟩,
  ⟨⟨⟨![5214, 8604, 9690, 12492], 10⟩, [⟨![456, 900, 912, 1332], 1⟩, ⟨![456, 786, 1014, 1344], 1⟩, ⟨![456, 888, 912, 1344], 1⟩, ⟨![600, 888, 912, 1200], 1⟩, ⟨![600, 828, 972, 1200], 1⟩, ⟨![558, 786, 1014, 1242], 1⟩, ⟨![456, 900, 1014, 1230], 1⟩, ⟨![486, 900, 1014, 1200], 1⟩, ⟨![558, 828, 1014, 1200], 1⟩, ⟨![588, 900, 912, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 1, 5, 4], ![0, 6, 1, 5], ![0, 6, 7, 8], ![0, 6, 8, 5], ![0, 8, 5, 4], ![0, 9, 3, 4], ![0, 9, 8, 4], ![0, 9, 7, 8]], [
      ⟨⟨![⟨17, 0⟩, ⟨204, 0⟩, ⟨228, 0⟩], ⟨399288, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨17, 0⟩, ⟨19, 0⟩], ⟨33084, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨19, 0⟩], ⟨32628, 0⟩⟩, [0, 1, 2, 7], [3, 4, 5, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨17, 0⟩, ⟨18, 0⟩], ⟨32172, 0⟩⟩, [0, 1, 2], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩], ⟨22200, 0⟩⟩, [0, 1, 2], [7, 8, 9]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨204, 0⟩, ⟨228, 0⟩], ⟨394728, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨24, 0⟩, ⟨0, 0⟩], ⟨30264, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨23964, 0⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 456⟩⟩, [3, 4, 5], [6]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 5⟩], ⟨18492, 0⟩⟩, [3, 4, 5], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 20772⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨17, 0⟩, ⟨6, 0⟩], ⟨23508, 0⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩], ⟨9972, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨12, 0⟩], ⟨26244, 0⟩⟩, [8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 4, 4, 4], [5, 2, 2, 2, 3, 4, 4, 4], [2, 2, 2, 3, 4, 4, 4], [6, 7, 8, 9, 9, 9], [10, 8, 9, 9, 9], [8, 9, 9, 9], [11, 11, 11], [12, 2], [13], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨76, by decide⟩],
    22835960403571637781813993926148982990928084992⟩,
  ⟨⟨⟨![5454, 8244, 9480, 12822], 10⟩, [⟨![552, 786, 912, 1350], 1⟩, ⟨![456, 786, 1014, 1344], 1⟩, ⟨![558, 786, 1014, 1242], 1⟩, ⟨![600, 828, 972, 1200], 1⟩, ⟨![600, 888, 912, 1200], 1⟩, ⟨![456, 888, 912, 1344], 1⟩, ⟨![660, 828, 912, 1200], 1⟩, ⟨![660, 786, 912, 1242], 1⟩, ⟨![456, 882, 912, 1350], 1⟩, ⟨![456, 786, 1008, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 1, 5, 4], ![0, 6, 4, 3], ![0, 7, 2, 3], ![0, 7, 6, 3], ![0, 8, 1, 5], ![0, 8, 9, 1]], [
      ⟨⟨![⟨0, 119⟩, ⟨296, 0⟩, ⟨0, 112⟩], ⟨64824, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨18, 0⟩, ⟨0, 16⟩], ⟨0, 9828⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 8⟩, ⟨0, 8⟩], ⟨0, 4200⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 18⟩, ⟨0, 1⟩], ⟨0, 5676⟩⟩, [0, 1, 2], [4, 5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 16⟩, ⟨0, 16⟩], ⟨0, 36552⟩⟩, [0, 1, 2], [6, 7]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨8, 0⟩, ⟨0, 16⟩], ⟨0, 17688⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 18⟩, ⟨7, 0⟩], ⟨0, 3900⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 16⟩, ⟨0, 16⟩], ⟨0, 49800⟩⟩, [3], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨10, 0⟩, ⟨0, 7⟩], ⟨1476, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 16680⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 16⟩], ⟨0, 37338⟩⟩, [6], [7]⟩]⟩,
    [[0, 1, 2, 3, 3, 4, 4], [5, 2, 3, 3, 4, 4], [2, 3, 3, 4, 4], [6, 6, 7, 7], [8, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨84, by decide⟩],
    22835960403571637781813993926148982999515922432⟩,
  ⟨⟨⟨![2316, 3228, 4014, 4842], 4⟩, [⟨![558, 828, 1014, 1200], 1⟩, ⟨![600, 786, 1014, 1200], 1⟩, ⟨![558, 786, 1014, 1242], 1⟩, ⟨![600, 828, 972, 1200], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨85, by decide⟩],
    22835960403571637781813993926148982716050243584⟩]

theorem w150D4Packet0033_checked : w150D4Packet0033.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0033_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0033) 1679616000000 71370720 = true := by decide +kernel

def w150D4Packet0034 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3738, 4800, 5778, 7284], 6⟩, [⟨![660, 786, 954, 1200], 1⟩, ⟨![600, 786, 1014, 1200], 1⟩, ⟨![558, 786, 1014, 1242], 1⟩, ⟨![600, 828, 972, 1200], 1⟩, ⟨![660, 786, 912, 1242], 1⟩, ⟨![660, 828, 912, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 10⟩, ⟨0, 7⟩, ⟨0, 17⟩], ⟨0, 28320⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩], ⟨12480, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0011 w150MassD4Chunk0011_checked ⟨88, by decide⟩],
    22835960403571637781813993926148982724638081024⟩,
  ⟨⟨⟨![2910, 4890, 5646, 8154], 6⟩, [⟨![552, 786, 912, 1350], 1⟩, ⟨![534, 786, 912, 1368], 1⟩, ⟨![456, 864, 912, 1368], 1⟩, ⟨![456, 786, 990, 1368], 1⟩, ⟨![456, 882, 912, 1350], 1⟩, ⟨![456, 786, 1008, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨13, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩], ⟨34344, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨16, 0⟩], ⟨31986, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨2, by decide⟩],
    22835960403571637781813993631001077820163096576⟩,
  ⟨⟨⟨![1902, 3222, 3726, 5550], 4⟩, [⟨![456, 786, 912, 1446], 1⟩, ⟨![534, 786, 912, 1368], 1⟩, ⟨![456, 864, 912, 1368], 1⟩, ⟨![456, 786, 990, 1368], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨3, by decide⟩],
    22835960403571637781813993483427125230486683648⟩,
  ⟨⟨⟨![4920, 6768, 8409, 8703], 8⟩, [⟨![660, 786, 1077, 1077], 1⟩, ⟨![582, 786, 1116, 1116], 1⟩, ⟨![660, 810, 1014, 1116], 1⟩, ⟨![570, 900, 1014, 1116], 1⟩, ⟨![660, 786, 1038, 1116], 1⟩, ⟨![468, 900, 1116, 1116], 1⟩, ⟨![660, 900, 1014, 1026], 1⟩, ⟨![660, 900, 1020, 1020], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 1, 5, 3], ![0, 6, 2, 3], ![0, 7, 5, 3], ![0, 7, 6, 3]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 8⟩], ⟨0, 27762⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨36, 0⟩, ⟨38, 0⟩], ⟨81762, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨8, 0⟩], ⟨38982, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨51, 0⟩, ⟨38, 0⟩], ⟨106092, 0⟩⟩, [0, 1, 2], [4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨51, 0⟩, ⟨38, 0⟩], ⟨93552, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨21, 0⟩, ⟨38, 0⟩], ⟨57432, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 30⟩], ⟨0, 42780⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 2, 3, 3], [4, 2, 3, 3], [2, 3, 3], [5, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨9, by decide⟩],
    22835960403571637623357673029690980040036122624⟩,
  ⟨⟨⟨![5844, 8352, 10584, 11220], 10⟩, [⟨![582, 786, 1116, 1116], 1⟩, ⟨![456, 900, 1116, 1128], 1⟩, ⟨![660, 786, 1026, 1128], 1⟩, ⟨![570, 786, 1116, 1128], 1⟩, ⟨![660, 798, 1014, 1128], 1⟩, ⟨![558, 900, 1014, 1128], 1⟩, ⟨![468, 900, 1116, 1116], 1⟩, ⟨![570, 900, 1014, 1116], 1⟩, ⟨![660, 786, 1038, 1116], 1⟩, ⟨![660, 810, 1014, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 5], ![0, 1, 2, 4], ![0, 6, 1, 5], ![0, 6, 7, 5], ![0, 8, 2, 4], ![0, 8, 9, 4], ![0, 9, 4, 5], ![0, 9, 7, 5]], [
      ⟨⟨![⟨323, 0⟩, ⟨357, 0⟩, ⟨285, 0⟩], ⟨786648, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨285, 0⟩, ⟨315, 0⟩, ⟨247, 0⟩], ⟨689112, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨21, 0⟩, ⟨19, 0⟩], ⟨48768, 0⟩⟩, [0, 1, 2], [3, 4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨33456, 0⟩⟩, [0, 1, 2], [5, 6]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨39996, 0⟩⟩, [0, 1, 2, 3], [4, 7, 8]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 21⟩, ⟨0, 17⟩], ⟨0, 46536⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨840, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 34566⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3270, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 24402⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨255, 0⟩, ⟨289, 0⟩, ⟨263, 0⟩], ⟨669072, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 3, 3, 4, 4], [5, 2, 2, 3, 3, 4, 4], [2, 2, 3, 3, 4, 4], [4, 6, 6, 7, 7], [6, 6, 7, 7], [8, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨18, by decide⟩],
    22835960403571637623357670668507738605079298048⟩,
  ⟨⟨⟨![2970, 5256, 6318, 7056], 6⟩, [⟨![456, 900, 1044, 1200], 1⟩, ⟨![486, 900, 1014, 1200], 1⟩, ⟨![558, 900, 1014, 1128], 1⟩, ⟨![558, 828, 1014, 1200], 1⟩, ⟨![456, 900, 1116, 1128], 1⟩, ⟨![456, 828, 1116, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨5, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨20028, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 20772⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨21, by decide⟩],
    22835960403571637623357669487916118162545836032⟩,
  ⟨⟨⟨![5676, 8184, 10560, 11580], 10⟩, [⟨![660, 786, 1014, 1140], 1⟩, ⟨![456, 900, 1116, 1128], 1⟩, ⟨![456, 828, 1116, 1200], 1⟩, ⟨![558, 828, 1014, 1200], 1⟩, ⟨![558, 900, 1014, 1128], 1⟩, ⟨![600, 786, 1014, 1200], 1⟩, ⟨![498, 786, 1116, 1200], 1⟩, ⟨![570, 786, 1116, 1128], 1⟩, ⟨![660, 786, 1026, 1128], 1⟩, ⟨![660, 798, 1014, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 2, 3], ![0, 5, 6, 2], ![0, 7, 1, 2], ![0, 7, 6, 2], ![0, 8, 1, 4], ![0, 8, 7, 1], ![0, 8, 9, 4]], [
      ⟨⟨![⟨7, 0⟩, ⟨17, 0⟩, ⟨0, 5⟩], ⟨12912, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 17⟩, ⟨0, 7⟩], ⟨0, 25080⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2688, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨19, 0⟩], ⟨45168, 0⟩⟩, [0, 1], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨7, 0⟩], ⟨0, 6264⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨27, 0⟩], ⟨51960, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2460, 0⟩⟩, [2, 3], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 119⟩, ⟨0, 323⟩, ⟨0, 105⟩], ⟨0, 438888⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨39792, 0⟩⟩, [4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 39264⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨25902, 0⟩⟩, [6], [8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1446, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3], [1, 1, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 6], [5, 5, 6, 6, 6], [7, 8, 8, 8], [8, 8, 8], [9, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨30, by decide⟩],
    22835960403571637623357669487916117887667994624⟩]

theorem w150D4Packet0034_checked : w150D4Packet0034.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0034_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0034) 1679616000000 55934712 = true := by decide +kernel


end Goldbach.DS7.Finite
