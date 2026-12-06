import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part002

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0035 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3882, 6714, 8346, 9858], 8⟩, [⟨![456, 786, 1014, 1344], 1⟩, ⟨![456, 786, 1116, 1242], 1⟩, ⟨![558, 786, 1014, 1242], 1⟩, ⟨![558, 828, 1014, 1200], 1⟩, ⟨![456, 828, 1116, 1200], 1⟩, ⟨![456, 900, 1044, 1200], 1⟩, ⟨![486, 900, 1014, 1200], 1⟩, ⟨![456, 900, 1014, 1230], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 4, 3], ![0, 7, 5, 6]], [
      ⟨⟨![⟨0, 7⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨10170, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨17, 0⟩, ⟨0, 7⟩], ⟨3072, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨17, 0⟩, ⟨0, 19⟩], ⟨0, 14568⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨0, 85⟩, ⟨323, 0⟩], ⟨276672, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨5, 0⟩, ⟨0, 19⟩], ⟨0, 24000⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 1, 1, 2], [1, 1, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨35, by decide⟩],
    22835960403571637623357668897620307803840184320⟩,
  ⟨⟨⟨![3126, 4800, 6390, 7284], 6⟩, [⟨![600, 786, 1014, 1200], 1⟩, ⟨![456, 786, 1116, 1242], 1⟩, ⟨![456, 828, 1116, 1200], 1⟩, ⟨![558, 828, 1014, 1200], 1⟩, ⟨![558, 786, 1014, 1242], 1⟩, ⟨![498, 786, 1116, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 24⟩], ⟨0, 47898⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨24, 0⟩], ⟨34536, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨38, by decide⟩],
    22835960403571637623357668897620307528962342912⟩,
  ⟨⟨⟨![3546, 5946, 7842, 7866], 7⟩, [⟨![456, 900, 1122, 1122], 1⟩, ⟨![456, 900, 1116, 1128], 1⟩, ⟨![558, 786, 1128, 1128], 1⟩, ⟨![570, 786, 1116, 1128], 1⟩, ⟨![456, 888, 1128, 1128], 1⟩, ⟨![582, 786, 1116, 1116], 1⟩, ⟨![468, 900, 1116, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 2, 3], ![0, 5, 1, 3], ![0, 5, 6, 1]], [
      ⟨⟨![⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 23964⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨18, 0⟩, ⟨19, 0⟩], ⟨46182, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1356, 0⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 19⟩], ⟨0, 20418⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩], ⟨27564, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 2], [1, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨43, by decide⟩],
    22835960403571637544129508154243392215442325504⟩,
  ⟨⟨⟨![3936, 6576, 8976, 9312], 8⟩, [⟨![456, 900, 1116, 1128], 1⟩, ⟨![456, 828, 1116, 1200], 1⟩, ⟨![456, 816, 1128, 1200], 1⟩, ⟨![486, 786, 1128, 1200], 1⟩, ⟨![498, 786, 1116, 1200], 1⟩, ⟨![558, 786, 1128, 1128], 1⟩, ⟨![570, 786, 1116, 1128], 1⟩, ⟨![456, 888, 1128, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 4, 3], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 4668⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨7, 0⟩, ⟨19, 0⟩], ⟨36168, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩], ⟨9168, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨7, 0⟩, ⟨0, 95⟩], ⟨0, 91056⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨23004, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨17832, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨49, by decide⟩],
    22835960403571637544129506973651771498031022080⟩,
  ⟨⟨⟨![2808, 4788, 6732, 7272], 6⟩, [⟨![456, 786, 1116, 1242], 1⟩, ⟨![456, 786, 1128, 1230], 1⟩, ⟨![456, 816, 1128, 1200], 1⟩, ⟨![486, 786, 1128, 1200], 1⟩, ⟨![456, 828, 1116, 1200], 1⟩, ⟨![498, 786, 1116, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 5⟩], ⟨0, 3096⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨4668, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨52, by decide⟩],
    22835960403571637544129506383355961139325370368⟩,
  ⟨⟨⟨![2868, 4848, 6849, 7035], 6⟩, [⟨![456, 786, 1179, 1179], 1⟩, ⟨![456, 786, 1158, 1200], 1⟩, ⟨![456, 816, 1128, 1200], 1⟩, ⟨![486, 786, 1128, 1200], 1⟩, ⟨![456, 888, 1128, 1128], 1⟩, ⟨![558, 786, 1128, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨10, 0⟩], ⟨32904, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨5, 0⟩, ⟨10, 0⟩], ⟨23472, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨55, by decide⟩],
    22835960403571637504515425716519602701259046912⟩,
  ⟨⟨⟨![1854, 3174, 4542, 4830], 4⟩, [⟨![456, 786, 1128, 1230], 1⟩, ⟨![456, 786, 1158, 1200], 1⟩, ⟨![456, 816, 1128, 1200], 1⟩, ⟨![486, 786, 1128, 1200], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨56, by decide⟩],
    22835960403571637504515425126223792342553395200⟩,
  ⟨⟨⟨![2628, 3630, 3642, 4500], 4⟩, [⟨![660, 912, 912, 1116], 1⟩, ⟨![660, 900, 912, 1128], 1⟩, ⟨![660, 906, 906, 1128], 1⟩, ⟨![648, 912, 912, 1128], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨57, by decide⟩],
    22835960382303990166167991787632851476735328256⟩,
  ⟨⟨⟨![4392, 6330, 6354, 8124], 7⟩, [⟨![660, 900, 900, 1140], 1⟩, ⟨![600, 900, 900, 1200], 1⟩, ⟨![576, 912, 912, 1200], 1⟩, ⟨![588, 900, 912, 1200], 1⟩, ⟨![660, 900, 912, 1128], 1⟩, ⟨![648, 912, 912, 1128], 1⟩, ⟨![660, 906, 906, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 2], ![0, 4, 2, 3], ![0, 4, 6, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩], ⟨6960, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2460, 0⟩⟩, [0], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 7⟩, ⟨0, 0⟩], ⟨0, 6960⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1560, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨61, by decide⟩],
    22835960382303990166167990607041230759324024832⟩]

theorem w150D4Packet0035_checked : w150D4Packet0035.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0035_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0035) 1679616000000 23491944 = true := by decide +kernel

def w150D4Packet0036 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3132, 5424, 5448, 7596], 6⟩, [⟨![456, 900, 900, 1344], 1⟩, ⟨![600, 900, 900, 1200], 1⟩, ⟨![576, 912, 912, 1200], 1⟩, ⟨![588, 900, 912, 1200], 1⟩, ⟨![456, 912, 912, 1320], 1⟩, ⟨![456, 900, 912, 1332], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨11, 0⟩], ⟨8544, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 11⟩, ⟨11, 0⟩], ⟨0, 456⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨64, by decide⟩],
    22835960382303990166167990016745420400618373120⟩,
  ⟨⟨⟨![3768, 5436, 5892, 6504], 6⟩, [⟨![660, 912, 1014, 1014], 1⟩, ⟨![660, 900, 1014, 1026], 1⟩, ⟨![660, 900, 924, 1116], 1⟩, ⟨![570, 900, 1014, 1116], 1⟩, ⟨![660, 912, 912, 1116], 1⟩, ⟨![558, 912, 1014, 1116], 1⟩], [![0, 1, 2, 3], ![0, 4, 3, 5], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 2⟩], ⟨10332, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 12360⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨67, by decide⟩],
    22835960382303989849255344091758742262638510080⟩,
  ⟨⟨⟨![3630, 5448, 5778, 6744], 6⟩, [⟨![648, 912, 912, 1128], 1⟩, ⟨![546, 912, 1014, 1128], 1⟩, ⟨![558, 912, 1014, 1116], 1⟩, ⟨![558, 900, 1014, 1128], 1⟩, ⟨![660, 912, 912, 1116], 1⟩, ⟨![660, 900, 912, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨24696, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 17328⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨70, by decide⟩],
    22835960382303989849255341730575501102559526912⟩,
  ⟨⟨⟨![3666, 5424, 5790, 6720], 6⟩, [⟨![660, 900, 924, 1116], 1⟩, ⟨![570, 900, 1014, 1116], 1⟩, ⟨![558, 912, 1014, 1116], 1⟩, ⟨![558, 900, 1014, 1128], 1⟩, ⟨![660, 912, 912, 1116], 1⟩, ⟨![660, 900, 912, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 25608⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 40908⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨73, by decide⟩],
    22835960382303989849255341730575500827681685504⟩,
  ⟨⟨⟨![4536, 7248, 7704, 9312], 8⟩, [⟨![660, 900, 912, 1128], 1⟩, ⟨![576, 912, 912, 1200], 1⟩, ⟨![588, 900, 912, 1200], 1⟩, ⟨![486, 900, 1014, 1200], 1⟩, ⟨![474, 912, 1014, 1200], 1⟩, ⟨![648, 912, 912, 1128], 1⟩, ⟨![546, 912, 1014, 1128], 1⟩, ⟨![558, 900, 1014, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 6, 4], ![0, 5, 1, 4], ![0, 7, 3, 4], ![0, 7, 6, 4]], [
      ⟨⟨![⟨17, 0⟩, ⟨119, 0⟩, ⟨29, 0⟩], ⟨144768, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨7, 0⟩, ⟨1, 0⟩], ⟨7872, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨29, 0⟩], ⟨52968, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 29⟩], ⟨0, 52968⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨2, 0⟩], ⟨0, 13476⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨79, by decide⟩],
    22835960382303989849255340549983880385148223488⟩,
  ⟨⟨⟨![3948, 7248, 7704, 9900], 8⟩, [⟨![456, 912, 912, 1320], 1⟩, ⟨![576, 912, 912, 1200], 1⟩, ⟨![588, 900, 912, 1200], 1⟩, ⟨![486, 900, 1014, 1200], 1⟩, ⟨![474, 912, 1014, 1200], 1⟩, ⟨![456, 900, 1014, 1230], 1⟩, ⟨![456, 912, 1014, 1218], 1⟩, ⟨![456, 900, 912, 1332], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨17328, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨3, 0⟩], ⟨0, 20520⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 11⟩, ⟨0, 1⟩], ⟨0, 11400⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨51, 0⟩, ⟨6, 0⟩], ⟨36480, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 17328⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨0, 3192⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨85, by decide⟩],
    22835960382303989849255339959688070026442571776⟩,
  ⟨⟨⟨![4032, 6336, 7308, 7524], 7⟩, [⟨![660, 900, 1020, 1020], 1⟩, ⟨![456, 912, 1116, 1116], 1⟩, ⟨![570, 900, 1014, 1116], 1⟩, ⟨![558, 912, 1014, 1116], 1⟩, ⟨![468, 900, 1116, 1116], 1⟩, ⟨![660, 912, 1014, 1014], 1⟩, ⟨![660, 900, 1014, 1026], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 3], ![0, 5, 2, 3], ![0, 5, 6, 2]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 137⟩, ⟨15, 0⟩], ⟨0, 108660⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨9, 0⟩, ⟨1, 0⟩], ⟨9780, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 15⟩], ⟨0, 13740⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2940⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 30⟩], ⟨0, 42780⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 2], [1, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨88, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨89, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨90, by decide⟩],
    22835960382303989690799019063230067075550609408⟩,
  ⟨⟨⟨![3030, 5448, 6378, 6744], 6⟩, [⟨![456, 912, 1104, 1128], 1⟩, ⟨![546, 912, 1014, 1128], 1⟩, ⟨![558, 912, 1014, 1116], 1⟩, ⟨![558, 900, 1014, 1128], 1⟩, ⟨![456, 912, 1116, 1116], 1⟩, ⟨![456, 900, 1116, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨25608, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 16416⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨91, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨92, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨93, by decide⟩],
    22835960382303989690799016702046825915471626240⟩]

theorem w150D4Packet0036_checked : w150D4Packet0036.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0036_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0036) 1679616000000 11827296 = true := by decide +kernel


end Goldbach.DS7.Finite
