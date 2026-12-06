import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part003

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0059 : List (ChamberPacket 3) := [
  ⟨⟨⟨![2889, 2991, 4158, 4362], 4⟩, [⟨![735, 735, 1014, 1116], 1⟩, ⟨![786, 786, 1014, 1014], 1⟩, ⟨![684, 684, 1116, 1116], 1⟩, ⟨![684, 786, 1014, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨165, by decide⟩],
    2854492748223495153658977390319874068236533760⟩,
  ⟨⟨⟨![4072, 4418, 6398, 6712], 6⟩, [⟨![676, 692, 1116, 1116], 1⟩, ⟨![676, 786, 1014, 1124], 1⟩, ⟨![684, 684, 1116, 1116], 1⟩, ⟨![676, 684, 1116, 1124], 1⟩, ⟨![684, 786, 1014, 1116], 1⟩, ⟨![676, 786, 1022, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 5, 1, 4]], [
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩], ⟨122220, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩], ⟨87744, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨166, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨167, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨168, by decide⟩],
    2854492748223495153658975029136632624691871744⟩,
  ⟨⟨⟨![6214, 6544, 9534, 10108], 9⟩, [⟨![735, 735, 1014, 1116], 1⟩, ⟨![676, 786, 1014, 1124], 1⟩, ⟨![684, 684, 1116, 1116], 1⟩, ⟨![684, 786, 1014, 1116], 1⟩, ⟨![676, 684, 1116, 1124], 1⟩, ⟨![676, 782, 1014, 1128], 1⟩, ⟨![676, 680, 1116, 1128], 1⟩, ⟨![678, 678, 1116, 1128], 1⟩, ⟨![729, 729, 1014, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 5, 1, 4], ![0, 5, 6, 4], ![0, 6, 2, 4], ![0, 6, 7, 2], ![0, 5, 6, 7], ![0, 5, 8, 7]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 59⟩, ⟨0, 55⟩], ⟨0, 136620⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 59⟩, ⟨0, 59⟩], ⟨0, 140676⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2484⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 49224⟩⟩, [0, 1], [6, 7]⟩,
      ⟨⟨![⟨0, 2397⟩, ⟨0, 3009⟩, ⟨0, 2891⟩], ⟨0, 6904884⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨0, 0⟩, ⟨59, 0⟩], ⟨134796, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 59⟩, ⟨0, 59⟩], ⟨0, 137736⟩⟩, [2, 3], [6, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 2484⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 44256⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 799⟩, ⟨0, 1003⟩, ⟨0, 1007⟩], ⟨0, 2345568⟩⟩, [6], [7]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3], [1, 1, 2, 2, 3, 3], [4, 5, 5, 6, 6], [5, 5, 6, 6], [7, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨169, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨170, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨171, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨172, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨173, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨174, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨175, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨176, by decide⟩],
    2854492748223495153658975029136632633279709184⟩,
  ⟨⟨⟨![5480, 5624, 8452, 9244], 8⟩, [⟨![676, 676, 1116, 1132], 1⟩, ⟨![676, 676, 1048, 1200], 1⟩, ⟨![676, 710, 1014, 1200], 1⟩, ⟨![693, 693, 1014, 1200], 1⟩, ⟨![676, 782, 1014, 1128], 1⟩, ⟨![729, 729, 1014, 1128], 1⟩, ⟨![676, 680, 1116, 1128], 1⟩, ⟨![678, 678, 1116, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3], ![0, 4, 6, 7], ![0, 4, 5, 7]], [
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨5172, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2468, 0⟩⟩, [0], [3, 4]⟩,
      ⟨⟨![⟨267, 0⟩, ⟨51, 0⟩, ⟨53, 0⟩], ⟨274116, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨53, 0⟩], ⟨128100, 0⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 51⟩, ⟨0, 53⟩], ⟨0, 59148⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 1, 1], [2, 3, 3], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨177, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨178, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨179, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨180, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨181, by decide⟩],
    2854492748223495153658973848545011915868405760⟩,
  ⟨⟨⟨![2721, 2755, 4090, 4834], 4⟩, [⟨![676, 676, 1014, 1234], 1⟩, ⟨![676, 676, 1048, 1200], 1⟩, ⟨![676, 710, 1014, 1200], 1⟩, ⟨![693, 693, 1014, 1200], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨182, by decide⟩],
    2854492748223495153658973258249201557162754048⟩,
  ⟨⟨⟨![2712, 2736, 4472, 4480], 4⟩, [⟨![676, 692, 1116, 1116], 1⟩, ⟨![676, 676, 1124, 1124], 1⟩, ⟨![684, 684, 1116, 1116], 1⟩, ⟨![676, 684, 1116, 1124], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨183, by decide⟩],
    2854492748223495074430812514872286235054899200⟩,
  ⟨⟨⟨![4066, 4078, 6708, 6748], 6⟩, [⟨![676, 676, 1120, 1128], 1⟩, ⟨![676, 676, 1124, 1124], 1⟩, ⟨![684, 684, 1116, 1116], 1⟩, ⟨![676, 684, 1116, 1124], 1⟩, ⟨![676, 680, 1116, 1128], 1⟩, ⟨![678, 678, 1116, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2916⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 2916⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨184, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨185, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨186, by decide⟩],
    2854492748223495074430812514872286243642736640⟩,
  ⟨⟨⟨![2706, 2710, 4468, 4516], 4⟩, [⟨![676, 676, 1116, 1132], 1⟩, ⟨![676, 676, 1120, 1128], 1⟩, ⟨![676, 680, 1116, 1128], 1⟩, ⟨![678, 678, 1116, 1128], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨187, by decide⟩],
    2854492748223495074430811334280665526231433216⟩,
  ⟨⟨⟨![3042, 3447, 3549, 4362], 4⟩, [⟨![786, 900, 900, 1014], 1⟩, ⟨![786, 849, 849, 1116], 1⟩, ⟨![684, 900, 900, 1116], 1⟩, ⟨![786, 798, 900, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨188, by decide⟩],
    2854492705688200397735944657098704080136634624⟩,
  ⟨⟨⟨![5856, 6870, 7090, 8984], 8⟩, [⟨![676, 900, 900, 1124], 1⟩, ⟨![786, 786, 900, 1128], 1⟩, ⟨![676, 898, 898, 1128], 1⟩, ⟨![676, 896, 900, 1128], 1⟩, ⟨![786, 843, 843, 1128], 1⟩, ⟨![786, 849, 849, 1116], 1⟩, ⟨![786, 798, 900, 1116], 1⟩, ⟨![684, 900, 900, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 4], ![0, 5, 6, 1], ![0, 5, 7, 6]], [
      ⟨⟨![⟨57, 0⟩, ⟨55, 0⟩, ⟨0, 55⟩], ⟨38532, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨137532, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2476, 0⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨969, 0⟩, ⟨935, 0⟩, ⟨1155, 0⟩], ⟨2536044, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨133476, 0⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 1, 1, 2], [1, 1, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨189, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨190, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨191, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨192, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨193, by decide⟩],
    2854492705688200397735942295915462645179810048⟩]

theorem w150D4Packet0059_checked : w150D4Packet0059.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0059_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0059) 1679616000000 12547944 = true := by decide +kernel

def w150D4Packet0060 : List (ChamberPacket 3) := [
  ⟨⟨⟨![2772, 3414, 3482, 4732], 4⟩, [⟨![676, 862, 862, 1200], 1⟩, ⟨![676, 896, 896, 1132], 1⟩, ⟨![744, 828, 828, 1200], 1⟩, ⟨![676, 828, 896, 1200], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨194, by decide⟩],
    2854492705688200397735941115323912571390525440⟩,
  ⟨⟨⟨![5734, 6630, 7048, 9388], 8⟩, [⟨![714, 786, 900, 1200], 1⟩, ⟨![676, 896, 896, 1132], 1⟩, ⟨![744, 828, 828, 1200], 1⟩, ⟨![676, 828, 896, 1200], 1⟩, ⟨![676, 824, 900, 1200], 1⟩, ⟨![676, 896, 900, 1128], 1⟩, ⟨![786, 786, 900, 1128], 1⟩, ⟨![786, 786, 828, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3], ![0, 4, 5, 1], ![0, 6, 1, 2], ![0, 6, 5, 1], ![0, 6, 7, 2]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨19, 0⟩], ⟨15672, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨7, 0⟩, ⟨12, 0⟩], ⟨29868, 0⟩⟩, [0], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨18, 0⟩], ⟨17700, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩], ⟨54204, 0⟩⟩, [1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨55, 0⟩], ⟨51072, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 7⟩], ⟨0, 15732⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 36⟩, ⟨0, 55⟩], ⟨0, 77796⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 3, 3, 3], [3, 3, 3], [4, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨195, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨196, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨197, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨198, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨199, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨200, by decide⟩],
    2854492705688200397735941115323912296512684032⟩,
  ⟨⟨⟨![5916, 6740, 6900, 9244], 8⟩, [⟨![786, 843, 843, 1128], 1⟩, ⟨![786, 786, 900, 1128], 1⟩, ⟨![786, 786, 828, 1200], 1⟩, ⟨![744, 828, 828, 1200], 1⟩, ⟨![676, 896, 900, 1128], 1⟩, ⟨![676, 896, 896, 1132], 1⟩, ⟨![676, 898, 898, 1128], 1⟩, ⟨![786, 807, 807, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 5], ![0, 1, 5, 3], ![0, 6, 4, 5], ![0, 7, 2, 3]], [
      ⟨⟨![⟨19, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨107664, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨7, 0⟩, ⟨7, 0⟩], ⟨7872, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨110, 0⟩, ⟨0, 0⟩], ⟨134388, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 19⟩], ⟨0, 7872⟩⟩, [0, 1, 2], [4]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 134388⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 107664⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 3], [4, 2, 3], [2, 3], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨201, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨202, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨203, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨204, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨205, by decide⟩],
    2854492705688200397735941115323841927768506624⟩,
  ⟨⟨⟨![5588, 6449, 6629, 10134], 8⟩, [⟨![676, 862, 862, 1200], 1⟩, ⟨![786, 786, 786, 1242], 1⟩, ⟨![744, 828, 828, 1200], 1⟩, ⟨![676, 828, 896, 1200], 1⟩, ⟨![676, 786, 896, 1242], 1⟩, ⟨![678, 786, 786, 1350], 1⟩, ⟨![676, 786, 788, 1350], 1⟩, ⟨![676, 787, 787, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 4], ![0, 5, 6, 4], ![0, 5, 6, 7]], [
      ⟨⟨![⟨0, 76⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 146196⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 17⟩, ⟨0, 38⟩], ⟨0, 73098⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 92⟩, ⟨0, 17⟩, ⟨0, 92⟩], ⟨0, 156150⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨0, 2090⟩, ⟨0, 17⟩, ⟨0, 38⟩], ⟨0, 1460250⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨37, 0⟩, ⟨0, 38⟩], ⟨0, 26550⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 1, 1, 2], [1, 1, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨206, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨207, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨208, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨209, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨210, by decide⟩],
    2854492705688200397735940525028102212684873728⟩,
  ⟨⟨⟨![5734, 6410, 6934, 9722], 8⟩, [⟨![676, 786, 900, 1238], 1⟩, ⟨![786, 786, 786, 1242], 1⟩, ⟨![676, 786, 896, 1242], 1⟩, ⟨![676, 828, 896, 1200], 1⟩, ⟨![744, 828, 828, 1200], 1⟩, ⟨![786, 786, 828, 1200], 1⟩, ⟨![714, 786, 900, 1200], 1⟩, ⟨![676, 824, 900, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 4], ![0, 6, 4, 3], ![0, 6, 5, 4], ![0, 6, 7, 3]], [
      ⟨⟨![⟨1197, 0⟩, ⟨110, 0⟩, ⟨1155, 0⟩], ⟨1935132, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨2, 0⟩, ⟨55, 0⟩], ⟨89604, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨2, 0⟩, ⟨21, 0⟩], ⟨34668, 0⟩⟩, [0, 1], [3, 4, 5]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨36, 0⟩, ⟨55, 0⟩], ⟨102132, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 7⟩], ⟨0, 15732⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨21, 0⟩], ⟨20472, 0⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨36, 0⟩, ⟨55, 0⟩], ⟨77796, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [3, 3, 3], [4, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨211, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨212, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨213, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨214, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨215, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨0, by decide⟩],
    2854492705688200397735940525028101937807032320⟩,
  ⟨⟨⟨![3102, 3207, 3249, 4842], 4⟩, [⟨![786, 807, 807, 1200], 1⟩, ⟨![786, 786, 786, 1242], 1⟩, ⟨![786, 786, 828, 1200], 1⟩, ⟨![744, 828, 828, 1200], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨1, by decide⟩],
    2854492705688200397735940525028031569062854912⟩,
  ⟨⟨⟨![2706, 3145, 3147, 5402], 4⟩, [⟨![676, 786, 786, 1352], 1⟩, ⟨![678, 786, 786, 1350], 1⟩, ⟨![676, 786, 788, 1350], 1⟩, ⟨![676, 787, 787, 1350], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨2, by decide⟩],
    2854492705688200397735940229880197033332047872⟩,
  ⟨⟨⟨![3132, 3588, 3636, 4044], 4⟩, [⟨![786, 900, 912, 1002], 1⟩, ⟨![786, 900, 900, 1014], 1⟩, ⟨![786, 888, 912, 1014], 1⟩, ⟨![774, 900, 912, 1014], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨3, by decide⟩],
    2854492705688199763910649265350486192842408192⟩,
  ⟨⟨⟨![5742, 7172, 7268, 8618], 8⟩, [⟨![676, 900, 912, 1112], 1⟩, ⟨![786, 900, 900, 1014], 1⟩, ⟨![786, 888, 912, 1014], 1⟩, ⟨![684, 888, 912, 1116], 1⟩, ⟨![684, 900, 900, 1116], 1⟩, ⟨![774, 900, 912, 1014], 1⟩, ⟨![676, 900, 908, 1116], 1⟩, ⟨![676, 896, 912, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2], ![0, 6, 7, 3], ![0, 6, 4, 3]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 57816⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨103716, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5652⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2488⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨3828, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 2], [1, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨8, by decide⟩],
    2854492705688199763910644542984003323197194496⟩]

theorem w150D4Packet0060_checked : w150D4Packet0060.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0060_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0060) 1679616000000 21562008 = true := by decide +kernel


end Goldbach.DS7.Finite
