import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part002
import Goldbach.DoubleSieve7Data150MassD4Part003

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0037 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3066, 5424, 6390, 6720], 6⟩, [⟨![468, 900, 1116, 1116], 1⟩, ⟨![570, 900, 1014, 1116], 1⟩, ⟨![558, 912, 1014, 1116], 1⟩, ⟨![558, 900, 1014, 1128], 1⟩, ⟨![456, 912, 1116, 1116], 1⟩, ⟨![456, 900, 1116, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 24696⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩], ⟨0, 39996⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨94, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨95, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨96, by decide⟩],
    22835960382303989690799016702046825640593784832⟩,
  ⟨⟨⟨![3888, 7248, 8352, 9312], 8⟩, [⟨![456, 900, 1116, 1128], 1⟩, ⟨![456, 900, 1044, 1200], 1⟩, ⟨![486, 900, 1014, 1200], 1⟩, ⟨![474, 912, 1014, 1200], 1⟩, ⟨![456, 912, 1032, 1200], 1⟩, ⟨![558, 900, 1014, 1128], 1⟩, ⟨![546, 912, 1014, 1128], 1⟩, ⟨![456, 912, 1104, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨1788, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨5, 0⟩], ⟨28632, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨7, 0⟩, ⟨1, 0⟩], ⟨7872, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 7⟩, ⟨0, 1⟩], ⟨0, 7872⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨17532, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4296⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨97, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨98, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨99, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0012 w150MassD4Chunk0012_checked ⟨100, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨1, by decide⟩],
    22835960382303989690799015521455205198060322816⟩,
  ⟨⟨⟨![2784, 5436, 6132, 7248], 6⟩, [⟨![456, 900, 1014, 1230], 1⟩, ⟨![456, 912, 1014, 1218], 1⟩, ⟨![456, 912, 1032, 1200], 1⟩, ⟨![474, 912, 1014, 1200], 1⟩, ⟨![456, 900, 1044, 1200], 1⟩, ⟨![486, 900, 1014, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 3⟩, ⟨2, 0⟩], ⟨240, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨1788, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨4, by decide⟩],
    22835960382303989690799014931159394839354671104⟩,
  ⟨⟨⟨![1836, 3612, 4470, 4482], 4⟩, [⟨![456, 900, 1122, 1122], 1⟩, ⟨![456, 912, 1116, 1116], 1⟩, ⟨![468, 900, 1116, 1116], 1⟩, ⟨![456, 900, 1116, 1128], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨5, by decide⟩],
    22835960382303989611570854187782479250956812288⟩,
  ⟨⟨⟨![2538, 3869, 3971, 4022], 4⟩, [⟨![660, 980, 980, 980], 1⟩, ⟨![660, 912, 1014, 1014], 1⟩, ⟨![558, 1014, 1014, 1014], 1⟩, ⟨![660, 963, 963, 1014], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨6, by decide⟩],
    22835960371670165882976021830894698281296789760⟩,
  ⟨⟨⟨![2232, 3852, 3954, 4362], 4⟩, [⟨![456, 1014, 1014, 1116], 1⟩, ⟨![558, 912, 1014, 1116], 1⟩, ⟨![558, 1014, 1014, 1014], 1⟩, ⟨![660, 912, 912, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨7, by decide⟩],
    22835960371670165882976017108528286055273594880⟩,
  ⟨⟨⟨![2436, 3750, 3954, 4260], 4⟩, [⟨![660, 912, 1014, 1014], 1⟩, ⟨![558, 912, 1014, 1116], 1⟩, ⟨![558, 1014, 1014, 1014], 1⟩, ⟨![660, 912, 912, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨8, by decide⟩],
    22835960371670165882976017108528285780395753472⟩,
  ⟨⟨⟨![2538, 3801, 3903, 4158], 4⟩, [⟨![660, 963, 963, 1014], 1⟩, ⟨![660, 912, 1014, 1014], 1⟩, ⟨![558, 1014, 1014, 1014], 1⟩, ⟨![660, 912, 912, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨9, by decide⟩],
    22835960371670165882976017108528215411651576064⟩,
  ⟨⟨⟨![3780, 6672, 6888, 7860], 7⟩, [⟨![660, 912, 912, 1116], 1⟩, ⟨![648, 912, 912, 1128], 1⟩, ⟨![456, 1002, 1014, 1128], 1⟩, ⟨![546, 912, 1014, 1128], 1⟩, ⟨![456, 1008, 1008, 1128], 1⟩, ⟨![456, 1014, 1014, 1116], 1⟩, ⟨![558, 912, 1014, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 4, 2], ![0, 5, 2, 3], ![0, 5, 6, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 15⟩], ⟨1824, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨41568, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨19, 0⟩], ⟨44052, 0⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2484, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨19, 0⟩], ⟨42228, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 2], [1, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨14, by decide⟩],
    22835960371670165882976014747345044620316770304⟩,
  ⟨⟨⟨![4068, 7560, 7860, 9312], 8⟩, [⟨![648, 912, 912, 1128], 1⟩, ⟨![576, 912, 912, 1200], 1⟩, ⟨![456, 972, 972, 1200], 1⟩, ⟨![456, 930, 1014, 1200], 1⟩, ⟨![474, 912, 1014, 1200], 1⟩, ⟨![456, 1002, 1014, 1128], 1⟩, ⟨![546, 912, 1014, 1128], 1⟩, ⟨![456, 1008, 1008, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨3, 0⟩], ⟨0, 12768⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨29, 0⟩], ⟨52968, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩], ⟨17832, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨85, 0⟩, ⟨17, 0⟩, ⟨145, 0⟩], ⟨202824, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 32⟩], ⟨0, 40200⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩], ⟨17304, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨20, by decide⟩],
    22835960371670165882976013566753423902905466880⟩]

theorem w150D4Packet0037_checked : w150D4Packet0037.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0037_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0037) 1679616000000 33194880 = true := by decide +kernel

def w150D4Packet0038 : List (ChamberPacket 3) := [
  ⟨⟨⟨![2874, 5550, 5838, 7338], 6⟩, [⟨![456, 912, 912, 1320], 1⟩, ⟨![456, 912, 1014, 1218], 1⟩, ⟨![456, 930, 1014, 1200], 1⟩, ⟨![474, 912, 1014, 1200], 1⟩, ⟨![576, 912, 912, 1200], 1⟩, ⟨![456, 972, 972, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 3⟩], ⟨20520, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 3⟩], ⟨12768, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨23, by decide⟩],
    22835960371670165882976012976457613544199815168⟩,
  ⟨⟨⟨![1926, 3954, 4209, 4311], 4⟩, [⟨![456, 1014, 1065, 1065], 1⟩, ⟨![456, 1014, 1014, 1116], 1⟩, ⟨![558, 1014, 1014, 1014], 1⟩, ⟨![456, 912, 1116, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨24, by decide⟩],
    22835960371670165724519692079999610863894921216⟩,
  ⟨⟨⟨![2028, 3852, 4158, 4362], 4⟩, [⟨![558, 912, 1014, 1116], 1⟩, ⟨![456, 1014, 1014, 1116], 1⟩, ⟨![558, 1014, 1014, 1014], 1⟩, ⟨![456, 912, 1116, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨25, by decide⟩],
    22835960371670165724519692079999610868185694208⟩,
  ⟨⟨⟨![2232, 3750, 4158, 4260], 4⟩, [⟨![660, 912, 1014, 1014], 1⟩, ⟨![558, 1014, 1014, 1014], 1⟩, ⟨![456, 912, 1116, 1116], 1⟩, ⟨![558, 912, 1014, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨26, by decide⟩],
    22835960371670165724519692079999610593307852800⟩,
  ⟨⟨⟨![2928, 5664, 6276, 6732], 6⟩, [⟨![456, 912, 1116, 1116], 1⟩, ⟨![456, 912, 1104, 1128], 1⟩, ⟨![456, 1002, 1014, 1128], 1⟩, ⟨![546, 912, 1014, 1128], 1⟩, ⟨![456, 1014, 1014, 1116], 1⟩, ⟨![558, 912, 1014, 1116], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨39996, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨38172, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨29, by decide⟩],
    22835960371670165724519689718816369433228869632⟩,
  ⟨⟨⟨![2844, 5580, 6192, 6984], 6⟩, [⟨![456, 912, 1104, 1128], 1⟩, ⟨![456, 912, 1032, 1200], 1⟩, ⟨![456, 930, 1014, 1200], 1⟩, ⟨![474, 912, 1014, 1200], 1⟩, ⟨![456, 1002, 1014, 1128], 1⟩, ⟨![546, 912, 1014, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨1, 0⟩], ⟨7944, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4296, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨32, by decide⟩],
    22835960371670165724519688538224748715817566208⟩,
  ⟨⟨⟨![1842, 3666, 4074, 4818], 4⟩, [⟨![456, 912, 1014, 1218], 1⟩, ⟨![456, 912, 1032, 1200], 1⟩, ⟨![456, 930, 1014, 1200], 1⟩, ⟨![474, 912, 1014, 1200], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨33, by decide⟩],
    22835960371670165724519687947928938357111914496⟩,
  ⟨⟨⟨![1926, 4090, 4141, 4243], 4⟩, [⟨![456, 1048, 1048, 1048], 1⟩, ⟨![558, 1014, 1014, 1014], 1⟩, ⟨![456, 1014, 1065, 1065], 1⟩, ⟨![456, 1014, 1014, 1116], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨34, by decide⟩],
    22835960366353253741380028588384382622773542912⟩,
  ⟨⟨⟨![2652, 2664, 2676, 6408], 4⟩, [⟨![660, 660, 660, 1620], 1⟩, ⟨![672, 672, 672, 1584], 1⟩, ⟨![660, 672, 672, 1596], 1⟩, ⟨![660, 660, 672, 1608], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨35, by decide⟩],
    11417979159671039613461012953274830964213678080⟩,
  ⟨⟨⟨![3984, 4008, 4044, 9564], 6⟩, [⟨![672, 672, 672, 1584], 1⟩, ⟨![660, 660, 676, 1604], 1⟩, ⟨![672, 672, 676, 1580], 1⟩, ⟨![660, 672, 676, 1592], 1⟩, ⟨![660, 672, 672, 1596], 1⟩, ⟨![660, 660, 672, 1608], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3], ![0, 4, 5, 1]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨38, by decide⟩],
    11417979159671034542858612040357224977400856576⟩,
  ⟨⟨⟨![3984, 4008, 4446, 9162], 6⟩, [⟨![660, 660, 786, 1494], 1⟩, ⟨![660, 660, 708, 1572], 1⟩, ⟨![672, 672, 684, 1572], 1⟩, ⟨![660, 672, 696, 1572], 1⟩, ⟨![672, 672, 786, 1470], 1⟩, ⟨![660, 672, 786, 1482], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩], ⟨12792, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨41, by decide⟩],
    11417979159671032007557411657685398278631325696⟩]

theorem w150D4Packet0038_checked : w150D4Packet0038.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0038_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0038) 1679616000000 28749600 = true := by decide +kernel


end Goldbach.DS7.Finite
