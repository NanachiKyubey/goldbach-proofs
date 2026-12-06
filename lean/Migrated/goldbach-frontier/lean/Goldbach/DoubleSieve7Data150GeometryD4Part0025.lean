import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part002

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0025 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3776, 4048, 6760, 7016], 6⟩, [⟨![660, 676, 1128, 1136], 1⟩, ⟨![596, 676, 1128, 1200], 1⟩, ⟨![600, 672, 1128, 1200], 1⟩, ⟨![600, 676, 1124, 1200], 1⟩, ⟨![660, 672, 1128, 1140], 1⟩, ⟨![660, 676, 1124, 1140], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 26400⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 16260⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨54, by decide⟩],
    22835960531177525139481430772417249284944101376⟩,
  ⟨⟨⟨![5060, 5392, 8968, 9380], 8⟩, [⟨![660, 672, 1116, 1152], 1⟩, ⟨![660, 672, 1128, 1140], 1⟩, ⟨![660, 676, 1124, 1140], 1⟩, ⟨![600, 676, 1124, 1200], 1⟩, ⟨![600, 672, 1128, 1200], 1⟩, ⟨![660, 676, 1116, 1148], 1⟩, ⟨![608, 676, 1116, 1200], 1⟩, ⟨![612, 672, 1116, 1200], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 10740⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨228, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 9600⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨18060, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 1⟩], ⟨0, 10512⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨0, 228⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨60, by decide⟩],
    22835960531177525139481430772417249293531938816⟩,
  ⟨⟨⟨![3164, 4048, 6760, 7628], 6⟩, [⟨![456, 676, 1128, 1340], 1⟩, ⟨![596, 676, 1128, 1200], 1⟩, ⟨![600, 672, 1128, 1200], 1⟩, ⟨![600, 676, 1124, 1200], 1⟩, ⟨![456, 672, 1128, 1344], 1⟩, ⟨![456, 676, 1124, 1344], 1⟩], [![0, 1, 2, 3], ![0, 4, 3, 5], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 36⟩, ⟨0, 36⟩], ⟨0, 65400⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨36, 0⟩], ⟨41064, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨63, by decide⟩],
    22835960531177525139481430182121438926238449664⟩,
  ⟨⟨⟨![5164, 6740, 11208, 12888], 10⟩, [⟨![612, 672, 1116, 1200], 1⟩, ⟨![456, 672, 1128, 1344], 1⟩, ⟨![600, 672, 1128, 1200], 1⟩, ⟨![600, 676, 1124, 1200], 1⟩, ⟨![456, 676, 1124, 1344], 1⟩, ⟨![608, 676, 1116, 1200], 1⟩, ⟨![456, 676, 1118, 1350], 1⟩, ⟨![458, 676, 1116, 1350], 1⟩, ⟨![456, 672, 1122, 1350], 1⟩, ⟨![462, 672, 1116, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 5, 6, 7], ![0, 8, 1, 4], ![0, 8, 6, 4], ![0, 8, 9, 7], ![0, 8, 6, 7]], [
      ⟨⟨![⟨0, 1⟩, ⟨23, 0⟩, ⟨0, 13⟩], ⟨336, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨228, 0⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 23856⟩⟩, [0, 1], [5, 6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 27⟩, ⟨0, 27⟩], ⟨0, 49500⟩⟩, [0, 1], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 19⟩], ⟨0, 22488⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 79⟩], ⟨0, 93300⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 26820⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 77⟩, ⟨0, 2⟩], ⟨0, 55200⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 76⟩], ⟨0, 86100⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨13, 0⟩, ⟨0, 26⟩], ⟨0, 20892⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 26⟩, ⟨0, 26⟩], ⟨0, 47100⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨77, 0⟩, ⟨52, 0⟩], ⟨111000, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [4, 5, 6, 6, 7, 7], [8, 6, 6, 7, 7], [6, 6, 7, 7], [9, 10, 10], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨72, by decide⟩],
    22835960531177525139481430182121438934826287104⟩,
  ⟨⟨⟨![2744, 4044, 6704, 8108], 6⟩, [⟨![456, 672, 1116, 1356], 1⟩, ⟨![456, 676, 1116, 1352], 1⟩, ⟨![456, 676, 1118, 1350], 1⟩, ⟨![458, 676, 1116, 1350], 1⟩, ⟨![456, 672, 1122, 1350], 1⟩, ⟨![462, 672, 1116, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨2472, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 240⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨75, by decide⟩],
    22835960531177525139481429886973533755473461248⟩,
  ⟨⟨⟨![4888, 5392, 9178, 9342], 8⟩, [⟨![660, 672, 1134, 1134], 1⟩, ⟨![528, 672, 1200, 1200], 1⟩, ⟨![524, 676, 1200, 1200], 1⟩, ⟨![596, 676, 1128, 1200], 1⟩, ⟨![600, 672, 1128, 1200], 1⟩, ⟨![660, 676, 1132, 1132], 1⟩, ⟨![660, 676, 1128, 1136], 1⟩, ⟨![660, 672, 1128, 1140], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 15696⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨35, 0⟩, ⟨2, 0⟩], ⟨27108, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 10⟩], ⟨0, 10008⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨8, 0⟩, ⟨16, 0⟩], ⟨22860, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 4284⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 16⟩, ⟨0, 0⟩], ⟨0, 11412⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨81, by decide⟩],
    22835960531177525099867349515285080488172126208⟩,
  ⟨⟨⟨![4072, 5392, 9312, 10024], 8⟩, [⟨![456, 672, 1128, 1344], 1⟩, ⟨![528, 672, 1200, 1200], 1⟩, ⟨![600, 672, 1128, 1200], 1⟩, ⟨![596, 676, 1128, 1200], 1⟩, ⟨![524, 676, 1200, 1200], 1⟩, ⟨![456, 676, 1128, 1340], 1⟩, ⟨![456, 676, 1200, 1268], 1⟩, ⟨![456, 672, 1200, 1272], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 4, 3], ![0, 5, 6, 4], ![0, 7, 6, 4], ![0, 7, 1, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨35, 0⟩, ⟨1, 0⟩], ⟨24192, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨35, 0⟩, ⟨0, 1⟩], ⟨21936, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨10968, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 18⟩, ⟨1, 0⟩], ⟨0, 10968⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 10968⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨87, by decide⟩],
    22835960531177525099867348924989270129466474496⟩]

theorem w150D4Packet0025_checked : w150D4Packet0025.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0025_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0025) 1679616000000 1821120 = true := by decide +kernel

def w150D4Packet0026 : List (ChamberPacket 3) := [
  ⟨⟨⟨![2876, 4044, 7270, 7410], 6⟩, [⟨![456, 672, 1236, 1236], 1⟩, ⟨![456, 676, 1234, 1234], 1⟩, ⟨![524, 676, 1200, 1200], 1⟩, ⟨![456, 676, 1200, 1268], 1⟩, ⟨![528, 672, 1200, 1200], 1⟩, ⟨![456, 672, 1200, 1272], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 1⟩], ⟨0, 7284⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨18, 0⟩, ⟨2, 0⟩], ⟨15024, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨88, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨89, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨90, by decide⟩],
    22835960531177525080060308296423185731080486912⟩,
  ⟨⟨⟨![3662, 4284, 4520, 9134], 6⟩, [⟨![660, 786, 786, 1368], 1⟩, ⟨![660, 676, 786, 1478], 1⟩, ⟨![660, 676, 692, 1572], 1⟩, ⟨![566, 676, 786, 1572], 1⟩, ⟨![456, 786, 786, 1572], 1⟩, ⟨![660, 684, 684, 1572], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 55⟩, ⟨47, 0⟩, ⟨0, 55⟩], ⟨0, 42588⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨47, 0⟩, ⟨0, 55⟩], ⟨0, 6288⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨91, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨92, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨93, by decide⟩],
    22835960446106935865319851815750403795867140096⟩,
  ⟨⟨⟨![5498, 7094, 7387, 16021], 10⟩, [⟨![660, 676, 676, 1588], 1⟩, ⟨![619, 676, 676, 1629], 1⟩, ⟨![912, 1515, 1515, 3258], 2⟩, ⟨![456, 729, 786, 1629], 1⟩, ⟨![509, 676, 786, 1629], 1⟩, ⟨![456, 786, 786, 1572], 1⟩, ⟨![660, 676, 692, 1572], 1⟩, ⟨![566, 676, 786, 1572], 1⟩, ⟨![660, 684, 684, 1572], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 2, 3], ![0, 5, 6, 7], ![0, 5, 8, 6], ![0, 5, 3, 4], ![0, 5, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 110⟩, ⟨53, 0⟩], ⟨0, 38532⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨163, 0⟩, ⟨204, 0⟩, ⟨204, 0⟩], ⟨383388, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2012, 0⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨110, 0⟩, ⟨151, 0⟩], ⟨249036, 0⟩⟩, [0, 1], [5, 6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨105252, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨105252, 0⟩⟩, [2], [5, 6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨102, 0⟩, ⟨0, 0⟩], ⟨105252, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 47⟩], ⟨0, 105252⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨53, 0⟩, ⟨151, 0⟩], ⟨210504, 0⟩⟩, [5], [6]⟩]⟩,
    [[0, 1, 2, 2, 3, 3], [1, 2, 2, 3, 3], [4, 4, 5, 5], [6, 7, 7], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨94, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨95, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨96, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨97, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨98, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0008 w150MassD4Chunk0008_checked ⟨99, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨0, by decide⟩],
    22835960446106935865319851741963427501230260224⟩,
  ⟨⟨⟨![4426, 6353, 6736, 14885], 9⟩, [⟨![456, 676, 786, 1682], 1⟩, ⟨![456, 676, 782, 1686], 1⟩, ⟨![562, 676, 676, 1686], 1⟩, ⟨![456, 729, 729, 1686], 1⟩, ⟨![619, 676, 676, 1629], 1⟩, ⟨![912, 1515, 1515, 3258], 2⟩, ⟨![456, 729, 786, 1629], 1⟩, ⟨![509, 676, 786, 1629], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3], ![0, 4, 6, 7], ![0, 4, 5, 6]], [
      ⟨⟨![⟨55, 0⟩, ⟨57, 0⟩, ⟨53, 0⟩], ⟨105270, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1918, 0⟩⟩, [0], [3, 4]⟩,
      ⟨⟨![⟨5830, 0⟩, ⟨9291, 0⟩, ⟨8639, 0⟩], ⟨15729450, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨57, 0⟩, ⟨163, 0⟩], ⟨216810, 0⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨0, 0⟩, ⟨0, 163⟩], ⟨0, 178278⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 1, 1], [2, 3, 3], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨5, by decide⟩],
    22835960446106935865319851705069939353811156992⟩,
  ⟨⟨⟨![3347, 4834, 4989, 12030], 7⟩, [⟨![456, 676, 782, 1686], 1⟩, ⟨![456, 676, 725, 1743], 1⟩, ⟨![505, 676, 676, 1743], 1⟩, ⟨![912, 1401, 1401, 3486], 2⟩, ⟨![562, 676, 676, 1686], 1⟩, ⟨![456, 729, 729, 1686], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨106, 0⟩, ⟨163, 0⟩, ⟨49, 0⟩], ⟨196842, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨163, 0⟩, ⟨49, 0⟩], ⟨170850, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨8, by decide⟩],
    22835960446106935865319851686623195280101605376⟩,
  ⟨⟨⟨![3257, 4789, 4854, 12300], 7⟩, [⟨![456, 676, 725, 1743], 1⟩, ⟨![456, 676, 692, 1776], 1⟩, ⟨![472, 676, 676, 1776], 1⟩, ⟨![456, 684, 684, 1776], 1⟩, ⟨![505, 676, 676, 1743], 1⟩, ⟨![912, 1401, 1401, 3486], 2⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨49, 0⟩, ⟨82, 0⟩, ⟨16, 0⟩], ⟨89376, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨41, 0⟩, ⟨8, 0⟩], ⟨37164, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨11, by decide⟩],
    22835960446106935865319851677399823243246829568⟩,
  ⟨⟨⟨![1840, 2712, 2728, 7120], 4⟩, [⟨![456, 676, 676, 1792], 1⟩, ⟨![456, 676, 692, 1776], 1⟩, ⟨![472, 676, 676, 1776], 1⟩, ⟨![456, 684, 684, 1776], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨12, by decide⟩],
    22835960446106935865319851672788137224819441664⟩,
  ⟨⟨⟨![2544, 3048, 3504, 5304], 4⟩, [⟨![660, 786, 900, 1254], 1⟩, ⟨![660, 786, 804, 1350], 1⟩, ⟨![660, 690, 900, 1350], 1⟩, ⟨![564, 786, 900, 1350], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨13, by decide⟩],
    22835960446106934597669252030242860051014352896⟩,
  ⟨⟨⟨![5066, 5862, 6986, 10886], 8⟩, [⟨![660, 676, 900, 1364], 1⟩, ⟨![660, 786, 786, 1368], 1⟩, ⟨![660, 676, 896, 1368], 1⟩, ⟨![656, 676, 900, 1368], 1⟩, ⟨![546, 786, 900, 1368], 1⟩, ⟨![660, 786, 804, 1350], 1⟩, ⟨![564, 786, 900, 1350], 1⟩, ⟨![660, 690, 900, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 6, 4], ![0, 5, 1, 4], ![0, 5, 7, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨57, 0⟩, ⟨55, 0⟩], ⟨88032, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨57, 0⟩, ⟨55, 0⟩], ⟨124332, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2236, 0⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨0, 880⟩, ⟨0, 912⟩, ⟨0, 1045⟩], ⟨0, 2137812⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨48, 0⟩, ⟨55, 0⟩], ⟨118248, 0⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 1, 1, 2], [1, 1, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0009 w150MassD4Chunk0009_checked ⟨18, by decide⟩],
    22835960446106934597669251735094954871661527040⟩]

theorem w150D4Packet0026_checked : w150D4Packet0026.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0026_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0026) 1679616000000 53496528 = true := by decide +kernel


end Goldbach.DS7.Finite
