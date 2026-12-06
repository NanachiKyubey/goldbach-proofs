import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part003

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0055 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4044, 5184, 5880, 6492], 6⟩, [⟨![672, 798, 1014, 1116], 1⟩, ⟨![676, 794, 1014, 1116], 1⟩, ⟨![676, 896, 1014, 1014], 1⟩, ⟨![676, 896, 912, 1116], 1⟩, ⟨![672, 900, 1014, 1014], 1⟩, ⟨![672, 900, 912, 1116], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 49⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 31332⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 36300⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨39, by decide⟩],
    5708988091100119209114566424825713590531063808⟩,
  ⟨⟨⟨![4048, 5392, 5774, 6386], 6⟩, [⟨![676, 900, 912, 1112], 1⟩, ⟨![672, 900, 1014, 1014], 1⟩, ⟨![676, 896, 1014, 1014], 1⟩, ⟨![676, 896, 912, 1116], 1⟩, ⟨![672, 900, 912, 1116], 1⟩, ⟨![676, 900, 1010, 1014], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 36300⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨82200, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨42, by decide⟩],
    5708988091100119209114566424825643221786886400⟩,
  ⟨⟨⟨![5392, 6736, 7704, 8968], 8⟩, [⟨![672, 900, 912, 1116], 1⟩, ⟨![676, 786, 1014, 1124], 1⟩, ⟨![672, 786, 1014, 1128], 1⟩, ⟨![672, 888, 912, 1128], 1⟩, ⟨![676, 888, 912, 1124], 1⟩, ⟨![676, 896, 912, 1116], 1⟩, ⟨![676, 794, 1014, 1116], 1⟩, ⟨![672, 798, 1014, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 1, 4], ![0, 5, 6, 1], ![0, 7, 1, 2], ![0, 7, 6, 1]], [
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨32448, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3828, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨19, 0⟩], ⟨32628, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨55, 0⟩], ⟨130332, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 32448⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨48, by decide⟩],
    5708988091100119209114564063642472155574239232⟩,
  ⟨⟨⟨![4048, 5018, 5774, 6760], 6⟩, [⟨![676, 786, 1010, 1128], 1⟩, ⟨![676, 884, 912, 1128], 1⟩, ⟨![672, 888, 912, 1128], 1⟩, ⟨![676, 888, 912, 1124], 1⟩, ⟨![676, 786, 1014, 1124], 1⟩, ⟨![672, 786, 1014, 1128], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 0⟩, ⟨49, 0⟩, ⟨51, 0⟩], ⟨90024, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 36048⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨51, by decide⟩],
    5708988091100119209114564063642472164162076672⟩,
  ⟨⟨⟨![5392, 6544, 7552, 9312], 8⟩, [⟨![672, 786, 1014, 1128], 1⟩, ⟨![672, 786, 942, 1200], 1⟩, ⟨![672, 816, 912, 1200], 1⟩, ⟨![676, 812, 912, 1200], 1⟩, ⟨![676, 786, 938, 1200], 1⟩, ⟨![672, 888, 912, 1128], 1⟩, ⟨![676, 884, 912, 1128], 1⟩, ⟨![676, 786, 1010, 1128], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨13, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨7164, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨5, 0⟩], ⟨29856, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨14568, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 14568⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨36300, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 49⟩, ⟨0, 13⟩], ⟨0, 60432⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨57, by decide⟩],
    5708988091100119209114562883050851446750773248⟩,
  ⟨⟨⟨![4044, 4772, 5528, 7256], 6⟩, [⟨![672, 786, 912, 1230], 1⟩, ⟨![676, 786, 912, 1226], 1⟩, ⟨![676, 786, 938, 1200], 1⟩, ⟨![676, 812, 912, 1200], 1⟩, ⟨![672, 786, 942, 1200], 1⟩, ⟨![672, 816, 912, 1200], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 5340⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨7164, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨60, by decide⟩],
    5708988091100119209114562292755041088045121536⟩,
  ⟨⟨⟨![5392, 6532, 8244, 8632], 8⟩, [⟨![672, 786, 1071, 1071], 1⟩, ⟨![672, 786, 1026, 1116], 1⟩, ⟨![676, 786, 1022, 1116], 1⟩, ⟨![676, 794, 1014, 1116], 1⟩, ⟨![672, 798, 1014, 1116], 1⟩, ⟨![676, 786, 1069, 1069], 1⟩, ⟨![676, 896, 1014, 1014], 1⟩, ⟨![672, 900, 1014, 1014], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨40356, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨4, 0⟩], ⟨31986, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 8⟩], ⟨0, 54486⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 42588⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 41472⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨66, by decide⟩],
    5708988091100119050658241396297038403443163136⟩,
  ⟨⟨⟨![4044, 4736, 6104, 6716], 6⟩, [⟨![672, 786, 1014, 1128], 1⟩, ⟨![676, 786, 1014, 1124], 1⟩, ⟨![676, 786, 1022, 1116], 1⟩, ⟨![676, 794, 1014, 1116], 1⟩, ⟨![672, 786, 1026, 1116], 1⟩, ⟨![672, 798, 1014, 1116], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨456, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨558, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨69, by decide⟩],
    5708988091100119050658239035113796968486338560⟩]

theorem w150D4Packet0055_checked : w150D4Packet0055.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0055_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0055) 1679616000000 2125680 = true := by decide +kernel

def w150D4Packet0056 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4720, 6334, 6366, 7780], 7⟩, [⟨![672, 912, 912, 1104], 1⟩, ⟨![672, 900, 912, 1116], 1⟩, ⟨![676, 904, 904, 1116], 1⟩, ⟨![676, 900, 908, 1116], 1⟩, ⟨![672, 906, 906, 1116], 1⟩, ⟨![676, 900, 912, 1112], 1⟩, ⟨![676, 912, 912, 1100], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 3], ![0, 6, 2, 3], ![0, 6, 5, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2256⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1584, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4512, 0⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨2928, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩], ⟨1824, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 2], [1, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨74, by decide⟩],
    5708988069832471593468562515422080631477174528⟩,
  ⟨⟨⟨![4044, 5410, 5430, 6716], 6⟩, [⟨![672, 900, 900, 1128], 1⟩, ⟨![676, 900, 900, 1124], 1⟩, ⟨![676, 904, 904, 1116], 1⟩, ⟨![676, 900, 908, 1116], 1⟩, ⟨![672, 900, 912, 1116], 1⟩, ⟨![672, 906, 906, 1116], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨456, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨228, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨77, by decide⟩],
    5708988069832471593468560154238839196520349952⟩,
  ⟨⟨⟨![4720, 6348, 7050, 7082], 7⟩, [⟨![676, 900, 1012, 1012], 1⟩, ⟨![672, 900, 1014, 1014], 1⟩, ⟨![676, 912, 998, 1014], 1⟩, ⟨![676, 900, 1010, 1014], 1⟩, ⟨![672, 912, 1002, 1014], 1⟩, ⟨![672, 912, 1008, 1008], 1⟩, ⟨![676, 912, 1006, 1006], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 4], ![0, 5, 4, 2], ![0, 5, 6, 2]], [
      ⟨⟨![⟨3, 0⟩, ⟨7, 0⟩, ⟨6, 0⟩], ⟨14400, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4500, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨7, 0⟩, ⟨6, 0⟩], ⟨16428, 0⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨2928, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨7, 0⟩, ⟨6, 0⟩], ⟨22512, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 2], [1, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨82, by decide⟩],
    5708988069832471276555917180731213126946586880⟩,
  ⟨⟨⟨![5392, 7248, 7672, 8488], 8⟩, [⟨![672, 912, 912, 1104], 1⟩, ⟨![672, 900, 1014, 1014], 1⟩, ⟨![672, 912, 1002, 1014], 1⟩, ⟨![676, 912, 998, 1014], 1⟩, ⟨![676, 900, 1010, 1014], 1⟩, ⟨![676, 912, 912, 1100], 1⟩, ⟨![676, 900, 912, 1112], 1⟩, ⟨![672, 900, 912, 1116], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 6, 4], ![0, 7, 1, 4]], [
      ⟨⟨![⟨43, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨11568, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨25248, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 18672⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 6⟩], ⟨0, 50160⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2928⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 31104⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨88, by decide⟩],
    5708988069832471276555912458364730257301373184⟩,
  ⟨⟨⟨![6744, 9460, 9826, 9970], 10⟩, [⟨![672, 976, 976, 976], 1⟩, ⟨![672, 957, 957, 1014], 1⟩, ⟨![676, 955, 955, 1014], 1⟩, ⟨![676, 912, 998, 1014], 1⟩, ⟨![672, 912, 1002, 1014], 1⟩, ⟨![2028, 2924, 2924, 2924], 3⟩, ⟨![676, 912, 1006, 1006], 1⟩, ⟨![672, 912, 1008, 1008], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 43⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 28896⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨18016, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨13, 0⟩, ⟨32, 0⟩], ⟨65424, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 35⟩, ⟨0, 94⟩], ⟨0, 154800⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 11728⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 6288⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨89, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨90, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨91, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨92, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨93, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨94, by decide⟩],
    5708988059198647310276590197500756644703830272⟩,
  ⟨⟨⟨![4044, 5560, 5736, 6260], 6⟩, [⟨![672, 912, 912, 1104], 1⟩, ⟨![676, 912, 912, 1100], 1⟩, ⟨![676, 955, 955, 1014], 1⟩, ⟨![676, 912, 998, 1014], 1⟩, ⟨![672, 957, 957, 1014], 1⟩, ⟨![672, 912, 1002, 1014], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 43⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 25248⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨28896, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨95, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨96, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨97, by decide⟩],
    5708988059198647310276585475134273775058616576⟩,
  ⟨⟨⟨![2946, 3054, 3108, 5292], 4⟩, [⟨![786, 786, 786, 1242], 1⟩, ⟨![750, 750, 750, 1350], 1⟩, ⟨![678, 786, 786, 1350], 1⟩, ⟨![732, 732, 786, 1350], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨98, by decide⟩],
    2854492748223497530503848686179329655537926144⟩,
  ⟨⟨⟨![5655, 6069, 6202, 10874], 8⟩, [⟨![676, 786, 786, 1352], 1⟩, ⟨![676, 778, 778, 1368], 1⟩, ⟨![744, 744, 744, 1368], 1⟩, ⟨![723, 723, 786, 1368], 1⟩, ⟨![676, 770, 786, 1368], 1⟩, ⟨![750, 750, 750, 1350], 1⟩, ⟨![732, 732, 786, 1350], 1⟩, ⟨![678, 786, 786, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 5, 7, 6]], [
      ⟨⟨![⟨0, 63⟩, ⟨0, 47⟩, ⟨47, 0⟩], ⟨0, 42588⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨47, 0⟩, ⟨55, 0⟩], ⟨122760, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2248, 0⟩⟩, [0, 1], [4]⟩,
      ⟨⟨![⟨0, 126⟩, ⟨0, 94⟩, ⟨0, 165⟩], ⟨0, 288750⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨54, 0⟩, ⟨56, 0⟩, ⟨55, 0⟩], ⟨123750, 0⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 1, 1, 2], [1, 1, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨99, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨100, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨101, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨102, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0015 w150MassD4Chunk0015_checked ⟨103, by decide⟩],
    2854492748223497530503848391031424476185100288⟩]

theorem w150D4Packet0056_checked : w150D4Packet0056.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0056_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0056) 1679616000000 2601016 = true := by decide +kernel


end Goldbach.DS7.Finite
