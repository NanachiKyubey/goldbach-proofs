import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD3Part001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D3Packet0007 : List (ChamberPacket 2) := [
  ⟨⟨⟨![2301, 2643, 5856], 3⟩, [⟨![786, 900, 1914], 1⟩, ⟨![786, 843, 1971], 1⟩, ⟨![729, 900, 1971], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨166, by decide⟩],
    19807022034247495149271593216⟩,
  ⟨⟨⟨![3653, 4325, 10022], 5⟩, [⟨![676, 900, 2024], 1⟩, ⟨![786, 786, 2028], 1⟩, ⟨![676, 896, 2028], 1⟩, ⟨![786, 843, 1971], 1⟩, ⟨![729, 900, 1971], 1⟩], [![0, 1, 2], ![0, 3, 1], ![0, 3, 4]], [
      ⟨⟨![⟨57, 0⟩, ⟨55, 0⟩], ⟨88032, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩], ⟨1576, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨110, 0⟩], ⟨137532, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨167, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨168, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨169, by decide⟩],
    19807022034247495149238038784⟩,
  ⟨⟨⟨![2138, 2468, 6194], 3⟩, [⟨![676, 786, 2138], 1⟩, ⟨![786, 786, 2028], 1⟩, ⟨![676, 896, 2028], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨170, by decide⟩],
    19807022034247495149221277696⟩,
  ⟨⟨⟨![2346, 2724, 5730], 3⟩, [⟨![786, 912, 1902], 1⟩, ⟨![786, 900, 1914], 1⟩, ⟨![774, 912, 1914], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨171, by decide⟩],
    19807021886673542559662289152⟩,
  ⟨⟨⟨![3006, 3624, 7770], 4⟩, [⟨![786, 900, 1914], 1⟩, ⟨![774, 912, 1914], 1⟩, ⟨![717, 912, 1971], 1⟩, ⟨![729, 900, 1971], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 23⟩], ⟨0, 23844⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨172, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨173, by decide⟩],
    19807021886673542559595180288⟩,
  ⟨⟨⟨![2798, 3624, 7978], 4⟩, [⟨![676, 900, 2024], 1⟩, ⟨![676, 912, 2012], 1⟩, ⟨![717, 912, 1971], 1⟩, ⟨![729, 900, 1971], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨12, 0⟩, ⟨0, 41⟩], ⟨0, 28788⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨174, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨175, by decide⟩],
    19807021886673542559561625856⟩,
  ⟨⟨⟨![2334, 3018, 5448], 3⟩, [⟨![786, 1014, 1800], 1⟩, ⟨![786, 990, 1824], 1⟩, ⟨![762, 1014, 1824], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨176, by decide⟩],
    19807021812886566265226735872⟩,
  ⟨⟨⟨![3063, 3975, 7362], 4⟩, [⟨![786, 990, 1824], 1⟩, ⟨![762, 1014, 1824], 1⟩, ⟨![729, 1014, 1857], 1⟩, ⟨![786, 957, 1857], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 19⟩], ⟨0, 25098⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨177, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨178, by decide⟩],
    19807021812886566264958300416⟩,
  ⟨⟨⟨![4427, 5819, 11354], 6⟩, [⟨![786, 912, 1902], 1⟩, ⟨![774, 912, 1914], 1⟩, ⟨![676, 1010, 1914], 1⟩, ⟨![676, 1014, 1910], 1⟩, ⟨![729, 1014, 1857], 1⟩, ⟨![786, 957, 1857], 1⟩], [![0, 1, 2], ![0, 3, 2], ![0, 3, 4], ![0, 5, 4]], [
      ⟨⟨![⟨49, 0⟩, ⟨55, 0⟩], ⟨88674, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨19, 0⟩], ⟨30690, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩], ⟨1698, 0⟩⟩, [0], [3]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨55, 0⟩], ⟨90246, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨31, 0⟩, ⟨22, 0⟩], ⟨44430, 0⟩⟩, [1], [3]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨19, 0⟩], ⟨44052, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 1, 2], [3, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨179, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨180, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨181, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨182, by decide⟩],
    19807021812886566264824082688⟩,
  ⟨⟨⟨![2843, 3787, 7770], 4⟩, [⟨![774, 912, 1914], 1⟩, ⟨![676, 1010, 1914], 1⟩, ⟨![676, 953, 1971], 1⟩, ⟨![717, 912, 1971], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 41⟩, ⟨0, 98⟩], ⟨0, 121110⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨183, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨184, by decide⟩],
    19807021812886566264756973824⟩,
  ⟨⟨⟨![2069, 2777, 5954], 3⟩, [⟨![676, 912, 2012], 1⟩, ⟨![717, 912, 1971], 1⟩, ⟨![676, 953, 1971], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨185, by decide⟩],
    19807021812886566264723419392⟩,
  ⟨⟨⟨![2313, 3303, 5184], 3⟩, [⟨![786, 1116, 1698], 1⟩, ⟨![786, 1071, 1743], 1⟩, ⟨![741, 1116, 1743], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨186, by decide⟩],
    19807021775993078121565721344⟩,
  ⟨⟨⟨![3021, 4341, 7038], 4⟩, [⟨![786, 1071, 1743], 1⟩, ⟨![741, 1116, 1743], 1⟩, ⟨![708, 1116, 1776], 1⟩, ⟨![786, 1038, 1776], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 26⟩], ⟨0, 39636⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨187, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨188, by decide⟩],
    19807021775993078119418237696⟩,
  ⟨⟨⟨![2964, 4284, 7152], 4⟩, [⟨![786, 1038, 1776], 1⟩, ⟨![708, 1116, 1776], 1⟩, ⟨![684, 1116, 1800], 1⟩, ⟨![786, 1014, 1800], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 27864⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨189, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨190, by decide⟩],
    19807021775993078118344495872⟩,
  ⟨⟨⟨![3584, 5360, 9056], 5⟩, [⟨![676, 1116, 1808], 1⟩, ⟨![676, 1100, 1824], 1⟩, ⟨![762, 1014, 1824], 1⟩, ⟨![786, 1014, 1800], 1⟩, ⟨![684, 1116, 1800], 1⟩], [![0, 1, 2], ![0, 3, 2], ![0, 3, 4]], [
      ⟨⟨![⟨51, 0⟩, ⟨43, 0⟩], ⟨82464, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩], ⟨1792, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨55, 0⟩], ⟨95856, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨191, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨192, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨193, by decide⟩],
    19807021775993078117807632640⟩]

theorem w150D3Packet0007_checked : w150D3Packet0007.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D3Packet0007_volume :
    volumeSumCheck (packetsToGeometry w150D3Packet0007) 51840000 130408 = true := by decide +kernel


end Goldbach.DS7.Finite
