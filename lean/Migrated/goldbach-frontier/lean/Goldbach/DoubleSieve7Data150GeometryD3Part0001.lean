import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD3Part001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D3Packet0001 : List (ChamberPacket 2) := [
  ⟨⟨⟨![1674, 1878, 7248], 3⟩, [⟨![660, 660, 2280], 1⟩, ⟨![456, 660, 2484], 1⟩, ⟨![558, 558, 2484], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨0, by decide⟩],
    158456310861428663628215578624⟩,
  ⟨⟨⟨![1470, 1674, 7656], 3⟩, [⟨![456, 456, 2688], 1⟩, ⟨![456, 660, 2484], 1⟩, ⟨![558, 558, 2484], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨1, by decide⟩],
    158456310861428663628215611392⟩,
  ⟨⟨⟨![2232, 2664, 9504], 4⟩, [⟨![660, 660, 2280], 1⟩, ⟨![456, 672, 2472], 1⟩, ⟨![660, 672, 2268], 1⟩, ⟨![456, 660, 2484], 1⟩], [![0, 1, 2], ![0, 3, 1]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 17⟩], ⟨0, 11880⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨3, by decide⟩],
    158456308500245422193392971776⟩,
  ⟨⟨⟨![2232, 2696, 9472], 4⟩, [⟨![456, 672, 2472], 1⟩, ⟨![660, 672, 2268], 1⟩, ⟨![660, 676, 2264], 1⟩, ⟨![456, 676, 2468], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 1⟩, ⟨51, 0⟩], ⟨33816, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨5, by decide⟩],
    158456307319653801475981668352⟩,
  ⟨⟨⟨![2232, 2924, 9244], 4⟩, [⟨![456, 676, 2468], 1⟩, ⟨![660, 676, 2264], 1⟩, ⟨![660, 786, 2154], 1⟩, ⟨![456, 786, 2358], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 55⟩, ⟨102, 0⟩], ⟨43872, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨7, by decide⟩],
    158456306729357991117276016640⟩,
  ⟨⟨⟨![2232, 3372, 8796], 4⟩, [⟨![456, 786, 2358], 1⟩, ⟨![660, 786, 2154], 1⟩, ⟨![660, 900, 2040], 1⟩, ⟨![456, 900, 2244], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 19⟩, ⟨34, 0⟩], ⟨18060, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨9, by decide⟩],
    158456306434210085937923190784⟩,
  ⟨⟨⟨![2232, 3624, 8544], 4⟩, [⟨![456, 900, 2244], 1⟩, ⟨![660, 900, 2040], 1⟩, ⟨![660, 912, 2028], 1⟩, ⟨![456, 912, 2232], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 1⟩, ⟨17, 0⟩], ⟨14844, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨11, by decide⟩],
    158456306286636133348246777856⟩,
  ⟨⟨⟨![1935, 2997, 5868], 3⟩, [⟨![660, 1014, 1926], 1⟩, ⟨![660, 969, 1971], 1⟩, ⟨![615, 1014, 1971], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨12, by decide⟩],
    158456306212849157053458886912⟩,
  ⟨⟨⟨![2493, 3909, 7998], 4⟩, [⟨![660, 969, 1971], 1⟩, ⟨![615, 1014, 1971], 1⟩, ⟨![558, 1014, 2028], 1⟩, ⟨![660, 912, 2028], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 34⟩], ⟨0, 42846⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨14, by decide⟩],
    158456306212849157053425332480⟩,
  ⟨⟨⟨![2130, 3852, 8418], 4⟩, [⟨![456, 912, 2232], 1⟩, ⟨![456, 1014, 2130], 1⟩, ⟨![558, 1014, 2028], 1⟩, ⟨![660, 912, 2028], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 456⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨16, by decide⟩],
    158456306212849157053408571392⟩,
  ⟨⟨⟨![1947, 3315, 5538], 3⟩, [⟨![660, 1116, 1824], 1⟩, ⟨![660, 1083, 1857], 1⟩, ⟨![627, 1116, 1857], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨17, by decide⟩],
    158456306175955668906241110272⟩,
  ⟨⟨⟨![2517, 4341, 7542], 4⟩, [⟨![660, 1083, 1857], 1⟩, ⟨![627, 1116, 1857], 1⟩, ⟨![570, 1116, 1914], 1⟩, ⟨![660, 1026, 1914], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 11⟩, ⟨0, 30⟩], ⟨0, 39750⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨19, by decide⟩],
    158456306175955668906106892544⟩,
  ⟨⟨⟨![3018, 5286, 9696], 5⟩, [⟨![660, 1014, 1926], 1⟩, ⟨![615, 1014, 1971], 1⟩, ⟨![513, 1116, 1971], 1⟩, ⟨![570, 1116, 1914], 1⟩, ⟨![660, 1026, 1914], 1⟩], [![0, 1, 2], ![0, 3, 2], ![0, 4, 3]], [
      ⟨⟨![⟨34, 0⟩, ⟨49, 0⟩], ⟨72126, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩], ⟨1674, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩], ⟨26430, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨22, by decide⟩],
    158456306175955668906039783680⟩,
  ⟨⟨⟨![2142, 4260, 7998], 4⟩, [⟨![615, 1014, 1971], 1⟩, ⟨![456, 1116, 2028], 1⟩, ⟨![558, 1014, 2028], 1⟩, ⟨![513, 1116, 1971], 1⟩], [![0, 1, 2], ![0, 3, 1]], [
      ⟨⟨![⟨34, 0⟩, ⟨53, 0⟩], ⟨74652, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨24, by decide⟩],
    158456306175955668906006229248⟩,
  ⟨⟨⟨![1470, 3144, 6186], 3⟩, [⟨![456, 1014, 2130], 1⟩, ⟨![456, 1116, 2028], 1⟩, ⟨![558, 1014, 2028], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨25, by decide⟩],
    158456306175955668905989468160⟩,
  ⟨⟨⟨![1968, 3372, 5460], 3⟩, [⟨![660, 1128, 1812], 1⟩, ⟨![660, 1116, 1824], 1⟩, ⟨![648, 1128, 1824], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨26, by decide⟩],
    158456306157508924832799469824⟩]

theorem w150D3Packet0001_checked : w150D3Packet0001.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D3Packet0001_volume :
    volumeSumCheck (packetsToGeometry w150D3Packet0001) 51840000 455616 = true := by decide +kernel


end Goldbach.DS7.Finite
