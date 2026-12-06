import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD7Part003
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D7Packet0044 : List (ChamberPacket 6) := [
  ⟨⟨⟨![8497, 8735, 8803, 9228, 9483, 9687, 10367], 18⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩, ⟨![490, 490, 490, 524, 524, 524, 558], 1⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0017 w150MassD7Chunk0017_checked ⟨6, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555132711973679927631563202868447366519337844567461749626465062288317857031255056519463436288⟩,
  ⟨⟨⟨![7129, 7418, 7486, 7520, 7758, 7962, 8727], 15⟩, [⟨![456, 507, 507, 507, 507, 507, 609], 1⟩, ⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![507, 507, 507, 507, 507, 507, 558], 1⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0017 w150MassD7Chunk0017_checked ⟨7, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555132719865772302298587443953978027690409236967490742258532255722906555024478010682206322688⟩]

theorem w150D7Packet0044_fast : w150D7Packet0044.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0044_checked : w150D7Packet0044.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0044_fast

theorem w150D7Packet0044_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0044) 431982454579200000000000000000 788313693484800 = true := by decide +kernel

def w150D7Packet0045 : List (ChamberPacket 6) := [
  ⟨⟨⟨![8701, 8735, 8786, 8888, 9806, 9840, 10044], 18⟩, [⟨![963, 963, 963, 963, 1116, 1116, 1116], 2⟩, ⟨![456, 490, 490, 490, 558, 558, 558], 1⟩, ⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![2484, 2484, 2484, 2484, 2688, 2688, 2688], 5⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩, ⟨![3396, 3396, 3396, 3396, 3804, 3804, 4008], 7⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0018 w150MassD7Chunk0018_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547740336283317579558401577384250654239605489520176889666724690394398692789989377640140383830671360⟩]

theorem w150D7Packet0045_fast : w150D7Packet0045.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0045_checked : w150D7Packet0045.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0045_fast

theorem w150D7Packet0045_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0045) 431982454579200000000000000000 246348029214000 = true := by decide +kernel

def w150D7Packet0046 : List (ChamberPacket 6) := [
  ⟨⟨⟨![14074, 14108, 14176, 14839, 14924, 15332, 16947], 29⟩, [⟨![3396, 3396, 3396, 3600, 3600, 3600, 4212], 7⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩, ⟨![1436, 1436, 1436, 1572, 1572, 1572, 1776], 3⟩, ⟨![490, 490, 490, 524, 524, 524, 558], 1⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![507, 507, 507, 507, 507, 507, 558], 1⟩, ⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 1, 2, 4, 5, 6], ![0, 7, 8, 1, 2, 5, 6], ![0, 7, 8, 9, 1, 2, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0018 w150MassD7Chunk0018_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0018 w150MassD7Chunk0018_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0018 w150MassD7Chunk0018_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0018 w150MassD7Chunk0018_checked ⟨4, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555133217067591906321121640217218401020199287752071953323096062577499088887446151991119577088⟩]

theorem w150D7Packet0046_fast : w150D7Packet0046.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0046_checked : w150D7Packet0046.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0046_fast

theorem w150D7Packet0046_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0046) 431982454579200000000000000000 474448056264000 = true := by decide +kernel


end Goldbach.DS7.Finite
