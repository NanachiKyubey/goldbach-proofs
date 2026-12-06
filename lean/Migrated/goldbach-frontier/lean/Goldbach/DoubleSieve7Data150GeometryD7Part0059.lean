import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD7Part005
import Goldbach.DoubleSieve7Data150MassD7Part006
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D7Packet0059 : List (ChamberPacket 6) := [
  ⟨⟨⟨![17773, 17977, 18147, 18402, 19405, 20119, 21377], 37⟩, [⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![3396, 3396, 3396, 3396, 3804, 3804, 4008], 7⟩, ⟨![2382, 2382, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 2, 3, 4, 5, 6], ![0, 7, 3, 4, 8, 9, 6], ![0, 7, 3, 4, 8, 5, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2484⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2484, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0029 w150MassD7Chunk0029_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0029 w150MassD7Chunk0029_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0030 w150MassD7Chunk0030_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0030 w150MassD7Chunk0030_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742553087726596238453861936553058570532131503650281579106102473933509374795420749134583576920064⟩]

theorem w150D7Packet0059_fast : w150D7Packet0059.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0059_checked : w150D7Packet0059.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0059_fast

theorem w150D7Packet0059_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0059) 431982454579200000000000000000 919699309065600 = true := by decide +kernel

def w150D7Packet0060 : List (ChamberPacket 6) := [
  ⟨⟨⟨![15255, 15459, 15629, 15986, 16955, 17465, 18451], 32⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![3396, 3396, 3396, 3396, 3804, 3804, 4008], 7⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![2382, 2382, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 8, 2, 3, 7, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0031 w150MassD7Chunk0031_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0031 w150MassD7Chunk0031_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0032 w150MassD7Chunk0032_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742553087718825562884959020271065719571534343010878640192832642765604446682873917773831718567936⟩]

theorem w150D7Packet0060_fast : w150D7Packet0060.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0060_checked : w150D7Packet0060.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0060_fast

theorem w150D7Packet0060_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0060) 431982454579200000000000000000 1708013002550400 = true := by decide +kernel

def w150D7Packet0061 : List (ChamberPacket 6) := [
  ⟨⟨⟨![11352, 11556, 11777, 11879, 12848, 13154, 13834], 24⟩, [⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![3396, 3396, 3396, 3396, 3804, 3804, 4008], 7⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![2382, 2382, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 7, 2, 3, 4, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0032 w150MassD7Chunk0032_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0033 w150MassD7Chunk0033_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742552578459831479263437453159643642938002788287624632380163461189093748442796877464340537540608⟩]

theorem w150D7Packet0061_fast : w150D7Packet0061.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0061_checked : w150D7Packet0061.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0061_fast

theorem w150D7Packet0061_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0061) 431982454579200000000000000000 2102169849292800 = true := by decide +kernel


end Goldbach.DS7.Finite
