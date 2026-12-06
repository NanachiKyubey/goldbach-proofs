import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD7Part007
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D7Packet0065 : List (ChamberPacket 6) := [
  ⟨⟨⟨![10981, 11219, 11287, 11576, 11865, 12477, 13395], 23⟩, [⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 1, 2, 3, 4, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0037 w150MassD7Chunk0037_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0037 w150MassD7Chunk0037_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555132719744355496534479484861298327116498483970400662885662406226966642594855960789079031808⟩]

theorem w150D7Packet0065_fast : w150D7Packet0065.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0065_checked : w150D7Packet0065.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0065_fast

theorem w150D7Packet0065_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0065) 431982454579200000000000000000 1708013002550400 = true := by decide +kernel

def w150D7Packet0066 : List (ChamberPacket 6) := [
  ⟨⟨⟨![8463, 8701, 8769, 9160, 9415, 9823, 10469], 18⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0038 w150MassD7Chunk0038_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555132711973679927631563202868447366519337844567461749615831238322038530048024600037220679680⟩,
  ⟨⟨⟨![7078, 7367, 7435, 7469, 7707, 8115, 8829], 15⟩, [⟨![456, 507, 507, 507, 507, 507, 609], 1⟩, ⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0038 w150MassD7Chunk0038_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555132719865772302298587443953978027690409236967490742247898431756627228041247554199963566080⟩]

theorem w150D7Packet0066_fast : w150D7Packet0066.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0066_checked : w150D7Packet0066.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0066_fast

theorem w150D7Packet0066_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0066) 431982454579200000000000000000 3810182851843200 = true := by decide +kernel

def w150D7Packet0067 : List (ChamberPacket 6) := [
  ⟨⟨⟨![6673, 6707, 6758, 6860, 7574, 7812, 8016], 14⟩, [⟨![963, 963, 963, 963, 1116, 1116, 1116], 2⟩, ⟨![456, 490, 490, 490, 558, 558, 558], 1⟩, ⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 456, 456, 456, 660, 660], 1⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩, ⟨![3396, 3396, 3396, 3396, 3804, 3804, 4008], 7⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0039 w150MassD7Chunk0039_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547740336283317579558401577384250654239605489520176889666724679760574726510662394409683901587914752⟩]

theorem w150D7Packet0067_fast : w150D7Packet0067.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0067_checked : w150D7Packet0067.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0067_fast

theorem w150D7Packet0067_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0067) 431982454579200000000000000000 1231740146070000 = true := by decide +kernel


end Goldbach.DS7.Finite
