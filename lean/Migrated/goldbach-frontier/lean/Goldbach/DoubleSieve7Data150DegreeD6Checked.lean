import Goldbach.DoubleSieve7Data150DegreeD6Packets
import Goldbach.DoubleSieve7FinitePageAssembly

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

attribute [local irreducible] ChamberPacket.check volumeSumCheck w150D6Group001 w150D6Group002 w150D6Group003 w150D6Group004 w150D6Group005 w150D6Group006 w150D6Group007 w150D6Group008 w150D6Group009

theorem w150D6Packets_checked :
    List.all w150D6Packets (fun row : ChamberPacket 5 => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  (packetChecks_append (A := w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004 ++ w150D6Group005 ++ w150D6Group006 ++ w150D6Group007 ++ w150D6Group008) (B := w150D6Group009) (g := witness150Geometry) (orders := [1, 2, 3, 4, 5])
    (packetChecks_append (A := w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004 ++ w150D6Group005 ++ w150D6Group006 ++ w150D6Group007) (B := w150D6Group008) (g := witness150Geometry) (orders := [1, 2, 3, 4, 5])
    (packetChecks_append (A := w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004 ++ w150D6Group005 ++ w150D6Group006) (B := w150D6Group007) (g := witness150Geometry) (orders := [1, 2, 3, 4, 5])
    (packetChecks_append (A := w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004 ++ w150D6Group005) (B := w150D6Group006) (g := witness150Geometry) (orders := [1, 2, 3, 4, 5])
    (packetChecks_append (A := w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004) (B := w150D6Group005) (g := witness150Geometry) (orders := [1, 2, 3, 4, 5])
    (packetChecks_append (A := w150D6Group001 ++ w150D6Group002 ++ w150D6Group003) (B := w150D6Group004) (g := witness150Geometry) (orders := [1, 2, 3, 4, 5])
    (packetChecks_append (A := w150D6Group001 ++ w150D6Group002) (B := w150D6Group003) (g := witness150Geometry) (orders := [1, 2, 3, 4, 5])
    (packetChecks_append (A := w150D6Group001) (B := w150D6Group002) (g := witness150Geometry) (orders := [1, 2, 3, 4, 5])
    w150D6Group001_checked w150D6Group002_checked) w150D6Group003_checked) w150D6Group004_checked) w150D6Group005_checked) w150D6Group006_checked) w150D6Group007_checked) w150D6Group008_checked) w150D6Group009_checked)

end Goldbach.DS7.Finite
