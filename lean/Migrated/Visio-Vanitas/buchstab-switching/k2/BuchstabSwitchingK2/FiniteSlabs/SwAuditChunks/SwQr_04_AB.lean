import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMapTree
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrFast
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk04

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private def qr_04_AB_t0 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨10767, 800⟩, ⟨45, 2⟩, ⟨941, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨173, 10⟩, ⟨643, 32⟩, ⟨181, 8⟩, ⟨7687, 320⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨44251, 3200⟩, ⟨1403, 80⟩, ⟨23, 1⟩, ⟨168199, 6400⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AB_ok0 : qr_04_AB_t0.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 129 128 = true := by decide +kernel
private def qr_04_AB_t1 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨86379, 6400⟩, ⟨2737, 160⟩, ⟨181, 8⟩, ⟨330471, 12800⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨691, 50⟩, ⟨91, 4⟩, ⟨239, 8⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨89, 5⟩, ⟨331, 16⟩, ⟨185, 8⟩, ⟨3931, 160⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_AB_ok1 : qr_04_AB_t1.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 193 128 = true := by decide +kernel
private def qr_04_AB_n2 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨669, 40⟩, ⟨311, 16⟩, ⟨22, 1⟩, ⟨3737, 160⟩, ⟨217, 320⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_t0 qr_04_AB_t1
private theorem qr_04_AB_nok2 : qr_04_AB_n2.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 65 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_ok0 qr_04_AB_ok1
private def qr_04_AB_t3 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2699, 160⟩, ⟨2507, 128⟩, ⟨91, 4⟩, ⟨30859, 1280⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨22031, 1600⟩, ⟨349, 20⟩, ⟨181, 8⟩, ⟨82819, 3200⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨25, 4⟩, ⟨1121, 80⟩, ⟨23, 1⟩, ⟨483, 16⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AB_ok3 : qr_04_AB_t3.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 161 128 = true := by decide +kernel
private def qr_04_AB_t4 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨21453, 1600⟩, ⟨91, 4⟩, ⟨1895, 64⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨703, 40⟩, ⟨327, 16⟩, ⟨183, 8⟩, ⟨3889, 160⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AB_ok4 : qr_04_AB_t4.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 225 128 = true := by decide +kernel
private def qr_04_AB_n5 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨133, 10⟩, ⟨135, 8⟩, ⟨89, 4⟩, ⟨2033, 80⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_t3 qr_04_AB_t4
private theorem qr_04_AB_nok5 : qr_04_AB_n5.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 97 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_ok3 qr_04_AB_ok4
private def qr_04_AB_n6 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 8⟩, ⟨835, 64⟩, ⟨175, 8⟩, ⟨1825, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_n2 qr_04_AB_n5
private theorem qr_04_AB_nok6 : qr_04_AB_n6.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 33 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_nok2 qr_04_AB_nok5
private def qr_04_AB_t7 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨170571, 12800⟩, ⟨5393, 320⟩, ⟨91, 4⟩, ⟨662279, 25600⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨439, 32⟩, ⟨181, 8⟩, ⟨949, 32⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨88, 5⟩, ⟨655, 32⟩, ⟨23, 1⟩, ⟨7819, 320⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_AB_ok7 : qr_04_AB_t7.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 145 128 = true := by decide +kernel
private def qr_04_AB_t8 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1371, 80⟩, ⟨1275, 64⟩, ⟨181, 8⟩, ⟨15371, 640⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨22031, 1600⟩, ⟨349, 20⟩, ⟨183, 8⟩, ⟨83619, 3200⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AB_ok8 : qr_04_AB_t8.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 209 128 = true := by decide +kernel
private def qr_04_AB_n9 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 8⟩, ⟨10613, 800⟩, ⟨177, 8⟩, ⟨927, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_t7 qr_04_AB_t8
private theorem qr_04_AB_nok9 : qr_04_AB_n9.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 81 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_ok7 qr_04_AB_ok8
private def qr_04_AB_t10 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨42717, 3200⟩, ⟨91, 4⟩, ⟨3783, 128⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨139, 8⟩, ⟨323, 16⟩, ⟨91, 4⟩, ⟨773, 32⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨22339, 1600⟩, ⟨707, 40⟩, ⟨185, 8⟩, ⟨84511, 3200⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AB_ok10 : qr_04_AB_t10.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 177 128 = true := by decide +kernel
private def qr_04_AB_t11 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨43603, 3200⟩, ⟨1379, 80⟩, ⟨181, 8⟩, ⟨165247, 6400⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨11029, 800⟩, ⟨23, 1⟩, ⟨963, 32⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AB_ok11 : qr_04_AB_t11.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 241 128 = true := by decide +kernel
private def qr_04_AB_n12 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨339, 20⟩, ⟨315, 16⟩, ⟨179, 8⟩, ⟨3799, 160⟩, ⟨219, 320⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_t10 qr_04_AB_t11
private theorem qr_04_AB_nok12 : qr_04_AB_n12.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 113 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_ok10 qr_04_AB_ok11
private def qr_04_AB_n13 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨1303, 100⟩, ⟨659, 40⟩, ⟨22, 1⟩, ⟨10019, 400⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_n9 qr_04_AB_n12
private theorem qr_04_AB_nok13 : qr_04_AB_n13.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 49 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_nok9 qr_04_AB_nok12
private def qr_04_AB_n14 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨653, 40⟩, ⟨607, 32⟩, ⟨175, 8⟩, ⟨7423, 320⟩, ⟨423, 640⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_n6 qr_04_AB_n13
private theorem qr_04_AB_nok14 : qr_04_AB_n14.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 17 16 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_nok6 qr_04_AB_nok13
private def qr_04_AB_t15 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨339, 20⟩, ⟨315, 16⟩, ⟨181, 8⟩, ⟨3839, 160⟩, ⟨219, 320⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨43819, 3200⟩, ⟨1387, 80⟩, ⟨181, 8⟩, ⟨165431, 6400⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨49, 8⟩, ⟨11083, 800⟩, ⟨23, 1⟩, ⟨965, 32⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AB_ok15 : qr_04_AB_t15.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 137 128 = true := by decide +kernel
private def qr_04_AB_t16 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨4323, 320⟩, ⟨181, 8⟩, ⟨1893, 64⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨703, 40⟩, ⟨327, 16⟩, ⟨91, 4⟩, ⟨3869, 160⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨11291, 800⟩, ⟨179, 10⟩, ⟨185, 8⟩, ⟨42359, 1600⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AB_ok16 : qr_04_AB_t16.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 201 128 = true := by decide +kernel
private def qr_04_AB_n17 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨2633, 200⟩, ⟨667, 40⟩, ⟨177, 8⟩, ⟨2523, 100⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_t15 qr_04_AB_t16
private theorem qr_04_AB_nok17 : qr_04_AB_n17.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 73 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_ok15 qr_04_AB_ok16
private def qr_04_AB_t18 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨170787, 12800⟩, ⟨5401, 320⟩, ⟨91, 4⟩, ⟨662463, 25600⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨2737, 200⟩, ⟨91, 4⟩, ⟨119, 4⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨88, 5⟩, ⟨327, 16⟩, ⟨185, 8⟩, ⟨3927, 160⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_AB_ok18 : qr_04_AB_t18.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 169 128 = true := by decide +kernel
private def qr_04_AB_t19 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1359, 80⟩, ⟨1263, 64⟩, ⟨91, 4⟩, ⟨15439, 640⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨44467, 3200⟩, ⟨1411, 80⟩, ⟨183, 8⟩, ⟨167583, 6400⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AB_ok19 : qr_04_AB_t19.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 233 128 = true := by decide +kernel
private def qr_04_AB_n20 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨6, 1⟩, ⟨10659, 800⟩, ⟨179, 8⟩, ⟨933, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_t18 qr_04_AB_t19
private theorem qr_04_AB_nok20 : qr_04_AB_n20.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 105 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_ok18 qr_04_AB_ok19
private def qr_04_AB_n21 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨331, 20⟩, ⟨615, 32⟩, ⟨175, 8⟩, ⟨7427, 320⟩, ⟨427, 640⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_n17 qr_04_AB_n20
private theorem qr_04_AB_nok21 : qr_04_AB_n21.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 41 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_nok17 qr_04_AB_nok20
private def qr_04_AB_t22 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨42663, 3200⟩, ⟨91, 4⟩, ⟨3781, 128⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨87, 5⟩, ⟨647, 32⟩, ⟨181, 8⟩, ⟨7691, 320⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨22339, 1600⟩, ⟨707, 40⟩, ⟨23, 1⟩, ⟨84111, 3200⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AB_ok22 : qr_04_AB_t22.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 153 128 = true := by decide +kernel
private def qr_04_AB_t23 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨85731, 6400⟩, ⟨2713, 160⟩, ⟨91, 4⟩, ⟨331519, 12800⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨691, 50⟩, ⟨183, 8⟩, ⟨30, 1⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AB_ok23 : qr_04_AB_t23.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 217 128 = true := by decide +kernel
private def qr_04_AB_n24 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨669, 40⟩, ⟨311, 16⟩, ⟨89, 4⟩, ⟨3777, 160⟩, ⟨217, 320⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_t22 qr_04_AB_t23
private theorem qr_04_AB_nok24 : qr_04_AB_n24.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 89 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_ok22 qr_04_AB_ok23
private def qr_04_AB_t25 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2703, 160⟩, ⟨2511, 128⟩, ⟨91, 4⟩, ⟨30863, 1280⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨22031, 1600⟩, ⟨349, 20⟩, ⟨91, 4⟩, ⟨83219, 3200⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨25, 4⟩, ⟨1121, 80⟩, ⟨185, 8⟩, ⟨485, 16⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AB_ok25 : qr_04_AB_t25.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 185 128 = true := by decide +kernel
private def qr_04_AB_t26 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨49, 8⟩, ⟨10921, 800⟩, ⟨181, 8⟩, ⟨947, 32⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨35, 2⟩, ⟨651, 32⟩, ⟨23, 1⟩, ⟨1563, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AB_ok26 : qr_04_AB_t26.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 249 128 = true := by decide +kernel
private def qr_04_AB_n27 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨5343, 400⟩, ⟨169, 10⟩, ⟨45, 2⟩, ⟨20507, 800⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_t25 qr_04_AB_t26
private theorem qr_04_AB_nok27 : qr_04_AB_n27.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 121 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_ok25 qr_04_AB_ok26
private def qr_04_AB_n28 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 8⟩, ⟨2101, 160⟩, ⟨22, 1⟩, ⟨919, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_n24 qr_04_AB_n27
private theorem qr_04_AB_nok28 : qr_04_AB_n28.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 57 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_nok24 qr_04_AB_nok27
private def qr_04_AB_n29 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨10351, 800⟩, ⟨82, 5⟩, ⟨175, 8⟩, ⟨39899, 1600⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_n21 qr_04_AB_n28
private theorem qr_04_AB_nok29 : qr_04_AB_n29.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 25 16 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_nok21 qr_04_AB_nok28
private def qr_04_AB_n30 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨23, 4⟩, ⟨20783, 1600⟩, ⟨87, 4⟩, ⟨1821, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_n14 qr_04_AB_n29
private theorem qr_04_AB_nok30 : qr_04_AB_n30.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 9 8 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_nok14 qr_04_AB_nok29
private def qr_04_AB_t31 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨5397, 400⟩, ⟨171, 10⟩, ⟨45, 2⟩, ⟨20553, 800⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨2737, 200⟩, ⟨181, 8⟩, ⟨237, 8⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨351, 20⟩, ⟨653, 32⟩, ⟨23, 1⟩, ⟨7817, 320⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_AB_ok31 : qr_04_AB_t31.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 133 128 = true := by decide +kernel
private def qr_04_AB_t32 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1369, 80⟩, ⟨1273, 64⟩, ⟨181, 8⟩, ⟨15369, 640⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨22139, 1600⟩, ⟨351, 20⟩, ⟨91, 4⟩, ⟨83311, 3200⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨25, 4⟩, ⟨352, 25⟩, ⟨185, 8⟩, ⟨243, 8⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AB_ok32 : qr_04_AB_t32.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 197 128 = true := by decide +kernel
private def qr_04_AB_n33 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 8⟩, ⟨2101, 160⟩, ⟨177, 8⟩, ⟨923, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_t31 qr_04_AB_t32
private theorem qr_04_AB_nok33 : qr_04_AB_n33.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 69 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_ok31 qr_04_AB_ok32
private def qr_04_AB_t34 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨4269, 320⟩, ⟨91, 4⟩, ⟨1891, 64⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨699, 40⟩, ⟨325, 16⟩, ⟨181, 8⟩, ⟨3847, 160⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨22447, 1600⟩, ⟨711, 40⟩, ⟨23, 1⟩, ⟨84203, 3200⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AB_ok34 : qr_04_AB_t34.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 165 128 = true := by decide +kernel
private def qr_04_AB_t35 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨85839, 6400⟩, ⟨2717, 160⟩, ⟨91, 4⟩, ⟨331611, 12800⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨1111, 80⟩, ⟨183, 8⟩, ⟨481, 16⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AB_ok35 : qr_04_AB_t35.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 229 128 = true := by decide +kernel
private def qr_04_AB_n36 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨669, 40⟩, ⟨311, 16⟩, ⟨179, 8⟩, ⟨3797, 160⟩, ⟨217, 320⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_t34 qr_04_AB_t35
private theorem qr_04_AB_nok36 : qr_04_AB_n36.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 101 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_ok34 qr_04_AB_ok35
private def qr_04_AB_n37 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨10451, 800⟩, ⟨661, 40⟩, ⟨175, 8⟩, ⟨39899, 1600⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_n33 qr_04_AB_n36
private theorem qr_04_AB_nok37 : qr_04_AB_n37.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 37 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_nok33 qr_04_AB_nok36
private def qr_04_AB_t38 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2697, 160⟩, ⟨2505, 128⟩, ⟨91, 4⟩, ⟨30857, 1280⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨43927, 3200⟩, ⟨1391, 80⟩, ⟨181, 8⟩, ⟨165523, 6400⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨49, 8⟩, ⟨1111, 80⟩, ⟨23, 1⟩, ⟨483, 16⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AB_ok38 : qr_04_AB_t38.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 149 128 = true := by decide +kernel
private def qr_04_AB_t39 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨10821, 800⟩, ⟨181, 8⟩, ⟨947, 32⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨699, 40⟩, ⟨325, 16⟩, ⟨183, 8⟩, ⟨3887, 160⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AB_ok39 : qr_04_AB_t39.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 213 128 = true := by decide +kernel
private def qr_04_AB_n40 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨2633, 200⟩, ⟨667, 40⟩, ⟨89, 4⟩, ⟨5071, 200⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_t38 qr_04_AB_t39
private theorem qr_04_AB_nok40 : qr_04_AB_n40.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 85 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_ok38 qr_04_AB_ok39
private def qr_04_AB_t41 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨34179, 2560⟩, ⟨1081, 64⟩, ⟨91, 4⟩, ⟨132511, 5120⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨5501, 400⟩, ⟨91, 4⟩, ⟨477, 16⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨177, 10⟩, ⟨329, 16⟩, ⟨185, 8⟩, ⟨3929, 160⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_AB_ok41 : qr_04_AB_t41.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 181 128 = true := by decide +kernel
private def qr_04_AB_t42 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨69, 4⟩, ⟨641, 32⟩, ⟨181, 8⟩, ⟨1537, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨44143, 3200⟩, ⟨1399, 80⟩, ⟨23, 1⟩, ⟨168107, 6400⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AB_ok42 : qr_04_AB_t42.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 245 128 = true := by decide +kernel
private def qr_04_AB_n43 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨6, 1⟩, ⟨10659, 800⟩, ⟨45, 2⟩, ⟨937, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_t41 qr_04_AB_t42
private theorem qr_04_AB_nok43 : qr_04_AB_n43.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 117 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_ok41 qr_04_AB_ok42
private def qr_04_AB_n44 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨661, 40⟩, ⟨307, 16⟩, ⟨22, 1⟩, ⟨3733, 160⟩, ⟨213, 320⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_n40 qr_04_AB_n43
private theorem qr_04_AB_nok44 : qr_04_AB_n44.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 53 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_nok40 qr_04_AB_nok43
private def qr_04_AB_n45 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨23, 4⟩, ⟨827, 64⟩, ⟨175, 8⟩, ⟨1825, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_n37 qr_04_AB_n44
private theorem qr_04_AB_nok45 : qr_04_AB_n45.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 21 16 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_nok37 qr_04_AB_nok44
private def qr_04_AB_t46 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨10767, 800⟩, ⟨181, 8⟩, ⟨945, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨347, 20⟩, ⟨645, 32⟩, ⟨181, 8⟩, ⟨7689, 320⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨44359, 3200⟩, ⟨1407, 80⟩, ⟨23, 1⟩, ⟨168291, 6400⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AB_ok46 : qr_04_AB_t46.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 141 128 = true := by decide +kernel
private def qr_04_AB_t47 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨86487, 6400⟩, ⟨2741, 160⟩, ⟨181, 8⟩, ⟨330563, 12800⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨5501, 400⟩, ⟨183, 8⟩, ⟨479, 16⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AB_ok47 : qr_04_AB_t47.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 205 128 = true := by decide +kernel
private def qr_04_AB_n48 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨669, 40⟩, ⟨311, 16⟩, ⟨177, 8⟩, ⟨3757, 160⟩, ⟨217, 320⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_t46 qr_04_AB_t47
private theorem qr_04_AB_nok48 : qr_04_AB_n48.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 77 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_ok46 qr_04_AB_ok47
private def qr_04_AB_t49 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2701, 160⟩, ⟨2509, 128⟩, ⟨91, 4⟩, ⟨30861, 1280⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨21923, 1600⟩, ⟨347, 20⟩, ⟨91, 4⟩, ⟨83127, 3200⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨25, 4⟩, ⟨2789, 200⟩, ⟨185, 8⟩, ⟨121, 4⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AB_ok49 : qr_04_AB_t49.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 173 128 = true := by decide +kernel
private def qr_04_AB_t50 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨537, 40⟩, ⟨91, 4⟩, ⟨237, 8⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨353, 20⟩, ⟨657, 32⟩, ⟨183, 8⟩, ⟨7781, 320⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AB_ok50 : qr_04_AB_t50.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 237 128 = true := by decide +kernel
private def qr_04_AB_n51 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨5343, 400⟩, ⟨169, 10⟩, ⟨179, 8⟩, ⟨20407, 800⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_t49 qr_04_AB_t50
private theorem qr_04_AB_nok51 : qr_04_AB_n51.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 109 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_ok49 qr_04_AB_ok50
private def qr_04_AB_n52 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 8⟩, ⟨2101, 160⟩, ⟨175, 8⟩, ⟨915, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_n48 qr_04_AB_n51
private theorem qr_04_AB_nok52 : qr_04_AB_n52.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 45 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_nok48 qr_04_AB_nok51
private def qr_04_AB_t53 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨170679, 12800⟩, ⟨5397, 320⟩, ⟨91, 4⟩, ⟨662371, 25600⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨5501, 400⟩, ⟨181, 8⟩, ⟨475, 16⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨177, 10⟩, ⟨329, 16⟩, ⟨23, 1⟩, ⟨3909, 160⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_AB_ok53 : qr_04_AB_t53.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 157 128 = true := by decide +kernel
private def qr_04_AB_t54 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1357, 80⟩, ⟨1261, 64⟩, ⟨91, 4⟩, ⟨15437, 640⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨22139, 1600⟩, ⟨351, 20⟩, ⟨183, 8⟩, ⟨83711, 3200⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AB_ok54 : qr_04_AB_t54.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 221 128 = true := by decide +kernel
private def qr_04_AB_n55 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 8⟩, ⟨10613, 800⟩, ⟨89, 4⟩, ⟨931, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_t53 qr_04_AB_t54
private theorem qr_04_AB_nok55 : qr_04_AB_n55.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 93 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_ok53 qr_04_AB_ok54
private def qr_04_AB_t56 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨5343, 400⟩, ⟨91, 4⟩, ⟨473, 16⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨699, 40⟩, ⟨325, 16⟩, ⟨91, 4⟩, ⟨3867, 160⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨22447, 1600⟩, ⟨711, 40⟩, ⟨185, 8⟩, ⟨84603, 3200⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AB_ok56 : qr_04_AB_t56.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 189 128 = true := by decide +kernel
private def qr_04_AB_t57 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨43711, 3200⟩, ⟨1383, 80⟩, ⟨181, 8⟩, ⟨165339, 6400⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨691, 50⟩, ⟨23, 1⟩, ⟨241, 8⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AB_ok57 : qr_04_AB_t57.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 253 128 = true := by decide +kernel
private def qr_04_AB_n58 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨339, 20⟩, ⟨315, 16⟩, ⟨45, 2⟩, ⟨3819, 160⟩, ⟨219, 320⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_t56 qr_04_AB_t57
private theorem qr_04_AB_nok58 : qr_04_AB_n58.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 125 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_ok56 qr_04_AB_ok57
private def qr_04_AB_n59 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨2633, 200⟩, ⟨667, 40⟩, ⟨22, 1⟩, ⟨5021, 200⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_n55 qr_04_AB_n58
private theorem qr_04_AB_nok59 : qr_04_AB_n59.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 61 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_nok55 qr_04_AB_nok58
private def qr_04_AB_n60 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨657, 40⟩, ⟨611, 32⟩, ⟨175, 8⟩, ⟨7427, 320⟩, ⟨427, 640⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_n52 qr_04_AB_n59
private theorem qr_04_AB_nok60 : qr_04_AB_n60.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 29 16 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_nok52 qr_04_AB_nok59
private def qr_04_AB_n61 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨2081, 160⟩, ⟨33, 2⟩, ⟨87, 4⟩, ⟨7949, 320⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_n45 qr_04_AB_n60
private theorem qr_04_AB_nok61 : qr_04_AB_n61.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 13 8 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_nok45 qr_04_AB_nok60
private def qr_04_AB_n62 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨657, 40⟩, ⟨611, 32⟩, ⟨87, 4⟩, ⟨7387, 320⟩, ⟨427, 640⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AB_n30 qr_04_AB_n61
private theorem qr_04_AB_nok62 : qr_04_AB_n62.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 5 4 = true := MapTree.allAt_node (by decide +kernel) qr_04_AB_nok30 qr_04_AB_nok61

def qrTree_04_AB : MapTree (QrCertSpec × Nat) := qr_04_AB_n62
theorem qrTree_04_AB_ok : qrTree_04_AB.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 5 4 = true := qr_04_AB_nok62

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
