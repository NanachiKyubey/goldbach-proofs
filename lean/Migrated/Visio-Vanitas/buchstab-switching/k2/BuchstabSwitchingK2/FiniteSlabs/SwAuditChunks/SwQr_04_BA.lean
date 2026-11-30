import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMapTree
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrFast
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk04

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private def qr_04_BA_t0 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨17, 1⟩, ⟨79, 4⟩, ⟨45, 2⟩, ⟨191, 8⟩, ⟨11, 16⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨21869, 1600⟩, ⟨173, 10⟩, ⟨181, 8⟩, ⟨82681, 3200⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨49, 8⟩, ⟨44251, 3200⟩, ⟨23, 1⟩, ⟨3857, 128⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BA_ok0 : qr_04_BA_t0.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 128 128 = true := by decide +kernel
private def qr_04_BA_t1 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨86379, 6400⟩, ⟨181, 8⟩, ⟨7569, 256⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨35, 2⟩, ⟨651, 32⟩, ⟨91, 4⟩, ⟨1547, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨11237, 800⟩, ⟨89, 5⟩, ⟨185, 8⟩, ⟨42313, 1600⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BA_ok1 : qr_04_BA_t1.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 192 128 = true := by decide +kernel
private def qr_04_BA_n2 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨10559, 800⟩, ⟨669, 40⟩, ⟨22, 1⟩, ⟨40191, 1600⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_t0 qr_04_BA_t1
private theorem qr_04_BA_nok2 : qr_04_BA_n2.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 64 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_ok0 qr_04_BA_ok1
private def qr_04_BA_t3 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨85353, 6400⟩, ⟨2699, 160⟩, ⟨91, 4⟩, ⟨331197, 12800⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨22031, 1600⟩, ⟨181, 8⟩, ⟨1901, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨709, 40⟩, ⟨659, 32⟩, ⟨23, 1⟩, ⟨7819, 320⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_BA_ok3 : qr_04_BA_t3.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 160 128 = true := by decide +kernel
private def qr_04_BA_t4 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨543, 32⟩, ⟨2523, 128⟩, ⟨91, 4⟩, ⟨6175, 256⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨11083, 800⟩, ⟨703, 40⟩, ⟨183, 8⟩, ⟨41867, 1600⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BA_ok4 : qr_04_BA_t4.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 224 128 = true := by decide +kernel
private def qr_04_BA_n5 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 8⟩, ⟨133, 10⟩, ⟨89, 4⟩, ⟨233, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_t3 qr_04_BA_t4
private theorem qr_04_BA_nok5 : qr_04_BA_n5.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 96 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_ok3 qr_04_BA_ok4
private def qr_04_BA_n6 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨659, 40⟩, ⟨153, 8⟩, ⟨175, 8⟩, ⟨116, 5⟩, ⟨53, 80⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_n2 qr_04_BA_n5
private theorem qr_04_BA_nok6 : qr_04_BA_n6.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 32 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_nok2 qr_04_BA_nok5
private def qr_04_BA_t7 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨170571, 12800⟩, ⟨91, 4⟩, ⟨15121, 512⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨1389, 80⟩, ⟨1291, 64⟩, ⟨181, 8⟩, ⟨15379, 640⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨22193, 1600⟩, ⟨88, 5⟩, ⟨23, 1⟩, ⟨84157, 3200⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BA_ok7 : qr_04_BA_t7.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 144 128 = true := by decide +kernel
private def qr_04_BA_t8 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨43257, 3200⟩, ⟨1371, 80⟩, ⟨181, 8⟩, ⟨165293, 6400⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨22031, 1600⟩, ⟨183, 8⟩, ⟨1917, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BA_ok8 : qr_04_BA_t8.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 208 128 = true := by decide +kernel
private def qr_04_BA_n9 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨671, 40⟩, ⟨39, 2⟩, ⟨177, 8⟩, ⟨1879, 80⟩, ⟨109, 160⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_t7 qr_04_BA_t8
private theorem qr_04_BA_nok9 : qr_04_BA_n9.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 80 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_ok7 qr_04_BA_ok8
private def qr_04_BA_t10 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨5403, 320⟩, ⟨5019, 256⟩, ⟨91, 4⟩, ⟨61723, 2560⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨439, 32⟩, ⟨139, 8⟩, ⟨91, 4⟩, ⟨1663, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨25, 4⟩, ⟨22339, 1600⟩, ⟨185, 8⟩, ⟨1937, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BA_ok10 : qr_04_BA_t10.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 176 128 = true := by decide +kernel
private def qr_04_BA_t11 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨49, 8⟩, ⟨43603, 3200⟩, ⟨181, 8⟩, ⟨3785, 128⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨1413, 80⟩, ⟨1315, 64⟩, ⟨183, 8⟩, ⟨15563, 640⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BA_ok11 : qr_04_BA_t11.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 240 128 = true := by decide +kernel
private def qr_04_BA_n12 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨10713, 800⟩, ⟨339, 20⟩, ⟨179, 8⟩, ⟨40837, 1600⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_t10 qr_04_BA_t11
private theorem qr_04_BA_nok12 : qr_04_BA_n12.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 112 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_ok10 qr_04_BA_ok11
private def qr_04_BA_n13 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 8⟩, ⟨1303, 100⟩, ⟨22, 1⟩, ⟨229, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_n9 qr_04_BA_n12
private theorem qr_04_BA_nok13 : qr_04_BA_n13.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 48 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_nok9 qr_04_BA_nok12
private def qr_04_BA_n14 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨20621, 1600⟩, ⟨653, 40⟩, ⟨175, 8⟩, ⟨79729, 3200⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_n6 qr_04_BA_n13
private theorem qr_04_BA_nok14 : qr_04_BA_n14.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 16 16 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_nok6 qr_04_BA_nok13
private def qr_04_BA_t15 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨10713, 800⟩, ⟨339, 20⟩, ⟨181, 8⟩, ⟨41237, 1600⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨43819, 3200⟩, ⟨181, 8⟩, ⟨3793, 128⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨281, 16⟩, ⟨1307, 64⟩, ⟨23, 1⟩, ⟨3127, 128⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_BA_ok15 : qr_04_BA_t15.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 136 128 = true := by decide +kernel
private def qr_04_BA_t16 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2739, 160⟩, ⟨2547, 128⟩, ⟨181, 8⟩, ⟨30739, 1280⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨11083, 800⟩, ⟨703, 40⟩, ⟨91, 4⟩, ⟨41667, 1600⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨25, 4⟩, ⟨11291, 800⟩, ⟨185, 8⟩, ⟨973, 32⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BA_ok16 : qr_04_BA_t16.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 200 128 = true := by decide +kernel
private def qr_04_BA_n17 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 8⟩, ⟨2633, 200⟩, ⟨177, 8⟩, ⟨231, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_t15 qr_04_BA_t16
private theorem qr_04_BA_nok17 : qr_04_BA_n17.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 72 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_ok15 qr_04_BA_ok16
private def qr_04_BA_t18 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨170787, 12800⟩, ⟨91, 4⟩, ⟨15129, 512⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨173, 10⟩, ⟨643, 32⟩, ⟨91, 4⟩, ⟨7727, 320⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨11129, 800⟩, ⟨88, 5⟩, ⟨185, 8⟩, ⟨42221, 1600⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BA_ok18 : qr_04_BA_t18.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 168 128 = true := by decide +kernel
private def qr_04_BA_t19 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨42933, 3200⟩, ⟨1359, 80⟩, ⟨91, 4⟩, ⟨165817, 6400⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨44467, 3200⟩, ⟨183, 8⟩, ⟨3849, 128⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BA_ok19 : qr_04_BA_t19.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 232 128 = true := by decide +kernel
private def qr_04_BA_n20 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨84, 5⟩, ⟨39, 2⟩, ⟨179, 8⟩, ⟨949, 40⟩, ⟨27, 40⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_t18 qr_04_BA_t19
private theorem qr_04_BA_nok20 : qr_04_BA_n20.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 104 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_ok18 qr_04_BA_ok19
private def qr_04_BA_n21 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨20929, 1600⟩, ⟨331, 20⟩, ⟨175, 8⟩, ⟨79821, 3200⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_n17 qr_04_BA_n20
private theorem qr_04_BA_nok21 : qr_04_BA_n21.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 40 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_nok17 qr_04_BA_nok20
private def qr_04_BA_t22 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1079, 64⟩, ⟨5011, 256⟩, ⟨91, 4⟩, ⟨12343, 512⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨21977, 1600⟩, ⟨87, 5⟩, ⟨181, 8⟩, ⟨82773, 3200⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨25, 4⟩, ⟨22339, 1600⟩, ⟨23, 1⟩, ⟨1929, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BA_ok22 : qr_04_BA_t22.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 152 128 = true := by decide +kernel
private def qr_04_BA_t23 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨85731, 6400⟩, ⟨91, 4⟩, ⟨7577, 256⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨35, 2⟩, ⟨651, 32⟩, ⟨183, 8⟩, ⟨1555, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BA_ok23 : qr_04_BA_t23.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 216 128 = true := by decide +kernel
private def qr_04_BA_n24 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨10559, 800⟩, ⟨669, 40⟩, ⟨89, 4⟩, ⟨40591, 1600⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_t22 qr_04_BA_t23
private theorem qr_04_BA_nok24 : qr_04_BA_n24.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 88 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_ok22 qr_04_BA_ok23
private def qr_04_BA_t25 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨85461, 6400⟩, ⟨2703, 160⟩, ⟨91, 4⟩, ⟨331289, 12800⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨22031, 1600⟩, ⟨91, 4⟩, ⟨1909, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨709, 40⟩, ⟨659, 32⟩, ⟨185, 8⟩, ⟨7859, 320⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_BA_ok25 : qr_04_BA_t25.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 184 128 = true := by decide +kernel
private def qr_04_BA_t26 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1381, 80⟩, ⟨1283, 64⟩, ⟨181, 8⟩, ⟨15371, 640⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨4417, 320⟩, ⟨35, 2⟩, ⟨23, 1⟩, ⟨16813, 640⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BA_ok26 : qr_04_BA_t26.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 248 128 = true := by decide +kernel
private def qr_04_BA_n27 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨6, 1⟩, ⟨5343, 400⟩, ⟨45, 2⟩, ⟨469, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_t25 qr_04_BA_t26
private theorem qr_04_BA_nok27 : qr_04_BA_n27.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 120 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_ok25 qr_04_BA_ok26
private def qr_04_BA_n28 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨663, 40⟩, ⟨77, 4⟩, ⟨22, 1⟩, ⟨1867, 80⟩, ⟨107, 160⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_n24 qr_04_BA_n27
private theorem qr_04_BA_nok28 : qr_04_BA_n28.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 56 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_nok24 qr_04_BA_nok27
private def qr_04_BA_n29 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨23, 4⟩, ⟨10351, 800⟩, ⟨175, 8⟩, ⟨913, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_n21 qr_04_BA_n28
private theorem qr_04_BA_nok29 : qr_04_BA_n29.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 24 16 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_nok21 qr_04_BA_nok28
private def qr_04_BA_n30 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨329, 20⟩, ⟨153, 8⟩, ⟨87, 4⟩, ⟨1847, 80⟩, ⟨107, 160⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_n14 qr_04_BA_n29
private theorem qr_04_BA_nok30 : qr_04_BA_n30.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 8 8 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_nok14 qr_04_BA_nok29
private def qr_04_BA_t31 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨5397, 400⟩, ⟨45, 2⟩, ⟨471, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨277, 16⟩, ⟨1287, 64⟩, ⟨181, 8⟩, ⟨3075, 128⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨22139, 1600⟩, ⟨351, 20⟩, ⟨23, 1⟩, ⟨84111, 3200⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BA_ok31 : qr_04_BA_t31.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 132 128 = true := by decide +kernel
private def qr_04_BA_t32 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨43203, 3200⟩, ⟨1369, 80⟩, ⟨181, 8⟩, ⟨165247, 6400⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨22139, 1600⟩, ⟨91, 4⟩, ⟨1913, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨713, 40⟩, ⟨663, 32⟩, ⟨185, 8⟩, ⟨7863, 320⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_BA_ok32 : qr_04_BA_t32.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 196 128 = true := by decide +kernel
private def qr_04_BA_n33 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨663, 40⟩, ⟨77, 4⟩, ⟨177, 8⟩, ⟨1877, 80⟩, ⟨107, 160⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_t31 qr_04_BA_t32
private theorem qr_04_BA_nok33 : qr_04_BA_n33.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 68 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_ok31 qr_04_BA_ok32
private def qr_04_BA_t34 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨5399, 320⟩, ⟨5015, 256⟩, ⟨91, 4⟩, ⟨61719, 2560⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨11029, 800⟩, ⟨699, 40⟩, ⟨181, 8⟩, ⟨41421, 1600⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨25, 4⟩, ⟨22447, 1600⟩, ⟨23, 1⟩, ⟨1933, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BA_ok34 : qr_04_BA_t34.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 164 128 = true := by decide +kernel
private def qr_04_BA_t35 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨85839, 6400⟩, ⟨91, 4⟩, ⟨7581, 256⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨88, 5⟩, ⟨655, 32⟩, ⟨183, 8⟩, ⟨7779, 320⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BA_ok35 : qr_04_BA_t35.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 228 128 = true := by decide +kernel
private def qr_04_BA_n36 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨10559, 800⟩, ⟨669, 40⟩, ⟨179, 8⟩, ⟨40791, 1600⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_t34 qr_04_BA_t35
private theorem qr_04_BA_nok36 : qr_04_BA_n36.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 100 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_ok34 qr_04_BA_ok35
private def qr_04_BA_n37 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 8⟩, ⟨10451, 800⟩, ⟨175, 8⟩, ⟨913, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_n33 qr_04_BA_n36
private theorem qr_04_BA_nok37 : qr_04_BA_n37.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 36 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_nok33 qr_04_BA_nok36
private def qr_04_BA_t38 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨85299, 6400⟩, ⟨2697, 160⟩, ⟨91, 4⟩, ⟨331151, 12800⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨43927, 3200⟩, ⟨181, 8⟩, ⟨3797, 128⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨1409, 80⟩, ⟨1311, 64⟩, ⟨23, 1⟩, ⟨15639, 640⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_BA_ok38 : qr_04_BA_t38.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 148 128 = true := by decide +kernel
private def qr_04_BA_t39 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2743, 160⟩, ⟨2551, 128⟩, ⟨181, 8⟩, ⟨30743, 1280⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨11029, 800⟩, ⟨699, 40⟩, ⟨183, 8⟩, ⟨41821, 1600⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BA_ok39 : qr_04_BA_t39.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 212 128 = true := by decide +kernel
private def qr_04_BA_n40 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 8⟩, ⟨2633, 200⟩, ⟨89, 4⟩, ⟨29, 1⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_t38 qr_04_BA_t39
private theorem qr_04_BA_nok40 : qr_04_BA_n40.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 84 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_ok38 qr_04_BA_ok39
private def qr_04_BA_t41 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨34179, 2560⟩, ⟨91, 4⟩, ⟨15133, 512⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨87, 5⟩, ⟨647, 32⟩, ⟨91, 4⟩, ⟨7731, 320⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨11183, 800⟩, ⟨177, 10⟩, ⟨185, 8⟩, ⟨42267, 1600⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BA_ok41 : qr_04_BA_t41.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 180 128 = true := by decide +kernel
private def qr_04_BA_t42 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨4363, 320⟩, ⟨69, 4⟩, ⟨181, 8⟩, ⟨16527, 640⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨44143, 3200⟩, ⟨23, 1⟩, ⟨3853, 128⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BA_ok42 : qr_04_BA_t42.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 244 128 = true := by decide +kernel
private def qr_04_BA_n43 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨17, 1⟩, ⟨79, 4⟩, ⟨179, 8⟩, ⟨95, 4⟩, ⟨11, 16⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_t41 qr_04_BA_t42
private theorem qr_04_BA_nok43 : qr_04_BA_n43.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 116 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_ok41 qr_04_BA_ok42
private def qr_04_BA_n44 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨10451, 800⟩, ⟨661, 40⟩, ⟨22, 1⟩, ⟨40099, 1600⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_n40 qr_04_BA_n43
private theorem qr_04_BA_nok44 : qr_04_BA_n44.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 52 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_nok40 qr_04_BA_nok43
private def qr_04_BA_n45 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨327, 20⟩, ⟨19, 1⟩, ⟨175, 8⟩, ⟨116, 5⟩, ⟨53, 80⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_n37 qr_04_BA_n44
private theorem qr_04_BA_nok45 : qr_04_BA_n45.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 20 16 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_nok37 qr_04_BA_nok44
private def qr_04_BA_t46 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨17, 1⟩, ⟨79, 4⟩, ⟨181, 8⟩, ⟨24, 1⟩, ⟨11, 16⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨21923, 1600⟩, ⟨347, 20⟩, ⟨181, 8⟩, ⟨82727, 3200⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨49, 8⟩, ⟨44359, 3200⟩, ⟨23, 1⟩, ⟨3861, 128⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BA_ok46 : qr_04_BA_t46.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 140 128 = true := by decide +kernel
private def qr_04_BA_t47 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨86487, 6400⟩, ⟨181, 8⟩, ⟨7573, 256⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨87, 5⟩, ⟨647, 32⟩, ⟨183, 8⟩, ⟨7771, 320⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BA_ok47 : qr_04_BA_t47.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 204 128 = true := by decide +kernel
private def qr_04_BA_n48 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨10559, 800⟩, ⟨669, 40⟩, ⟨177, 8⟩, ⟨40391, 1600⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_t46 qr_04_BA_t47
private theorem qr_04_BA_nok48 : qr_04_BA_n48.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 76 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_ok46 qr_04_BA_ok47
private def qr_04_BA_t49 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨85407, 6400⟩, ⟨2701, 160⟩, ⟨91, 4⟩, ⟨331243, 12800⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨21923, 1600⟩, ⟨91, 4⟩, ⟨1905, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨141, 8⟩, ⟨655, 32⟩, ⟨185, 8⟩, ⟨1571, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_BA_ok49 : qr_04_BA_t49.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 172 128 = true := by decide +kernel
private def qr_04_BA_t50 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2719, 160⟩, ⟨2527, 128⟩, ⟨91, 4⟩, ⟨30879, 1280⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨22247, 1600⟩, ⟨353, 20⟩, ⟨183, 8⟩, ⟨83803, 3200⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BA_ok50 : qr_04_BA_t50.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 236 128 = true := by decide +kernel
private def qr_04_BA_n51 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨6, 1⟩, ⟨5343, 400⟩, ⟨179, 8⟩, ⟨467, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_t49 qr_04_BA_t50
private theorem qr_04_BA_nok51 : qr_04_BA_n51.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 108 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_ok49 qr_04_BA_ok50
private def qr_04_BA_n52 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨663, 40⟩, ⟨77, 4⟩, ⟨175, 8⟩, ⟨1857, 80⟩, ⟨107, 160⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_n48 qr_04_BA_n51
private theorem qr_04_BA_nok52 : qr_04_BA_n52.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 44 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_nok48 qr_04_BA_nok51
private def qr_04_BA_t53 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨170679, 12800⟩, ⟨91, 4⟩, ⟨15125, 512⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨1393, 80⟩, ⟨1295, 64⟩, ⟨181, 8⟩, ⟨15383, 640⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨11183, 800⟩, ⟨177, 10⟩, ⟨23, 1⟩, ⟨42067, 1600⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BA_ok53 : qr_04_BA_t53.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 156 128 = true := by decide +kernel
private def qr_04_BA_t54 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨42879, 3200⟩, ⟨1357, 80⟩, ⟨91, 4⟩, ⟨165771, 6400⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨22139, 1600⟩, ⟨183, 8⟩, ⟨1921, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BA_ok54 : qr_04_BA_t54.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 220 128 = true := by decide +kernel
private def qr_04_BA_n55 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨671, 40⟩, ⟨39, 2⟩, ⟨89, 4⟩, ⟨1889, 80⟩, ⟨109, 160⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_t53 qr_04_BA_t54
private theorem qr_04_BA_nok55 : qr_04_BA_n55.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 92 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_ok53 qr_04_BA_ok54
private def qr_04_BA_t56 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨5407, 320⟩, ⟨5023, 256⟩, ⟨91, 4⟩, ⟨61727, 2560⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨11029, 800⟩, ⟨699, 40⟩, ⟨91, 4⟩, ⟨41621, 1600⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨25, 4⟩, ⟨22447, 1600⟩, ⟨185, 8⟩, ⟨1941, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BA_ok56 : qr_04_BA_t56.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 188 128 = true := by decide +kernel
private def qr_04_BA_t57 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨49, 8⟩, ⟨43711, 3200⟩, ⟨181, 8⟩, ⟨3789, 128⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨1401, 80⟩, ⟨1303, 64⟩, ⟨23, 1⟩, ⟨15631, 640⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BA_ok57 : qr_04_BA_t57.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 252 128 = true := by decide +kernel
private def qr_04_BA_n58 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨10713, 800⟩, ⟨339, 20⟩, ⟨45, 2⟩, ⟨41037, 1600⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_t56 qr_04_BA_t57
private theorem qr_04_BA_nok58 : qr_04_BA_n58.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 124 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_ok56 qr_04_BA_ok57
private def qr_04_BA_n59 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 8⟩, ⟨2633, 200⟩, ⟨22, 1⟩, ⟨115, 4⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_n55 qr_04_BA_n58
private theorem qr_04_BA_nok59 : qr_04_BA_n59.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 60 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_nok55 qr_04_BA_nok58
private def qr_04_BA_n60 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨20729, 1600⟩, ⟨657, 40⟩, ⟨175, 8⟩, ⟨79821, 3200⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_n52 qr_04_BA_n59
private theorem qr_04_BA_nok60 : qr_04_BA_n60.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 28 16 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_nok52 qr_04_BA_nok59
private def qr_04_BA_n61 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨23, 4⟩, ⟨2081, 160⟩, ⟨87, 4⟩, ⟨911, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_n45 qr_04_BA_n60
private theorem qr_04_BA_nok61 : qr_04_BA_n61.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 12 8 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_nok45 qr_04_BA_nok60
private def qr_04_BA_n62 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨20729, 1600⟩, ⟨657, 40⟩, ⟨87, 4⟩, ⟨79421, 3200⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BA_n30 qr_04_BA_n61
private theorem qr_04_BA_nok62 : qr_04_BA_n62.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 4 4 = true := MapTree.allAt_node (by decide +kernel) qr_04_BA_nok30 qr_04_BA_nok61

def qrTree_04_BA : MapTree (QrCertSpec × Nat) := qr_04_BA_n62
theorem qrTree_04_BA_ok : qrTree_04_BA.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 4 4 = true := qr_04_BA_nok62

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
