import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMapTree
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrFast
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk04

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private def qr_04_BB_t0 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨10767, 800⟩, ⟨341, 20⟩, ⟨45, 2⟩, ⟨41083, 1600⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨8753, 640⟩, ⟨181, 8⟩, ⟨3791, 128⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨1403, 80⟩, ⟨1305, 64⟩, ⟨23, 1⟩, ⟨15633, 640⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_BB_ok0 : qr_04_BB_t0.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 130 128 = true := by decide +kernel
private def qr_04_BB_t1 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2737, 160⟩, ⟨2545, 128⟩, ⟨181, 8⟩, ⟨30737, 1280⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨691, 50⟩, ⟨701, 40⟩, ⟨91, 4⟩, ⟨10411, 400⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨25, 4⟩, ⟨22501, 1600⟩, ⟨185, 8⟩, ⟨1943, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BB_ok1 : qr_04_BB_t1.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 194 128 = true := by decide +kernel
private def qr_04_BB_n2 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 8⟩, ⟨5239, 400⟩, ⟨177, 8⟩, ⟨461, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_t0 qr_04_BB_t1
private theorem qr_04_BB_nok2 : qr_04_BB_n2.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 66 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_ok0 qr_04_BB_ok1
private def qr_04_BB_t3 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨170733, 12800⟩, ⟨91, 4⟩, ⟨15127, 512⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨349, 20⟩, ⟨649, 32⟩, ⟨181, 8⟩, ⟨7693, 320⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨1121, 80⟩, ⟨71, 4⟩, ⟨23, 1⟩, ⟨4209, 160⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BB_ok3 : qr_04_BB_t3.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 162 128 = true := by decide +kernel
private def qr_04_BB_t4 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨21453, 1600⟩, ⟨679, 40⟩, ⟨91, 4⟩, ⟨82897, 3200⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨22193, 1600⟩, ⟨183, 8⟩, ⟨1923, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BB_ok4 : qr_04_BB_t4.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 226 128 = true := by decide +kernel
private def qr_04_BB_n5 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨135, 8⟩, ⟨157, 8⟩, ⟨89, 4⟩, ⟨189, 8⟩, ⟨11, 16⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_t3 qr_04_BB_t4
private theorem qr_04_BB_nok5 : qr_04_BB_n5.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 98 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_ok3 qr_04_BB_ok4
private def qr_04_BB_n6 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨835, 64⟩, ⟨33, 2⟩, ⟨175, 8⟩, ⟨3191, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_n2 qr_04_BB_n5
private theorem qr_04_BB_nok6 : qr_04_BB_n6.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 34 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_nok2 qr_04_BB_nok5
private def qr_04_BB_t7 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨5393, 320⟩, ⟨5009, 256⟩, ⟨91, 4⟩, ⟨61713, 2560⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨439, 32⟩, ⟨139, 8⟩, ⟨181, 8⟩, ⟨1655, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨49, 8⟩, ⟨44413, 3200⟩, ⟨23, 1⟩, ⟨3863, 128⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BB_ok7 : qr_04_BB_t7.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 146 128 = true := by decide +kernel
private def qr_04_BB_t8 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨86541, 6400⟩, ⟨181, 8⟩, ⟨7575, 256⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨349, 20⟩, ⟨649, 32⟩, ⟨183, 8⟩, ⟨7773, 320⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BB_ok8 : qr_04_BB_t8.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 210 128 = true := by decide +kernel
private def qr_04_BB_n9 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨10613, 800⟩, ⟨673, 40⟩, ⟨177, 8⟩, ⟨40437, 1600⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_t7 qr_04_BB_t8
private theorem qr_04_BB_nok9 : qr_04_BB_n9.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 82 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_ok7 qr_04_BB_ok8
private def qr_04_BB_t10 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨42717, 3200⟩, ⟨1351, 80⟩, ⟨91, 4⟩, ⟨165633, 6400⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨21977, 1600⟩, ⟨91, 4⟩, ⟨1907, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨707, 40⟩, ⟨657, 32⟩, ⟨185, 8⟩, ⟨7857, 320⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_BB_ok10 : qr_04_BB_t10.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 178 128 = true := by decide +kernel
private def qr_04_BB_t11 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1379, 80⟩, ⟨1281, 64⟩, ⟨181, 8⟩, ⟨15369, 640⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨11029, 800⟩, ⟨699, 40⟩, ⟨23, 1⟩, ⟨42021, 1600⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BB_ok11 : qr_04_BB_t11.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 242 128 = true := by decide +kernel
private def qr_04_BB_n12 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨6, 1⟩, ⟨537, 40⟩, ⟨179, 8⟩, ⟨117, 4⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_t10 qr_04_BB_t11
private theorem qr_04_BB_nok12 : qr_04_BB_n12.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 114 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_ok10 qr_04_BB_ok11
private def qr_04_BB_n13 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨659, 40⟩, ⟨153, 8⟩, ⟨22, 1⟩, ⟨933, 40⟩, ⟨53, 80⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_n9 qr_04_BB_n12
private theorem qr_04_BB_nok13 : qr_04_BB_n13.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 50 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_nok9 qr_04_BB_nok12
private def qr_04_BB_n14 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨23, 4⟩, ⟨2581, 200⟩, ⟨175, 8⟩, ⟨57, 2⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_n6 qr_04_BB_n13
private theorem qr_04_BB_nok14 : qr_04_BB_n14.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 18 16 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_nok6 qr_04_BB_nok13
private def qr_04_BB_t15 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨537, 40⟩, ⟨181, 8⟩, ⟨59, 2⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨1387, 80⟩, ⟨1289, 64⟩, ⟨181, 8⟩, ⟨15377, 640⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨11083, 800⟩, ⟨703, 40⟩, ⟨23, 1⟩, ⟨42067, 1600⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BB_ok15 : qr_04_BB_t15.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 138 128 = true := by decide +kernel
private def qr_04_BB_t16 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨4323, 320⟩, ⟨137, 8⟩, ⟨181, 8⟩, ⟨16527, 640⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨21977, 1600⟩, ⟨183, 8⟩, ⟨1915, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨179, 10⟩, ⟨333, 16⟩, ⟨185, 8⟩, ⟨3933, 160⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_BB_ok16 : qr_04_BB_t16.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 202 128 = true := by decide +kernel
private def qr_04_BB_n17 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨667, 40⟩, ⟨155, 8⟩, ⟨177, 8⟩, ⟨939, 40⟩, ⟨27, 40⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_t15 qr_04_BB_t16
private theorem qr_04_BB_nok17 : qr_04_BB_n17.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 74 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_ok15 qr_04_BB_ok16
private def qr_04_BB_t18 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨5401, 320⟩, ⟨5017, 256⟩, ⟨91, 4⟩, ⟨61721, 2560⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨2737, 200⟩, ⟨693, 40⟩, ⟨91, 4⟩, ⟨2597, 100⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨25, 4⟩, ⟨4457, 320⟩, ⟨185, 8⟩, ⟨1935, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BB_ok18 : qr_04_BB_t18.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 170 128 = true := by decide +kernel
private def qr_04_BB_t19 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨85893, 6400⟩, ⟨91, 4⟩, ⟨7583, 256⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨1411, 80⟩, ⟨1313, 64⟩, ⟨183, 8⟩, ⟨15561, 640⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BB_ok19 : qr_04_BB_t19.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 234 128 = true := by decide +kernel
private def qr_04_BB_n20 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨10659, 800⟩, ⟨337, 20⟩, ⟨179, 8⟩, ⟨40791, 1600⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_t18 qr_04_BB_t19
private theorem qr_04_BB_nok20 : qr_04_BB_n20.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 106 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_ok18 qr_04_BB_ok19
private def qr_04_BB_n21 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 8⟩, ⟨5239, 400⟩, ⟨175, 8⟩, ⟨457, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_n17 qr_04_BB_n20
private theorem qr_04_BB_nok21 : qr_04_BB_n21.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 42 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_nok17 qr_04_BB_nok20
private def qr_04_BB_t22 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨42663, 3200⟩, ⟨1349, 80⟩, ⟨91, 4⟩, ⟨165587, 6400⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨43981, 3200⟩, ⟨181, 8⟩, ⟨3799, 128⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨707, 40⟩, ⟨657, 32⟩, ⟨23, 1⟩, ⟨7817, 320⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_BB_ok22 : qr_04_BB_t22.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 154 128 = true := by decide +kernel
private def qr_04_BB_t23 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2713, 160⟩, ⟨2521, 128⟩, ⟨91, 4⟩, ⟨30873, 1280⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨691, 50⟩, ⟨701, 40⟩, ⟨183, 8⟩, ⟨10461, 400⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BB_ok23 : qr_04_BB_t23.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 218 128 = true := by decide +kernel
private def qr_04_BB_n24 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 8⟩, ⟨5293, 400⟩, ⟨89, 4⟩, ⟨465, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_t22 qr_04_BB_t23
private theorem qr_04_BB_nok24 : qr_04_BB_n24.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 90 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_ok22 qr_04_BB_ok23
private def qr_04_BB_t25 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨170949, 12800⟩, ⟨91, 4⟩, ⟨15135, 512⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨349, 20⟩, ⟨649, 32⟩, ⟨91, 4⟩, ⟨7733, 320⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨1121, 80⟩, ⟨71, 4⟩, ⟨185, 8⟩, ⟨4229, 160⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BB_ok25 : qr_04_BB_t25.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 186 128 = true := by decide +kernel
private def qr_04_BB_t26 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨10921, 800⟩, ⟨691, 40⟩, ⟨181, 8⟩, ⟨41329, 1600⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨44197, 3200⟩, ⟨23, 1⟩, ⟨3855, 128⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BB_ok26 : qr_04_BB_t26.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 250 128 = true := by decide +kernel
private def qr_04_BB_n27 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨169, 10⟩, ⟨157, 8⟩, ⟨45, 2⟩, ⟨1909, 80⟩, ⟨109, 160⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_t25 qr_04_BB_t26
private theorem qr_04_BB_nok27 : qr_04_BB_n27.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 122 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_ok25 qr_04_BB_ok26
private def qr_04_BB_n28 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨2101, 160⟩, ⟨133, 8⟩, ⟨22, 1⟩, ⟨8029, 320⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_n24 qr_04_BB_n27
private theorem qr_04_BB_nok28 : qr_04_BB_n28.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 58 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_nok24 qr_04_BB_nok27
private def qr_04_BB_n29 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨82, 5⟩, ⟨305, 16⟩, ⟨175, 8⟩, ⟨3713, 160⟩, ⟨213, 320⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_n21 qr_04_BB_n28
private theorem qr_04_BB_nok29 : qr_04_BB_n29.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 26 16 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_nok21 qr_04_BB_nok28
private def qr_04_BB_n30 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨20783, 1600⟩, ⟨659, 40⟩, ⟨87, 4⟩, ⟨79467, 3200⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_n14 qr_04_BB_n29
private theorem qr_04_BB_nok30 : qr_04_BB_n30.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 10 8 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_nok14 qr_04_BB_nok29
private def qr_04_BB_t31 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨171, 10⟩, ⟨159, 8⟩, ⟨45, 2⟩, ⟨1911, 80⟩, ⟨111, 160⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨2737, 200⟩, ⟨693, 40⟩, ⟨181, 8⟩, ⟨5169, 200⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨49, 8⟩, ⟨8861, 640⟩, ⟨23, 1⟩, ⟨3859, 128⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BB_ok31 : qr_04_BB_t31.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 134 128 = true := by decide +kernel
private def qr_04_BB_t32 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨86433, 6400⟩, ⟨181, 8⟩, ⟨7571, 256⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨351, 20⟩, ⟨653, 32⟩, ⟨91, 4⟩, ⟨7737, 320⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨352, 25⟩, ⟨357, 20⟩, ⟨185, 8⟩, ⟨1323, 50⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BB_ok32 : qr_04_BB_t32.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 198 128 = true := by decide +kernel
private def qr_04_BB_n33 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨2101, 160⟩, ⟨133, 8⟩, ⟨177, 8⟩, ⟨8069, 320⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_t31 qr_04_BB_t32
private theorem qr_04_BB_nok33 : qr_04_BB_n33.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 70 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_ok31 qr_04_BB_ok32
private def qr_04_BB_t34 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨4269, 320⟩, ⟨135, 8⟩, ⟨91, 4⟩, ⟨16561, 640⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨21869, 1600⟩, ⟨91, 4⟩, ⟨1903, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨711, 40⟩, ⟨661, 32⟩, ⟨23, 1⟩, ⟨7821, 320⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_BB_ok34 : qr_04_BB_t34.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 166 128 = true := by decide +kernel
private def qr_04_BB_t35 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2717, 160⟩, ⟨2525, 128⟩, ⟨91, 4⟩, ⟨30877, 1280⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨1111, 80⟩, ⟨141, 8⟩, ⟨183, 8⟩, ⟨4189, 160⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BB_ok35 : qr_04_BB_t35.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 230 128 = true := by decide +kernel
private def qr_04_BB_n36 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨6, 1⟩, ⟨1329, 100⟩, ⟨179, 8⟩, ⟨233, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_t34 qr_04_BB_t35
private theorem qr_04_BB_nok36 : qr_04_BB_n36.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 102 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_ok34 qr_04_BB_ok35
private def qr_04_BB_n37 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨661, 40⟩, ⟨307, 16⟩, ⟨175, 8⟩, ⟨3713, 160⟩, ⟨213, 320⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_n33 qr_04_BB_n36
private theorem qr_04_BB_nok37 : qr_04_BB_n37.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 38 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_nok33 qr_04_BB_nok36
private def qr_04_BB_t38 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨6825, 512⟩, ⟨91, 4⟩, ⟨15123, 512⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨1391, 80⟩, ⟨1293, 64⟩, ⟨181, 8⟩, ⟨15381, 640⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨1111, 80⟩, ⟨141, 8⟩, ⟨23, 1⟩, ⟨4209, 160⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BB_ok38 : qr_04_BB_t38.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 150 128 = true := by decide +kernel
private def qr_04_BB_t39 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨10821, 800⟩, ⟨343, 20⟩, ⟨181, 8⟩, ⟨41329, 1600⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨4417, 320⟩, ⟨183, 8⟩, ⟨1919, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BB_ok39 : qr_04_BB_t39.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 214 128 = true := by decide +kernel
private def qr_04_BB_n40 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨667, 40⟩, ⟨155, 8⟩, ⟨89, 4⟩, ⟨118, 5⟩, ⟨27, 40⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_t38 qr_04_BB_t39
private theorem qr_04_BB_nok40 : qr_04_BB_n40.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 86 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_ok38 qr_04_BB_ok39
private def qr_04_BB_t41 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1081, 64⟩, ⟨5021, 256⟩, ⟨91, 4⟩, ⟨12345, 512⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨5501, 400⟩, ⟨697, 40⟩, ⟨91, 4⟩, ⟨20799, 800⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨25, 4⟩, ⟨22393, 1600⟩, ⟨185, 8⟩, ⟨1939, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BB_ok41 : qr_04_BB_t41.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 182 128 = true := by decide +kernel
private def qr_04_BB_t42 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨49, 8⟩, ⟨43657, 3200⟩, ⟨181, 8⟩, ⟨3787, 128⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨1399, 80⟩, ⟨1301, 64⟩, ⟨23, 1⟩, ⟨15629, 640⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BB_ok42 : qr_04_BB_t42.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 246 128 = true := by decide +kernel
private def qr_04_BB_n43 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨10659, 800⟩, ⟨337, 20⟩, ⟨45, 2⟩, ⟨40991, 1600⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_t41 qr_04_BB_t42
private theorem qr_04_BB_nok43 : qr_04_BB_n43.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 118 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_ok41 qr_04_BB_ok42
private def qr_04_BB_n44 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 8⟩, ⟨5239, 400⟩, ⟨22, 1⟩, ⟨459, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_n40 qr_04_BB_n43
private theorem qr_04_BB_nok44 : qr_04_BB_n44.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 54 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_nok40 qr_04_BB_nok43
private def qr_04_BB_n45 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨827, 64⟩, ⟨131, 8⟩, ⟨175, 8⟩, ⟨3191, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_n37 qr_04_BB_n44
private theorem qr_04_BB_nok45 : qr_04_BB_n45.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 22 16 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_nok37 qr_04_BB_nok44
private def qr_04_BB_t46 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨10767, 800⟩, ⟨341, 20⟩, ⟨181, 8⟩, ⟨41283, 1600⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨43873, 3200⟩, ⟨181, 8⟩, ⟨3795, 128⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨1407, 80⟩, ⟨1309, 64⟩, ⟨23, 1⟩, ⟨15637, 640⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_BB_ok46 : qr_04_BB_t46.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 142 128 = true := by decide +kernel
private def qr_04_BB_t47 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2741, 160⟩, ⟨2549, 128⟩, ⟨181, 8⟩, ⟨30741, 1280⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨5501, 400⟩, ⟨697, 40⟩, ⟨183, 8⟩, ⟨20899, 800⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BB_ok47 : qr_04_BB_t47.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 206 128 = true := by decide +kernel
private def qr_04_BB_n48 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 8⟩, ⟨5293, 400⟩, ⟨177, 8⟩, ⟨463, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_t46 qr_04_BB_t47
private theorem qr_04_BB_nok48 : qr_04_BB_n48.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 78 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_ok46 qr_04_BB_ok47
private def qr_04_BB_t49 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨170841, 12800⟩, ⟨91, 4⟩, ⟨15131, 512⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨347, 20⟩, ⟨645, 32⟩, ⟨91, 4⟩, ⟨7729, 320⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨2789, 200⟩, ⟨353, 20⟩, ⟨185, 8⟩, ⟨10561, 400⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BB_ok49 : qr_04_BB_t49.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 174 128 = true := by decide +kernel
private def qr_04_BB_t50 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨537, 40⟩, ⟨17, 1⟩, ⟨91, 4⟩, ⟨2073, 80⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨44521, 3200⟩, ⟨183, 8⟩, ⟨3851, 128⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BB_ok50 : qr_04_BB_t50.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 238 128 = true := by decide +kernel
private def qr_04_BB_n51 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨169, 10⟩, ⟨157, 8⟩, ⟨179, 8⟩, ⟨1899, 80⟩, ⟨109, 160⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_t49 qr_04_BB_t50
private theorem qr_04_BB_nok51 : qr_04_BB_n51.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 110 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_ok49 qr_04_BB_ok50
private def qr_04_BB_n52 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨2101, 160⟩, ⟨133, 8⟩, ⟨175, 8⟩, ⟨7989, 320⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_n48 qr_04_BB_n51
private theorem qr_04_BB_nok52 : qr_04_BB_n52.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 46 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_nok48 qr_04_BB_nok51
private def qr_04_BB_t53 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨5397, 320⟩, ⟨5013, 256⟩, ⟨91, 4⟩, ⟨61717, 2560⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨5501, 400⟩, ⟨697, 40⟩, ⟨181, 8⟩, ⟨20699, 800⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨25, 4⟩, ⟨22393, 1600⟩, ⟨23, 1⟩, ⟨1931, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_BB_ok53 : qr_04_BB_t53.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 158 128 = true := by decide +kernel
private def qr_04_BB_t54 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨17157, 1280⟩, ⟨91, 4⟩, ⟨7579, 256⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨351, 20⟩, ⟨653, 32⟩, ⟨183, 8⟩, ⟨7777, 320⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BB_ok54 : qr_04_BB_t54.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 222 128 = true := by decide +kernel
private def qr_04_BB_n55 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨10613, 800⟩, ⟨673, 40⟩, ⟨89, 4⟩, ⟨40637, 1600⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_t53 qr_04_BB_t54
private theorem qr_04_BB_nok55 : qr_04_BB_n55.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 94 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_ok53 qr_04_BB_ok54
private def qr_04_BB_t56 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨5343, 400⟩, ⟨169, 10⟩, ⟨91, 4⟩, ⟨20707, 800⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨4417, 320⟩, ⟨91, 4⟩, ⟨1911, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨711, 40⟩, ⟨661, 32⟩, ⟨185, 8⟩, ⟨7861, 320⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_BB_ok56 : qr_04_BB_t56.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 190 128 = true := by decide +kernel
private def qr_04_BB_t57 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1383, 80⟩, ⟨1285, 64⟩, ⟨181, 8⟩, ⟨15373, 640⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨691, 50⟩, ⟨701, 40⟩, ⟨23, 1⟩, ⟨10511, 400⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_BB_ok57 : qr_04_BB_t57.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 254 128 = true := by decide +kernel
private def qr_04_BB_n58 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨6, 1⟩, ⟨537, 40⟩, ⟨45, 2⟩, ⟨235, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_t56 qr_04_BB_t57
private theorem qr_04_BB_nok58 : qr_04_BB_n58.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 126 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_ok56 qr_04_BB_ok57
private def qr_04_BB_n59 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨667, 40⟩, ⟨155, 8⟩, ⟨22, 1⟩, ⟨467, 20⟩, ⟨27, 40⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_n55 qr_04_BB_n58
private theorem qr_04_BB_nok59 : qr_04_BB_n59.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 62 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_nok55 qr_04_BB_nok58
private def qr_04_BB_n60 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 8⟩, ⟨1303, 100⟩, ⟨175, 8⟩, ⟨57, 2⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_n52 qr_04_BB_n59
private theorem qr_04_BB_nok60 : qr_04_BB_n60.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 30 16 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_nok52 qr_04_BB_nok59
private def qr_04_BB_n61 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨33, 2⟩, ⟨307, 16⟩, ⟨87, 4⟩, ⟨739, 32⟩, ⟨43, 64⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_n45 qr_04_BB_n60
private theorem qr_04_BB_nok61 : qr_04_BB_n61.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 14 8 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_nok45 qr_04_BB_nok60
private def qr_04_BB_n62 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨23, 4⟩, ⟨5189, 400⟩, ⟨87, 4⟩, ⟨455, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_BB_n30 qr_04_BB_n61
private theorem qr_04_BB_nok62 : qr_04_BB_n62.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 6 4 = true := MapTree.allAt_node (by decide +kernel) qr_04_BB_nok30 qr_04_BB_nok61

def qrTree_04_BB : MapTree (QrCertSpec × Nat) := qr_04_BB_n62
theorem qrTree_04_BB_ok : qrTree_04_BB.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 6 4 = true := qr_04_BB_nok62

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
