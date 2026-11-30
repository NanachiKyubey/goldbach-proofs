import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMapTree
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrFast
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk04

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private def qr_04_AA_t0 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨537, 40⟩, ⟨17, 1⟩, ⟨45, 2⟩, ⟨2053, 80⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨21869, 1600⟩, ⟨181, 8⟩, ⟨1895, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨701, 40⟩, ⟨163, 8⟩, ⟨23, 1⟩, ⟨977, 40⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_AA_ok0 : qr_04_AA_t0.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 127 128 = true := by decide +kernel
private def qr_04_AA_t1 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨169, 10⟩, ⟨157, 8⟩, ⟨91, 4⟩, ⟨1929, 80⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨4417, 320⟩, ⟨35, 2⟩, ⟨91, 4⟩, ⟨16653, 640⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨25, 4⟩, ⟨11237, 800⟩, ⟨185, 8⟩, ⟨971, 32⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AA_ok1 : qr_04_AA_t1.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 191 128 = true := by decide +kernel
private def qr_04_AA_n2 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 8⟩, ⟨10559, 800⟩, ⟨22, 1⟩, ⟨921, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_t0 qr_04_AA_t1
private theorem qr_04_AA_nok2 : qr_04_AA_n2.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 63 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_ok0 qr_04_AA_ok1
private def qr_04_AA_t3 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨85353, 6400⟩, ⟨91, 4⟩, ⟨7563, 256⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨697, 40⟩, ⟨81, 4⟩, ⟨181, 8⟩, ⟨1923, 80⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨22393, 1600⟩, ⟨709, 40⟩, ⟨23, 1⟩, ⟨84157, 3200⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AA_ok3 : qr_04_AA_t3.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 159 128 = true := by decide +kernel
private def qr_04_AA_t4 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨17157, 1280⟩, ⟨543, 32⟩, ⟨91, 4⟩, ⟨66313, 2560⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨11083, 800⟩, ⟨183, 8⟩, ⟨961, 32⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AA_ok4 : qr_04_AA_t4.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 223 128 = true := by decide +kernel
private def qr_04_AA_n5 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨673, 40⟩, ⟨313, 16⟩, ⟨89, 4⟩, ⟨3779, 160⟩, ⟨219, 320⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_t3 qr_04_AA_t4
private theorem qr_04_AA_nok5 : qr_04_AA_n5.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 95 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_ok3 qr_04_AA_ok4
private def qr_04_AA_n6 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨1303, 100⟩, ⟨659, 40⟩, ⟨175, 8⟩, ⟨9969, 400⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_n2 qr_04_AA_n5
private theorem qr_04_AA_nok6 : qr_04_AA_n6.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 31 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_nok2 qr_04_AA_nok5
private def qr_04_AA_t7 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨341, 20⟩, ⟨317, 16⟩, ⟨181, 8⟩, ⟨3841, 160⟩, ⟨221, 320⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨43873, 3200⟩, ⟨1389, 80⟩, ⟨181, 8⟩, ⟨165477, 6400⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨49, 8⟩, ⟨22193, 1600⟩, ⟨23, 1⟩, ⟨1931, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AA_ok7 : qr_04_AA_t7.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 143 128 = true := by decide +kernel
private def qr_04_AA_t8 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨43257, 3200⟩, ⟨181, 8⟩, ⟨3787, 128⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨697, 40⟩, ⟨81, 4⟩, ⟨183, 8⟩, ⟨1943, 80⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AA_ok8 : qr_04_AA_t8.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 207 128 = true := by decide +kernel
private def qr_04_AA_n9 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨5293, 400⟩, ⟨671, 40⟩, ⟨177, 8⟩, ⟨20207, 800⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_t7 qr_04_AA_t8
private theorem qr_04_AA_nok9 : qr_04_AA_n9.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 79 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_ok7 qr_04_AA_ok8
private def qr_04_AA_t10 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨170841, 12800⟩, ⟨5403, 320⟩, ⟨91, 4⟩, ⟨662509, 25600⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨439, 32⟩, ⟨91, 4⟩, ⟨953, 32⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨353, 20⟩, ⟨41, 2⟩, ⟨185, 8⟩, ⟨491, 20⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_AA_ok10 : qr_04_AA_t10.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 175 128 = true := by decide +kernel
private def qr_04_AA_t11 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨17, 1⟩, ⟨79, 4⟩, ⟨91, 4⟩, ⟨193, 8⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨44521, 3200⟩, ⟨1413, 80⟩, ⟨183, 8⟩, ⟨167629, 6400⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AA_ok11 : qr_04_AA_t11.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 239 128 = true := by decide +kernel
private def qr_04_AA_n12 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨6, 1⟩, ⟨10713, 800⟩, ⟨179, 8⟩, ⟨935, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_t10 qr_04_AA_t11
private theorem qr_04_AA_nok12 : qr_04_AA_n12.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 111 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_ok10 qr_04_AA_ok11
private def qr_04_AA_n13 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨133, 8⟩, ⟨309, 16⟩, ⟨175, 8⟩, ⟨743, 32⟩, ⟨43, 64⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_n9 qr_04_AA_n12
private theorem qr_04_AA_nok13 : qr_04_AA_n13.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 47 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_nok9 qr_04_AA_nok12
private def qr_04_AA_n14 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨23, 4⟩, ⟨20621, 1600⟩, ⟨175, 8⟩, ⟨1823, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_n6 qr_04_AA_n13
private theorem qr_04_AA_nok14 : qr_04_AA_n14.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 15 16 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_nok6 qr_04_AA_nok13
private def qr_04_AA_t15 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨10713, 800⟩, ⟨181, 8⟩, ⟨943, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨693, 40⟩, ⟨161, 8⟩, ⟨181, 8⟩, ⟨961, 40⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨8861, 640⟩, ⟨281, 16⟩, ⟨23, 1⟩, ⟨33649, 1280⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AA_ok15 : qr_04_AA_t15.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 135 128 = true := by decide +kernel
private def qr_04_AA_t16 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨86433, 6400⟩, ⟨2739, 160⟩, ⟨181, 8⟩, ⟨330517, 12800⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨11083, 800⟩, ⟨91, 4⟩, ⟨957, 32⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨357, 20⟩, ⟨83, 4⟩, ⟨185, 8⟩, ⟨983, 40⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_AA_ok16 : qr_04_AA_t16.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 199 128 = true := by decide +kernel
private def qr_04_AA_n17 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨133, 8⟩, ⟨309, 16⟩, ⟨177, 8⟩, ⟨751, 32⟩, ⟨43, 64⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_t15 qr_04_AA_t16
private theorem qr_04_AA_nok17 : qr_04_AA_n17.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 71 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_ok15 qr_04_AA_ok16
private def qr_04_AA_t18 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨135, 8⟩, ⟨627, 32⟩, ⟨91, 4⟩, ⟨1543, 64⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨21869, 1600⟩, ⟨173, 10⟩, ⟨91, 4⟩, ⟨83081, 3200⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨25, 4⟩, ⟨11129, 800⟩, ⟨185, 8⟩, ⟨967, 32⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AA_ok18 : qr_04_AA_t18.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 167 128 = true := by decide +kernel
private def qr_04_AA_t19 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨42933, 3200⟩, ⟨91, 4⟩, ⟨3791, 128⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨141, 8⟩, ⟨41, 2⟩, ⟨183, 8⟩, ⟨389, 16⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AA_ok19 : qr_04_AA_t19.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 231 128 = true := by decide +kernel
private def qr_04_AA_n20 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨1329, 100⟩, ⟨84, 5⟩, ⟨179, 8⟩, ⟨637, 25⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_t18 qr_04_AA_t19
private theorem qr_04_AA_nok20 : qr_04_AA_n20.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 103 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_ok18 qr_04_AA_ok19
private def qr_04_AA_n21 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 8⟩, ⟨20929, 1600⟩, ⟨175, 8⟩, ⟨1827, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_n17 qr_04_AA_n20
private theorem qr_04_AA_nok21 : qr_04_AA_n21.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 39 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_nok17 qr_04_AA_nok20
private def qr_04_AA_t22 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6825, 512⟩, ⟨1079, 64⟩, ⟨91, 4⟩, ⟨26493, 1024⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨21977, 1600⟩, ⟨181, 8⟩, ⟨1899, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨141, 8⟩, ⟨41, 2⟩, ⟨23, 1⟩, ⟨391, 16⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_AA_ok22 : qr_04_AA_t22.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 151 128 = true := by decide +kernel
private def qr_04_AA_t23 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨343, 20⟩, ⟨319, 16⟩, ⟨181, 8⟩, ⟨3843, 160⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨4417, 320⟩, ⟨35, 2⟩, ⟨183, 8⟩, ⟨16733, 640⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AA_ok23 : qr_04_AA_t23.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 215 128 = true := by decide +kernel
private def qr_04_AA_n24 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 8⟩, ⟨10559, 800⟩, ⟨89, 4⟩, ⟨929, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_t22 qr_04_AA_t23
private theorem qr_04_AA_nok24 : qr_04_AA_n24.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 87 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_ok22 qr_04_AA_ok23
private def qr_04_AA_t25 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨85461, 6400⟩, ⟨91, 4⟩, ⟨7567, 256⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨697, 40⟩, ⟨81, 4⟩, ⟨91, 4⟩, ⟨1933, 80⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨22393, 1600⟩, ⟨709, 40⟩, ⟨185, 8⟩, ⟨84557, 3200⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AA_ok25 : qr_04_AA_t25.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 183 128 = true := by decide +kernel
private def qr_04_AA_t26 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨43657, 3200⟩, ⟨1381, 80⟩, ⟨181, 8⟩, ⟨165293, 6400⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨4417, 320⟩, ⟨23, 1⟩, ⟨1927, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AA_ok26 : qr_04_AA_t26.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 247 128 = true := by decide +kernel
private def qr_04_AA_n27 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨337, 20⟩, ⟨313, 16⟩, ⟨45, 2⟩, ⟨3817, 160⟩, ⟨217, 320⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_t25 qr_04_AA_t26
private theorem qr_04_AA_nok27 : qr_04_AA_n27.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 119 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_ok25 qr_04_AA_ok26
private def qr_04_AA_n28 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨5239, 400⟩, ⟨663, 40⟩, ⟨22, 1⟩, ⟨20061, 800⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_n24 qr_04_AA_n27
private theorem qr_04_AA_nok28 : qr_04_AA_n28.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 55 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_nok24 qr_04_AA_nok27
private def qr_04_AA_n29 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨131, 8⟩, ⟨609, 32⟩, ⟨175, 8⟩, ⟨1485, 64⟩, ⟨85, 128⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_n21 qr_04_AA_n28
private theorem qr_04_AA_nok29 : qr_04_AA_n29.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 23 16 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_nok21 qr_04_AA_nok28
private def qr_04_AA_n30 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨5189, 400⟩, ⟨329, 20⟩, ⟨87, 4⟩, ⟨19861, 800⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_n14 qr_04_AA_n29
private theorem qr_04_AA_nok30 : qr_04_AA_n30.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 7 8 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_nok14 qr_04_AA_nok29
private def qr_04_AA_t31 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨341, 20⟩, ⟨317, 16⟩, ⟨45, 2⟩, ⟨3821, 160⟩, ⟨221, 320⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨8753, 640⟩, ⟨277, 16⟩, ⟨181, 8⟩, ⟨33077, 1280⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨49, 8⟩, ⟨22139, 1600⟩, ⟨23, 1⟩, ⟨1929, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AA_ok31 : qr_04_AA_t31.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 131 128 = true := by decide +kernel
private def qr_04_AA_t32 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨43203, 3200⟩, ⟨181, 8⟩, ⟨3785, 128⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨701, 40⟩, ⟨163, 8⟩, ⟨91, 4⟩, ⟨967, 40⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨22501, 1600⟩, ⟨713, 40⟩, ⟨185, 8⟩, ⟨84649, 3200⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AA_ok32 : qr_04_AA_t32.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 195 128 = true := by decide +kernel
private def qr_04_AA_n33 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨5239, 400⟩, ⟨663, 40⟩, ⟨177, 8⟩, ⟨20161, 800⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_t31 qr_04_AA_t32
private theorem qr_04_AA_nok33 : qr_04_AA_n33.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 67 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_ok31 qr_04_AA_ok32
private def qr_04_AA_t34 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨170733, 12800⟩, ⟨5399, 320⟩, ⟨91, 4⟩, ⟨662417, 25600⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨11029, 800⟩, ⟨181, 8⟩, ⟨951, 32⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨71, 4⟩, ⟨165, 8⟩, ⟨23, 1⟩, ⟨391, 16⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_AA_ok34 : qr_04_AA_t34.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 163 128 = true := by decide +kernel
private def qr_04_AA_t35 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨679, 40⟩, ⟨631, 32⟩, ⟨91, 4⟩, ⟨7719, 320⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨22193, 1600⟩, ⟨88, 5⟩, ⟨183, 8⟩, ⟨83757, 3200⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AA_ok35 : qr_04_AA_t35.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 227 128 = true := by decide +kernel
private def qr_04_AA_n36 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 8⟩, ⟨10559, 800⟩, ⟨179, 8⟩, ⟨933, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_t34 qr_04_AA_t35
private theorem qr_04_AA_nok36 : qr_04_AA_n36.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 99 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_ok34 qr_04_AA_ok35
private def qr_04_AA_n37 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨33, 2⟩, ⟨613, 32⟩, ⟨175, 8⟩, ⟨1485, 64⟩, ⟨85, 128⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_n33 qr_04_AA_n36
private theorem qr_04_AA_nok37 : qr_04_AA_n37.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 35 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_nok33 qr_04_AA_nok36
private def qr_04_AA_t38 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨85299, 6400⟩, ⟨91, 4⟩, ⟨7561, 256⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨139, 8⟩, ⟨323, 16⟩, ⟨181, 8⟩, ⟨769, 32⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨44413, 3200⟩, ⟨1409, 80⟩, ⟨23, 1⟩, ⟨168337, 6400⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AA_ok38 : qr_04_AA_t38.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 147 128 = true := by decide +kernel
private def qr_04_AA_t39 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨86541, 6400⟩, ⟨2743, 160⟩, ⟨181, 8⟩, ⟨330609, 12800⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨11029, 800⟩, ⟨183, 8⟩, ⟨959, 32⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AA_ok39 : qr_04_AA_t39.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 211 128 = true := by decide +kernel
private def qr_04_AA_n40 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨673, 40⟩, ⟨313, 16⟩, ⟨177, 8⟩, ⟨3759, 160⟩, ⟨219, 320⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_t38 qr_04_AA_t39
private theorem qr_04_AA_nok40 : qr_04_AA_n40.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 83 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_ok38 qr_04_AA_ok39
private def qr_04_AA_t41 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1351, 80⟩, ⟨1255, 64⟩, ⟨91, 4⟩, ⟨15431, 640⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨21977, 1600⟩, ⟨87, 5⟩, ⟨91, 4⟩, ⟨83173, 3200⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨25, 4⟩, ⟨11183, 800⟩, ⟨185, 8⟩, ⟨969, 32⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AA_ok41 : qr_04_AA_t41.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 179 128 = true := by decide +kernel
private def qr_04_AA_t42 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨49, 8⟩, ⟨4363, 320⟩, ⟨181, 8⟩, ⟨1893, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨699, 40⟩, ⟨325, 16⟩, ⟨23, 1⟩, ⟨3907, 160⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AA_ok42 : qr_04_AA_t42.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 243 128 = true := by decide +kernel
private def qr_04_AA_n43 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨537, 40⟩, ⟨17, 1⟩, ⟨179, 8⟩, ⟨2043, 80⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_t41 qr_04_AA_t42
private theorem qr_04_AA_nok43 : qr_04_AA_n43.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 115 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_ok41 qr_04_AA_ok42
private def qr_04_AA_n44 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 8⟩, ⟨10451, 800⟩, ⟨22, 1⟩, ⟨917, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_n40 qr_04_AA_n43
private theorem qr_04_AA_nok44 : qr_04_AA_n44.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 51 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_nok40 qr_04_AA_nok43
private def qr_04_AA_n45 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨2581, 200⟩, ⟨327, 20⟩, ⟨175, 8⟩, ⟨9969, 400⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_n37 qr_04_AA_n44
private theorem qr_04_AA_nok45 : qr_04_AA_n45.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 19 16 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_nok37 qr_04_AA_nok44
private def qr_04_AA_t46 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨537, 40⟩, ⟨17, 1⟩, ⟨181, 8⟩, ⟨2063, 80⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨21923, 1600⟩, ⟨181, 8⟩, ⟨1897, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨703, 40⟩, ⟨327, 16⟩, ⟨23, 1⟩, ⟨3909, 160⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_AA_ok46 : qr_04_AA_t46.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 139 128 = true := by decide +kernel
private def qr_04_AA_t47 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨137, 8⟩, ⟨637, 32⟩, ⟨181, 8⟩, ⟨1537, 64⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨21977, 1600⟩, ⟨87, 5⟩, ⟨183, 8⟩, ⟨83573, 3200⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AA_ok47 : qr_04_AA_t47.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 203 128 = true := by decide +kernel
private def qr_04_AA_n48 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 8⟩, ⟨10559, 800⟩, ⟨177, 8⟩, ⟨925, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_t46 qr_04_AA_t47
private theorem qr_04_AA_nok48 : qr_04_AA_n48.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 75 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_ok46 qr_04_AA_ok47
private def qr_04_AA_t49 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨85407, 6400⟩, ⟨91, 4⟩, ⟨7565, 256⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨693, 40⟩, ⟨161, 8⟩, ⟨91, 4⟩, ⟨483, 20⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨4457, 320⟩, ⟨141, 8⟩, ⟨185, 8⟩, ⟨16893, 640⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AA_ok49 : qr_04_AA_t49.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 171 128 = true := by decide +kernel
private def qr_04_AA_t50 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨85893, 6400⟩, ⟨2719, 160⟩, ⟨91, 4⟩, ⟨331657, 12800⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨22247, 1600⟩, ⟨183, 8⟩, ⟨1925, 64⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AA_ok50 : qr_04_AA_t50.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 235 128 = true := by decide +kernel
private def qr_04_AA_n51 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨337, 20⟩, ⟨313, 16⟩, ⟨179, 8⟩, ⟨3797, 160⟩, ⟨217, 320⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_t49 qr_04_AA_t50
private theorem qr_04_AA_nok51 : qr_04_AA_n51.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 107 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_ok49 qr_04_AA_ok50
private def qr_04_AA_n52 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨5239, 400⟩, ⟨663, 40⟩, ⟨175, 8⟩, ⟨19961, 800⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_n48 qr_04_AA_n51
private theorem qr_04_AA_nok52 : qr_04_AA_n52.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 43 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_nok48 qr_04_AA_nok51
private def qr_04_AA_t53 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1349, 80⟩, ⟨1253, 64⟩, ⟨91, 4⟩, ⟨15429, 640⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨43981, 3200⟩, ⟨1393, 80⟩, ⟨181, 8⟩, ⟨165569, 6400⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨25, 4⟩, ⟨11183, 800⟩, ⟨23, 1⟩, ⟨965, 32⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty))
private theorem qr_04_AA_ok53 : qr_04_AA_t53.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 155 128 = true := by decide +kernel
private def qr_04_AA_t54 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨6, 1⟩, ⟨42879, 3200⟩, ⟨91, 4⟩, ⟨3789, 128⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨701, 40⟩, ⟨163, 8⟩, ⟨183, 8⟩, ⟨243, 10⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AA_ok54 : qr_04_AA_t54.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 219 128 = true := by decide +kernel
private def qr_04_AA_n55 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨5293, 400⟩, ⟨671, 40⟩, ⟨89, 4⟩, ⟨20307, 800⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_t53 qr_04_AA_t54
private theorem qr_04_AA_nok55 : qr_04_AA_n55.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 91 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_ok53 qr_04_AA_ok54
private def qr_04_AA_t56 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨170949, 12800⟩, ⟨5407, 320⟩, ⟨91, 4⟩, ⟨662601, 25600⟩, ⟨0, 1⟩, ⟨1, 40⟩, true, true, true⟩, 146)) (MapTree.node (some (⟨⟨49, 8⟩, ⟨11029, 800⟩, ⟨91, 4⟩, ⟨955, 32⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨71, 4⟩, ⟨165, 8⟩, ⟨185, 8⟩, ⟨393, 16⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) MapTree.empty MapTree.empty))
private theorem qr_04_AA_ok56 : qr_04_AA_t56.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 187 128 = true := by decide +kernel
private def qr_04_AA_t57 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨691, 40⟩, ⟨321, 16⟩, ⟨181, 8⟩, ⟨3843, 160⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 74)) (MapTree.node (some (⟨⟨44197, 3200⟩, ⟨1401, 80⟩, ⟨23, 1⟩, ⟨168153, 6400⟩, ⟨0, 1⟩, ⟨3, 100⟩, true, true, true⟩, 146)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_04_AA_ok57 : qr_04_AA_t57.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 251 128 = true := by decide +kernel
private def qr_04_AA_n58 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨6, 1⟩, ⟨10713, 800⟩, ⟨45, 2⟩, ⟨939, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_t56 qr_04_AA_t57
private theorem qr_04_AA_nok58 : qr_04_AA_n58.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 123 64 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_ok56 qr_04_AA_ok57
private def qr_04_AA_n59 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨133, 8⟩, ⟨309, 16⟩, ⟨22, 1⟩, ⟨747, 32⟩, ⟨43, 64⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_n55 qr_04_AA_n58
private theorem qr_04_AA_nok59 : qr_04_AA_n59.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 59 32 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_nok55 qr_04_AA_nok58
private def qr_04_AA_n60 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨23, 4⟩, ⟨20729, 1600⟩, ⟨175, 8⟩, ⟨1827, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_n52 qr_04_AA_n59
private theorem qr_04_AA_nok60 : qr_04_AA_n60.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 27 16 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_nok52 qr_04_AA_nok59
private def qr_04_AA_n61 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨659, 40⟩, ⟨613, 32⟩, ⟨87, 4⟩, ⟨7389, 320⟩, ⟨429, 640⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_n45 qr_04_AA_n60
private theorem qr_04_AA_nok61 : qr_04_AA_n61.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 11 8 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_nok45 qr_04_AA_nok60
private def qr_04_AA_n62 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨23, 4⟩, ⟨20729, 1600⟩, ⟨87, 4⟩, ⟨1819, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_04_AA_n30 qr_04_AA_n61
private theorem qr_04_AA_nok62 : qr_04_AA_n62.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 3 4 = true := MapTree.allAt_node (by decide +kernel) qr_04_AA_nok30 qr_04_AA_nok61

def qrTree_04_AA : MapTree (QrCertSpec × Nat) := qr_04_AA_n62
theorem qrTree_04_AA_ok : qrTree_04_AA.allAt (fun idx p => match chunk04.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 3 4 = true := qr_04_AA_nok62

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
