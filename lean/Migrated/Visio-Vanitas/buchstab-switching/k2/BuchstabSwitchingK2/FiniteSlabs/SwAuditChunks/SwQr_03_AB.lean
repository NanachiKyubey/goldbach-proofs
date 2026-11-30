import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMapTree
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrFast
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk03

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private def qr_03_AB_t0 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨151, 12⟩, ⟨21, 1⟩, ⟨1757, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨515, 32⟩, ⟨2395, 128⟩, ⟨85, 4⟩, ⟨5775, 256⟩, ⟨335, 512⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨10297, 800⟩, ⟨163, 10⟩, ⟨87, 4⟩, ⟨39653, 1600⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_03_AB_ok0 : qr_03_AB_t0.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 129 128 = true := by decide +kernel
private def qr_03_AB_t1 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨40329, 3200⟩, ⟨1277, 80⟩, ⟨85, 4⟩, ⟨155021, 6400⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨613, 48⟩, ⟨43, 2⟩, ⟨1793, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok1 : qr_03_AB_t1.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 193 128 = true := by decide +kernel
private def qr_03_AB_n2 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨253, 16⟩, ⟨2355, 128⟩, ⟨167, 8⟩, ⟨5675, 256⟩, ⟨331, 512⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_t0 qr_03_AB_t1
private theorem qr_03_AB_nok2 : qr_03_AB_n2.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 65 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_ok0 qr_03_AB_ok1
private def qr_03_AB_t3 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨16, 1⟩, ⟨595, 32⟩, ⟨169, 8⟩, ⟨1435, 64⟩, ⟨83, 128⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨38, 3⟩, ⟨257, 16⟩, ⟨171, 8⟩, ⟨2341, 96⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok3 : qr_03_AB_t3.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 161 128 = true := by decide +kernel
private def qr_03_AB_t4 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨16191, 1280⟩, ⟨85, 4⟩, ⟨7105, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨649, 40⟩, ⟨603, 32⟩, ⟨173, 8⟩, ⟨7339, 320⟩, ⟨419, 640⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok4 : qr_03_AB_t4.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 225 128 = true := by decide +kernel
private def qr_03_AB_n5 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨149, 12⟩, ⟨377, 24⟩, ⟨21, 1⟩, ⟨9181, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_t3 qr_03_AB_t4
private theorem qr_03_AB_nok5 : qr_03_AB_n5.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 97 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_ok3 qr_03_AB_ok4
private def qr_03_AB_n6 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨149, 12⟩, ⟨167, 8⟩, ⟨6985, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_n2 qr_03_AB_n5
private theorem qr_03_AB_nok6 : qr_03_AB_n6.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 33 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_nok2 qr_03_AB_nok5
private def qr_03_AB_t7 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨301, 24⟩, ⟨127, 8⟩, ⟨169, 8⟩, ⟨2311, 96⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨45, 8⟩, ⟨151, 12⟩, ⟨171, 8⟩, ⟨1781, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok7 : qr_03_AB_t7.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 145 128 = true := by decide +kernel
private def qr_03_AB_t8 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2559, 160⟩, ⟨2379, 128⟩, ⟨85, 4⟩, ⟨28859, 1280⟩, ⟨1659, 2560⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨617, 48⟩, ⟨391, 24⟩, ⟨43, 2⟩, ⟨589, 24⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok8 : qr_03_AB_t8.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 209 128 = true := by decide +kernel
private def qr_03_AB_n9 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨45, 8⟩, ⟨595, 48⟩, ⟨21, 1⟩, ⟨6985, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_t7 qr_03_AB_t8
private theorem qr_03_AB_nok9 : qr_03_AB_n9.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 81 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_ok7 qr_03_AB_ok8
private def qr_03_AB_t10 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨80523, 6400⟩, ⟨85, 4⟩, ⟨7089, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨389, 24⟩, ⟨603, 32⟩, ⟨171, 8⟩, ⟨4357, 192⟩, ⟨253, 384⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok10 : qr_03_AB_t10.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 177 128 = true := by decide +kernel
private def qr_03_AB_t11 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨8109, 640⟩, ⟨257, 16⟩, ⟨85, 4⟩, ⟨31041, 1280⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨827, 64⟩, ⟨173, 8⟩, ⟨1809, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok11 : qr_03_AB_t11.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 241 128 = true := by decide +kernel
private def qr_03_AB_n12 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨379, 24⟩, ⟨587, 32⟩, ⟨21, 1⟩, ⟨4277, 192⟩, ⟨245, 384⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_t10 qr_03_AB_t11
private theorem qr_03_AB_nok12 : qr_03_AB_n12.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 113 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_ok10 qr_03_AB_ok11
private def qr_03_AB_n13 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨199, 16⟩, ⟨757, 48⟩, ⟨167, 8⟩, ⟨3051, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_n9 qr_03_AB_n12
private theorem qr_03_AB_nok13 : qr_03_AB_n13.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 49 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_nok9 qr_03_AB_nok12
private def qr_03_AB_n14 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨377, 24⟩, ⟨2339, 128⟩, ⟨167, 8⟩, ⟨17017, 768⟩, ⟨985, 1536⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_n6 qr_03_AB_n13
private theorem qr_03_AB_nok14 : qr_03_AB_n14.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 17 16 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_nok6 qr_03_AB_nok13
private def qr_03_AB_t15 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨379, 24⟩, ⟨587, 32⟩, ⟨169, 8⟩, ⟨4301, 192⟩, ⟨245, 384⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨40653, 3200⟩, ⟨1289, 80⟩, ⟨85, 4⟩, ⟨155297, 6400⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨23, 4⟩, ⟨827, 64⟩, ⟨87, 4⟩, ⟨1817, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_03_AB_ok15 : qr_03_AB_t15.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 137 128 = true := by decide +kernel
private def qr_03_AB_t16 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨80739, 6400⟩, ⟨85, 4⟩, ⟨7097, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨389, 24⟩, ⟨603, 32⟩, ⟨43, 2⟩, ⟨4381, 192⟩, ⟨253, 384⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok16 : qr_03_AB_t16.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 201 128 = true := by decide +kernel
private def qr_03_AB_n17 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨601, 48⟩, ⟨761, 48⟩, ⟨167, 8⟩, ⟨9149, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_t15 qr_03_AB_t16
private theorem qr_03_AB_nok17 : qr_03_AB_n17.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 73 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_ok15 qr_03_AB_ok16
private def qr_03_AB_t18 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨301, 24⟩, ⟨127, 8⟩, ⟨85, 4⟩, ⟨2323, 96⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨613, 48⟩, ⟨171, 8⟩, ⟨1785, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok18 : qr_03_AB_t18.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 169 128 = true := by decide +kernel
private def qr_03_AB_t19 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2567, 160⟩, ⟨2387, 128⟩, ⟨85, 4⟩, ⟨28867, 1280⟩, ⟨1667, 2560⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨10297, 800⟩, ⟨163, 10⟩, ⟨173, 8⟩, ⟨39453, 1600⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok19 : qr_03_AB_t19.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 233 128 = true := by decide +kernel
private def qr_03_AB_n20 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨45, 8⟩, ⟨299, 24⟩, ⟨21, 1⟩, ⟨1749, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_t18 qr_03_AB_t19
private theorem qr_03_AB_nok20 : qr_03_AB_n20.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 105 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_ok18 qr_03_AB_ok19
private def qr_03_AB_n21 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨63, 4⟩, ⟨2347, 128⟩, ⟨167, 8⟩, ⟨5675, 256⟩, ⟨331, 512⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_n17 qr_03_AB_n20
private theorem qr_03_AB_nok21 : qr_03_AB_n21.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 41 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_nok17 qr_03_AB_nok20
private def qr_03_AB_t22 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨151, 12⟩, ⟨169, 8⟩, ⟨1765, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨16, 1⟩, ⟨595, 32⟩, ⟨171, 8⟩, ⟨1451, 64⟩, ⟨83, 128⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok22 : qr_03_AB_t22.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 153 128 = true := by decide +kernel
private def qr_03_AB_t23 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨40437, 3200⟩, ⟨1281, 80⟩, ⟨85, 4⟩, ⟨155113, 6400⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨20459, 1600⟩, ⟨173, 8⟩, ⟨1801, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok23 : qr_03_AB_t23.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 217 128 = true := by decide +kernel
private def qr_03_AB_n24 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨251, 16⟩, ⟨2331, 128⟩, ⟨21, 1⟩, ⟨5699, 256⟩, ⟨323, 512⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_t22 qr_03_AB_t23
private theorem qr_03_AB_nok24 : qr_03_AB_n24.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 89 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_ok22 qr_03_AB_ok23
private def qr_03_AB_t25 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2551, 160⟩, ⟨2371, 128⟩, ⟨85, 4⟩, ⟨28851, 1280⟩, ⟨1651, 2560⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨611, 48⟩, ⟨193, 12⟩, ⟨43, 2⟩, ⟨1175, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok25 : qr_03_AB_t25.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 185 128 = true := by decide +kernel
private def qr_03_AB_t26 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨81171, 6400⟩, ⟨85, 4⟩, ⟨7113, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨657, 40⟩, ⟨611, 32⟩, ⟨173, 8⟩, ⟨7347, 320⟩, ⟨427, 640⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok26 : qr_03_AB_t26.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 249 128 = true := by decide +kernel
private def qr_03_AB_n27 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨301, 24⟩, ⟨127, 8⟩, ⟨21, 1⟩, ⟨2299, 96⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_t25 qr_03_AB_t26
private theorem qr_03_AB_nok27 : qr_03_AB_n27.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 121 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_ok25 qr_03_AB_ok26
private def qr_03_AB_n28 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨199, 16⟩, ⟨167, 8⟩, ⟨6993, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_n24 qr_03_AB_n27
private theorem qr_03_AB_nok28 : qr_03_AB_n28.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 57 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_nok24 qr_03_AB_nok27
private def qr_03_AB_n29 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨595, 48⟩, ⟨755, 48⟩, ⟨167, 8⟩, ⟨9149, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_n21 qr_03_AB_n28
private theorem qr_03_AB_nok29 : qr_03_AB_n29.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 25 16 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_nok21 qr_03_AB_nok28
private def qr_03_AB_n30 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨99, 8⟩, ⟨167, 8⟩, ⟨6977, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_n14 qr_03_AB_n29
private theorem qr_03_AB_nok30 : qr_03_AB_n30.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 9 8 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_nok14 qr_03_AB_nok29
private def qr_03_AB_t31 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨299, 24⟩, ⟨757, 48⟩, ⟨169, 8⟩, ⟨2309, 96⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨45, 8⟩, ⟨81279, 6400⟩, ⟨85, 4⟩, ⟨7117, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨653, 40⟩, ⟨607, 32⟩, ⟨87, 4⟩, ⟨7383, 320⟩, ⟨423, 640⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_03_AB_ok31 : qr_03_AB_t31.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 133 128 = true := by decide +kernel
private def qr_03_AB_t32 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨511, 32⟩, ⟨2375, 128⟩, ⟨85, 4⟩, ⟨5771, 256⟩, ⟨331, 512⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨307, 24⟩, ⟨259, 16⟩, ⟨43, 2⟩, ⟨2353, 96⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok32 : qr_03_AB_t32.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 197 128 = true := by decide +kernel
private def qr_03_AB_n33 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨299, 24⟩, ⟨167, 8⟩, ⟨6997, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_t31 qr_03_AB_t32
private theorem qr_03_AB_nok33 : qr_03_AB_n33.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 69 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_ok31 qr_03_AB_ok32
private def qr_03_AB_t34 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨607, 48⟩, ⟨169, 8⟩, ⟨1769, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨193, 12⟩, ⟨599, 32⟩, ⟨171, 8⟩, ⟨4357, 192⟩, ⟨253, 384⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok34 : qr_03_AB_t34.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 165 128 = true := by decide +kernel
private def qr_03_AB_t35 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨40491, 3200⟩, ⟨1283, 80⟩, ⟨85, 4⟩, ⟨155159, 6400⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨20567, 1600⟩, ⟨173, 8⟩, ⟨1805, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok35 : qr_03_AB_t35.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 229 128 = true := by decide +kernel
private def qr_03_AB_n36 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨377, 24⟩, ⟨2335, 128⟩, ⟨21, 1⟩, ⟨17101, 768⟩, ⟨973, 1536⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_t34 qr_03_AB_t35
private theorem qr_03_AB_nok36 : qr_03_AB_n36.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 101 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_ok34 qr_03_AB_ok35
private def qr_03_AB_n37 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨149, 12⟩, ⟨63, 4⟩, ⟨167, 8⟩, ⟨9151, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_n33 qr_03_AB_n36
private theorem qr_03_AB_nok37 : qr_03_AB_n37.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 37 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_nok33 qr_03_AB_nok36
private def qr_03_AB_t38 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨763, 48⟩, ⟨591, 32⟩, ⟨169, 8⟩, ⟨4303, 192⟩, ⟨247, 384⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨605, 48⟩, ⟨383, 24⟩, ⟨171, 8⟩, ⟨1169, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok38 : qr_03_AB_t38.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 149 128 = true := by decide +kernel
private def qr_03_AB_t39 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨80847, 6400⟩, ⟨85, 4⟩, ⟨7101, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨261, 16⟩, ⟨607, 32⟩, ⟨43, 2⟩, ⟨1461, 64⟩, ⟨85, 128⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok39 : qr_03_AB_t39.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 213 128 = true := by decide +kernel
private def qr_03_AB_n40 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨149, 12⟩, ⟨251, 16⟩, ⟨21, 1⟩, ⟨9175, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_t38 qr_03_AB_t39
private theorem qr_03_AB_nok40 : qr_03_AB_n40.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 85 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_ok38 qr_03_AB_ok39
private def qr_03_AB_t41 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1611, 128⟩, ⟨255, 16⟩, ⟨85, 4⟩, ⟨6199, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨305, 24⟩, ⟨43, 2⟩, ⟨1789, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok41 : qr_03_AB_t41.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 181 128 = true := by decide +kernel
private def qr_03_AB_t42 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2571, 160⟩, ⟨2391, 128⟩, ⟨85, 4⟩, ⟨28871, 1280⟩, ⟨1671, 2560⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨10351, 800⟩, ⟨82, 5⟩, ⟨173, 8⟩, ⟨39499, 1600⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok42 : qr_03_AB_t42.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 245 128 = true := by decide +kernel
private def qr_03_AB_n43 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨45, 8⟩, ⟨601, 48⟩, ⟨21, 1⟩, ⟨1753, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_t41 qr_03_AB_t42
private theorem qr_03_AB_nok43 : qr_03_AB_n43.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 117 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_ok41 qr_03_AB_ok42
private def qr_03_AB_n44 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨379, 24⟩, ⟨2351, 128⟩, ⟨167, 8⟩, ⟨17021, 768⟩, ⟨989, 1536⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_n40 qr_03_AB_n43
private theorem qr_03_AB_nok44 : qr_03_AB_n44.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 53 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_nok40 qr_03_AB_nok43
private def qr_03_AB_n45 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨595, 48⟩, ⟨167, 8⟩, ⟨6981, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_n37 qr_03_AB_n44
private theorem qr_03_AB_nok45 : qr_03_AB_n45.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 21 16 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_nok37 qr_03_AB_nok44
private def qr_03_AB_t46 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨601, 48⟩, ⟨169, 8⟩, ⟨1761, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨2579, 160⟩, ⟨2399, 128⟩, ⟨85, 4⟩, ⟨28879, 1280⟩, ⟨1679, 2560⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok46 : qr_03_AB_t46.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 141 128 = true := by decide +kernel
private def qr_03_AB_t47 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨40383, 3200⟩, ⟨1279, 80⟩, ⟨85, 4⟩, ⟨155067, 6400⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨617, 48⟩, ⟨43, 2⟩, ⟨1797, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok47 : qr_03_AB_t47.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 205 128 = true := by decide +kernel
private def qr_03_AB_n48 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨761, 48⟩, ⟨2359, 128⟩, ⟨167, 8⟩, ⟨17021, 768⟩, ⟨989, 1536⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_t46 qr_03_AB_t47
private theorem qr_03_AB_nok48 : qr_03_AB_n48.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 77 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_ok46 qr_03_AB_ok47
private def qr_03_AB_t49 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨763, 48⟩, ⟨591, 32⟩, ⟨85, 4⟩, ⟨4327, 192⟩, ⟨247, 384⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨307, 24⟩, ⟨259, 16⟩, ⟨171, 8⟩, ⟨2341, 96⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok49 : qr_03_AB_t49.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 173 128 = true := by decide +kernel
private def qr_03_AB_t50 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨81063, 6400⟩, ⟨85, 4⟩, ⟨7109, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨653, 40⟩, ⟨607, 32⟩, ⟨173, 8⟩, ⟨7343, 320⟩, ⟨423, 640⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok50 : qr_03_AB_t50.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 237 128 = true := by decide +kernel
private def qr_03_AB_n51 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨299, 24⟩, ⟨757, 48⟩, ⟨21, 1⟩, ⟨2297, 96⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_t49 qr_03_AB_t50
private theorem qr_03_AB_nok51 : qr_03_AB_n51.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 109 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_ok49 qr_03_AB_ok50
private def qr_03_AB_n52 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨199, 16⟩, ⟨167, 8⟩, ⟨6989, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_n48 qr_03_AB_n51
private theorem qr_03_AB_nok52 : qr_03_AB_n52.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 45 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_nok48 qr_03_AB_nok51
private def qr_03_AB_t53 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨605, 48⟩, ⟨383, 24⟩, ⟨169, 8⟩, ⟨1157, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨45, 8⟩, ⟨607, 48⟩, ⟨171, 8⟩, ⟨1785, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok53 : qr_03_AB_t53.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 157 128 = true := by decide +kernel
private def qr_03_AB_t54 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2563, 160⟩, ⟨2383, 128⟩, ⟨85, 4⟩, ⟨28863, 1280⟩, ⟨1663, 2560⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨10243, 800⟩, ⟨81, 5⟩, ⟨173, 8⟩, ⟨39407, 1600⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok54 : qr_03_AB_t54.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 221 128 = true := by decide +kernel
private def qr_03_AB_n55 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨45, 8⟩, ⟨149, 12⟩, ⟨21, 1⟩, ⟨6989, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_t53 qr_03_AB_t54
private theorem qr_03_AB_nok55 : qr_03_AB_n55.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 93 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_ok53 qr_03_AB_ok54
private def qr_03_AB_t56 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨80631, 6400⟩, ⟨85, 4⟩, ⟨7093, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨129, 8⟩, ⟨599, 32⟩, ⟨43, 2⟩, ⟨1459, 64⟩, ⟨83, 128⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok56 : qr_03_AB_t56.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 189 128 = true := by decide +kernel
private def qr_03_AB_t57 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨40599, 3200⟩, ⟨1287, 80⟩, ⟨85, 4⟩, ⟨155251, 6400⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨20567, 1600⟩, ⟨87, 4⟩, ⟨1813, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AB_ok57 : qr_03_AB_t57.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 253 128 = true := by decide +kernel
private def qr_03_AB_n58 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨763, 48⟩, ⟨591, 32⟩, ⟨21, 1⟩, ⟨4279, 192⟩, ⟨247, 384⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_t56 qr_03_AB_t57
private theorem qr_03_AB_nok58 : qr_03_AB_n58.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 125 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_ok56 qr_03_AB_ok57
private def qr_03_AB_n59 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨299, 24⟩, ⟨253, 16⟩, ⟨167, 8⟩, ⟨9155, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_n55 qr_03_AB_n58
private theorem qr_03_AB_nok59 : qr_03_AB_n59.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 61 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_nok55 qr_03_AB_nok58
private def qr_03_AB_n60 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨755, 48⟩, ⟨2343, 128⟩, ⟨167, 8⟩, ⟨17021, 768⟩, ⟨989, 1536⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_n52 qr_03_AB_n59
private theorem qr_03_AB_nok60 : qr_03_AB_n60.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 29 16 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_nok52 qr_03_AB_nok59
private def qr_03_AB_n61 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨99, 8⟩, ⟨377, 24⟩, ⟨167, 8⟩, ⟨3049, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_n45 qr_03_AB_n60
private theorem qr_03_AB_nok61 : qr_03_AB_n61.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 13 8 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_nok45 qr_03_AB_nok60
private def qr_03_AB_n62 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨251, 16⟩, ⟨1167, 64⟩, ⟨167, 8⟩, ⟨2835, 128⟩, ⟨163, 256⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AB_n30 qr_03_AB_n61
private theorem qr_03_AB_nok62 : qr_03_AB_n62.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 5 4 = true := MapTree.allAt_node (by decide +kernel) qr_03_AB_nok30 qr_03_AB_nok61

def qrTree_03_AB : MapTree (QrCertSpec × Nat) := qr_03_AB_n62
theorem qrTree_03_AB_ok : qrTree_03_AB.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 5 4 = true := qr_03_AB_nok62

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
