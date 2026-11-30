import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMapTree
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrFast
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk03

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private def qr_03_AA_t0 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨201, 16⟩, ⟨191, 12⟩, ⟨21, 1⟩, ⟨767, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨45, 8⟩, ⟨3249, 256⟩, ⟨85, 4⟩, ⟨7115, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨651, 40⟩, ⟨605, 32⟩, ⟨87, 4⟩, ⟨7381, 320⟩, ⟨421, 640⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_03_AA_ok0 : qr_03_AA_t0.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 127 128 = true := by decide +kernel
private def qr_03_AA_t1 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2553, 160⟩, ⟨2373, 128⟩, ⟨85, 4⟩, ⟨28853, 1280⟩, ⟨1653, 2560⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨51, 4⟩, ⟨775, 48⟩, ⟨43, 2⟩, ⟨49, 2⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok1 : qr_03_AA_t1.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 191 128 = true := by decide +kernel
private def qr_03_AA_n2 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨299, 24⟩, ⟨167, 8⟩, ⟨6995, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_t0 qr_03_AA_t1
private theorem qr_03_AA_nok2 : qr_03_AA_n2.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 63 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_ok0 qr_03_AA_ok1
private def qr_03_AA_t3 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨101, 8⟩, ⟨169, 8⟩, ⟨1767, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨385, 24⟩, ⟨597, 32⟩, ⟨171, 8⟩, ⟨4355, 192⟩, ⟨251, 384⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok3 : qr_03_AA_t3.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 159 128 = true := by decide +kernel
private def qr_03_AA_t4 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2529, 200⟩, ⟨641, 40⟩, ⟨85, 4⟩, ⟨606, 25⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨20513, 1600⟩, ⟨173, 8⟩, ⟨1803, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok4 : qr_03_AA_t4.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 223 128 = true := by decide +kernel
private def qr_03_AA_n5 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨251, 16⟩, ⟨2333, 128⟩, ⟨21, 1⟩, ⟨5701, 256⟩, ⟨325, 512⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_t3 qr_03_AA_t4
private theorem qr_03_AA_nok5 : qr_03_AA_n5.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 95 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_ok3 qr_03_AA_ok4
private def qr_03_AA_n6 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨149, 12⟩, ⟨63, 4⟩, ⟨167, 8⟩, ⟨2287, 96⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_n2 qr_03_AA_n5
private theorem qr_03_AA_nok6 : qr_03_AA_n6.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 31 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_nok2 qr_03_AA_nok5
private def qr_03_AA_t7 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨95, 6⟩, ⟨589, 32⟩, ⟨169, 8⟩, ⟨4303, 192⟩, ⟨247, 384⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨1017, 80⟩, ⟨129, 8⟩, ⟨85, 4⟩, ⟨3883, 160⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok7 : qr_03_AA_t7.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 143 128 = true := by decide +kernel
private def qr_03_AA_t8 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨80793, 6400⟩, ⟨85, 4⟩, ⟨7099, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨781, 48⟩, ⟨605, 32⟩, ⟨43, 2⟩, ⟨4381, 192⟩, ⟨253, 384⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok8 : qr_03_AA_t8.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 207 128 = true := by decide +kernel
private def qr_03_AA_n9 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨595, 48⟩, ⟨47, 3⟩, ⟨21, 1⟩, ⟨1147, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_t7 qr_03_AA_t8
private theorem qr_03_AA_nok9 : qr_03_AA_n9.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 79 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_ok7 qr_03_AA_ok8
private def qr_03_AA_t10 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨201, 16⟩, ⟨191, 12⟩, ⟨85, 4⟩, ⟨775, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨205, 16⟩, ⟨171, 8⟩, ⟨1787, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok10 : qr_03_AA_t10.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 175 128 = true := by decide +kernel
private def qr_03_AA_t11 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2569, 160⟩, ⟨2389, 128⟩, ⟨85, 4⟩, ⟨28869, 1280⟩, ⟨1669, 2560⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨2581, 200⟩, ⟨327, 20⟩, ⟨173, 8⟩, ⟨9869, 400⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok11 : qr_03_AA_t11.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 239 128 = true := by decide +kernel
private def qr_03_AA_n12 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨45, 8⟩, ⟨599, 48⟩, ⟨21, 1⟩, ⟨1751, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_t10 qr_03_AA_t11
private theorem qr_03_AA_nok12 : qr_03_AA_n12.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 111 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_ok10 qr_03_AA_ok11
private def qr_03_AA_n13 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨757, 48⟩, ⟨2349, 128⟩, ⟨167, 8⟩, ⟨17023, 768⟩, ⟨991, 1536⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_n9 qr_03_AA_n12
private theorem qr_03_AA_nok13 : qr_03_AA_n13.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 47 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_nok9 qr_03_AA_nok12
private def qr_03_AA_n14 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨595, 48⟩, ⟨167, 8⟩, ⟨6979, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_n6 qr_03_AA_n13
private theorem qr_03_AA_nok14 : qr_03_AA_n14.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 15 16 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_nok6 qr_03_AA_nok13
private def qr_03_AA_t15 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨599, 48⟩, ⟨169, 8⟩, ⟨1759, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨2577, 160⟩, ⟨2397, 128⟩, ⟨85, 4⟩, ⟨28877, 1280⟩, ⟨1677, 2560⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨2581, 200⟩, ⟨327, 20⟩, ⟨87, 4⟩, ⟨9919, 400⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_03_AA_ok15 : qr_03_AA_t15.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 135 128 = true := by decide +kernel
private def qr_03_AA_t16 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨10089, 800⟩, ⟨639, 40⟩, ⟨85, 4⟩, ⟨38761, 1600⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨205, 16⟩, ⟨43, 2⟩, ⟨1795, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok16 : qr_03_AA_t16.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 199 128 = true := by decide +kernel
private def qr_03_AA_n17 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨253, 16⟩, ⟨2357, 128⟩, ⟨167, 8⟩, ⟨5677, 256⟩, ⟨333, 512⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_t15 qr_03_AA_t16
private theorem qr_03_AA_nok17 : qr_03_AA_n17.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 71 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_ok15 qr_03_AA_ok16
private def qr_03_AA_t18 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨385, 24⟩, ⟨597, 32⟩, ⟨169, 8⟩, ⟨4307, 192⟩, ⟨251, 384⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨305, 24⟩, ⟨129, 8⟩, ⟨171, 8⟩, ⟨1171, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok18 : qr_03_AA_t18.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 167 128 = true := by decide +kernel
private def qr_03_AA_t19 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨81009, 6400⟩, ⟨85, 4⟩, ⟨7107, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨651, 40⟩, ⟨605, 32⟩, ⟨173, 8⟩, ⟨7341, 320⟩, ⟨421, 640⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok19 : qr_03_AA_t19.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 231 128 = true := by decide +kernel
private def qr_03_AA_n20 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨199, 16⟩, ⟨377, 24⟩, ⟨21, 1⟩, ⟨765, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_t18 qr_03_AA_t19
private theorem qr_03_AA_nok20 : qr_03_AA_n20.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 103 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_ok18 qr_03_AA_ok19
private def qr_03_AA_n21 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨149, 12⟩, ⟨167, 8⟩, ⟨6987, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_n17 qr_03_AA_n20
private theorem qr_03_AA_nok21 : qr_03_AA_n21.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 39 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_nok17 qr_03_AA_nok20
private def qr_03_AA_t22 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨201, 16⟩, ⟨191, 12⟩, ⟨169, 8⟩, ⟨771, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨45, 8⟩, ⟨101, 8⟩, ⟨171, 8⟩, ⟨1783, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok22 : qr_03_AA_t22.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 151 128 = true := by decide +kernel
private def qr_03_AA_t23 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2561, 160⟩, ⟨2381, 128⟩, ⟨85, 4⟩, ⟨28861, 1280⟩, ⟨1661, 2560⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨51, 4⟩, ⟨775, 48⟩, ⟨173, 8⟩, ⟨197, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok23 : qr_03_AA_t23.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 215 128 = true := by decide +kernel
private def qr_03_AA_n24 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨45, 8⟩, ⟨149, 12⟩, ⟨21, 1⟩, ⟨6987, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_t22 qr_03_AA_t23
private theorem qr_03_AA_nok24 : qr_03_AA_n24.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 87 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_ok22 qr_03_AA_ok23
private def qr_03_AA_t25 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨80577, 6400⟩, ⟨85, 4⟩, ⟨7091, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨257, 16⟩, ⟨597, 32⟩, ⟨43, 2⟩, ⟨1459, 64⟩, ⟨83, 128⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok25 : qr_03_AA_t25.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 183 128 = true := by decide +kernel
private def qr_03_AA_t26 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨10143, 800⟩, ⟨643, 40⟩, ⟨85, 4⟩, ⟨38807, 1600⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨20729, 1600⟩, ⟨173, 8⟩, ⟨1811, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok26 : qr_03_AA_t26.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 247 128 = true := by decide +kernel
private def qr_03_AA_n27 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨95, 6⟩, ⟨589, 32⟩, ⟨21, 1⟩, ⟨4279, 192⟩, ⟨247, 384⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_t25 qr_03_AA_t26
private theorem qr_03_AA_nok27 : qr_03_AA_n27.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 119 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_ok25 qr_03_AA_ok26
private def qr_03_AA_n28 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨199, 16⟩, ⟨379, 24⟩, ⟨167, 8⟩, ⟨763, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_n24 qr_03_AA_n27
private theorem qr_03_AA_nok28 : qr_03_AA_n28.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 55 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_nok24 qr_03_AA_nok27
private def qr_03_AA_n29 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨755, 48⟩, ⟨2341, 128⟩, ⟨167, 8⟩, ⟨17015, 768⟩, ⟨983, 1536⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_n21 qr_03_AA_n28
private theorem qr_03_AA_nok29 : qr_03_AA_n29.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 23 16 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_nok21 qr_03_AA_nok28
private def qr_03_AA_n30 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨99, 8⟩, ⟨251, 16⟩, ⟨167, 8⟩, ⟨381, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_n14 qr_03_AA_n29
private theorem qr_03_AA_nok30 : qr_03_AA_n30.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 7 8 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_nok14 qr_03_AA_nok29
private def qr_03_AA_t31 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨255, 16⟩, ⟨593, 32⟩, ⟨21, 1⟩, ⟨1427, 64⟩, ⟨83, 128⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨20313, 1600⟩, ⟨161, 10⟩, ⟨85, 4⟩, ⟨77637, 3200⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨23, 4⟩, ⟨20621, 1600⟩, ⟨87, 4⟩, ⟨1815, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_03_AA_ok31 : qr_03_AA_t31.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 131 128 = true := by decide +kernel
private def qr_03_AA_t32 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨16137, 1280⟩, ⟨85, 4⟩, ⟨7095, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨97, 6⟩, ⟨601, 32⟩, ⟨43, 2⟩, ⟨4379, 192⟩, ⟨251, 384⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok32 : qr_03_AA_t32.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 195 128 = true := by decide +kernel
private def qr_03_AA_n33 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨299, 24⟩, ⟨253, 16⟩, ⟨167, 8⟩, ⟨4579, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_t31 qr_03_AA_t32
private theorem qr_03_AA_nok33 : qr_03_AA_n33.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 67 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_ok31 qr_03_AA_ok32
private def qr_03_AA_t34 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨101, 8⟩, ⟨769, 48⟩, ⟨169, 8⟩, ⟨193, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨45, 8⟩, ⟨203, 16⟩, ⟨171, 8⟩, ⟨1787, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok34 : qr_03_AA_t34.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 163 128 = true := by decide +kernel
private def qr_03_AA_t35 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨513, 32⟩, ⟨2385, 128⟩, ⟨85, 4⟩, ⟨5773, 256⟩, ⟨333, 512⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨1027, 80⟩, ⟨65, 4⟩, ⟨173, 8⟩, ⟨3943, 160⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok35 : qr_03_AA_t35.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 227 128 = true := by decide +kernel
private def qr_03_AA_n36 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨45, 8⟩, ⟨199, 16⟩, ⟨21, 1⟩, ⟨6991, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_t34 qr_03_AA_t35
private theorem qr_03_AA_nok36 : qr_03_AA_n36.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 99 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_ok34 qr_03_AA_ok35
private def qr_03_AA_n37 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨63, 4⟩, ⟨2345, 128⟩, ⟨167, 8⟩, ⟨5673, 256⟩, ⟨329, 512⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_n33 qr_03_AA_n36
private theorem qr_03_AA_nok37 : qr_03_AA_n37.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 35 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_nok33 qr_03_AA_nok36
private def qr_03_AA_t38 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨301, 24⟩, ⟨169, 8⟩, ⟨1763, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨255, 16⟩, ⟨593, 32⟩, ⟨171, 8⟩, ⟨1451, 64⟩, ⟨83, 128⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok38 : qr_03_AA_t38.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 147 128 = true := by decide +kernel
private def qr_03_AA_t39 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨4041, 320⟩, ⟨16, 1⟩, ⟨85, 4⟩, ⟨15509, 640⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨103, 8⟩, ⟨43, 2⟩, ⟨1799, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok39 : qr_03_AA_t39.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 211 128 = true := by decide +kernel
private def qr_03_AA_n40 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 3⟩, ⟨2329, 128⟩, ⟨21, 1⟩, ⟨17099, 768⟩, ⟨971, 1536⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_t38 qr_03_AA_t39
private theorem qr_03_AA_nok40 : qr_03_AA_n40.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 83 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_ok38 qr_03_AA_ok39
private def qr_03_AA_t41 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2549, 160⟩, ⟨2369, 128⟩, ⟨85, 4⟩, ⟨28849, 1280⟩, ⟨1649, 2560⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨77, 6⟩, ⟨65, 4⟩, ⟨171, 8⟩, ⟨1171, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok41 : qr_03_AA_t41.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 179 128 = true := by decide +kernel
private def qr_03_AA_t42 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨81117, 6400⟩, ⟨85, 4⟩, ⟨7111, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨131, 8⟩, ⟨609, 32⟩, ⟨173, 8⟩, ⟨1469, 64⟩, ⟨85, 128⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok42 : qr_03_AA_t42.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 243 128 = true := by decide +kernel
private def qr_03_AA_n43 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨25, 2⟩, ⟨253, 16⟩, ⟨21, 1⟩, ⟨383, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_t41 qr_03_AA_t42
private theorem qr_03_AA_nok43 : qr_03_AA_n43.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 115 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_ok41 qr_03_AA_ok42
private def qr_03_AA_n44 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨199, 16⟩, ⟨167, 8⟩, ⟨6991, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_n40 qr_03_AA_n43
private theorem qr_03_AA_nok44 : qr_03_AA_n44.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 51 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_nok40 qr_03_AA_nok43
private def qr_03_AA_n45 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨595, 48⟩, ⟨377, 24⟩, ⟨167, 8⟩, ⟨4573, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_n37 qr_03_AA_n44
private theorem qr_03_AA_nok45 : qr_03_AA_n45.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 19 16 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_nok37 qr_03_AA_nok44
private def qr_03_AA_t46 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨25, 2⟩, ⟨253, 16⟩, ⟨169, 8⟩, ⟨385, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨45, 8⟩, ⟨81333, 6400⟩, ⟨85, 4⟩, ⟨7119, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨131, 8⟩, ⟨609, 32⟩, ⟨87, 4⟩, ⟨1477, 64⟩, ⟨85, 128⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_03_AA_ok46 : qr_03_AA_t46.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 139 128 = true := by decide +kernel
private def qr_03_AA_t47 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2557, 160⟩, ⟨2377, 128⟩, ⟨85, 4⟩, ⟨28857, 1280⟩, ⟨1657, 2560⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨77, 6⟩, ⟨65, 4⟩, ⟨43, 2⟩, ⟨1177, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok47 : qr_03_AA_t47.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 203 128 = true := by decide +kernel
private def qr_03_AA_n48 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨45, 8⟩, ⟨601, 48⟩, ⟨167, 8⟩, ⟨6983, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_t46 qr_03_AA_t47
private theorem qr_03_AA_nok48 : qr_03_AA_n48.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 75 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_ok46 qr_03_AA_ok47
private def qr_03_AA_t49 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨301, 24⟩, ⟨85, 4⟩, ⟨1771, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨97, 6⟩, ⟨601, 32⟩, ⟨171, 8⟩, ⟨4355, 192⟩, ⟨251, 384⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok49 : qr_03_AA_t49.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 171 128 = true := by decide +kernel
private def qr_03_AA_t50 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨20259, 1600⟩, ⟨321, 20⟩, ⟨85, 4⟩, ⟨77591, 3200⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨20621, 1600⟩, ⟨173, 8⟩, ⟨1807, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok50 : qr_03_AA_t50.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 235 128 = true := by decide +kernel
private def qr_03_AA_n51 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨63, 4⟩, ⟨585, 32⟩, ⟨21, 1⟩, ⟨1425, 64⟩, ⟨81, 128⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_t49 qr_03_AA_t50
private theorem qr_03_AA_nok51 : qr_03_AA_n51.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 107 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_ok49 qr_03_AA_ok50
private def qr_03_AA_n52 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨149, 12⟩, ⟨757, 48⟩, ⟨167, 8⟩, ⟨4577, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_n48 qr_03_AA_n51
private theorem qr_03_AA_nok52 : qr_03_AA_n52.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 43 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_nok48 qr_03_AA_nok51
private def qr_03_AA_t53 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨255, 16⟩, ⟨593, 32⟩, ⟨169, 8⟩, ⟨1435, 64⟩, ⟨83, 128⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨101, 8⟩, ⟨769, 48⟩, ⟨171, 8⟩, ⟨195, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok53 : qr_03_AA_t53.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 155 128 = true := by decide +kernel
private def qr_03_AA_t54 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨80901, 6400⟩, ⟨85, 4⟩, ⟨7103, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨647, 40⟩, ⟨601, 32⟩, ⟨173, 8⟩, ⟨7337, 320⟩, ⟨417, 640⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok54 : qr_03_AA_t54.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 219 128 = true := by decide +kernel
private def qr_03_AA_n55 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨149, 12⟩, ⟨251, 16⟩, ⟨21, 1⟩, ⟨4589, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_t53 qr_03_AA_t54
private theorem qr_03_AA_nok55 : qr_03_AA_n55.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 91 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_ok53 qr_03_AA_ok54
private def qr_03_AA_t56 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨20151, 1600⟩, ⟨319, 20⟩, ⟨85, 4⟩, ⟨77499, 3200⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨51, 4⟩, ⟨43, 2⟩, ⟨1791, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok56 : qr_03_AA_t56.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 187 128 = true := by decide +kernel
private def qr_03_AA_t57 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2573, 160⟩, ⟨2393, 128⟩, ⟨85, 4⟩, ⟨28873, 1280⟩, ⟨1673, 2560⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨1027, 80⟩, ⟨65, 4⟩, ⟨87, 4⟩, ⟨3963, 160⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_AA_ok57 : qr_03_AA_t57.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 251 128 = true := by decide +kernel
private def qr_03_AA_n58 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨45, 8⟩, ⟨301, 24⟩, ⟨21, 1⟩, ⟨1755, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_t56 qr_03_AA_t57
private theorem qr_03_AA_nok58 : qr_03_AA_n58.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 123 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_ok56 qr_03_AA_ok57
private def qr_03_AA_n59 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨379, 24⟩, ⟨2353, 128⟩, ⟨167, 8⟩, ⟨17027, 768⟩, ⟨995, 1536⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_n55 qr_03_AA_n58
private theorem qr_03_AA_nok59 : qr_03_AA_n59.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 59 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_nok55 qr_03_AA_nok58
private def qr_03_AA_n60 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨595, 48⟩, ⟨167, 8⟩, ⟨6983, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_n52 qr_03_AA_n59
private theorem qr_03_AA_nok60 : qr_03_AA_n60.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 27 16 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_nok52 qr_03_AA_nok59
private def qr_03_AA_n61 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨251, 16⟩, ⟨2337, 128⟩, ⟨167, 8⟩, ⟨5673, 256⟩, ⟨329, 512⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_n45 qr_03_AA_n60
private theorem qr_03_AA_nok61 : qr_03_AA_n61.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 11 8 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_nok45 qr_03_AA_nok60
private def qr_03_AA_n62 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨99, 8⟩, ⟨167, 8⟩, ⟨3487, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_AA_n30 qr_03_AA_n61
private theorem qr_03_AA_nok62 : qr_03_AA_n62.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 3 4 = true := MapTree.allAt_node (by decide +kernel) qr_03_AA_nok30 qr_03_AA_nok61

def qrTree_03_AA : MapTree (QrCertSpec × Nat) := qr_03_AA_n62
theorem qrTree_03_AA_ok : qrTree_03_AA.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 3 4 = true := qr_03_AA_nok62

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
