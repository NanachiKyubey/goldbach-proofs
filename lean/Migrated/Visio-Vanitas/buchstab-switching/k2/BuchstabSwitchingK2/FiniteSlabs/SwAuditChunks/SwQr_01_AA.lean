import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMapTree
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrFast
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk01

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private def qr_01_AA_t0 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨203, 16⟩, ⟨109, 8⟩, ⟨259, 16⟩, ⟨533, 32⟩, ⟨15, 64⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨5, 1⟩, ⟨151, 12⟩, ⟨147, 8⟩, ⟨193, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨197, 12⟩, ⟨573, 32⟩, ⟨41, 2⟩, ⟨4079, 192⟩, ⟨143, 384⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty))
private theorem qr_01_AA_ok0 : qr_01_AA_t0.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 127 128 = true := by decide +kernel
private def qr_01_AA_t1 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨61, 8⟩, ⟨645, 64⟩, ⟨139, 8⟩, ⟨333, 16⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨55, 4⟩, ⟨33, 2⟩, ⟨81, 4⟩, ⟨179, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AA_ok1 : qr_01_AA_t1.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 191 128 = true := by decide +kernel
private def qr_01_AA_n2 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨437, 64⟩, ⟨289, 32⟩, ⟨125, 8⟩, ⟨2395, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_t0 qr_01_AA_t1
private theorem qr_01_AA_nok2 : qr_01_AA_n2.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 63 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_ok0 qr_01_AA_ok1
private def qr_01_AA_t3 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨835, 64⟩, ⟨14, 1⟩, ⟨67, 4⟩, ⟨2205, 128⟩, ⟨61, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨379, 24⟩, ⟨69, 4⟩, ⟨77, 4⟩, ⟨959, 48⟩, ⟨35, 96⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AA_ok3 : qr_01_AA_t3.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 159 128 = true := by decide +kernel
private def qr_01_AA_t4 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨12, 1⟩, ⟨173, 12⟩, ⟨141, 8⟩, ⟨39, 2⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨219, 16⟩, ⟨163, 8⟩, ⟨3403, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AA_ok4 : qr_01_AA_t4.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 223 128 = true := by decide +kernel
private def qr_01_AA_n5 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨709, 64⟩, ⟨783, 64⟩, ⟨127, 8⟩, ⟨2163, 128⟩, ⟨131, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_t3 qr_01_AA_t4
private theorem qr_01_AA_nok5 : qr_01_AA_n5.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 95 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_ok3 qr_01_AA_ok4
private def qr_01_AA_n6 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨95, 8⟩, ⟨51, 4⟩, ⟨123, 8⟩, ⟨253, 16⟩, ⟨7, 32⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_n2 qr_01_AA_n5
private theorem qr_01_AA_nok6 : qr_01_AA_n6.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 31 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_nok2 qr_01_AA_nok5
private def qr_01_AA_t7 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨371, 32⟩, ⟨205, 16⟩, ⟨33, 2⟩, ⟨1125, 64⟩, ⟨69, 128⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨307, 24⟩, ⟨737, 48⟩, ⟨151, 8⟩, ⟨1001, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨11, 2⟩, ⟨331, 24⟩, ⟨41, 2⟩, ⟨1715, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_01_AA_ok7 : qr_01_AA_t7.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 143 128 = true := by decide +kernel
private def qr_01_AA_t8 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨41, 4⟩, ⟨199, 16⟩, ⟨141, 8⟩, ⟨159, 8⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨49, 3⟩, ⟨1141, 64⟩, ⟨163, 8⟩, ⟨8111, 384⟩, ⟨287, 768⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AA_ok8 : qr_01_AA_t8.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 207 128 = true := by decide +kernel
private def qr_01_AA_n9 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨97, 8⟩, ⟨13, 1⟩, ⟨63, 4⟩, ⟨259, 16⟩, ⟨7, 32⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_t7 qr_01_AA_t8
private theorem qr_01_AA_nok9 : qr_01_AA_n9.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 79 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_ok7 qr_01_AA_ok8
private def qr_01_AA_t10 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨37, 8⟩, ⟨15, 2⟩, ⟨137, 8⟩, ⟨351, 16⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨43, 8⟩, ⟨325, 24⟩, ⟨79, 4⟩, ⟨415, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AA_ok10 : qr_01_AA_t10.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 175 128 = true := by decide +kernel
private def qr_01_AA_t11 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨293, 24⟩, ⟨703, 48⟩, ⟨18, 1⟩, ⟨955, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨55, 4⟩, ⟨33, 2⟩, ⟨163, 8⟩, ⟨45, 2⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AA_ok11 : qr_01_AA_t11.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 239 128 = true := by decide +kernel
private def qr_01_AA_n12 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨225, 32⟩, ⟨595, 64⟩, ⟨257, 16⟩, ⟨1231, 64⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_t10 qr_01_AA_t11
private theorem qr_01_AA_nok12 : qr_01_AA_n12.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 111 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_ok10 qr_01_AA_ok11
private def qr_01_AA_n13 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨87, 8⟩, ⟨12, 1⟩, ⟨31, 2⟩, ⟨33, 2⟩, ⟨1, 2⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_n9 qr_01_AA_n12
private theorem qr_01_AA_nok13 : qr_01_AA_n13.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 47 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_nok9 qr_01_AA_nok12
private def qr_01_AA_n14 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨567, 64⟩, ⟨689, 64⟩, ⟨61, 4⟩, ⟨2201, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_n6 qr_01_AA_n13
private theorem qr_01_AA_nok14 : qr_01_AA_n14.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 15 16 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_nok6 qr_01_AA_nok13
private def qr_01_AA_t15 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨231, 32⟩, ⟨611, 64⟩, ⟨131, 8⟩, ⟨1257, 64⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨725, 48⟩, ⟨33, 2⟩, ⟨149, 8⟩, ⟨1855, 96⟩, ⟨67, 192⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨55, 4⟩, ⟨33, 2⟩, ⟨41, 2⟩, ⟨181, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_01_AA_ok15 : qr_01_AA_t15.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 135 128 = true := by decide +kernel
private def qr_01_AA_t16 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨109, 8⟩, ⟨117, 8⟩, ⟨279, 16⟩, ⟨287, 16⟩, ⟨1, 4⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨653, 48⟩, ⟨163, 8⟩, ⟨3395, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AA_ok16 : qr_01_AA_t16.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 199 128 = true := by decide +kernel
private def qr_01_AA_n17 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨351, 32⟩, ⟨775, 64⟩, ⟨251, 16⟩, ⟨1069, 64⟩, ⟨65, 128⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_t15 qr_01_AA_t16
private theorem qr_01_AA_nok17 : qr_01_AA_n17.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 71 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_ok15 qr_01_AA_ok16
private def qr_01_AA_t18 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨157, 16⟩, ⟨763, 64⟩, ⟨271, 16⟩, ⟨611, 32⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨40, 3⟩, ⟨769, 48⟩, ⟨39, 2⟩, ⟨259, 12⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AA_ok18 : qr_01_AA_t18.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 167 128 = true := by decide +kernel
private def qr_01_AA_t19 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨73, 6⟩, ⟨703, 48⟩, ⟨71, 4⟩, ⟨59, 3⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨395, 24⟩, ⟨1149, 64⟩, ⟨163, 8⟩, ⟨8111, 384⟩, ⟨287, 768⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AA_ok19 : qr_01_AA_t19.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 231 128 = true := by decide +kernel
private def qr_01_AA_n20 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨395, 32⟩, ⟨53, 4⟩, ⟨127, 8⟩, ⟨1045, 64⟩, ⟨29, 128⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_t18 qr_01_AA_t19
private theorem qr_01_AA_nok20 : qr_01_AA_n20.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 103 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_ok18 qr_01_AA_ok19
private def qr_01_AA_n21 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨217, 32⟩, ⟨573, 64⟩, ⟨247, 16⟩, ⟨1183, 64⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_n17 qr_01_AA_n20
private theorem qr_01_AA_nok21 : qr_01_AA_n21.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 39 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_nok17 qr_01_AA_nok20
private def qr_01_AA_t22 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨235, 32⟩, ⟨311, 32⟩, ⟨133, 8⟩, ⟨1277, 64⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨41, 8⟩, ⟨311, 24⟩, ⟨153, 8⟩, ⟨401, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨133, 8⟩, ⟨581, 32⟩, ⟨41, 2⟩, ⟨1361, 64⟩, ⟨49, 128⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty))
private theorem qr_01_AA_ok22 : qr_01_AA_t22.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 151 128 = true := by decide +kernel
private def qr_01_AA_t23 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨283, 24⟩, ⟨227, 16⟩, ⟨35, 2⟩, ⟨929, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨41, 3⟩, ⟨131, 8⟩, ⟨163, 8⟩, ⟨1079, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AA_ok23 : qr_01_AA_t23.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 215 128 = true := by decide +kernel
private def qr_01_AA_n24 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨221, 32⟩, ⟨73, 8⟩, ⟨253, 16⟩, ⟨1211, 64⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_t22 qr_01_AA_t23
private theorem qr_01_AA_nok24 : qr_01_AA_n24.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 87 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_ok22 qr_01_AA_ok23
private def qr_01_AA_t25 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨97, 8⟩, ⟨857, 64⟩, ⟨275, 16⟩, ⟨293, 16⟩, ⟨9, 16⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨65, 4⟩, ⟨71, 4⟩, ⟨20, 1⟩, ⟨83, 4⟩, ⟨3, 8⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AA_ok25 : qr_01_AA_t25.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 183 128 = true := by decide +kernel
private def qr_01_AA_t26 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨99, 8⟩, ⟨119, 8⟩, ⟨145, 8⟩, ⟨321, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨331, 24⟩, ⟨163, 8⟩, ⟨1707, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AA_ok26 : qr_01_AA_t26.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 247 128 = true := by decide +kernel
private def qr_01_AA_n27 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨91, 8⟩, ⟨805, 64⟩, ⟨129, 8⟩, ⟨275, 16⟩, ⟨17, 32⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_t25 qr_01_AA_t26
private theorem qr_01_AA_nok27 : qr_01_AA_n27.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 119 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_ok25 qr_01_AA_ok26
private def qr_01_AA_n28 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨12, 1⟩, ⟨103, 8⟩, ⟨249, 16⟩, ⟨16, 1⟩, ⟨7, 32⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_n24 qr_01_AA_n27
private theorem qr_01_AA_nok28 : qr_01_AA_n28.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 55 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_nok24 qr_01_AA_nok27
private def qr_01_AA_n29 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨689, 64⟩, ⟨95, 8⟩, ⟨245, 16⟩, ⟨2087, 128⟩, ⟨127, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_n21 qr_01_AA_n28
private theorem qr_01_AA_nok29 : qr_01_AA_n29.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 23 16 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_nok21 qr_01_AA_nok28
private def qr_01_AA_n30 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨427, 64⟩, ⟨563, 64⟩, ⟨61, 4⟩, ⟨2333, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_n14 qr_01_AA_n29
private theorem qr_01_AA_nok30 : qr_01_AA_n30.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 7 8 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_nok14 qr_01_AA_nok29
private def qr_01_AA_t31 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨735, 64⟩, ⟨203, 16⟩, ⟨261, 16⟩, ⟨2225, 128⟩, ⟨137, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨151, 12⟩, ⟨725, 48⟩, ⟨37, 2⟩, ⟨491, 24⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨11, 2⟩, ⟨659, 48⟩, ⟨41, 2⟩, ⟨1711, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_01_AA_ok31 : qr_01_AA_t31.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 131 128 = true := by decide +kernel
private def qr_01_AA_t32 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨75, 16⟩, ⟨245, 32⟩, ⟨279, 16⟩, ⟨717, 32⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨391, 24⟩, ⟨1137, 64⟩, ⟨163, 8⟩, ⟨8107, 384⟩, ⟨283, 768⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AA_ok32 : qr_01_AA_t32.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 195 128 = true := by decide +kernel
private def qr_01_AA_n33 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨775, 64⟩, ⟨13, 1⟩, ⟨125, 8⟩, ⟨2057, 128⟩, ⟨57, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_t31 qr_01_AA_t32
private theorem qr_01_AA_nok33 : qr_01_AA_n33.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 67 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_ok31 qr_01_AA_ok32
private def qr_01_AA_t34 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨381, 32⟩, ⟨421, 32⟩, ⟨269, 16⟩, ⟨1147, 64⟩, ⟨71, 128⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨21, 4⟩, ⟨79, 6⟩, ⟨39, 2⟩, ⟨51, 2⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AA_ok34 : qr_01_AA_t34.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 163 128 = true := by decide +kernel
private def qr_01_AA_t35 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨12, 1⟩, ⟨173, 12⟩, ⟨71, 4⟩, ⟨157, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨329, 24⟩, ⟨263, 16⟩, ⟨163, 8⟩, ⟨2159, 96⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AA_ok35 : qr_01_AA_t35.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 227 128 = true := by decide +kernel
private def qr_01_AA_n36 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨111, 16⟩, ⟨147, 16⟩, ⟨127, 8⟩, ⟨609, 32⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_t34 qr_01_AA_t35
private theorem qr_01_AA_nok36 : qr_01_AA_n36.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 99 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_ok34 qr_01_AA_ok35
private def qr_01_AA_n37 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨689, 64⟩, ⟨95, 8⟩, ⟨247, 16⟩, ⟨2103, 128⟩, ⟨127, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_n33 qr_01_AA_n36
private theorem qr_01_AA_nok37 : qr_01_AA_n37.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 35 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_nok33 qr_01_AA_nok36
private def qr_01_AA_t38 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨77, 8⟩, ⟨749, 64⟩, ⟨265, 16⟩, ⟨299, 16⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨249, 16⟩, ⟨17, 1⟩, ⟨151, 8⟩, ⟨627, 32⟩, ⟨23, 64⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨221, 16⟩, ⟨797, 48⟩, ⟨41, 2⟩, ⟨725, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_01_AA_ok38 : qr_01_AA_t38.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 147 128 = true := by decide +kernel
private def qr_01_AA_t39 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨283, 24⟩, ⟨227, 16⟩, ⟨139, 8⟩, ⟨923, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨655, 48⟩, ⟨163, 8⟩, ⟨3399, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AA_ok39 : qr_01_AA_t39.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 211 128 = true := by decide +kernel
private def qr_01_AA_n40 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨709, 64⟩, ⟨783, 64⟩, ⟨63, 4⟩, ⟨2147, 128⟩, ⟨131, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_t38 qr_01_AA_t39
private theorem qr_01_AA_nok40 : qr_01_AA_n40.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 83 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_ok38 qr_01_AA_ok39
private def qr_01_AA_t41 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨425, 32⟩, ⟨57, 4⟩, ⟨137, 8⟩, ⟨1127, 64⟩, ⟨31, 128⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨325, 24⟩, ⟨65, 4⟩, ⟨159, 8⟩, ⟨1055, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AA_ok41 : qr_01_AA_t41.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 179 128 = true := by decide +kernel
private def qr_01_AA_t42 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨99, 8⟩, ⟨119, 8⟩, ⟨18, 1⟩, ⟨319, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨793, 48⟩, ⟨577, 32⟩, ⟨163, 8⟩, ⟨4057, 192⟩, ⟨145, 384⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AA_ok42 : qr_01_AA_t42.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 243 128 = true := by decide +kernel
private def qr_01_AA_n43 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨399, 32⟩, ⟨107, 8⟩, ⟨257, 16⟩, ⟨1057, 64⟩, ⟨29, 128⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_t41 qr_01_AA_t42
private theorem qr_01_AA_nok43 : qr_01_AA_n43.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 115 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_ok41 qr_01_AA_ok42
private def qr_01_AA_n44 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨217, 32⟩, ⟨573, 64⟩, ⟨249, 16⟩, ⟨1191, 64⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_n40 qr_01_AA_n43
private theorem qr_01_AA_nok44 : qr_01_AA_n44.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 51 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_nok40 qr_01_AA_nok43
private def qr_01_AA_n45 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨95, 8⟩, ⟨51, 4⟩, ⟨61, 4⟩, ⟨251, 16⟩, ⟨7, 32⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_n37 qr_01_AA_n44
private theorem qr_01_AA_nok45 : qr_01_AA_n45.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 19 16 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_nok37 qr_01_AA_nok44
private def qr_01_AA_t46 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨205, 16⟩, ⟨55, 4⟩, ⟨131, 8⟩, ⟨539, 32⟩, ⟨15, 64⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨5, 1⟩, ⟨51, 4⟩, ⟨75, 4⟩, ⟨197, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨793, 48⟩, ⟨577, 32⟩, ⟨41, 2⟩, ⟨4081, 192⟩, ⟨145, 384⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty))
private theorem qr_01_AA_ok46 : qr_01_AA_t46.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 139 128 = true := by decide +kernel
private def qr_01_AA_t47 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨395, 32⟩, ⟨109, 8⟩, ⟨281, 16⟩, ⟨1197, 64⟩, ⟨73, 128⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨109, 8⟩, ⟨49, 3⟩, ⟨163, 8⟩, ⟨719, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AA_ok47 : qr_01_AA_t47.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 203 128 = true := by decide +kernel
private def qr_01_AA_n48 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨55, 8⟩, ⟨145, 16⟩, ⟨63, 4⟩, ⟨301, 16⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_t46 qr_01_AA_t47
private theorem qr_01_AA_nok48 : qr_01_AA_n48.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 75 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_ok46 qr_01_AA_ok47
private def qr_01_AA_t49 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨239, 32⟩, ⟨633, 64⟩, ⟨17, 1⟩, ⟨1305, 64⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨769, 48⟩, ⟨35, 2⟩, ⟨157, 8⟩, ⟨1955, 96⟩, ⟨71, 192⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AA_ok49 : qr_01_AA_t49.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 171 128 = true := by decide +kernel
private def qr_01_AA_t50 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨73, 6⟩, ⟨703, 48⟩, ⟨143, 8⟩, ⟨475, 24⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨659, 48⟩, ⟨163, 8⟩, ⟨3407, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AA_ok50 : qr_01_AA_t50.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 235 128 = true := by decide +kernel
private def qr_01_AA_n51 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨361, 32⟩, ⟨399, 32⟩, ⟨255, 16⟩, ⟨1087, 64⟩, ⟨67, 128⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_t49 qr_01_AA_t50
private theorem qr_01_AA_nok51 : qr_01_AA_n51.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 107 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_ok49 qr_01_AA_ok50
private def qr_01_AA_n52 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨12, 1⟩, ⟨103, 8⟩, ⟨247, 16⟩, ⟨127, 8⟩, ⟨7, 32⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_n48 qr_01_AA_n51
private theorem qr_01_AA_nok52 : qr_01_AA_n52.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 43 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_nok48 qr_01_AA_nok51
private def qr_01_AA_t53 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨9, 2⟩, ⟨235, 32⟩, ⟨67, 4⟩, ⟨43, 2⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨311, 24⟩, ⟨249, 16⟩, ⟨77, 4⟩, ⟨1021, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨11, 2⟩, ⟨659, 48⟩, ⟨165, 8⟩, ⟨1719, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_01_AA_ok53 : qr_01_AA_t53.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 155 128 = true := by decide +kernel
private def qr_01_AA_t54 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨12, 1⟩, ⟨173, 12⟩, ⟨35, 2⟩, ⟨155, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨787, 48⟩, ⟨1145, 64⟩, ⟨163, 8⟩, ⟨8111, 384⟩, ⟨287, 768⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AA_ok54 : qr_01_AA_t54.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 219 128 = true := by decide +kernel
private def qr_01_AA_n55 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨783, 64⟩, ⟨105, 8⟩, ⟨253, 16⟩, ⟨2081, 128⟩, ⟨57, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_t53 qr_01_AA_t54
private theorem qr_01_AA_nok55 : qr_01_AA_n55.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 91 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_ok53 qr_01_AA_ok54
private def qr_01_AA_t56 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨643, 64⟩, ⟨391, 32⟩, ⟨69, 4⟩, ⟨2493, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨43, 8⟩, ⟨219, 16⟩, ⟨161, 8⟩, ⟨423, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AA_ok56 : qr_01_AA_t56.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 187 128 = true := by decide +kernel
private def qr_01_AA_t57 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨119, 8⟩, ⟨65, 4⟩, ⟨73, 4⟩, ⟨303, 16⟩, ⟨11, 32⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨41, 3⟩, ⟨131, 8⟩, ⟨41, 2⟩, ⟨1085, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AA_ok57 : qr_01_AA_t57.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 251 128 = true := by decide +kernel
private def qr_01_AA_n58 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨457, 64⟩, ⟨605, 64⟩, ⟨259, 16⟩, ⟨2487, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_t56 qr_01_AA_t57
private theorem qr_01_AA_nok58 : qr_01_AA_n58.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 123 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_ok56 qr_01_AA_ok57
private def qr_01_AA_n59 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨351, 32⟩, ⟨775, 64⟩, ⟨249, 16⟩, ⟨1061, 64⟩, ⟨65, 128⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_n55 qr_01_AA_n58
private theorem qr_01_AA_nok59 : qr_01_AA_n59.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 59 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_nok55 qr_01_AA_nok58
private def qr_01_AA_n60 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨429, 64⟩, ⟨567, 64⟩, ⟨123, 8⟩, ⟨2355, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_n52 qr_01_AA_n59
private theorem qr_01_AA_nok60 : qr_01_AA_n60.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 27 16 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_nok52 qr_01_AA_nok59
private def qr_01_AA_n61 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨753, 64⟩, ⟨101, 8⟩, ⟨61, 4⟩, ⟨2007, 128⟩, ⟨55, 256⟩, ⟨1, 100⟩, true, false, false⟩, 25)) qr_01_AA_n45 qr_01_AA_n60
private theorem qr_01_AA_nok61 : qr_01_AA_n61.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 11 8 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_nok45 qr_01_AA_nok60
private def qr_01_AA_n62 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨681, 64⟩, ⟨753, 64⟩, ⟨243, 16⟩, ⟨2071, 128⟩, ⟨127, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AA_n30 qr_01_AA_n61
private theorem qr_01_AA_nok62 : qr_01_AA_n62.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 3 4 = true := MapTree.allAt_node (by decide +kernel) qr_01_AA_nok30 qr_01_AA_nok61

def qrTree_01_AA : MapTree (QrCertSpec × Nat) := qr_01_AA_n62
theorem qrTree_01_AA_ok : qrTree_01_AA.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 3 4 = true := qr_01_AA_nok62

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
