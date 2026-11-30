import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMapTree
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrFast
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk02

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private def qr_02_AA_t0 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨37, 3⟩, ⟨125, 8⟩, ⟨165, 8⟩, ⟨18079, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨295, 24⟩, ⟨83, 4⟩, ⟨13845, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AA_ok0 : qr_02_AA_t0.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 127 128 = true := by decide +kernel
private def qr_02_AA_t1 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨743, 48⟩, ⟨4607, 256⟩, ⟨83, 4⟩, ⟨33805, 1536⟩, ⟨1933, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨595, 48⟩, ⟨377, 24⟩, ⟨83, 4⟩, ⟨4549, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AA_ok1 : qr_02_AA_t1.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 191 128 = true := by decide +kernel
private def qr_02_AA_n2 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨295, 24⟩, ⟨165, 8⟩, ⟨13781, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AA_t0 qr_02_AA_t1
private theorem qr_02_AA_nok2 : qr_02_AA_n2.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 63 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_AA_ok0 qr_02_AA_ok1
private def qr_02_AA_t3 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨593, 48⟩, ⟨165, 8⟩, ⟨13813, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨187, 12⟩, ⟨4639, 256⟩, ⟨83, 4⟩, ⟨33821, 1536⟩, ⟨1949, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AA_ok3 : qr_02_AA_t3.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 159 128 = true := by decide +kernel
private def qr_02_AA_t4 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨589, 48⟩, ⟨745, 48⟩, ⟨83, 4⟩, ⟨18151, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨593, 48⟩, ⟨167, 8⟩, ⟨3485, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AA_ok4 : qr_02_AA_t4.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 223 128 = true := by decide +kernel
private def qr_02_AA_n5 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨187, 12⟩, ⟨4639, 256⟩, ⟨165, 8⟩, ⟨33629, 1536⟩, ⟨1949, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AA_t3 qr_02_AA_t4
private theorem qr_02_AA_nok5 : qr_02_AA_n5.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 95 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_AA_ok3 qr_02_AA_ok4
private def qr_02_AA_n6 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨661, 48⟩, ⟨793, 48⟩, ⟨165, 8⟩, ⟨17479, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AA_n2 qr_02_AA_n5
private theorem qr_02_AA_nok6 : qr_02_AA_n6.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 31 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_AA_nok2 qr_02_AA_nok5
private def qr_02_AA_t7 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨751, 48⟩, ⟨4655, 256⟩, ⟨165, 8⟩, ⟨33629, 1536⟩, ⟨1949, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨295, 24⟩, ⟨249, 16⟩, ⟨83, 4⟩, ⟨18167, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AA_ok7 : qr_02_AA_t7.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 143 128 = true := by decide +kernel
private def qr_02_AA_t8 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨49, 4⟩, ⟨83, 4⟩, ⟨13829, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨187, 12⟩, ⟨1159, 64⟩, ⟨167, 8⟩, ⟨8501, 384⟩, ⟨485, 768⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AA_ok8 : qr_02_AA_t8.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 207 128 = true := by decide +kernel
private def qr_02_AA_n9 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨295, 24⟩, ⟨249, 16⟩, ⟨165, 8⟩, ⟨18071, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AA_t7 qr_02_AA_t8
private theorem qr_02_AA_nok9 : qr_02_AA_n9.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 79 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_AA_ok7 qr_02_AA_ok8
private def qr_02_AA_t10 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨197, 16⟩, ⟨165, 8⟩, ⟨13797, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨587, 48⟩, ⟨743, 48⟩, ⟨83, 4⟩, ⟨18143, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨593, 48⟩, ⟨83, 4⟩, ⟨3469, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨373, 24⟩, ⟨4623, 256⟩, ⟨83, 4⟩, ⟨33805, 1536⟩, ⟨1933, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty))
private theorem qr_02_AA_ok10 : qr_02_AA_t10.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 111 64 = true := by decide +kernel
private def qr_02_AA_n11 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨397, 24⟩, ⟨4623, 256⟩, ⟨165, 8⟩, ⟨32845, 1536⟩, ⟨1165, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 217)) qr_02_AA_n9 qr_02_AA_t10
private theorem qr_02_AA_nok11 : qr_02_AA_n11.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 47 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_AA_nok9 qr_02_AA_ok10
private def qr_02_AA_n12 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨55, 4⟩, ⟨165, 8⟩, ⟨13765, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AA_n6 qr_02_AA_n11
private theorem qr_02_AA_nok12 : qr_02_AA_n12.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 15 16 = true := MapTree.allAt_node (by decide +kernel) qr_02_AA_nok6 qr_02_AA_nok11
private def qr_02_AA_t13 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨37, 3⟩, ⟨165, 8⟩, ⟨13805, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨249, 16⟩, ⟨4631, 256⟩, ⟨83, 4⟩, ⟨11271, 512⟩, ⟨647, 1024⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AA_ok13 : qr_02_AA_t13.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 135 128 = true := by decide +kernel
private def qr_02_AA_t14 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨49, 4⟩, ⟨31, 2⟩, ⟨83, 4⟩, ⟨6049, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨149, 12⟩, ⟨83, 4⟩, ⟨3477, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AA_ok14 : qr_02_AA_t14.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 199 128 = true := by decide +kernel
private def qr_02_AA_n15 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨249, 16⟩, ⟨4631, 256⟩, ⟨165, 8⟩, ⟨11207, 512⟩, ⟨647, 1024⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AA_t13 qr_02_AA_t14
private theorem qr_02_AA_nok15 : qr_02_AA_n15.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 71 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_AA_ok13 qr_02_AA_ok14
private def qr_02_AA_t16 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨197, 16⟩, ⟨749, 48⟩, ⟨165, 8⟩, ⟨6025, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨371, 24⟩, ⟨4599, 256⟩, ⟨83, 4⟩, ⟨33797, 1536⟩, ⟨1925, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨37, 3⟩, ⟨125, 8⟩, ⟨83, 4⟩, ⟨4543, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨11, 2⟩, ⟨589, 48⟩, ⟨83, 4⟩, ⟨13837, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_02_AA_ok16 : qr_02_AA_t16.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 103 64 = true := by decide +kernel
private def qr_02_AA_n17 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨661, 48⟩, ⟨165, 8⟩, ⟨13773, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AA_n15 qr_02_AA_t16
private theorem qr_02_AA_nok17 : qr_02_AA_n17.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 39 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_AA_nok15 qr_02_AA_ok16
private def qr_02_AA_t18 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨593, 48⟩, ⟨751, 48⟩, ⟨165, 8⟩, ⟨18083, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨295, 24⟩, ⟨83, 4⟩, ⟨13853, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AA_ok18 : qr_02_AA_t18.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 151 128 = true := by decide +kernel
private def qr_02_AA_t19 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨745, 48⟩, ⟨4615, 256⟩, ⟨83, 4⟩, ⟨33797, 1536⟩, ⟨1925, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨37, 3⟩, ⟨125, 8⟩, ⟨167, 8⟩, ⟨4567, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AA_ok19 : qr_02_AA_t19.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 215 128 = true := by decide +kernel
private def qr_02_AA_n20 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨295, 24⟩, ⟨165, 8⟩, ⟨13789, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AA_t18 qr_02_AA_t19
private theorem qr_02_AA_nok20 : qr_02_AA_n20.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 87 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_AA_ok18 qr_02_AA_ok19
private def qr_02_AA_t21 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨749, 48⟩, ⟨4647, 256⟩, ⟨165, 8⟩, ⟨33637, 1536⟩, ⟨1957, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨587, 48⟩, ⟨83, 4⟩, ⟨13821, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨251, 16⟩, ⟨1167, 64⟩, ⟨83, 4⟩, ⟨2819, 128⟩, ⟨163, 256⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨589, 48⟩, ⟨373, 24⟩, ⟨83, 4⟩, ⟨18163, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_02_AA_ok21 : qr_02_AA_t21.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 119 64 = true := by decide +kernel
private def qr_02_AA_n22 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨589, 48⟩, ⟨373, 24⟩, ⟨165, 8⟩, ⟨18067, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AA_n20 qr_02_AA_t21
private theorem qr_02_AA_nok22 : qr_02_AA_n22.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 55 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_AA_nok20 qr_02_AA_ok21
private def qr_02_AA_n23 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨793, 48⟩, ⟨4615, 256⟩, ⟨165, 8⟩, ⟨32837, 1536⟩, ⟨1157, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 217)) qr_02_AA_n17 qr_02_AA_n22
private theorem qr_02_AA_nok23 : qr_02_AA_n23.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 23 16 = true := MapTree.allAt_node (by decide +kernel) qr_02_AA_nok17 qr_02_AA_nok22
private def qr_02_AA_n24 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨55, 4⟩, ⟨33, 2⟩, ⟨165, 8⟩, ⟨5825, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AA_n12 qr_02_AA_n23
private theorem qr_02_AA_nok24 : qr_02_AA_n24.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 7 8 = true := MapTree.allAt_node (by decide +kernel) qr_02_AA_nok12 qr_02_AA_nok23
private def qr_02_AA_t25 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨125, 8⟩, ⟨4651, 256⟩, ⟨165, 8⟩, ⟨11211, 512⟩, ⟨651, 1024⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨295, 24⟩, ⟨249, 16⟩, ⟨83, 4⟩, ⟨18161, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AA_ok25 : qr_02_AA_t25.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 131 128 = true := by decide +kernel
private def qr_02_AA_t26 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨49, 4⟩, ⟨83, 4⟩, ⟨13825, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨755, 48⟩, ⟨1171, 64⟩, ⟨83, 4⟩, ⟨8461, 384⟩, ⟨493, 768⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AA_ok26 : qr_02_AA_t26.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 195 128 = true := by decide +kernel
private def qr_02_AA_n27 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨295, 24⟩, ⟨249, 16⟩, ⟨165, 8⟩, ⟨18065, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AA_t25 qr_02_AA_t26
private theorem qr_02_AA_nok27 : qr_02_AA_n27.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 67 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_AA_ok25 qr_02_AA_ok26
private def qr_02_AA_t28 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨197, 16⟩, ⟨165, 8⟩, ⟨13793, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨293, 24⟩, ⟨371, 24⟩, ⟨83, 4⟩, ⟨18145, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨197, 16⟩, ⟨83, 4⟩, ⟨3465, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨745, 48⟩, ⟨4619, 256⟩, ⟨83, 4⟩, ⟨33809, 1536⟩, ⟨1937, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty))
private theorem qr_02_AA_ok28 : qr_02_AA_t28.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 99 64 = true := by decide +kernel
private def qr_02_AA_n29 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨793, 48⟩, ⟨4619, 256⟩, ⟨165, 8⟩, ⟨32849, 1536⟩, ⟨1169, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 217)) qr_02_AA_n27 qr_02_AA_t28
private theorem qr_02_AA_nok29 : qr_02_AA_n29.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 35 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_AA_nok27 qr_02_AA_ok28
private def qr_02_AA_t30 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨37, 3⟩, ⟨165, 8⟩, ⟨13809, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨187, 12⟩, ⟨4635, 256⟩, ⟨83, 4⟩, ⟨33809, 1536⟩, ⟨1937, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AA_ok30 : qr_02_AA_t30.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 147 128 = true := by decide +kernel
private def qr_02_AA_t31 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨49, 4⟩, ⟨31, 2⟩, ⟨83, 4⟩, ⟨6051, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨197, 16⟩, ⟨167, 8⟩, ⟨3481, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AA_ok31 : qr_02_AA_t31.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 211 128 = true := by decide +kernel
private def qr_02_AA_n32 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨187, 12⟩, ⟨4635, 256⟩, ⟨165, 8⟩, ⟨33617, 1536⟩, ⟨1937, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 217)) qr_02_AA_t30 qr_02_AA_t31
private theorem qr_02_AA_nok32 : qr_02_AA_n32.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 83 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_AA_ok30 qr_02_AA_ok31
private def qr_02_AA_t33 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨197, 16⟩, ⟨749, 48⟩, ⟨165, 8⟩, ⟨6027, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨743, 48⟩, ⟨4603, 256⟩, ⟨83, 4⟩, ⟨33793, 1536⟩, ⟨1921, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨593, 48⟩, ⟨47, 3⟩, ⟨83, 4⟩, ⟨4547, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨11, 2⟩, ⟨589, 48⟩, ⟨83, 4⟩, ⟨13841, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_02_AA_ok33 : qr_02_AA_t33.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 115 64 = true := by decide +kernel
private def qr_02_AA_n34 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨589, 48⟩, ⟨165, 8⟩, ⟨13777, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AA_n32 qr_02_AA_t33
private theorem qr_02_AA_nok34 : qr_02_AA_n34.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 51 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_AA_nok32 qr_02_AA_ok33
private def qr_02_AA_n35 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨55, 4⟩, ⟨33, 2⟩, ⟨165, 8⟩, ⟨5827, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AA_n29 qr_02_AA_n34
private theorem qr_02_AA_nok35 : qr_02_AA_n35.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 19 16 = true := MapTree.allAt_node (by decide +kernel) qr_02_AA_nok29 qr_02_AA_nok34
private def qr_02_AA_t36 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨37, 3⟩, ⟨125, 8⟩, ⟨165, 8⟩, ⟨18085, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨295, 24⟩, ⟨83, 4⟩, ⟨13849, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AA_ok36 : qr_02_AA_t36.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 139 128 = true := by decide +kernel
private def qr_02_AA_t37 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨31, 2⟩, ⟨4611, 256⟩, ⟨83, 4⟩, ⟨11267, 512⟩, ⟨643, 1024⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨295, 24⟩, ⟨249, 16⟩, ⟨167, 8⟩, ⟨4565, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AA_ok37 : qr_02_AA_t37.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 203 128 = true := by decide +kernel
private def qr_02_AA_n38 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨295, 24⟩, ⟨165, 8⟩, ⟨13785, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AA_t36 qr_02_AA_t37
private theorem qr_02_AA_nok38 : qr_02_AA_n38.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 75 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_AA_ok36 qr_02_AA_ok37
private def qr_02_AA_t39 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨749, 48⟩, ⟨4643, 256⟩, ⟨165, 8⟩, ⟨33625, 1536⟩, ⟨1945, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨587, 48⟩, ⟨83, 4⟩, ⟨13817, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨125, 8⟩, ⟨1163, 64⟩, ⟨83, 4⟩, ⟨2819, 128⟩, ⟨163, 256⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨589, 48⟩, ⟨373, 24⟩, ⟨83, 4⟩, ⟨18157, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_02_AA_ok39 : qr_02_AA_t39.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 107 64 = true := by decide +kernel
private def qr_02_AA_n40 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨661, 48⟩, ⟨397, 24⟩, ⟨165, 8⟩, ⟨17485, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AA_n38 qr_02_AA_t39
private theorem qr_02_AA_nok40 : qr_02_AA_n40.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 43 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_AA_nok38 qr_02_AA_ok39
private def qr_02_AA_t41 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨751, 48⟩, ⟨4659, 256⟩, ⟨165, 8⟩, ⟨33641, 1536⟩, ⟨1961, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨197, 16⟩, ⟨187, 12⟩, ⟨83, 4⟩, ⟨6055, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AA_ok41 : qr_02_AA_t41.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 155 128 = true := by decide +kernel
private def qr_02_AA_t42 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨49, 4⟩, ⟨83, 4⟩, ⟨13833, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨125, 8⟩, ⟨1163, 64⟩, ⟨167, 8⟩, ⟨2835, 128⟩, ⟨163, 256⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AA_ok42 : qr_02_AA_t42.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 219 128 = true := by decide +kernel
private def qr_02_AA_n43 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨197, 16⟩, ⟨187, 12⟩, ⟨165, 8⟩, ⟨6023, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AA_t41 qr_02_AA_t42
private theorem qr_02_AA_nok43 : qr_02_AA_n43.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 91 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_AA_ok41 qr_02_AA_ok42
private def qr_02_AA_t44 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨37, 3⟩, ⟨165, 8⟩, ⟨13801, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨587, 48⟩, ⟨743, 48⟩, ⟨83, 4⟩, ⟨18149, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨99, 8⟩, ⟨83, 4⟩, ⟨3473, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨373, 24⟩, ⟨4627, 256⟩, ⟨83, 4⟩, ⟨33817, 1536⟩, ⟨1945, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_02_AA_ok44 : qr_02_AA_t44.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 123 64 = true := by decide +kernel
private def qr_02_AA_n45 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨373, 24⟩, ⟨4627, 256⟩, ⟨165, 8⟩, ⟨33625, 1536⟩, ⟨1945, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AA_n43 qr_02_AA_t44
private theorem qr_02_AA_nok45 : qr_02_AA_n45.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 59 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_AA_nok43 qr_02_AA_ok44
private def qr_02_AA_n46 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨661, 48⟩, ⟨165, 8⟩, ⟨13769, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AA_n40 qr_02_AA_n45
private theorem qr_02_AA_nok46 : qr_02_AA_n46.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 27 16 = true := MapTree.allAt_node (by decide +kernel) qr_02_AA_nok40 qr_02_AA_nok45
private def qr_02_AA_n47 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨33, 2⟩, ⟨4611, 256⟩, ⟨165, 8⟩, ⟨10947, 512⟩, ⟨387, 1024⟩, ⟨1, 40⟩, true, true, true⟩, 217)) qr_02_AA_n35 qr_02_AA_n46
private theorem qr_02_AA_nok47 : qr_02_AA_n47.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 11 8 = true := MapTree.allAt_node (by decide +kernel) qr_02_AA_nok35 qr_02_AA_nok46
private def qr_02_AA_n48 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨55, 4⟩, ⟨165, 8⟩, ⟨13761, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AA_n24 qr_02_AA_n47
private theorem qr_02_AA_nok48 : qr_02_AA_n48.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 3 4 = true := MapTree.allAt_node (by decide +kernel) qr_02_AA_nok24 qr_02_AA_nok47

def qrTree_02_AA : MapTree (QrCertSpec × Nat) := qr_02_AA_n48
theorem qrTree_02_AA_ok : qrTree_02_AA.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 3 4 = true := qr_02_AA_nok48

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
