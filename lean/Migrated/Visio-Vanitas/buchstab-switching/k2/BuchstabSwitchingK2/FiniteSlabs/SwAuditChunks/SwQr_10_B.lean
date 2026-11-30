import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMapTree
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrFast
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private def qr_10_B_t0 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨553, 20⟩, ⟨129, 4⟩, ⟨67, 2⟩, ⟨179, 5⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨709, 32⟩, ⟨113, 4⟩, ⟨69, 2⟩, ⟨2553, 64⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok0 : qr_10_B_t0.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 128 128 = true := by decide +kernel
private def qr_10_B_t1 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨75, 8⟩, ⟨2193, 100⟩, ⟨34, 1⟩, ⟨365, 8⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨1149, 40⟩, ⟨67, 2⟩, ⟨35, 1⟩, ⟨2991, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok1 : qr_10_B_t1.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 192 128 = true := by decide +kernel
private def qr_10_B_n2 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨17047, 800⟩, ⟨1087, 40⟩, ⟨265, 8⟩, ⟨61303, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_t0 qr_10_B_t1
private theorem qr_10_B_nok2 : qr_10_B_n2.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 64 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok0 qr_10_B_ok1
private def qr_10_B_t3 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨17463, 800⟩, ⟨1113, 40⟩, ⟨135, 4⟩, ⟨62487, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨77, 8⟩, ⟨4463, 200⟩, ⟨139, 4⟩, ⟨93, 2⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok3 : qr_10_B_t3.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 160 128 = true := by decide +kernel
private def qr_10_B_t4 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨281, 10⟩, ⟨131, 4⟩, ⟨137, 4⟩, ⟨1463, 40⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) MapTree.empty MapTree.empty)
private theorem qr_10_B_ok4 : qr_10_B_t4.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 224 128 = true := by decide +kernel
private def qr_10_B_n5 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨37, 4⟩, ⟨8587, 400⟩, ⟨267, 8⟩, ⟨715, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_t3 qr_10_B_t4
private theorem qr_10_B_nok5 : qr_10_B_n5.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 96 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok3 qr_10_B_ok4
private def qr_10_B_n6 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨269, 10⟩, ⟨251, 8⟩, ⟨261, 8⟩, ⟨2789, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_B_n2 qr_10_B_n5
private theorem qr_10_B_nok6 : qr_10_B_n6.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 32 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok2 qr_10_B_nok5
private def qr_10_B_t7 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨37, 4⟩, ⟨8641, 400⟩, ⟨135, 4⟩, ⟨723, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨283, 10⟩, ⟨33, 1⟩, ⟨277, 8⟩, ⟨1479, 40⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok7 : qr_10_B_t7.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 144 128 = true := by decide +kernel
private def qr_10_B_t8 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨17571, 800⟩, ⟨1121, 40⟩, ⟨273, 8⟩, ⟨63179, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨39, 4⟩, ⟨2271, 100⟩, ⟨141, 4⟩, ⟨189, 4⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok8 : qr_10_B_t8.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 208 128 = true := by decide +kernel
private def qr_10_B_n9 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨1089, 40⟩, ⟨127, 4⟩, ⟨133, 4⟩, ⟨2841, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_B_t7 qr_10_B_t8
private theorem qr_10_B_nok9 : qr_10_B_n9.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 80 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok7 qr_10_B_ok8
private def qr_10_B_t10 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨223, 8⟩, ⟨65, 2⟩, ⟨271, 8⟩, ⟨579, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨17987, 800⟩, ⟨1147, 40⟩, ⟨139, 4⟩, ⟨64363, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok10 : qr_10_B_t10.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 176 128 = true := by decide +kernel
private def qr_10_B_t11 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨19, 2⟩, ⟨8849, 400⟩, ⟨275, 8⟩, ⟨737, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_B_ok11 : qr_10_B_t11.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 240 128 = true := by decide +kernel
private def qr_10_B_n12 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨17201, 800⟩, ⟨137, 5⟩, ⟨67, 2⟩, ⟨61949, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_t10 qr_10_B_t11
private theorem qr_10_B_nok12 : qr_10_B_n12.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 112 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok10 qr_10_B_ok11
private def qr_10_B_n13 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨73, 8⟩, ⟨851, 40⟩, ⟨263, 8⟩, ⟨353, 8⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_n9 qr_10_B_n12
private theorem qr_10_B_nok13 : qr_10_B_n13.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 48 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok9 qr_10_B_nok12
private def qr_10_B_n14 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨522, 25⟩, ⟨133, 5⟩, ⟨65, 2⟩, ⟨939, 25⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_n6 qr_10_B_n13
private theorem qr_10_B_nok14 : qr_10_B_n14.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 16 16 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok6 qr_10_B_nok13
private def qr_10_B_t15 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨17309, 800⟩, ⟨138, 5⟩, ⟨269, 8⟩, ⟨62241, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨19, 2⟩, ⟨8903, 400⟩, ⟨69, 2⟩, ⟨741, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok15 : qr_10_B_t15.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 136 128 = true := by decide +kernel
private def qr_10_B_t16 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨223, 8⟩, ⟨65, 2⟩, ⟨273, 8⟩, ⟨583, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨9057, 400⟩, ⟨577, 20⟩, ⟨281, 8⟩, ⟨32493, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok16 : qr_10_B_t16.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 200 128 = true := by decide +kernel
private def qr_10_B_n17 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨73, 8⟩, ⟨2141, 100⟩, ⟨265, 8⟩, ⟨89, 2⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_t15 qr_10_B_t16
private theorem qr_10_B_nok17 : qr_10_B_n17.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 72 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok15 qr_10_B_ok16
private def qr_10_B_t18 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨75, 8⟩, ⟨4359, 200⟩, ⟨271, 8⟩, ⟨363, 8⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨1141, 40⟩, ⟨133, 4⟩, ⟨139, 4⟩, ⟨2969, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok18 : qr_10_B_t18.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 168 128 = true := by decide +kernel
private def qr_10_B_t19 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨709, 32⟩, ⟨113, 4⟩, ⟨137, 4⟩, ⟨2537, 64⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_B_ok19 : qr_10_B_t19.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 232 128 = true := by decide +kernel
private def qr_10_B_n20 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨549, 20⟩, ⟨32, 1⟩, ⟨267, 8⟩, ⟨713, 20⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_B_t18 qr_10_B_t19
private theorem qr_10_B_nok20 : qr_10_B_n20.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 104 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok18 qr_10_B_ok19
private def qr_10_B_n21 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨423, 20⟩, ⟨27, 1⟩, ⟨131, 4⟩, ⟨1517, 40⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_n17 qr_10_B_n20
private theorem qr_10_B_nok21 : qr_10_B_n21.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 40 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok17 qr_10_B_nok20
private def qr_10_B_t22 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨553, 20⟩, ⟨129, 4⟩, ⟨135, 4⟩, ⟨721, 20⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨17833, 800⟩, ⟨569, 20⟩, ⟨277, 8⟩, ⟨64117, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok22 : qr_10_B_t22.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 152 128 = true := by decide +kernel
private def qr_10_B_t23 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨75, 8⟩, ⟨2193, 100⟩, ⟨137, 4⟩, ⟨367, 8⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨579, 20⟩, ⟨135, 4⟩, ⟨283, 8⟩, ⟨1511, 40⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok23 : qr_10_B_t23.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 216 128 = true := by decide +kernel
private def qr_10_B_n24 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨3431, 160⟩, ⟨219, 8⟩, ⟨133, 4⟩, ⟨12319, 320⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_t22 qr_10_B_t23
private theorem qr_10_B_nok24 : qr_10_B_n24.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 88 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok22 qr_10_B_ok23
private def qr_10_B_t25 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨17463, 800⟩, ⟨1113, 40⟩, ⟨34, 1⟩, ⟨62887, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨77, 8⟩, ⟨9007, 400⟩, ⟨279, 8⟩, ⟨749, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok25 : qr_10_B_t25.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 184 128 = true := by decide +kernel
private def qr_10_B_t26 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨283, 10⟩, ⟨33, 1⟩, ⟨275, 8⟩, ⟨1469, 40⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_B_ok26 : qr_10_B_t26.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 248 128 = true := by decide +kernel
private def qr_10_B_n27 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨37, 4⟩, ⟨8641, 400⟩, ⟨67, 2⟩, ⟨719, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_t25 qr_10_B_t26
private theorem qr_10_B_nok27 : qr_10_B_n27.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 120 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok25 qr_10_B_ok26
private def qr_10_B_n28 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨217, 8⟩, ⟨253, 8⟩, ⟨33, 1⟩, ⟨141, 4⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_B_n24 qr_10_B_n27
private theorem qr_10_B_nok28 : qr_10_B_n28.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 56 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok24 qr_10_B_nok27
private def qr_10_B_n29 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨9, 1⟩, ⟨8379, 400⟩, ⟨261, 8⟩, ⟨699, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_n21 qr_10_B_n28
private theorem qr_10_B_nok29 : qr_10_B_n29.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 24 16 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok21 qr_10_B_nok28
private def qr_10_B_n30 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨1067, 40⟩, ⟨249, 8⟩, ⟨129, 4⟩, ⟨1379, 40⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_B_n14 qr_10_B_n29
private theorem qr_10_B_nok30 : qr_10_B_n30.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 8 8 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok14 qr_10_B_nok29
private def qr_10_B_t31 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨37, 4⟩, ⟨8641, 400⟩, ⟨269, 8⟩, ⟨721, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨283, 10⟩, ⟨33, 1⟩, ⟨69, 2⟩, ⟨737, 20⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok31 : qr_10_B_t31.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 132 128 = true := by decide +kernel
private def qr_10_B_t32 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨17571, 800⟩, ⟨1121, 40⟩, ⟨34, 1⟩, ⟨62979, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨77, 8⟩, ⟨9007, 400⟩, ⟨281, 8⟩, ⟨753, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok32 : qr_10_B_t32.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 196 128 = true := by decide +kernel
private def qr_10_B_n33 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨1089, 40⟩, ⟨127, 4⟩, ⟨265, 8⟩, ⟨2831, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_B_t31 qr_10_B_t32
private theorem qr_10_B_nok33 : qr_10_B_n33.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 68 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok31 qr_10_B_ok32
private def qr_10_B_t34 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1107, 40⟩, ⟨129, 4⟩, ⟨271, 8⟩, ⟨2893, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨17879, 800⟩, ⟨1139, 40⟩, ⟨139, 4⟩, ⟨64271, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok34 : qr_10_B_t34.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 164 128 = true := by decide +kernel
private def qr_10_B_t35 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨19, 2⟩, ⟨8849, 400⟩, ⟨137, 4⟩, ⟨735, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_B_ok35 : qr_10_B_t35.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 228 128 = true := by decide +kernel
private def qr_10_B_n36 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨17201, 800⟩, ⟨137, 5⟩, ⟨267, 8⟩, ⟨61749, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_t34 qr_10_B_t35
private theorem qr_10_B_nok36 : qr_10_B_n36.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 100 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok34 qr_10_B_ok35
private def qr_10_B_n37 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨9, 1⟩, ⟨8433, 400⟩, ⟨131, 4⟩, ⟨703, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_n33 qr_10_B_n36
private theorem qr_10_B_nok37 : qr_10_B_n37.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 36 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok33 qr_10_B_nok36
private def qr_10_B_t38 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨17309, 800⟩, ⟨138, 5⟩, ⟨135, 4⟩, ⟨62441, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨19, 2⟩, ⟨8903, 400⟩, ⟨277, 8⟩, ⟨743, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok38 : qr_10_B_t38.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 148 128 = true := by decide +kernel
private def qr_10_B_t39 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1123, 40⟩, ⟨131, 4⟩, ⟨273, 8⟩, ⟨2917, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨9111, 400⟩, ⟨581, 20⟩, ⟨141, 4⟩, ⟨32639, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok39 : qr_10_B_t39.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 212 128 = true := by decide +kernel
private def qr_10_B_n40 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨73, 8⟩, ⟨2141, 100⟩, ⟨133, 4⟩, ⟨357, 8⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_t38 qr_10_B_t39
private theorem qr_10_B_nok40 : qr_10_B_n40.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 84 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok38 qr_10_B_ok39
private def qr_10_B_t41 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨75, 8⟩, ⟨4359, 200⟩, ⟨34, 1⟩, ⟨91, 2⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨1141, 40⟩, ⟨133, 4⟩, ⟨279, 8⟩, ⟨2979, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok41 : qr_10_B_t41.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 180 128 = true := by decide +kernel
private def qr_10_B_t42 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨709, 32⟩, ⟨113, 4⟩, ⟨275, 8⟩, ⟨2545, 64⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_B_ok42 : qr_10_B_t42.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 244 128 = true := by decide +kernel
private def qr_10_B_n43 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨549, 20⟩, ⟨32, 1⟩, ⟨67, 2⟩, ⟨1431, 40⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_B_t41 qr_10_B_t42
private theorem qr_10_B_nok43 : qr_10_B_n43.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 116 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok41 qr_10_B_ok42
private def qr_10_B_n44 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨8483, 400⟩, ⟨1081, 40⟩, ⟨33, 1⟩, ⟨30517, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_n40 qr_10_B_n43
private theorem qr_10_B_nok44 : qr_10_B_n44.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 52 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok40 qr_10_B_nok43
private def qr_10_B_n45 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨267, 10⟩, ⟨249, 8⟩, ⟨65, 2⟩, ⟨2777, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_B_n37 qr_10_B_n44
private theorem qr_10_B_nok45 : qr_10_B_n45.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 20 16 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok37 qr_10_B_nok44
private def qr_10_B_t46 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨553, 20⟩, ⟨129, 4⟩, ⟨269, 8⟩, ⟨1437, 40⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨17833, 800⟩, ⟨569, 20⟩, ⟨69, 2⟩, ⟨63917, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok46 : qr_10_B_t46.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 140 128 = true := by decide +kernel
private def qr_10_B_t47 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨75, 8⟩, ⟨2193, 100⟩, ⟨273, 8⟩, ⟨183, 4⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨579, 20⟩, ⟨135, 4⟩, ⟨281, 8⟩, ⟨1501, 40⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok47 : qr_10_B_t47.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 204 128 = true := by decide +kernel
private def qr_10_B_n48 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨17047, 800⟩, ⟨1087, 40⟩, ⟨133, 4⟩, ⟨61503, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_t46 qr_10_B_t47
private theorem qr_10_B_nok48 : qr_10_B_n48.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 76 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok46 qr_10_B_ok47
private def qr_10_B_t49 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨17463, 800⟩, ⟨1113, 40⟩, ⟨271, 8⟩, ⟨62687, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨77, 8⟩, ⟨449, 20⟩, ⟨139, 4⟩, ⟨373, 8⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok49 : qr_10_B_t49.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 172 128 = true := by decide +kernel
private def qr_10_B_t50 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨281, 10⟩, ⟨131, 4⟩, ⟨275, 8⟩, ⟨367, 10⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) MapTree.empty MapTree.empty)
private theorem qr_10_B_ok50 : qr_10_B_t50.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 236 128 = true := by decide +kernel
private def qr_10_B_n51 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨37, 4⟩, ⟨8641, 400⟩, ⟨267, 8⟩, ⟨717, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_t49 qr_10_B_t50
private theorem qr_10_B_nok51 : qr_10_B_n51.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 108 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok49 qr_10_B_ok50
private def qr_10_B_n52 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨269, 10⟩, ⟨251, 8⟩, ⟨263, 8⟩, ⟨2809, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_B_n48 qr_10_B_n51
private theorem qr_10_B_nok52 : qr_10_B_n52.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 44 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok48 qr_10_B_nok51
private def qr_10_B_t53 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨75, 8⟩, ⟨4359, 200⟩, ⟨135, 4⟩, ⟨181, 4⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨1141, 40⟩, ⟨133, 4⟩, ⟨277, 8⟩, ⟨2959, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok53 : qr_10_B_t53.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 156 128 = true := by decide +kernel
private def qr_10_B_t54 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨17617, 800⟩, ⟨561, 20⟩, ⟨137, 4⟩, ⟨63333, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨39, 4⟩, ⟨4569, 200⟩, ⟨283, 8⟩, ⟨95, 2⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok54 : qr_10_B_t54.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 220 128 = true := by decide +kernel
private def qr_10_B_n55 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨549, 20⟩, ⟨32, 1⟩, ⟨133, 4⟩, ⟨1421, 40⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_B_t53 qr_10_B_t54
private theorem qr_10_B_nok55 : qr_10_B_n55.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 92 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok53 qr_10_B_ok54
private def qr_10_B_t56 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨223, 8⟩, ⟨65, 2⟩, ⟨34, 1⟩, ⟨581, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨449, 20⟩, ⟨229, 8⟩, ⟨35, 1⟩, ⟨3237, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok56 : qr_10_B_t56.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 188 128 = true := by decide +kernel
private def qr_10_B_t57 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨19, 2⟩, ⟨8849, 400⟩, ⟨69, 2⟩, ⟨739, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_B_ok57 : qr_10_B_t57.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 252 128 = true := by decide +kernel
private def qr_10_B_n58 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨17309, 800⟩, ⟨138, 5⟩, ⟨67, 2⟩, ⟨62041, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_t56 qr_10_B_t57
private theorem qr_10_B_nok58 : qr_10_B_n58.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 124 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok56 qr_10_B_ok57
private def qr_10_B_n59 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨73, 8⟩, ⟨851, 40⟩, ⟨265, 8⟩, ⟨355, 8⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_n55 qr_10_B_n58
private theorem qr_10_B_nok59 : qr_10_B_n59.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 60 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok55 qr_10_B_nok58
private def qr_10_B_n60 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨4203, 200⟩, ⟨134, 5⟩, ⟨261, 8⟩, ⟨15097, 400⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_n52 qr_10_B_n59
private theorem qr_10_B_nok60 : qr_10_B_n60.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 28 16 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok52 qr_10_B_nok59
private def qr_10_B_n61 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨9, 1⟩, ⟨8379, 400⟩, ⟨259, 8⟩, ⟨695, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_n45 qr_10_B_n60
private theorem qr_10_B_nok61 : qr_10_B_n61.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 12 8 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok45 qr_10_B_nok60
private def qr_10_B_n62 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨8329, 400⟩, ⟨1063, 40⟩, ⟨129, 4⟩, ⟨29871, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_n30 qr_10_B_n61
private theorem qr_10_B_nok62 : qr_10_B_n62.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 4 4 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok30 qr_10_B_nok61
private def qr_10_B_t63 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨3451, 160⟩, ⟨55, 2⟩, ⟨269, 8⟩, ⟨12439, 320⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨19, 2⟩, ⟨2219, 100⟩, ⟨69, 2⟩, ⟨185, 4⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok63 : qr_10_B_t63.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 130 128 = true := by decide +kernel
private def qr_10_B_t64 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1119, 40⟩, ⟨261, 8⟩, ⟨34, 1⟩, ⟨1453, 40⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨4517, 200⟩, ⟨1153, 40⟩, ⟨35, 1⟩, ⟨1013, 25⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok64 : qr_10_B_t64.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 194 128 = true := by decide +kernel
private def qr_10_B_n65 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨73, 8⟩, ⟨8537, 400⟩, ⟨265, 8⟩, ⟨711, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_t63 qr_10_B_t64
private theorem qr_10_B_nok65 : qr_10_B_n65.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 66 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok63 qr_10_B_ok64
private def qr_10_B_t66 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨75, 8⟩, ⟨8691, 400⟩, ⟨271, 8⟩, ⟨725, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨1137, 40⟩, ⟨265, 8⟩, ⟨139, 4⟩, ⟨371, 10⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok66 : qr_10_B_t66.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 162 128 = true := by decide +kernel
private def qr_10_B_t67 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨17671, 800⟩, ⟨563, 20⟩, ⟨137, 4⟩, ⟨63379, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_B_ok67 : qr_10_B_t67.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 226 128 = true := by decide +kernel
private def qr_10_B_n68 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨547, 20⟩, ⟨255, 8⟩, ⟨267, 8⟩, ⟨2851, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_B_t66 qr_10_B_t67
private theorem qr_10_B_nok68 : qr_10_B_n68.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 98 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok66 qr_10_B_ok67
private def qr_10_B_n69 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨4203, 200⟩, ⟨134, 5⟩, ⟨131, 4⟩, ⟨15147, 400⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_n65 qr_10_B_n68
private theorem qr_10_B_nok69 : qr_10_B_n69.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 34 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok65 qr_10_B_nok68
private def qr_10_B_t70 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨551, 20⟩, ⟨257, 8⟩, ⟨135, 4⟩, ⟨2883, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨17779, 800⟩, ⟨567, 20⟩, ⟨277, 8⟩, ⟨64071, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok70 : qr_10_B_t70.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 146 128 = true := by decide +kernel
private def qr_10_B_t71 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨75, 8⟩, ⟨8799, 400⟩, ⟨273, 8⟩, ⟨733, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨579, 20⟩, ⟨135, 4⟩, ⟨141, 4⟩, ⟨753, 20⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok71 : qr_10_B_t71.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 210 128 = true := by decide +kernel
private def qr_10_B_n72 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨17101, 800⟩, ⟨1091, 40⟩, ⟨133, 4⟩, ⟨61549, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_t70 qr_10_B_t71
private theorem qr_10_B_nok72 : qr_10_B_n72.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 82 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok70 qr_10_B_ok71
private def qr_10_B_t73 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨17517, 800⟩, ⟨1117, 40⟩, ⟨271, 8⟩, ⟨62733, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨77, 8⟩, ⟨8953, 400⟩, ⟨279, 8⟩, ⟨747, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok73 : qr_10_B_t73.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 178 128 = true := by decide +kernel
private def qr_10_B_t74 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨141, 5⟩, ⟨263, 8⟩, ⟨275, 8⟩, ⟨2937, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_B_ok74 : qr_10_B_t74.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 242 128 = true := by decide +kernel
private def qr_10_B_n75 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨37, 4⟩, ⟨4307, 200⟩, ⟨67, 2⟩, ⟨359, 8⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_t73 qr_10_B_t74
private theorem qr_10_B_nok75 : qr_10_B_n75.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 114 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok73 qr_10_B_ok74
private def qr_10_B_n76 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨217, 8⟩, ⟨253, 8⟩, ⟨263, 8⟩, ⟨281, 8⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_B_n72 qr_10_B_n75
private theorem qr_10_B_nok76 : qr_10_B_n76.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 50 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok72 qr_10_B_nok75
private def qr_10_B_n77 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨9, 1⟩, ⟨8379, 400⟩, ⟨65, 2⟩, ⟨697, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_n69 qr_10_B_n76
private theorem qr_10_B_nok77 : qr_10_B_n77.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 18 16 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok69 qr_10_B_nok76
private def qr_10_B_t78 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨37, 4⟩, ⟨2167, 100⟩, ⟨269, 8⟩, ⟨361, 8⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨142, 5⟩, ⟨265, 8⟩, ⟨69, 2⟩, ⟨2949, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok78 : qr_10_B_t78.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 138 128 = true := by decide +kernel
private def qr_10_B_t79 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨17517, 800⟩, ⟨1117, 40⟩, ⟨273, 8⟩, ⟨63133, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨39, 4⟩, ⟨2271, 100⟩, ⟨281, 8⟩, ⟨377, 8⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok79 : qr_10_B_t79.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 202 128 = true := by decide +kernel
private def qr_10_B_n80 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨1093, 40⟩, ⟨255, 8⟩, ⟨265, 8⟩, ⟨177, 5⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_B_t78 qr_10_B_t79
private theorem qr_10_B_nok80 : qr_10_B_n80.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 74 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok78 qr_10_B_ok79
private def qr_10_B_t81 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1111, 40⟩, ⟨259, 8⟩, ⟨271, 8⟩, ⟨1447, 40⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨17933, 800⟩, ⟨1143, 40⟩, ⟨139, 4⟩, ⟨64317, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok81 : qr_10_B_t81.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 170 128 = true := by decide +kernel
private def qr_10_B_t82 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨19, 2⟩, ⟨4411, 200⟩, ⟨275, 8⟩, ⟨46, 1⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_B_ok82 : qr_10_B_t82.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 234 128 = true := by decide +kernel
private def qr_10_B_n83 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨3451, 160⟩, ⟨55, 2⟩, ⟨267, 8⟩, ⟨12359, 320⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_t81 qr_10_B_t82
private theorem qr_10_B_nok83 : qr_10_B_n83.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 106 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok81 qr_10_B_ok82
private def qr_10_B_n84 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨9, 1⟩, ⟨8433, 400⟩, ⟨263, 8⟩, ⟨705, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_n80 qr_10_B_n83
private theorem qr_10_B_nok84 : qr_10_B_n84.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 42 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok80 qr_10_B_nok83
private def qr_10_B_t85 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨17409, 800⟩, ⟨1109, 40⟩, ⟨135, 4⟩, ⟨62441, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨77, 8⟩, ⟨8953, 400⟩, ⟨277, 8⟩, ⟨743, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok85 : qr_10_B_t85.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 154 128 = true := by decide +kernel
private def qr_10_B_t86 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1119, 40⟩, ⟨261, 8⟩, ⟨137, 4⟩, ⟨1463, 40⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨9111, 400⟩, ⟨581, 20⟩, ⟨283, 8⟩, ⟨32739, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok86 : qr_10_B_t86.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 218 128 = true := by decide +kernel
private def qr_10_B_n87 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨37, 4⟩, ⟨4307, 200⟩, ⟨133, 4⟩, ⟨357, 8⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_t85 qr_10_B_t86
private theorem qr_10_B_nok87 : qr_10_B_n87.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 90 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok85 qr_10_B_ok86
private def qr_10_B_t88 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨75, 8⟩, ⟨1749, 80⟩, ⟨34, 1⟩, ⟨729, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨1149, 40⟩, ⟨67, 2⟩, ⟨279, 8⟩, ⟨2981, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok88 : qr_10_B_t88.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 186 128 = true := by decide +kernel
private def qr_10_B_t89 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨17779, 800⟩, ⟨567, 20⟩, ⟨275, 8⟩, ⟨63671, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_B_ok89 : qr_10_B_t89.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 250 128 = true := by decide +kernel
private def qr_10_B_n90 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨551, 20⟩, ⟨257, 8⟩, ⟨67, 2⟩, ⟨2863, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_B_t88 qr_10_B_t89
private theorem qr_10_B_nok90 : qr_10_B_n90.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 122 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok88 qr_10_B_ok89
private def qr_10_B_n91 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨8537, 400⟩, ⟨1089, 40⟩, ⟨33, 1⟩, ⟨30563, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_n87 qr_10_B_n90
private theorem qr_10_B_nok91 : qr_10_B_n91.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 58 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok87 qr_10_B_nok90
private def qr_10_B_n92 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨267, 10⟩, ⟨249, 8⟩, ⟨261, 8⟩, ⟨2787, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_B_n84 qr_10_B_n91
private theorem qr_10_B_nok92 : qr_10_B_n92.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 26 16 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok84 qr_10_B_nok91
private def qr_10_B_n93 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨8329, 400⟩, ⟨1063, 40⟩, ⟨259, 8⟩, ⟨29971, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_n77 qr_10_B_n92
private theorem qr_10_B_nok93 : qr_10_B_n93.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 10 8 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok77 qr_10_B_nok92
private def qr_10_B_t94 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨551, 20⟩, ⟨257, 8⟩, ⟨269, 8⟩, ⟨2873, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨17779, 800⟩, ⟨567, 20⟩, ⟨69, 2⟩, ⟨63871, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok94 : qr_10_B_t94.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 134 128 = true := by decide +kernel
private def qr_10_B_t95 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨75, 8⟩, ⟨1749, 80⟩, ⟨273, 8⟩, ⟨731, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨1149, 40⟩, ⟨67, 2⟩, ⟨281, 8⟩, ⟨3001, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok95 : qr_10_B_t95.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 198 128 = true := by decide +kernel
private def qr_10_B_n96 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨17101, 800⟩, ⟨1091, 40⟩, ⟨265, 8⟩, ⟨61349, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_t94 qr_10_B_t95
private theorem qr_10_B_nok96 : qr_10_B_n96.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 70 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok94 qr_10_B_ok95
private def qr_10_B_t97 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨17409, 800⟩, ⟨1109, 40⟩, ⟨271, 8⟩, ⟨62641, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨77, 8⟩, ⟨8953, 400⟩, ⟨139, 4⟩, ⟨745, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok97 : qr_10_B_t97.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 166 128 = true := by decide +kernel
private def qr_10_B_t98 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨141, 5⟩, ⟨263, 8⟩, ⟨137, 4⟩, ⟨2927, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_B_ok98 : qr_10_B_t98.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 230 128 = true := by decide +kernel
private def qr_10_B_n99 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨37, 4⟩, ⟨4307, 200⟩, ⟨267, 8⟩, ⟨179, 4⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_t97 qr_10_B_t98
private theorem qr_10_B_nok99 : qr_10_B_n99.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 102 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok97 qr_10_B_ok98
private def qr_10_B_n100 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨269, 10⟩, ⟨251, 8⟩, ⟨131, 4⟩, ⟨2799, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_B_n96 qr_10_B_n99
private theorem qr_10_B_nok100 : qr_10_B_n100.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 38 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok96 qr_10_B_nok99
private def qr_10_B_t101 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨37, 4⟩, ⟨2167, 100⟩, ⟨135, 4⟩, ⟨181, 4⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨142, 5⟩, ⟨265, 8⟩, ⟨277, 8⟩, ⟨2959, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok101 : qr_10_B_t101.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 150 128 = true := by decide +kernel
private def qr_10_B_t102 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨705, 32⟩, ⟨225, 8⟩, ⟨273, 8⟩, ⟨2529, 64⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨39, 4⟩, ⟨2271, 100⟩, ⟨283, 8⟩, ⟨379, 8⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok102 : qr_10_B_t102.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 214 128 = true := by decide +kernel
private def qr_10_B_n103 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨1093, 40⟩, ⟨255, 8⟩, ⟨133, 4⟩, ⟨1421, 40⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_B_t101 qr_10_B_t102
private theorem qr_10_B_nok103 : qr_10_B_n103.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 86 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok101 qr_10_B_ok102
private def qr_10_B_t104 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1111, 40⟩, ⟨259, 8⟩, ⟨34, 1⟩, ⟨363, 10⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨449, 20⟩, ⟨229, 8⟩, ⟨279, 8⟩, ⟨3227, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok104 : qr_10_B_t104.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 182 128 = true := by decide +kernel
private def qr_10_B_t105 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨19, 2⟩, ⟨2219, 100⟩, ⟨275, 8⟩, ⟨369, 8⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_B_ok105 : qr_10_B_t105.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 246 128 = true := by decide +kernel
private def qr_10_B_n106 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨3451, 160⟩, ⟨55, 2⟩, ⟨67, 2⟩, ⟨12399, 320⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_t104 qr_10_B_t105
private theorem qr_10_B_nok106 : qr_10_B_n106.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 118 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok104 qr_10_B_ok105
private def qr_10_B_n107 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨73, 8⟩, ⟨851, 40⟩, ⟨33, 1⟩, ⟨177, 4⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_n103 qr_10_B_n106
private theorem qr_10_B_nok107 : qr_10_B_n107.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 54 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok103 qr_10_B_nok106
private def qr_10_B_n108 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨4203, 200⟩, ⟨134, 5⟩, ⟨65, 2⟩, ⟨15047, 400⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_n100 qr_10_B_n107
private theorem qr_10_B_nok108 : qr_10_B_n108.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 22 16 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok100 qr_10_B_nok107
private def qr_10_B_t109 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨17363, 800⟩, ⟨277, 10⟩, ⟨269, 8⟩, ⟨62287, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨19, 2⟩, ⟨2219, 100⟩, ⟨277, 8⟩, ⟨371, 8⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok109 : qr_10_B_t109.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 142 128 = true := by decide +kernel
private def qr_10_B_t110 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1119, 40⟩, ⟨261, 8⟩, ⟨273, 8⟩, ⟨729, 20⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨9057, 400⟩, ⟨577, 20⟩, ⟨141, 4⟩, ⟨32593, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok110 : qr_10_B_t110.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 206 128 = true := by decide +kernel
private def qr_10_B_n111 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨73, 8⟩, ⟨8537, 400⟩, ⟨133, 4⟩, ⟨713, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_t109 qr_10_B_t110
private theorem qr_10_B_nok111 : qr_10_B_n111.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 78 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok109 qr_10_B_ok110
private def qr_10_B_t112 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨75, 8⟩, ⟨1749, 80⟩, ⟨271, 8⟩, ⟨727, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨229, 8⟩, ⟨267, 8⟩, ⟨139, 4⟩, ⟨297, 8⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok112 : qr_10_B_t112.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 174 128 = true := by decide +kernel
private def qr_10_B_t113 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨17671, 800⟩, ⟨563, 20⟩, ⟨275, 8⟩, ⟨63579, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_B_ok113 : qr_10_B_t113.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 238 128 = true := by decide +kernel
private def qr_10_B_n114 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨551, 20⟩, ⟨257, 8⟩, ⟨267, 8⟩, ⟨2853, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_B_t112 qr_10_B_t113
private theorem qr_10_B_nok114 : qr_10_B_n114.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 110 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok112 qr_10_B_ok113
private def qr_10_B_n115 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨8483, 400⟩, ⟨1081, 40⟩, ⟨263, 8⟩, ⟨30417, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_n111 qr_10_B_n114
private theorem qr_10_B_nok115 : qr_10_B_n115.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 46 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok111 qr_10_B_nok114
private def qr_10_B_t116 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1111, 40⟩, ⟨259, 8⟩, ⟨135, 4⟩, ⟨721, 20⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨17933, 800⟩, ⟨1143, 40⟩, ⟨277, 8⟩, ⟨64117, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok116 : qr_10_B_t116.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 158 128 = true := by decide +kernel
private def qr_10_B_t117 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨19, 2⟩, ⟨4411, 200⟩, ⟨137, 4⟩, ⟨367, 8⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨583, 20⟩, ⟨34, 1⟩, ⟨283, 8⟩, ⟨189, 5⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok117 : qr_10_B_t117.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 222 128 = true := by decide +kernel
private def qr_10_B_n118 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨17147, 800⟩, ⟨273, 10⟩, ⟨267, 8⟩, ⟨61703, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_t116 qr_10_B_t117
private theorem qr_10_B_nok118 : qr_10_B_n118.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 94 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok116 qr_10_B_ok117
private def qr_10_B_t119 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨17517, 800⟩, ⟨1117, 40⟩, ⟨34, 1⟩, ⟨62933, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨77, 8⟩, ⟨9007, 400⟩, ⟨35, 1⟩, ⟨751, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_B_ok119 : qr_10_B_t119.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 190 128 = true := by decide +kernel
private def qr_10_B_t120 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨141, 5⟩, ⟨263, 8⟩, ⟨69, 2⟩, ⟨2947, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_B_ok120 : qr_10_B_t120.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 254 128 = true := by decide +kernel
private def qr_10_B_n121 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨37, 4⟩, ⟨2167, 100⟩, ⟨67, 2⟩, ⟨45, 1⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_t119 qr_10_B_t120
private theorem qr_10_B_nok121 : qr_10_B_n121.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 126 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_ok119 qr_10_B_ok120
private def qr_10_B_n122 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨217, 8⟩, ⟨253, 8⟩, ⟨265, 8⟩, ⟨283, 8⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_B_n118 qr_10_B_n121
private theorem qr_10_B_nok122 : qr_10_B_n122.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 62 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok118 qr_10_B_nok121
private def qr_10_B_n123 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨9, 1⟩, ⟨8433, 400⟩, ⟨261, 8⟩, ⟨701, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_n115 qr_10_B_n122
private theorem qr_10_B_nok123 : qr_10_B_n123.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 30 16 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok115 qr_10_B_nok122
private def qr_10_B_n124 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨267, 10⟩, ⟨249, 8⟩, ⟨259, 8⟩, ⟨2767, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_B_n108 qr_10_B_n123
private theorem qr_10_B_nok124 : qr_10_B_n124.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 14 8 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok108 qr_10_B_nok123
private def qr_10_B_n125 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨71, 8⟩, ⟨2089, 100⟩, ⟨129, 4⟩, ⟨347, 8⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_B_n93 qr_10_B_n124
private theorem qr_10_B_nok125 : qr_10_B_n125.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 6 4 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok93 qr_10_B_nok124
private def qr_10_B_n126 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨1061, 40⟩, ⟨495, 16⟩, ⟨129, 4⟩, ⟨5513, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_B_n62 qr_10_B_n125
private theorem qr_10_B_nok126 : qr_10_B_n126.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 2 2 = true := MapTree.allAt_node (by decide +kernel) qr_10_B_nok62 qr_10_B_nok125

def qrTree_10_B : MapTree (QrCertSpec × Nat) := qr_10_B_n126
theorem qrTree_10_B_ok : qrTree_10_B.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 2 2 = true := qr_10_B_nok126

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
