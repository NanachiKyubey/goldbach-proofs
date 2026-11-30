import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajTabsData
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk10
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk12
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk13
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk14
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk15
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk17
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk18

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem momChunk10_ok : momChunkOk chunk10 = true := by decide +kernel
theorem momChunk11_ok : momChunkOk chunk11 = true := by decide +kernel
theorem momChunk12_ok : momChunkOk chunk12 = true := by decide +kernel
theorem momChunk13_ok : momChunkOk chunk13 = true := by decide +kernel
theorem momChunk14_ok : momChunkOk chunk14 = true := by decide +kernel
theorem momChunk15_ok : momChunkOk chunk15 = true := by decide +kernel
theorem momChunk16_ok : momChunkOk chunk16 = true := by decide +kernel
theorem momChunk17_ok : momChunkOk chunk17 = true := by decide +kernel
theorem momChunk18_ok : momChunkOk chunk18 = true := by decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
