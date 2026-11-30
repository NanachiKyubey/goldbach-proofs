import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMomTrajTabsData
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk01
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk02
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk03
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk04
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk05
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk06
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk07
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk08
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk09

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem momChunk01_ok : momChunkOk chunk01 = true := by decide +kernel
theorem momChunk02_ok : momChunkOk chunk02 = true := by decide +kernel
theorem momChunk03_ok : momChunkOk chunk03 = true := by decide +kernel
theorem momChunk04_ok : momChunkOk chunk04 = true := by decide +kernel
theorem momChunk05_ok : momChunkOk chunk05 = true := by decide +kernel
theorem momChunk06_ok : momChunkOk chunk06 = true := by decide +kernel
theorem momChunk07_ok : momChunkOk chunk07 = true := by decide +kernel
theorem momChunk08_ok : momChunkOk chunk08 = true := by decide +kernel
theorem momChunk09_ok : momChunkOk chunk09 = true := by decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
