import BuchstabSwitchingK2.FiniteSlabs.GlobalAuditCerts
import BuchstabSwitchingK2.FiniteSlabs.OrdDpFast
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TreeMaxLogData
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.OrdCh01
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.OrdCh02
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.OrdCh03
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.OrdCh04
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.OrdCh05
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.OrdCh06
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.OrdCh07
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.OrdCh08
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.OrdCh09
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.OrdCh10
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.OrdCh11
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.OrdCh12
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.OrdCh13
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.OrdCh14
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.OrdCh15
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.OrdCh16
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.OrdCh17
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.OrdCh18

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BuchstabSwitchingK2.FiniteSlabs

theorem ordAll18_valid :
    ∀ ch ∈ (allChunks ++ [chunk17, chunk18]), ∀ c ∈ ch.certs,
      OrdCellCertOK sharedGridsExt ch.dpTab sharedTreeMaxLogTab.get c := by
  intro ch hch c hc
  have hmem : ch = chunk01 ∨ ch = chunk02 ∨ ch = chunk03 ∨ ch = chunk04 ∨
      ch = chunk05 ∨ ch = chunk06 ∨ ch = chunk07 ∨ ch = chunk08 ∨
      ch = chunk09 ∨ ch = chunk10 ∨ ch = chunk11 ∨ ch = chunk12 ∨
      ch = chunk13 ∨ ch = chunk14 ∨ ch = chunk15 ∨ ch = chunk16 ∨
      ch = chunk17 ∨ ch = chunk18 := by
    simpa [allChunks, chunksFrom01, chunksFrom02, chunksFrom03, chunksFrom04,
      chunksFrom05, chunksFrom06, chunksFrom07, chunksFrom08, chunksFrom09,
      chunksFrom10, chunksFrom11, chunksFrom12, chunksFrom13, chunksFrom14,
      chunksFrom15, chunksFrom16] using hch
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordCh01_valid c hc
  · exact ordCh02_valid c hc
  · exact ordCh03_valid sharedTreeMaxLogTab.get c hc
  · exact ordCh04_valid sharedTreeMaxLogTab.get c hc
  · exact ordCh05_valid sharedTreeMaxLogTab.get c hc
  · exact ordCh06_valid sharedTreeMaxLogTab.get c hc
  · exact ordCh07_valid sharedTreeMaxLogTab.get c hc
  · exact ordCh08_valid sharedTreeMaxLogTab.get c hc
  · exact ordCh09_valid sharedTreeMaxLogTab.get c hc
  · exact ordCh10_valid sharedTreeMaxLogTab.get c hc
  · exact ordCh11_valid sharedTreeMaxLogTab.get c hc
  · exact ordCh12_valid sharedTreeMaxLogTab.get c hc
  · exact ordCh13_valid sharedTreeMaxLogTab.get c hc
  · exact ordCh14_valid sharedTreeMaxLogTab.get c hc
  · exact ordCh15_valid sharedTreeMaxLogTab.get c hc
  · exact ordCh16_valid sharedTreeMaxLogTab.get c hc
  · exact ordCh17_valid sharedTreeMaxLogTab.get c hc
  · exact ordCh18_valid sharedTreeMaxLogTab.get c hc

end BuchstabSwitchingK2.FiniteSlabs
