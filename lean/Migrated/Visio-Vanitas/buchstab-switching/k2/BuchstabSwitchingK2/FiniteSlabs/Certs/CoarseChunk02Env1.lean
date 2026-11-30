import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk02Tab

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

namespace BuchstabSwitchingK2.FiniteSlabs

private abbrev ceE : CoarseEnvTab := .empty
private abbrev ceN := CoarseEnvTab.node
private abbrev mkCE := CoarseEnvEntry.mk
private abbrev wE : WitRunTree := .empty
private abbrev wL := WitRunTree.leaf
private abbrev wB := WitRunTree.branch

theorem cc2_eb_3_ok : checkCoarseEnvList coarseSharedGrids cc2_envTab 192 cc2_eb_3 = true := by decide +kernel
theorem cc2_eb_4_ok : checkCoarseEnvList coarseSharedGrids cc2_envTab 256 cc2_eb_4 = true := by decide +kernel
theorem cc2_eb_5_ok : checkCoarseEnvList coarseSharedGrids cc2_envTab 320 cc2_eb_5 = true := by decide +kernel

end BuchstabSwitchingK2.FiniteSlabs
