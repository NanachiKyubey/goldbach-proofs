import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk05Tab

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

theorem cc5_eb_3_ok : checkCoarseEnvList coarseSharedGrids cc5_envTab 192 cc5_eb_3 = true := by decide +kernel
theorem cc5_eb_4_ok : checkCoarseEnvList coarseSharedGrids cc5_envTab 256 cc5_eb_4 = true := by decide +kernel
theorem cc5_eb_5_ok : checkCoarseEnvList coarseSharedGrids cc5_envTab 320 cc5_eb_5 = true := by decide +kernel

end BuchstabSwitchingK2.FiniteSlabs
