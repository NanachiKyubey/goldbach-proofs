import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03Tab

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

theorem cc3_eb_0_ok : checkCoarseEnvList coarseSharedGrids cc3_envTab 0 cc3_eb_0 = true := by decide +kernel
theorem cc3_eb_1_ok : checkCoarseEnvList coarseSharedGrids cc3_envTab 64 cc3_eb_1 = true := by decide +kernel
theorem cc3_eb_2_ok : checkCoarseEnvList coarseSharedGrids cc3_envTab 128 cc3_eb_2 = true := by decide +kernel

end BuchstabSwitchingK2.FiniteSlabs
