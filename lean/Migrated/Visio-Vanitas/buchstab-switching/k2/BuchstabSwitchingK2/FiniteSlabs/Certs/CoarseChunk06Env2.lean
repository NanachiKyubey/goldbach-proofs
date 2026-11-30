import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk06Tab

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

theorem cc6_eb_6_ok : checkCoarseEnvList coarseSharedGrids cc6_envTab 384 cc6_eb_6 = true := by decide +kernel
theorem cc6_eb_7_ok : checkCoarseEnvList coarseSharedGrids cc6_envTab 448 cc6_eb_7 = true := by decide +kernel
theorem cc6_eb_8_ok : checkCoarseEnvList coarseSharedGrids cc6_envTab 512 cc6_eb_8 = true := by decide +kernel

end BuchstabSwitchingK2.FiniteSlabs
