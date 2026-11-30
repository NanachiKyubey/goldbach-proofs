import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_Ch1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_S96
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_S97
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_S98
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_S99
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_S100
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT4_G_S101

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT4

theorem g_110_eq : runGapDp18 (bins18For 4) 110 745 = g_110 := runGapDp18_step (by decide) g_109_eq gstep_110
theorem g_111_eq : runGapDp18 (bins18For 4) 111 745 = g_111 := runGapDp18_step (by decide) g_110_eq gstep_111
theorem g_112_eq : runGapDp18 (bins18For 4) 112 745 = g_112 := runGapDp18_step (by decide) g_111_eq gstep_112
theorem g_113_eq : runGapDp18 (bins18For 4) 113 745 = g_113 := runGapDp18_step (by decide) g_112_eq gstep_113
theorem g_114_eq : runGapDp18 (bins18For 4) 114 745 = g_114 := runGapDp18_step (by decide) g_113_eq gstep_114
theorem g_115_eq : runGapDp18 (bins18For 4) 115 745 = g_115 := runGapDp18_step (by decide) g_114_eq gstep_115
theorem g_116_eq : runGapDp18 (bins18For 4) 116 745 = g_116 := runGapDp18_step (by decide) g_115_eq gstep_116
theorem g_117_eq : runGapDp18 (bins18For 4) 117 745 = g_117 := runGapDp18_step (by decide) g_116_eq gstep_117
theorem g_118_eq : runGapDp18 (bins18For 4) 118 745 = g_118 := runGapDp18_step (by decide) g_117_eq gstep_118
theorem g_119_eq : runGapDp18 (bins18For 4) 119 745 = g_119 := runGapDp18_step (by decide) g_118_eq gstep_119
theorem g_120_eq : runGapDp18 (bins18For 4) 120 745 = g_120 := runGapDp18_step (by decide) g_119_eq gstep_120
theorem g_122_eq : runGapDp18 (bins18For 4) 122 745 = g_122 := runGapDp18_step (by decide) g_120_eq gstep_122
theorem g_124_eq : runGapDp18 (bins18For 4) 124 745 = g_124 := runGapDp18_step (by decide) g_122_eq gstep_124
theorem g_126_eq : runGapDp18 (bins18For 4) 126 745 = g_126 := runGapDp18_step (by decide) g_124_eq gstep_126
theorem g_128_eq : runGapDp18 (bins18For 4) 128 745 = g_128 := runGapDp18_step (by decide) g_126_eq gstep_128
theorem g_130_eq : runGapDp18 (bins18For 4) 130 745 = g_130 := runGapDp18_step (by decide) g_128_eq gstep_130
theorem g_132_eq : runGapDp18 (bins18For 4) 132 745 = g_132 := runGapDp18_step (by decide) g_130_eq gstep_132

end TrajT4
end BuchstabSwitchingK2.FiniteSlabs
