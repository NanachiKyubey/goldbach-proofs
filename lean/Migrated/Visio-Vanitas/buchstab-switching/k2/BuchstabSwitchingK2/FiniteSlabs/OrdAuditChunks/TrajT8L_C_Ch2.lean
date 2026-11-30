import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.StepHelpers
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.LoopRSplit
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_Ch1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_S82
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_S83
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_S84
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.TrajT8L_C_S85

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

theorem c_160_eq : runCountDp18 (bins18For 8) 160 982 = c_160 := runCountDp18_step (by decide) c_159_eq cstep_160
theorem c_161_eq : runCountDp18 (bins18For 8) 161 982 = c_161 := runCountDp18_step (by decide) c_160_eq cstep_161
theorem c_162_eq : runCountDp18 (bins18For 8) 162 982 = c_162 := runCountDp18_step (by decide) c_161_eq cstep_162
theorem c_163_eq : runCountDp18 (bins18For 8) 163 982 = c_163 := runCountDp18_step (by decide) c_162_eq cstep_163
theorem c_164_eq : runCountDp18 (bins18For 8) 164 982 = c_164 := runCountDp18_step (by decide) c_163_eq cstep_164
theorem c_165_eq : runCountDp18 (bins18For 8) 165 982 = c_165 := runCountDp18_step (by decide) c_164_eq cstep_165
theorem c_166_eq : runCountDp18 (bins18For 8) 166 982 = c_166 := runCountDp18_step (by decide) c_165_eq cstep_166
theorem c_167_eq : runCountDp18 (bins18For 8) 167 982 = c_167 := runCountDp18_step (by decide) c_166_eq cstep_167
theorem c_168_eq : runCountDp18 (bins18For 8) 168 982 = c_168 := runCountDp18_step (by decide) c_167_eq cstep_168
theorem c_169_eq : runCountDp18 (bins18For 8) 169 982 = c_169 := runCountDp18_step (by decide) c_168_eq cstep_169
theorem c_170_eq : runCountDp18 (bins18For 8) 170 982 = c_170 := runCountDp18_step (by decide) c_169_eq cstep_170
theorem c_171_eq : runCountDp18 (bins18For 8) 171 982 = c_171 := runCountDp18_step (by decide) c_170_eq cstep_171
theorem c_172_eq : runCountDp18 (bins18For 8) 172 982 = c_172 := runCountDp18_step (by decide) c_171_eq cstep_172
theorem c_173_eq : runCountDp18 (bins18For 8) 173 982 = c_173 := runCountDp18_step (by decide) c_172_eq cstep_173
theorem c_174_eq : runCountDp18 (bins18For 8) 174 982 = c_174 := runCountDp18_step (by decide) c_173_eq cstep_174

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
