import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.HeadProfSwarCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.HeadProfSwar

theorem slice_8_19_s0_0_145 :
    checkSlice blk_8_19 denom19 0 0 145
      (headProf18 8 19 false).2.1 (headProf18 8 19 true).2.1 = true := by
  decide +kernel

theorem slice_8_19_s1_0_144 :
    checkSlice blk_8_19 denom19 1 0 144
      (headProf18 8 19 false).2.2 (headProf18 8 19 true).2.2 = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.HeadProfSwar
