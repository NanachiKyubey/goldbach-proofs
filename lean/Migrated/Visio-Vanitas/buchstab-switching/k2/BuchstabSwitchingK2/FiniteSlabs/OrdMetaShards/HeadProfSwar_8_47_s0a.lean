import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.HeadProfSwarCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.HeadProfSwar

theorem slice_8_47_s0_0_86 :
    checkSlice blk_8_47 denom47 0 0 86
      (headProf18 8 47 false).2.1 (headProf18 8 47 true).2.1 = true := by
  decide +kernel

theorem slice_8_47_s0_87_110 :
    checkSlice blk_8_47 denom47 0 87 110
      (headProf18 8 47 false).2.1 (headProf18 8 47 true).2.1 = true := by
  decide +kernel

theorem slice_8_47_s0_111_134 :
    checkSlice blk_8_47 denom47 0 111 134
      (headProf18 8 47 false).2.1 (headProf18 8 47 true).2.1 = true := by
  decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.HeadProfSwar
