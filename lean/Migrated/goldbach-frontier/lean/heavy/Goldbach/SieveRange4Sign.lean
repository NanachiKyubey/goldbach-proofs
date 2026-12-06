import Goldbach.SieveRange4SignAuxTableChecked
import Goldbach.SieveRange4SignAuxBlocksChecked
import Goldbach.SieveRange4SignAuxSound

/-!
# Stage 4: the sign certificate (assignment S)

`sr4_table_bounds_of` and `sr4_sign_certificate_of` prove the two frozen interfaces
`sr4_table_bounds` and `sr4_sign_certificate` of `SieveRange4Defs`, without hypotheses:
the layout check (`allRows_ok4`) and the sign check of the coarse blocks (`allBlocks_ok4`) are the
kernel computations of the data modules `SieveRange4SignAuxTableChecked` and
`SieveRange4SignAuxBlocksChecked`.
-/

namespace Goldbach

theorem sr4_table_bounds_of : sr4_table_bounds :=
  SieveRange4Sign.table_bounds4 SieveRange4Sign.allRows_ok4

theorem sr4_sign_certificate_of : sr4_sign_certificate :=
  SieveRange4Sign.sign_certificate4 SieveRange4Sign.allRows_ok4 SieveRange4Sign.allBlocks_ok4

end Goldbach
