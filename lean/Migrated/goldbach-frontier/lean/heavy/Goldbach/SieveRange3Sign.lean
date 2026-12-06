import Goldbach.SieveRange3SignAuxTableChecked
import Goldbach.SieveRange3SignAuxBlocksChecked
import Goldbach.SieveRange3SignAuxSound

namespace Goldbach

theorem sr3_table_bounds_of : sr3_table_bounds :=
  SieveRange3Sign.table_bounds SieveRange3Sign.allRows_ok

theorem sr3_sign_certificate_of : sr3_sign_certificate :=
  SieveRange3Sign.sign_certificate SieveRange3Sign.allRows_ok SieveRange3Sign.allBlocks_ok

end Goldbach
