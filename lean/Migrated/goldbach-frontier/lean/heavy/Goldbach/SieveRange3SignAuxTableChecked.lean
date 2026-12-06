import Goldbach.SieveRange3SignAuxTableProof
import Goldbach.SieveRange3SignAuxLayout000
import Goldbach.SieveRange3SignAuxLayout064
import Goldbach.SieveRange3SignAuxLayout128
import Goldbach.SieveRange3SignAuxLayout192
import Goldbach.SieveRange3SignAuxLayout256
import Goldbach.SieveRange3SignAuxLayout320
import Goldbach.SieveRange3SignAuxLayout358
import Goldbach.SieveRange3SignAuxLayout422
import Goldbach.SieveRange3SignAuxLayout486
import Goldbach.SieveRange3SignAuxLayout550

namespace Goldbach.SieveRange3Sign

theorem allRows_ok : tableRows.all rowOK = true := by
  have h128 := layout_join 0 64 64 layout000 layout064
  have h192 := layout_join 0 128 64 h128 layout128
  have h256 := layout_join 0 192 64 h192 layout192
  have h320 := layout_join 0 256 64 h256 layout256
  have h358 := layout_join 0 320 38 h320 layout320
  have h422 := layout_join 0 358 64 h358 layout358
  have h486 := layout_join 0 422 64 h422 layout422
  have h550 := layout_join 0 486 64 h486 layout486
  have h562 := layout_join 0 550 12 h550 layout550
  simpa only [layoutRange, List.drop_zero, List.take_of_length_le tableRows_length.le] using h562

end Goldbach.SieveRange3Sign
