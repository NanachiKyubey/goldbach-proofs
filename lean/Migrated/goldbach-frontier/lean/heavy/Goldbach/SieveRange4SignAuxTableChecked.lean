import Goldbach.SieveRange4SignAuxTableData
import Goldbach.SieveRange4SignAuxLayout000
import Goldbach.SieveRange4SignAuxLayout048
import Goldbach.SieveRange4SignAuxLayout096
import Goldbach.SieveRange4SignAuxLayout144
import Goldbach.SieveRange4SignAuxLayout192
import Goldbach.SieveRange4SignAuxLayout240
import Goldbach.SieveRange4SignAuxLayout288
import Goldbach.SieveRange4SignAuxLayout336
import Goldbach.SieveRange4SignAuxLayout384
import Goldbach.SieveRange4SignAuxLayout432
import Goldbach.SieveRange4SignAuxLayout480
import Goldbach.SieveRange4SignAuxLayout528
import Goldbach.SieveRange4SignAuxLayout576
import Goldbach.SieveRange4SignAuxLayout624

/-! Assembly of the layout shards: every tile of the table passes `rowOK4`. -/

namespace Goldbach.SieveRange4Sign

theorem allRows_ok4 : tableRows4.all rowOK4 = true := by
  have h96 := layout_join4 0 48 48 layout000 layout048
  have h144 := layout_join4 0 96 48 h96 layout096
  have h192 := layout_join4 0 144 48 h144 layout144
  have h240 := layout_join4 0 192 48 h192 layout192
  have h288 := layout_join4 0 240 48 h240 layout240
  have h336 := layout_join4 0 288 48 h288 layout288
  have h384 := layout_join4 0 336 48 h336 layout336
  have h432 := layout_join4 0 384 48 h384 layout384
  have h480 := layout_join4 0 432 48 h432 layout432
  have h528 := layout_join4 0 480 48 h480 layout480
  have h576 := layout_join4 0 528 48 h528 layout528
  have h624 := layout_join4 0 576 48 h576 layout576
  have h633 := layout_join4 0 624 9 h624 layout624
  simpa only [layoutRange4, List.drop_zero, List.take_of_length_le tableRows4_length.le] using h633

end Goldbach.SieveRange4Sign
