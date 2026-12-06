import Goldbach.DoubleSieve2MeanDataCompute
import Goldbach.DoubleSieve2MeanDataGrid

/-! Double sieve 2 mean certificate, the grid checks of `ds2GridOK` (module D2-data, generated). -/

set_option Elab.async false

namespace Goldbach.DS2Mean

open Goldbach.DS2Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridI : ds2Loop (gridInit ds2GridRows) 5632 11265 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridS0 : ds2Loop (gridStep ds2GridRows) 11265 19265 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridS1 : ds2Loop (gridStep ds2GridRows) 19265 27265 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridS2 : ds2Loop (gridStep ds2GridRows) 27265 35265 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridS3 : ds2Loop (gridStep ds2GridRows) 35265 43009 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem gridTop : gridF ds2GridRows 43008 = 4287508790697788098385048 := by
  decide +kernel

end Goldbach.DS2Mean
