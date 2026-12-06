import Goldbach.DoubleSieve3MeanDataCompute
import Goldbach.DoubleSieve3MeanDataGrid

set_option Elab.async false

namespace Goldbach.DS3Mean

open Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridI : ds3Loop (gridInit ds3GridRows) 8704 17409 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridS0 : ds3Loop (gridStep ds3GridRows) 17409 25409 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridS1 : ds3Loop (gridStep ds3GridRows) 25409 33409 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridS2 : ds3Loop (gridStep ds3GridRows) 33409 41409 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridS3 : ds3Loop (gridStep ds3GridRows) 41409 49409 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridS4 : ds3Loop (gridStep ds3GridRows) 49409 57409 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridS5 : ds3Loop (gridStep ds3GridRows) 57409 65409 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridS6 : ds3Loop (gridStep ds3GridRows) 65409 67073 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridTop : gridF ds3GridRows 67072 = 4326540730151358387498109 := by
  decide +kernel

end Goldbach.DS3Mean
