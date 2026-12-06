import Goldbach.DoubleSieve4MeanDataCompute
import Goldbach.DoubleSieve4MeanDataGrid

set_option Elab.async false

namespace Goldbach.DS4Mean

open Goldbach.DS4Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridI : ds4Loop (gridInit ds4GridRows) 10624 21249 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridS0 : ds4Loop (gridStep ds4GridRows) 21249 29249 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridS1 : ds4Loop (gridStep ds4GridRows) 29249 37249 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridS2 : ds4Loop (gridStep ds4GridRows) 37249 45249 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridS3 : ds4Loop (gridStep ds4GridRows) 45249 53249 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridS4 : ds4Loop (gridStep ds4GridRows) 53249 61249 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridS5 : ds4Loop (gridStep ds4GridRows) 61249 69249 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridS6 : ds4Loop (gridStep ds4GridRows) 69249 77249 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridS7 : ds4Loop (gridStep ds4GridRows) 77249 82049 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gridTop : gridF ds4GridRows 82048 = 4336090713527763306017701 := by
  decide +kernel

end Goldbach.DS4Mean
