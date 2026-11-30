import GBLinnikHighQ1FastBlock
import GBLinnikHighQ1W0Data
namespace GBLinnikHighQ1

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option profiler true in
theorem fast0_2 : (fastLocal 11 30 w0_2 (256*2) 256).all id=true := by decide +kernel
set_option profiler true in
theorem octW0_2 : octCheck (11/30) W0 2=true := by
  apply octCheck_of_fastLocal (tn:=11) (td:=30) (u:=w0_2) (by decide)
  · decide +kernel
  · decide +kernel
  · exact fast0_2

end GBLinnikHighQ1
