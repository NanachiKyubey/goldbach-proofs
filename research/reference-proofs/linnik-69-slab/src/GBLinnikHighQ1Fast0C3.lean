import GBLinnikHighQ1FastBlock
import GBLinnikHighQ1W0Data
namespace GBLinnikHighQ1

set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem fast0_3 : (fastLocal 11 30 w0_3 (256*3) 256).all id=true := by decide +kernel
theorem octW0_3 : octCheck (11/30) W0 3=true := by
  apply octCheck_of_fastLocal (tn:=11) (td:=30) (u:=w0_3) (by decide)
  · decide +kernel
  · decide +kernel
  · exact fast0_3

end GBLinnikHighQ1
