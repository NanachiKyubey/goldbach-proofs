import GBLinnikHighQ4FastBlock
import GBLinnikHighQ4W0Data
namespace GBLinnikHighQ4
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem fast0_15 : (fastLocal 11 30 w0_15 (256*15) 256).all id=true := by
  decide +kernel
theorem octW0_15 : octCheck (11/30) W0 15=true := by
  apply octCheck_of_fastLocal (tn:=11) (td:=30) (u:=w0_15) (by decide)
  · decide +kernel
  · decide +kernel
  · exact fast0_15
end GBLinnikHighQ4
