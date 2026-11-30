import GBLinnikHighQ2FastBlock
import GBLinnikHighQ2W0Data
namespace GBLinnikHighQ2
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem fast0_14 : (fastLocal 11 30 w0_14 (256*14) 256).all id=true := by
  decide +kernel
theorem octW0_14 : octCheck (11/30) W0 14=true := by
  apply octCheck_of_fastLocal (tn:=11) (td:=30) (u:=w0_14) (by decide)
  · decide +kernel
  · decide +kernel
  · exact fast0_14
end GBLinnikHighQ2
