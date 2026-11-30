import GBLinnikHighQ2FastBlock
import GBLinnikHighQ2W0Data
namespace GBLinnikHighQ2
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem fast0_13 : (fastLocal 11 30 w0_13 (256*13) 256).all id=true := by
  decide +kernel
theorem octW0_13 : octCheck (11/30) W0 13=true := by
  apply octCheck_of_fastLocal (tn:=11) (td:=30) (u:=w0_13) (by decide)
  · decide +kernel
  · decide +kernel
  · exact fast0_13
end GBLinnikHighQ2
