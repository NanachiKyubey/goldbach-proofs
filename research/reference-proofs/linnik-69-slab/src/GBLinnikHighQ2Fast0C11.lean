import GBLinnikHighQ2FastBlock
import GBLinnikHighQ2W0Data
namespace GBLinnikHighQ2
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem fast0_11 : (fastLocal 11 30 w0_11 (256*11) 256).all id=true := by
  decide +kernel
theorem octW0_11 : octCheck (11/30) W0 11=true := by
  apply octCheck_of_fastLocal (tn:=11) (td:=30) (u:=w0_11) (by decide)
  · decide +kernel
  · decide +kernel
  · exact fast0_11
end GBLinnikHighQ2
