import GBLinnikHighQ2FastBlock
import GBLinnikHighQ2W1Data
namespace GBLinnikHighQ2
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem fast1_13 : (fastLocal 283 600 w1_13 (256*13) 256).all id=true := by
  decide +kernel
theorem octW1_13 : octCheck (283/600) W1 13=true := by
  apply octCheck_of_fastLocal (tn:=283) (td:=600) (u:=w1_13) (by decide)
  · decide +kernel
  · decide +kernel
  · exact fast1_13
end GBLinnikHighQ2
