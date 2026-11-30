import GBLinnikHighQ2FastBlock
import GBLinnikHighQ2W1Data
namespace GBLinnikHighQ2
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem fast1_6 : (fastLocal 283 600 w1_6 (256*6) 256).all id=true := by
  decide +kernel
theorem octW1_6 : octCheck (283/600) W1 6=true := by
  apply octCheck_of_fastLocal (tn:=283) (td:=600) (u:=w1_6) (by decide)
  · decide +kernel
  · decide +kernel
  · exact fast1_6
end GBLinnikHighQ2
