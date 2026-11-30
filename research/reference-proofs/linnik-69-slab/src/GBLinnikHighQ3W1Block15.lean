import GBLinnikHighQ3FastBlock
import GBLinnikHighQ3W1Data
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem fast1_15 : (fastLocal 29 60 w1_15 (256*15) 256).all id=true := by decide +kernel
theorem octW1_15 : octCheck (29/60) W1 15=true := by
  apply octCheck_of_fastLocal (tn:=29) (td:=60) (u:=w1_15) (by decide)
  · decide +kernel
  · decide +kernel
  · exact fast1_15

end GBLinnikHighQ3
