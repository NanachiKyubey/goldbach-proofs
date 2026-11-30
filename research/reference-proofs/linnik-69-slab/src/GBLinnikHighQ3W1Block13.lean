import GBLinnikHighQ3FastBlock
import GBLinnikHighQ3W1Data
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem fast1_13 : (fastLocal 29 60 w1_13 (256*13) 256).all id=true := by decide +kernel
theorem octW1_13 : octCheck (29/60) W1 13=true := by
  apply octCheck_of_fastLocal (tn:=29) (td:=60) (u:=w1_13) (by decide)
  · decide +kernel
  · decide +kernel
  · exact fast1_13

end GBLinnikHighQ3
