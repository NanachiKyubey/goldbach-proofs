import GBLinnikHighQ4FastBlock
import GBLinnikHighQ4W1Data
namespace GBLinnikHighQ4
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem fast1_12 : (fastLocal 29 60 w1_12 (256*12) 256).all id=true := by
  decide +kernel
theorem octW1_12 : octCheck (29/60) W1 12=true := by
  apply octCheck_of_fastLocal (tn:=29) (td:=60) (u:=w1_12) (by decide)
  · decide +kernel
  · decide +kernel
  · exact fast1_12
end GBLinnikHighQ4
