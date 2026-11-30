import GBLinnikHighQ4FastBlock
import GBLinnikHighQ4W0Data
namespace GBLinnikHighQ4
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem fast0_4 : (fastLocal 11 30 w0_4 (256*4) 256).all id=true := by
  decide +kernel
theorem octW0_4 : octCheck (11/30) W0 4=true := by
  apply octCheck_of_fastLocal (tn:=11) (td:=30) (u:=w0_4) (by decide)
  · decide +kernel
  · decide +kernel
  · exact fast0_4
end GBLinnikHighQ4
