import GBLinnikHighQ5FastBlock
import GBLinnikHighQ5W0Shape
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem part0 : (fastLocal 29 60 ((w0_0.drop 0).take 64) 0 64).all id=true := by decide +kernel
private theorem part1 : (fastLocal 29 60 ((w0_0.drop 64).take 64) 64 64).all id=true := by decide +kernel
private theorem part2 : (fastLocal 29 60 ((w0_0.drop 128).take 64) 128 64).all id=true := by decide +kernel
private theorem part3 : (fastLocal 29 60 ((w0_0.drop 192).take 64) 192 64).all id=true := by decide +kernel
theorem fast0_0 : (fastLocal 29 60 w0_0 (256*0) 256).all id=true := by
  apply fastLocal_all_split
  · decide +kernel
  · exact part0
  · exact part1
  · exact part2
  · exact part3

theorem octW0_0 : octCheck (29/60) W0 0=true := by
  apply octCheck_of_fastLocal (tn:=29) (td:=60) (u:=w0_0) (by decide)
  · exact shape0_0_len
  · exact shape0_0_slice
  · exact fast0_0

end GBLinnikHighQ5
