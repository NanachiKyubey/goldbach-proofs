import GBLinnikHighQ5FastBlock
import GBLinnikHighQ5W0Shape
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem part0 : (fastLocal 29 60 ((w0_8.drop 0).take 64) 2048 64).all id=true := by decide +kernel
private theorem part1 : (fastLocal 29 60 ((w0_8.drop 64).take 64) 2112 64).all id=true := by decide +kernel
private theorem part2 : (fastLocal 29 60 ((w0_8.drop 128).take 64) 2176 64).all id=true := by decide +kernel
private theorem part3 : (fastLocal 29 60 ((w0_8.drop 192).take 64) 2240 64).all id=true := by decide +kernel
theorem fast0_8 : (fastLocal 29 60 w0_8 (256*8) 256).all id=true := by
  apply fastLocal_all_split
  · decide +kernel
  · exact part0
  · exact part1
  · exact part2
  · exact part3

theorem octW0_8 : octCheck (29/60) W0 8=true := by
  apply octCheck_of_fastLocal (tn:=29) (td:=60) (u:=w0_8) (by decide)
  · exact shape0_8_len
  · exact shape0_8_slice
  · exact fast0_8

end GBLinnikHighQ5
