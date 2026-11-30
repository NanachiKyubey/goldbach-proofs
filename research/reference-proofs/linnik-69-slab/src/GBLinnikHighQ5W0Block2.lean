import GBLinnikHighQ5FastBlock
import GBLinnikHighQ5W0Shape
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem part0 : (fastLocal 29 60 ((w0_2.drop 0).take 64) 512 64).all id=true := by decide +kernel
private theorem part1 : (fastLocal 29 60 ((w0_2.drop 64).take 64) 576 64).all id=true := by decide +kernel
private theorem part2 : (fastLocal 29 60 ((w0_2.drop 128).take 64) 640 64).all id=true := by decide +kernel
private theorem part3 : (fastLocal 29 60 ((w0_2.drop 192).take 64) 704 64).all id=true := by decide +kernel
theorem fast0_2 : (fastLocal 29 60 w0_2 (256*2) 256).all id=true := by
  apply fastLocal_all_split
  · decide +kernel
  · exact part0
  · exact part1
  · exact part2
  · exact part3

theorem octW0_2 : octCheck (29/60) W0 2=true := by
  apply octCheck_of_fastLocal (tn:=29) (td:=60) (u:=w0_2) (by decide)
  · exact shape0_2_len
  · exact shape0_2_slice
  · exact fast0_2

end GBLinnikHighQ5
