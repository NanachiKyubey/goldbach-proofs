import GBLinnikHighQ5FastBlock
import GBLinnikHighQ5W2Shape
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem part0 : (fastLocal 11 20 ((w2_15.drop 0).take 64) 3840 64).all id=true := by decide +kernel
private theorem part1 : (fastLocal 11 20 ((w2_15.drop 64).take 64) 3904 64).all id=true := by decide +kernel
private theorem part2 : (fastLocal 11 20 ((w2_15.drop 128).take 64) 3968 64).all id=true := by decide +kernel
private theorem part3 : (fastLocal 11 20 ((w2_15.drop 192).take 64) 4032 64).all id=true := by decide +kernel
theorem fast2_15 : (fastLocal 11 20 w2_15 (256*15) 256).all id=true := by
  apply fastLocal_all_split
  · exact shape2_15_piece
  · exact part0
  · exact part1
  · exact part2
  · exact part3

theorem octW2_15 : octCheck (11/20) W2 15=true := by
  apply octCheck_of_fastLocal (tn:=11) (td:=20) (u:=w2_15) (by decide)
  · exact shape2_15_len
  · exact shape2_15_slice
  · exact fast2_15

end GBLinnikHighQ5
