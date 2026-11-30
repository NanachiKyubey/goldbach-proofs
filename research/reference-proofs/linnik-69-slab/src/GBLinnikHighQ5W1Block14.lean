import GBLinnikHighQ5FastBlock
import GBLinnikHighQ5W1Shape
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem part0 : (fastLocal 11 30 ((w1_14.drop 0).take 64) 3584 64).all id=true := by decide +kernel
private theorem part1 : (fastLocal 11 30 ((w1_14.drop 64).take 64) 3648 64).all id=true := by decide +kernel
private theorem part2 : (fastLocal 11 30 ((w1_14.drop 128).take 64) 3712 64).all id=true := by decide +kernel
private theorem part3 : (fastLocal 11 30 ((w1_14.drop 192).take 64) 3776 64).all id=true := by decide +kernel
theorem fast1_14 : (fastLocal 11 30 w1_14 (256*14) 256).all id=true := by
  apply fastLocal_all_split
  · exact shape1_14_piece
  · exact part0
  · exact part1
  · exact part2
  · exact part3

theorem octW1_14 : octCheck (11/30) W1 14=true := by
  apply octCheck_of_fastLocal (tn:=11) (td:=30) (u:=w1_14) (by decide)
  · exact shape1_14_len
  · exact shape1_14_slice
  · exact fast1_14

end GBLinnikHighQ5
