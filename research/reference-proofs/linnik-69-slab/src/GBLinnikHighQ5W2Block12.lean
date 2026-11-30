import GBLinnikHighQ5FastBlock
import GBLinnikHighQ5W2Shape
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem part0 : (fastLocal 11 20 ((w2_12.drop 0).take 64) 3072 64).all id=true := by decide +kernel
private theorem part1 : (fastLocal 11 20 ((w2_12.drop 64).take 64) 3136 64).all id=true := by decide +kernel
private theorem part2 : (fastLocal 11 20 ((w2_12.drop 128).take 64) 3200 64).all id=true := by decide +kernel
private theorem part3 : (fastLocal 11 20 ((w2_12.drop 192).take 64) 3264 64).all id=true := by decide +kernel
theorem fast2_12 : (fastLocal 11 20 w2_12 (256*12) 256).all id=true := by
  apply fastLocal_all_split
  · exact shape2_12_piece
  · exact part0
  · exact part1
  · exact part2
  · exact part3

theorem octW2_12 : octCheck (11/20) W2 12=true := by
  apply octCheck_of_fastLocal (tn:=11) (td:=20) (u:=w2_12) (by decide)
  · exact shape2_12_len
  · exact shape2_12_slice
  · exact fast2_12

end GBLinnikHighQ5
