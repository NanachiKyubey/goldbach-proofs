import GBLinnikHighQ5FastBlock
import GBLinnikHighQ5W2Shape
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem part0 : (fastLocal 11 20 ((w2_5.drop 0).take 64) 1280 64).all id=true := by decide +kernel
private theorem part1 : (fastLocal 11 20 ((w2_5.drop 64).take 64) 1344 64).all id=true := by decide +kernel
private theorem part2 : (fastLocal 11 20 ((w2_5.drop 128).take 64) 1408 64).all id=true := by decide +kernel
private theorem part3 : (fastLocal 11 20 ((w2_5.drop 192).take 64) 1472 64).all id=true := by decide +kernel
theorem fast2_5 : (fastLocal 11 20 w2_5 (256*5) 256).all id=true := by
  apply fastLocal_all_split
  · exact shape2_5_piece
  · exact part0
  · exact part1
  · exact part2
  · exact part3

theorem octW2_5 : octCheck (11/20) W2 5=true := by
  apply octCheck_of_fastLocal (tn:=11) (td:=20) (u:=w2_5) (by decide)
  · exact shape2_5_len
  · exact shape2_5_slice
  · exact fast2_5

end GBLinnikHighQ5
