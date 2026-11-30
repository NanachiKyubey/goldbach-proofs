import GBLinnikHighQ5FastBlock
import GBLinnikHighQ5W2Shape
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem part0 : (fastLocal 11 20 ((w2_2.drop 0).take 64) 512 64).all id=true := by decide +kernel
private theorem part1 : (fastLocal 11 20 ((w2_2.drop 64).take 64) 576 64).all id=true := by decide +kernel
private theorem part2 : (fastLocal 11 20 ((w2_2.drop 128).take 64) 640 64).all id=true := by decide +kernel
private theorem part3 : (fastLocal 11 20 ((w2_2.drop 192).take 64) 704 64).all id=true := by decide +kernel
theorem fast2_2 : (fastLocal 11 20 w2_2 (256*2) 256).all id=true := by
  apply fastLocal_all_split
  · exact shape2_2_piece
  · exact part0
  · exact part1
  · exact part2
  · exact part3

theorem octW2_2 : octCheck (11/20) W2 2=true := by
  apply octCheck_of_fastLocal (tn:=11) (td:=20) (u:=w2_2) (by decide)
  · exact shape2_2_len
  · exact shape2_2_slice
  · exact fast2_2

end GBLinnikHighQ5
