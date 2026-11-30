import GBLinnikHighQ1FastBlock
import GBLinnikHighQ1W1Data
namespace GBLinnikHighQ1

set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem fast1_0 : (fastLocal 137 300 w1_0 (256*0) 256).all id=true := by decide +kernel

theorem l1_0 : w1_0.length=256 := by decide +kernel
theorem l1_1 : w1_1.length=256 := by decide +kernel
theorem l1_2 : w1_2.length=256 := by decide +kernel
theorem l1_3 : w1_3.length=256 := by decide +kernel
theorem l1_4 : w1_4.length=256 := by decide +kernel
theorem l1_5 : w1_5.length=256 := by decide +kernel
theorem l1_6 : w1_6.length=256 := by decide +kernel
theorem l1_7 : w1_7.length=256 := by decide +kernel
theorem l1_8 : w1_8.length=256 := by decide +kernel
theorem l1_9 : w1_9.length=256 := by decide +kernel
theorem l1_10 : w1_10.length=256 := by decide +kernel
theorem l1_11 : w1_11.length=256 := by decide +kernel
theorem l1_12 : w1_12.length=256 := by decide +kernel
theorem l1_13 : w1_13.length=256 := by decide +kernel
theorem l1_14 : w1_14.length=256 := by decide +kernel
theorem l1_15 : w1_15.length=256 := by decide +kernel
theorem lenFast1 : W1.length=4096 := by simp only [W1,List.length_append,l1_0,l1_1,l1_2,l1_3,l1_4,l1_5,l1_6,l1_7,l1_8,l1_9,l1_10,l1_11,l1_12,l1_13,l1_14,l1_15,Nat.reduceAdd]

private theorem slice1_0 : (W1.drop (256*0)).take 256=w1_0 := by
  simp only [W1,List.append_assoc]
  rw [List.drop_zero, ← l1_0, List.take_append_length]

theorem octW1_0 : octCheck (137/300) W1 0=true := by
  apply octCheck_of_fastLocal (tn:=137) (td:=300) (u:=w1_0) (by decide)
  · rw [lenFast1] <;> decide
  · exact slice1_0
  · exact fast1_0

end GBLinnikHighQ1
