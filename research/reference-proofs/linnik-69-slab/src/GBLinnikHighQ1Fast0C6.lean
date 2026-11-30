import GBLinnikHighQ1FastBlock
import GBLinnikHighQ1W0Data
namespace GBLinnikHighQ1

set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem fast0_6 : (fastLocal 11 30 w0_6 (256*6) 256).all id=true := by decide +kernel

theorem l0_0 : w0_0.length=256 := by decide +kernel
theorem l0_1 : w0_1.length=256 := by decide +kernel
theorem l0_2 : w0_2.length=256 := by decide +kernel
theorem l0_3 : w0_3.length=256 := by decide +kernel
theorem l0_4 : w0_4.length=256 := by decide +kernel
theorem l0_5 : w0_5.length=256 := by decide +kernel
theorem l0_6 : w0_6.length=256 := by decide +kernel
theorem l0_7 : w0_7.length=256 := by decide +kernel
theorem l0_8 : w0_8.length=256 := by decide +kernel
theorem l0_9 : w0_9.length=256 := by decide +kernel
theorem l0_10 : w0_10.length=256 := by decide +kernel
theorem l0_11 : w0_11.length=256 := by decide +kernel
theorem l0_12 : w0_12.length=256 := by decide +kernel
theorem l0_13 : w0_13.length=256 := by decide +kernel
theorem l0_14 : w0_14.length=256 := by decide +kernel
theorem l0_15 : w0_15.length=256 := by decide +kernel
theorem lenFast0 : W0.length=4096 := by simp only [W0,List.length_append,l0_0,l0_1,l0_2,l0_3,l0_4,l0_5,l0_6,l0_7,l0_8,l0_9,l0_10,l0_11,l0_12,l0_13,l0_14,l0_15,Nat.reduceAdd]

private theorem slice0_6 : (W0.drop (256*6)).take 256=w0_6 := by
  simp only [W0,List.append_assoc]
  rw [show (256*6:ℕ)=w0_0.length+1280 by simp only [l0_0,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (1280:ℕ)=w0_1.length+1024 by simp only [l0_1,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (1024:ℕ)=w0_2.length+768 by simp only [l0_2,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (768:ℕ)=w0_3.length+512 by simp only [l0_3,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (512:ℕ)=w0_4.length+256 by simp only [l0_4,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (256:ℕ)=w0_5.length+0 by simp only [l0_5,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  simp only [l0_5,Nat.add_zero,List.drop_zero]
  rw [← l0_6, List.take_append_length]

theorem octW0_6 : octCheck (11/30) W0 6=true := by
  apply octCheck_of_fastLocal (tn:=11) (td:=30) (u:=w0_6) (by decide)
  · rw [lenFast0] <;> decide
  · exact slice0_6
  · exact fast0_6

end GBLinnikHighQ1
