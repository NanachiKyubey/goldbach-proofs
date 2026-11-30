import GBLinnikHighQ1Fast0C6
import GBLinnikHighQ1FastBlock
import GBLinnikHighQ1W0Data
namespace GBLinnikHighQ1

set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem fast0_15 : (fastLocal 11 30 w0_15 (256*15) 256).all id=true := by decide +kernel


private theorem slice0_15 : (W0.drop (256*15)).take 256=w0_15 := by
  simp only [W0,List.append_assoc]
  rw [show (256*15:ℕ)=w0_0.length+3584 by simp only [l0_0,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (3584:ℕ)=w0_1.length+3328 by simp only [l0_1,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (3328:ℕ)=w0_2.length+3072 by simp only [l0_2,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (3072:ℕ)=w0_3.length+2816 by simp only [l0_3,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (2816:ℕ)=w0_4.length+2560 by simp only [l0_4,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (2560:ℕ)=w0_5.length+2304 by simp only [l0_5,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (2304:ℕ)=w0_6.length+2048 by simp only [l0_6,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (2048:ℕ)=w0_7.length+1792 by simp only [l0_7,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (1792:ℕ)=w0_8.length+1536 by simp only [l0_8,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (1536:ℕ)=w0_9.length+1280 by simp only [l0_9,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (1280:ℕ)=w0_10.length+1024 by simp only [l0_10,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (1024:ℕ)=w0_11.length+768 by simp only [l0_11,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (768:ℕ)=w0_12.length+512 by simp only [l0_12,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (512:ℕ)=w0_13.length+256 by simp only [l0_13,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (256:ℕ)=w0_14.length+0 by simp only [l0_14,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  simp only [l0_14,Nat.add_zero,List.drop_zero]
  rw [← l0_15, List.take_length]

theorem octW0_15 : octCheck (11/30) W0 15=true := by
  apply octCheck_of_fastLocal (tn:=11) (td:=30) (u:=w0_15) (by decide)
  · rw [lenFast0] <;> decide
  · exact slice0_15
  · exact fast0_15

end GBLinnikHighQ1
