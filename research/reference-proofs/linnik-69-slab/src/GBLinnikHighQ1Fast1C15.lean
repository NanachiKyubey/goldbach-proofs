import GBLinnikHighQ1Fast1C0
import GBLinnikHighQ1FastBlock
import GBLinnikHighQ1W1Data
namespace GBLinnikHighQ1

set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem fast1_15 : (fastLocal 137 300 w1_15 (256*15) 256).all id=true := by decide +kernel


private theorem slice1_15 : (W1.drop (256*15)).take 256=w1_15 := by
  simp only [W1,List.append_assoc]
  rw [show (256*15:ℕ)=w1_0.length+3584 by simp only [l1_0,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (3584:ℕ)=w1_1.length+3328 by simp only [l1_1,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (3328:ℕ)=w1_2.length+3072 by simp only [l1_2,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (3072:ℕ)=w1_3.length+2816 by simp only [l1_3,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (2816:ℕ)=w1_4.length+2560 by simp only [l1_4,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (2560:ℕ)=w1_5.length+2304 by simp only [l1_5,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (2304:ℕ)=w1_6.length+2048 by simp only [l1_6,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (2048:ℕ)=w1_7.length+1792 by simp only [l1_7,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (1792:ℕ)=w1_8.length+1536 by simp only [l1_8,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (1536:ℕ)=w1_9.length+1280 by simp only [l1_9,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (1280:ℕ)=w1_10.length+1024 by simp only [l1_10,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (1024:ℕ)=w1_11.length+768 by simp only [l1_11,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (768:ℕ)=w1_12.length+512 by simp only [l1_12,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (512:ℕ)=w1_13.length+256 by simp only [l1_13,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (256:ℕ)=w1_14.length+0 by simp only [l1_14,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  simp only [l1_14,Nat.add_zero,List.drop_zero]
  rw [← l1_15, List.take_length]

theorem octW1_15 : octCheck (137/300) W1 15=true := by
  apply octCheck_of_fastLocal (tn:=137) (td:=300) (u:=w1_15) (by decide)
  · rw [lenFast1] <;> decide
  · exact slice1_15
  · exact fast1_15

end GBLinnikHighQ1
