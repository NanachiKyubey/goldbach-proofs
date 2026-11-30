import GBLinnikHighQ1Fast1C0
import GBLinnikHighQ1FastBlock
import GBLinnikHighQ1W1Data
namespace GBLinnikHighQ1

set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem fast1_5 : (fastLocal 137 300 w1_5 (256*5) 256).all id=true := by decide +kernel


private theorem slice1_5 : (W1.drop (256*5)).take 256=w1_5 := by
  simp only [W1,List.append_assoc]
  rw [show (256*5:ℕ)=w1_0.length+1024 by simp only [l1_0,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (1024:ℕ)=w1_1.length+768 by simp only [l1_1,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (768:ℕ)=w1_2.length+512 by simp only [l1_2,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (512:ℕ)=w1_3.length+256 by simp only [l1_3,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (256:ℕ)=w1_4.length+0 by simp only [l1_4,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  simp only [l1_4,Nat.add_zero,List.drop_zero]
  rw [← l1_5, List.take_append_length]

theorem octW1_5 : octCheck (137/300) W1 5=true := by
  apply octCheck_of_fastLocal (tn:=137) (td:=300) (u:=w1_5) (by decide)
  · rw [lenFast1] <;> decide
  · exact slice1_5
  · exact fast1_5

end GBLinnikHighQ1
