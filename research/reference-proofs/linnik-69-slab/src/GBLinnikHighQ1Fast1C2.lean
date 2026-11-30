import GBLinnikHighQ1Fast1C0
import GBLinnikHighQ1FastBlock
import GBLinnikHighQ1W1Data
namespace GBLinnikHighQ1

set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem fast1_2 : (fastLocal 137 300 w1_2 (256*2) 256).all id=true := by decide +kernel


private theorem slice1_2 : (W1.drop (256*2)).take 256=w1_2 := by
  simp only [W1,List.append_assoc]
  rw [show (256*2:ℕ)=w1_0.length+256 by simp only [l1_0,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (256:ℕ)=w1_1.length+0 by simp only [l1_1,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  simp only [l1_1,Nat.add_zero,List.drop_zero]
  rw [← l1_2, List.take_append_length]

theorem octW1_2 : octCheck (137/300) W1 2=true := by
  apply octCheck_of_fastLocal (tn:=137) (td:=300) (u:=w1_2) (by decide)
  · rw [lenFast1] <;> decide
  · exact slice1_2
  · exact fast1_2

end GBLinnikHighQ1
