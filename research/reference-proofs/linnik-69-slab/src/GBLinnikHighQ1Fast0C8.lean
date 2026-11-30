import GBLinnikHighQ1Fast0C6
import GBLinnikHighQ1FastBlock
import GBLinnikHighQ1W0Data
namespace GBLinnikHighQ1

set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem fast0_8 : (fastLocal 11 30 w0_8 (256*8) 256).all id=true := by decide +kernel


private theorem slice0_8 : (W0.drop (256*8)).take 256=w0_8 := by
  simp only [W0,List.append_assoc]
  rw [show (256*8:ℕ)=w0_0.length+1792 by simp only [l0_0,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (1792:ℕ)=w0_1.length+1536 by simp only [l0_1,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (1536:ℕ)=w0_2.length+1280 by simp only [l0_2,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (1280:ℕ)=w0_3.length+1024 by simp only [l0_3,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (1024:ℕ)=w0_4.length+768 by simp only [l0_4,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (768:ℕ)=w0_5.length+512 by simp only [l0_5,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (512:ℕ)=w0_6.length+256 by simp only [l0_6,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  rw [show (256:ℕ)=w0_7.length+0 by simp only [l0_7,Nat.reduceAdd,Nat.reduceMul], List.drop_length_add_append]
  simp only [l0_7,Nat.add_zero,List.drop_zero]
  rw [← l0_8, List.take_append_length]

theorem octW0_8 : octCheck (11/30) W0 8=true := by
  apply octCheck_of_fastLocal (tn:=11) (td:=30) (u:=w0_8) (by decide)
  · rw [lenFast0] <;> decide
  · exact slice0_8
  · exact fast0_8

end GBLinnikHighQ1
