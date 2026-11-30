import GBLinnikHighQ5W1Data
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem shape1_0_piece : w1_0.length=256 := by decide +kernel
theorem shape1_1_piece : w1_1.length=256 := by decide +kernel
theorem shape1_2_piece : w1_2.length=256 := by decide +kernel
theorem shape1_3_piece : w1_3.length=256 := by decide +kernel
theorem shape1_4_piece : w1_4.length=256 := by decide +kernel
theorem shape1_5_piece : w1_5.length=256 := by decide +kernel
theorem shape1_6_piece : w1_6.length=256 := by decide +kernel
theorem shape1_7_piece : w1_7.length=256 := by decide +kernel
theorem shape1_8_piece : w1_8.length=256 := by decide +kernel
theorem shape1_9_piece : w1_9.length=256 := by decide +kernel
theorem shape1_10_piece : w1_10.length=256 := by decide +kernel
theorem shape1_11_piece : w1_11.length=256 := by decide +kernel
theorem shape1_12_piece : w1_12.length=256 := by decide +kernel
theorem shape1_13_piece : w1_13.length=256 := by decide +kernel
theorem shape1_14_piece : w1_14.length=256 := by decide +kernel
theorem shape1_15_piece : w1_15.length=256 := by decide +kernel
theorem banklen1 : W1.length=4096 := by simp only [W1,List.length_append,shape1_0_piece,shape1_1_piece,shape1_2_piece,shape1_3_piece,shape1_4_piece,shape1_5_piece,shape1_6_piece,shape1_7_piece,shape1_8_piece,shape1_9_piece,shape1_10_piece,shape1_11_piece,shape1_12_piece,shape1_13_piece,shape1_14_piece,shape1_15_piece,Nat.reduceAdd]
private theorem tail0 : W1.drop 0=w1_0 ++ w1_1 ++ w1_2 ++ w1_3 ++ w1_4 ++ w1_5 ++ w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := rfl
theorem shape1_0_len : 256≤W1.length := by rw [banklen1]; decide
theorem shape1_0_slice : (W1.drop 0).take 256=w1_0 := by rw [tail0]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w1_1 ++ w1_2 ++ w1_3 ++ w1_4 ++ w1_5 ++ w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15) shape1_0_piece)
private theorem tail1 : W1.drop 256=w1_1 ++ w1_2 ++ w1_3 ++ w1_4 ++ w1_5 ++ w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := by
  calc
    W1.drop 256 = (W1.drop 0).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w1_1 ++ w1_2 ++ w1_3 ++ w1_4 ++ w1_5 ++ w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := by
      rw [tail0,←shape1_0_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w1_0) (l₂:=w1_1 ++ w1_2 ++ w1_3 ++ w1_4 ++ w1_5 ++ w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15))
theorem shape1_1_len : 512≤W1.length := by rw [banklen1]; decide
theorem shape1_1_slice : (W1.drop 256).take 256=w1_1 := by rw [tail1]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w1_2 ++ w1_3 ++ w1_4 ++ w1_5 ++ w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15) shape1_1_piece)
private theorem tail2 : W1.drop 512=w1_2 ++ w1_3 ++ w1_4 ++ w1_5 ++ w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := by
  calc
    W1.drop 512 = (W1.drop 256).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w1_2 ++ w1_3 ++ w1_4 ++ w1_5 ++ w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := by
      rw [tail1,←shape1_1_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w1_1) (l₂:=w1_2 ++ w1_3 ++ w1_4 ++ w1_5 ++ w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15))
theorem shape1_2_len : 768≤W1.length := by rw [banklen1]; decide
theorem shape1_2_slice : (W1.drop 512).take 256=w1_2 := by rw [tail2]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w1_3 ++ w1_4 ++ w1_5 ++ w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15) shape1_2_piece)
private theorem tail3 : W1.drop 768=w1_3 ++ w1_4 ++ w1_5 ++ w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := by
  calc
    W1.drop 768 = (W1.drop 512).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w1_3 ++ w1_4 ++ w1_5 ++ w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := by
      rw [tail2,←shape1_2_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w1_2) (l₂:=w1_3 ++ w1_4 ++ w1_5 ++ w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15))
theorem shape1_3_len : 1024≤W1.length := by rw [banklen1]; decide
theorem shape1_3_slice : (W1.drop 768).take 256=w1_3 := by rw [tail3]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w1_4 ++ w1_5 ++ w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15) shape1_3_piece)
private theorem tail4 : W1.drop 1024=w1_4 ++ w1_5 ++ w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := by
  calc
    W1.drop 1024 = (W1.drop 768).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w1_4 ++ w1_5 ++ w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := by
      rw [tail3,←shape1_3_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w1_3) (l₂:=w1_4 ++ w1_5 ++ w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15))
theorem shape1_4_len : 1280≤W1.length := by rw [banklen1]; decide
theorem shape1_4_slice : (W1.drop 1024).take 256=w1_4 := by rw [tail4]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w1_5 ++ w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15) shape1_4_piece)
private theorem tail5 : W1.drop 1280=w1_5 ++ w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := by
  calc
    W1.drop 1280 = (W1.drop 1024).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w1_5 ++ w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := by
      rw [tail4,←shape1_4_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w1_4) (l₂:=w1_5 ++ w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15))
theorem shape1_5_len : 1536≤W1.length := by rw [banklen1]; decide
theorem shape1_5_slice : (W1.drop 1280).take 256=w1_5 := by rw [tail5]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15) shape1_5_piece)
private theorem tail6 : W1.drop 1536=w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := by
  calc
    W1.drop 1536 = (W1.drop 1280).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := by
      rw [tail5,←shape1_5_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w1_5) (l₂:=w1_6 ++ w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15))
theorem shape1_6_len : 1792≤W1.length := by rw [banklen1]; decide
theorem shape1_6_slice : (W1.drop 1536).take 256=w1_6 := by rw [tail6]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15) shape1_6_piece)
private theorem tail7 : W1.drop 1792=w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := by
  calc
    W1.drop 1792 = (W1.drop 1536).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := by
      rw [tail6,←shape1_6_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w1_6) (l₂:=w1_7 ++ w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15))
theorem shape1_7_len : 2048≤W1.length := by rw [banklen1]; decide
theorem shape1_7_slice : (W1.drop 1792).take 256=w1_7 := by rw [tail7]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15) shape1_7_piece)
private theorem tail8 : W1.drop 2048=w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := by
  calc
    W1.drop 2048 = (W1.drop 1792).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := by
      rw [tail7,←shape1_7_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w1_7) (l₂:=w1_8 ++ w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15))
theorem shape1_8_len : 2304≤W1.length := by rw [banklen1]; decide
theorem shape1_8_slice : (W1.drop 2048).take 256=w1_8 := by rw [tail8]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15) shape1_8_piece)
private theorem tail9 : W1.drop 2304=w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := by
  calc
    W1.drop 2304 = (W1.drop 2048).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := by
      rw [tail8,←shape1_8_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w1_8) (l₂:=w1_9 ++ w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15))
theorem shape1_9_len : 2560≤W1.length := by rw [banklen1]; decide
theorem shape1_9_slice : (W1.drop 2304).take 256=w1_9 := by rw [tail9]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15) shape1_9_piece)
private theorem tail10 : W1.drop 2560=w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := by
  calc
    W1.drop 2560 = (W1.drop 2304).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := by
      rw [tail9,←shape1_9_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w1_9) (l₂:=w1_10 ++ w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15))
theorem shape1_10_len : 2816≤W1.length := by rw [banklen1]; decide
theorem shape1_10_slice : (W1.drop 2560).take 256=w1_10 := by rw [tail10]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15) shape1_10_piece)
private theorem tail11 : W1.drop 2816=w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := by
  calc
    W1.drop 2816 = (W1.drop 2560).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := by
      rw [tail10,←shape1_10_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w1_10) (l₂:=w1_11 ++ w1_12 ++ w1_13 ++ w1_14 ++ w1_15))
theorem shape1_11_len : 3072≤W1.length := by rw [banklen1]; decide
theorem shape1_11_slice : (W1.drop 2816).take 256=w1_11 := by rw [tail11]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w1_12 ++ w1_13 ++ w1_14 ++ w1_15) shape1_11_piece)
private theorem tail12 : W1.drop 3072=w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := by
  calc
    W1.drop 3072 = (W1.drop 2816).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w1_12 ++ w1_13 ++ w1_14 ++ w1_15 := by
      rw [tail11,←shape1_11_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w1_11) (l₂:=w1_12 ++ w1_13 ++ w1_14 ++ w1_15))
theorem shape1_12_len : 3328≤W1.length := by rw [banklen1]; decide
theorem shape1_12_slice : (W1.drop 3072).take 256=w1_12 := by rw [tail12]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w1_13 ++ w1_14 ++ w1_15) shape1_12_piece)
private theorem tail13 : W1.drop 3328=w1_13 ++ w1_14 ++ w1_15 := by
  calc
    W1.drop 3328 = (W1.drop 3072).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w1_13 ++ w1_14 ++ w1_15 := by
      rw [tail12,←shape1_12_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w1_12) (l₂:=w1_13 ++ w1_14 ++ w1_15))
theorem shape1_13_len : 3584≤W1.length := by rw [banklen1]; decide
theorem shape1_13_slice : (W1.drop 3328).take 256=w1_13 := by rw [tail13]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w1_14 ++ w1_15) shape1_13_piece)
private theorem tail14 : W1.drop 3584=w1_14 ++ w1_15 := by
  calc
    W1.drop 3584 = (W1.drop 3328).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w1_14 ++ w1_15 := by
      rw [tail13,←shape1_13_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w1_13) (l₂:=w1_14 ++ w1_15))
theorem shape1_14_len : 3840≤W1.length := by rw [banklen1]; decide
theorem shape1_14_slice : (W1.drop 3584).take 256=w1_14 := by rw [tail14]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w1_15) shape1_14_piece)
private theorem tail15 : W1.drop 3840=w1_15 := by
  calc
    W1.drop 3840 = (W1.drop 3584).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w1_15 := by
      rw [tail14,←shape1_14_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w1_14) (l₂:=w1_15))
theorem shape1_15_len : 4096≤W1.length := by rw [banklen1]; decide
theorem shape1_15_slice : (W1.drop 3840).take 256=w1_15 := by rw [tail15]; exact List.take_of_length_le (by rw [shape1_15_piece]; decide)
end GBLinnikHighQ5
