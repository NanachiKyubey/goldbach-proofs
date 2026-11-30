import GBLinnikHighQ5W2Data
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem shape2_0_piece : w2_0.length=256 := by decide +kernel
theorem shape2_1_piece : w2_1.length=256 := by decide +kernel
theorem shape2_2_piece : w2_2.length=256 := by decide +kernel
theorem shape2_3_piece : w2_3.length=256 := by decide +kernel
theorem shape2_4_piece : w2_4.length=256 := by decide +kernel
theorem shape2_5_piece : w2_5.length=256 := by decide +kernel
theorem shape2_6_piece : w2_6.length=256 := by decide +kernel
theorem shape2_7_piece : w2_7.length=256 := by decide +kernel
theorem shape2_8_piece : w2_8.length=256 := by decide +kernel
theorem shape2_9_piece : w2_9.length=256 := by decide +kernel
theorem shape2_10_piece : w2_10.length=256 := by decide +kernel
theorem shape2_11_piece : w2_11.length=256 := by decide +kernel
theorem shape2_12_piece : w2_12.length=256 := by decide +kernel
theorem shape2_13_piece : w2_13.length=256 := by decide +kernel
theorem shape2_14_piece : w2_14.length=256 := by decide +kernel
theorem shape2_15_piece : w2_15.length=256 := by decide +kernel
theorem banklen2 : W2.length=4096 := by simp only [W2,List.length_append,shape2_0_piece,shape2_1_piece,shape2_2_piece,shape2_3_piece,shape2_4_piece,shape2_5_piece,shape2_6_piece,shape2_7_piece,shape2_8_piece,shape2_9_piece,shape2_10_piece,shape2_11_piece,shape2_12_piece,shape2_13_piece,shape2_14_piece,shape2_15_piece,Nat.reduceAdd]
private theorem tail0 : W2.drop 0=w2_0 ++ w2_1 ++ w2_2 ++ w2_3 ++ w2_4 ++ w2_5 ++ w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := rfl
theorem shape2_0_len : 256≤W2.length := by rw [banklen2]; decide
theorem shape2_0_slice : (W2.drop 0).take 256=w2_0 := by rw [tail0]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w2_1 ++ w2_2 ++ w2_3 ++ w2_4 ++ w2_5 ++ w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15) shape2_0_piece)
private theorem tail1 : W2.drop 256=w2_1 ++ w2_2 ++ w2_3 ++ w2_4 ++ w2_5 ++ w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := by
  calc
    W2.drop 256 = (W2.drop 0).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w2_1 ++ w2_2 ++ w2_3 ++ w2_4 ++ w2_5 ++ w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := by
      rw [tail0,←shape2_0_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w2_0) (l₂:=w2_1 ++ w2_2 ++ w2_3 ++ w2_4 ++ w2_5 ++ w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15))
theorem shape2_1_len : 512≤W2.length := by rw [banklen2]; decide
theorem shape2_1_slice : (W2.drop 256).take 256=w2_1 := by rw [tail1]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w2_2 ++ w2_3 ++ w2_4 ++ w2_5 ++ w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15) shape2_1_piece)
private theorem tail2 : W2.drop 512=w2_2 ++ w2_3 ++ w2_4 ++ w2_5 ++ w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := by
  calc
    W2.drop 512 = (W2.drop 256).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w2_2 ++ w2_3 ++ w2_4 ++ w2_5 ++ w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := by
      rw [tail1,←shape2_1_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w2_1) (l₂:=w2_2 ++ w2_3 ++ w2_4 ++ w2_5 ++ w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15))
theorem shape2_2_len : 768≤W2.length := by rw [banklen2]; decide
theorem shape2_2_slice : (W2.drop 512).take 256=w2_2 := by rw [tail2]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w2_3 ++ w2_4 ++ w2_5 ++ w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15) shape2_2_piece)
private theorem tail3 : W2.drop 768=w2_3 ++ w2_4 ++ w2_5 ++ w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := by
  calc
    W2.drop 768 = (W2.drop 512).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w2_3 ++ w2_4 ++ w2_5 ++ w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := by
      rw [tail2,←shape2_2_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w2_2) (l₂:=w2_3 ++ w2_4 ++ w2_5 ++ w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15))
theorem shape2_3_len : 1024≤W2.length := by rw [banklen2]; decide
theorem shape2_3_slice : (W2.drop 768).take 256=w2_3 := by rw [tail3]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w2_4 ++ w2_5 ++ w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15) shape2_3_piece)
private theorem tail4 : W2.drop 1024=w2_4 ++ w2_5 ++ w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := by
  calc
    W2.drop 1024 = (W2.drop 768).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w2_4 ++ w2_5 ++ w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := by
      rw [tail3,←shape2_3_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w2_3) (l₂:=w2_4 ++ w2_5 ++ w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15))
theorem shape2_4_len : 1280≤W2.length := by rw [banklen2]; decide
theorem shape2_4_slice : (W2.drop 1024).take 256=w2_4 := by rw [tail4]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w2_5 ++ w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15) shape2_4_piece)
private theorem tail5 : W2.drop 1280=w2_5 ++ w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := by
  calc
    W2.drop 1280 = (W2.drop 1024).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w2_5 ++ w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := by
      rw [tail4,←shape2_4_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w2_4) (l₂:=w2_5 ++ w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15))
theorem shape2_5_len : 1536≤W2.length := by rw [banklen2]; decide
theorem shape2_5_slice : (W2.drop 1280).take 256=w2_5 := by rw [tail5]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15) shape2_5_piece)
private theorem tail6 : W2.drop 1536=w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := by
  calc
    W2.drop 1536 = (W2.drop 1280).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := by
      rw [tail5,←shape2_5_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w2_5) (l₂:=w2_6 ++ w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15))
theorem shape2_6_len : 1792≤W2.length := by rw [banklen2]; decide
theorem shape2_6_slice : (W2.drop 1536).take 256=w2_6 := by rw [tail6]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15) shape2_6_piece)
private theorem tail7 : W2.drop 1792=w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := by
  calc
    W2.drop 1792 = (W2.drop 1536).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := by
      rw [tail6,←shape2_6_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w2_6) (l₂:=w2_7 ++ w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15))
theorem shape2_7_len : 2048≤W2.length := by rw [banklen2]; decide
theorem shape2_7_slice : (W2.drop 1792).take 256=w2_7 := by rw [tail7]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15) shape2_7_piece)
private theorem tail8 : W2.drop 2048=w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := by
  calc
    W2.drop 2048 = (W2.drop 1792).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := by
      rw [tail7,←shape2_7_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w2_7) (l₂:=w2_8 ++ w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15))
theorem shape2_8_len : 2304≤W2.length := by rw [banklen2]; decide
theorem shape2_8_slice : (W2.drop 2048).take 256=w2_8 := by rw [tail8]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15) shape2_8_piece)
private theorem tail9 : W2.drop 2304=w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := by
  calc
    W2.drop 2304 = (W2.drop 2048).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := by
      rw [tail8,←shape2_8_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w2_8) (l₂:=w2_9 ++ w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15))
theorem shape2_9_len : 2560≤W2.length := by rw [banklen2]; decide
theorem shape2_9_slice : (W2.drop 2304).take 256=w2_9 := by rw [tail9]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15) shape2_9_piece)
private theorem tail10 : W2.drop 2560=w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := by
  calc
    W2.drop 2560 = (W2.drop 2304).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := by
      rw [tail9,←shape2_9_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w2_9) (l₂:=w2_10 ++ w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15))
theorem shape2_10_len : 2816≤W2.length := by rw [banklen2]; decide
theorem shape2_10_slice : (W2.drop 2560).take 256=w2_10 := by rw [tail10]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15) shape2_10_piece)
private theorem tail11 : W2.drop 2816=w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := by
  calc
    W2.drop 2816 = (W2.drop 2560).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := by
      rw [tail10,←shape2_10_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w2_10) (l₂:=w2_11 ++ w2_12 ++ w2_13 ++ w2_14 ++ w2_15))
theorem shape2_11_len : 3072≤W2.length := by rw [banklen2]; decide
theorem shape2_11_slice : (W2.drop 2816).take 256=w2_11 := by rw [tail11]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w2_12 ++ w2_13 ++ w2_14 ++ w2_15) shape2_11_piece)
private theorem tail12 : W2.drop 3072=w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := by
  calc
    W2.drop 3072 = (W2.drop 2816).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w2_12 ++ w2_13 ++ w2_14 ++ w2_15 := by
      rw [tail11,←shape2_11_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w2_11) (l₂:=w2_12 ++ w2_13 ++ w2_14 ++ w2_15))
theorem shape2_12_len : 3328≤W2.length := by rw [banklen2]; decide
theorem shape2_12_slice : (W2.drop 3072).take 256=w2_12 := by rw [tail12]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w2_13 ++ w2_14 ++ w2_15) shape2_12_piece)
private theorem tail13 : W2.drop 3328=w2_13 ++ w2_14 ++ w2_15 := by
  calc
    W2.drop 3328 = (W2.drop 3072).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w2_13 ++ w2_14 ++ w2_15 := by
      rw [tail12,←shape2_12_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w2_12) (l₂:=w2_13 ++ w2_14 ++ w2_15))
theorem shape2_13_len : 3584≤W2.length := by rw [banklen2]; decide
theorem shape2_13_slice : (W2.drop 3328).take 256=w2_13 := by rw [tail13]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w2_14 ++ w2_15) shape2_13_piece)
private theorem tail14 : W2.drop 3584=w2_14 ++ w2_15 := by
  calc
    W2.drop 3584 = (W2.drop 3328).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w2_14 ++ w2_15 := by
      rw [tail13,←shape2_13_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w2_13) (l₂:=w2_14 ++ w2_15))
theorem shape2_14_len : 3840≤W2.length := by rw [banklen2]; decide
theorem shape2_14_slice : (W2.drop 3584).take 256=w2_14 := by rw [tail14]; simpa only [List.append_assoc] using (List.take_left' (l₂:=w2_15) shape2_14_piece)
private theorem tail15 : W2.drop 3840=w2_15 := by
  calc
    W2.drop 3840 = (W2.drop 3584).drop 256 := by simp only [List.drop_drop,Nat.reduceAdd]
    _ = w2_15 := by
      rw [tail14,←shape2_14_piece]
      simpa only [List.append_assoc] using (List.drop_append_length (l₁:=w2_14) (l₂:=w2_15))
theorem shape2_15_len : 4096≤W2.length := by rw [banklen2]; decide
theorem shape2_15_slice : (W2.drop 3840).take 256=w2_15 := by rw [tail15]; exact List.take_of_length_le (by rw [shape2_15_piece]; decide)
end GBLinnikHighQ5
