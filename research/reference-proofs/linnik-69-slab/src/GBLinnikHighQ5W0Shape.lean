import GBLinnikHighQ5W0Data
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem shape0_0_len : 256≤W0.length := by decide +kernel
theorem shape0_0_slice : (W0.drop 0).take 256=w0_0 := by decide +kernel
theorem shape0_1_len : 512≤W0.length := by decide +kernel
theorem shape0_1_slice : (W0.drop 256).take 256=w0_1 := by decide +kernel
theorem shape0_2_len : 768≤W0.length := by decide +kernel
theorem shape0_2_slice : (W0.drop 512).take 256=w0_2 := by decide +kernel
theorem shape0_3_len : 1024≤W0.length := by decide +kernel
theorem shape0_3_slice : (W0.drop 768).take 256=w0_3 := by decide +kernel
theorem shape0_4_len : 1280≤W0.length := by decide +kernel
theorem shape0_4_slice : (W0.drop 1024).take 256=w0_4 := by decide +kernel
theorem shape0_5_len : 1536≤W0.length := by decide +kernel
theorem shape0_5_slice : (W0.drop 1280).take 256=w0_5 := by decide +kernel
theorem shape0_6_len : 1792≤W0.length := by decide +kernel
theorem shape0_6_slice : (W0.drop 1536).take 256=w0_6 := by decide +kernel
theorem shape0_7_len : 2048≤W0.length := by decide +kernel
theorem shape0_7_slice : (W0.drop 1792).take 256=w0_7 := by decide +kernel
theorem shape0_8_len : 2304≤W0.length := by decide +kernel
theorem shape0_8_slice : (W0.drop 2048).take 256=w0_8 := by decide +kernel
theorem shape0_9_len : 2560≤W0.length := by decide +kernel
theorem shape0_9_slice : (W0.drop 2304).take 256=w0_9 := by decide +kernel
theorem shape0_10_len : 2816≤W0.length := by decide +kernel
theorem shape0_10_slice : (W0.drop 2560).take 256=w0_10 := by decide +kernel
theorem shape0_11_len : 3072≤W0.length := by decide +kernel
theorem shape0_11_slice : (W0.drop 2816).take 256=w0_11 := by decide +kernel
theorem shape0_12_len : 3328≤W0.length := by decide +kernel
theorem shape0_12_slice : (W0.drop 3072).take 256=w0_12 := by decide +kernel
theorem shape0_13_len : 3584≤W0.length := by decide +kernel
theorem shape0_13_slice : (W0.drop 3328).take 256=w0_13 := by decide +kernel
theorem shape0_14_len : 3840≤W0.length := by decide +kernel
theorem shape0_14_slice : (W0.drop 3584).take 256=w0_14 := by decide +kernel
theorem shape0_15_len : 4096≤W0.length := by decide +kernel
theorem shape0_15_slice : (W0.drop 3840).take 256=w0_15 := by decide +kernel
end GBLinnikHighQ5
