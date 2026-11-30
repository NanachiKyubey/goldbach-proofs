import GBLinnikCompactL1Table
open GBLinnikCompactL1

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

private theorem ts0 : (∑ i ∈ Finset.range 0, ticks i) = 0 := by simp
private theorem tsBlock0 : (∑ i ∈ Finset.range 16, ticks (0+i)) = 15394483 := by decide +kernel
private theorem ts1 : (∑ i ∈ Finset.range 16, ticks i) = 15394483 := by
  rw [show (16:ℕ) = 0+16 by rfl, Finset.sum_range_add, ts0, tsBlock0]
private theorem tsBlock1 : (∑ i ∈ Finset.range 16, ticks (16+i)) = 14213282 := by decide +kernel
private theorem ts2 : (∑ i ∈ Finset.range 32, ticks i) = 29607765 := by
  rw [show (32:ℕ) = 16+16 by rfl, Finset.sum_range_add, ts1, tsBlock1]
private theorem tsBlock2 : (∑ i ∈ Finset.range 16, ticks (32+i)) = 12052834 := by decide +kernel
private theorem ts3 : (∑ i ∈ Finset.range 48, ticks i) = 41660599 := by
  rw [show (48:ℕ) = 32+16 by rfl, Finset.sum_range_add, ts2, tsBlock2]
private theorem tsBlock3 : (∑ i ∈ Finset.range 16, ticks (48+i)) = 9330615 := by decide +kernel
private theorem ts4 : (∑ i ∈ Finset.range 64, ticks i) = 50991214 := by
  rw [show (64:ℕ) = 48+16 by rfl, Finset.sum_range_add, ts3, tsBlock3]
private theorem tsBlock4 : (∑ i ∈ Finset.range 16, ticks (64+i)) = 6457003 := by decide +kernel
private theorem ts5 : (∑ i ∈ Finset.range 80, ticks i) = 57448217 := by
  rw [show (80:ℕ) = 64+16 by rfl, Finset.sum_range_add, ts4, tsBlock4]
private theorem tsBlock5 : (∑ i ∈ Finset.range 16, ticks (80+i)) = 3906153 := by decide +kernel
private theorem ts6 : (∑ i ∈ Finset.range 96, ticks i) = 61354370 := by
  rw [show (96:ℕ) = 80+16 by rfl, Finset.sum_range_add, ts5, tsBlock5]
private theorem tsBlock6 : (∑ i ∈ Finset.range 16, ticks (96+i)) = 1935625 := by decide +kernel
private theorem ts7 : (∑ i ∈ Finset.range 112, ticks i) = 63289995 := by
  rw [show (112:ℕ) = 96+16 by rfl, Finset.sum_range_add, ts6, tsBlock6]
private theorem tsBlock7 : (∑ i ∈ Finset.range 16, ticks (112+i)) = 771634 := by decide +kernel
private theorem ts8 : (∑ i ∈ Finset.range 128, ticks i) = 64061629 := by
  rw [show (128:ℕ) = 112+16 by rfl, Finset.sum_range_add, ts7, tsBlock7]
private theorem tsBlock8 : (∑ i ∈ Finset.range 16, ticks (128+i)) = 472387 := by decide +kernel
private theorem ts9 : (∑ i ∈ Finset.range 144, ticks i) = 64534016 := by
  rw [show (144:ℕ) = 128+16 by rfl, Finset.sum_range_add, ts8, tsBlock8]
private theorem tsBlock9 : (∑ i ∈ Finset.range 16, ticks (144+i)) = 468511 := by decide +kernel
private theorem ts10 : (∑ i ∈ Finset.range 160, ticks i) = 65002527 := by
  rw [show (160:ℕ) = 144+16 by rfl, Finset.sum_range_add, ts9, tsBlock9]
private theorem tsBlock10 : (∑ i ∈ Finset.range 16, ticks (160+i)) = 337901 := by decide +kernel
private theorem ts11 : (∑ i ∈ Finset.range 176, ticks i) = 65340428 := by
  rw [show (176:ℕ) = 160+16 by rfl, Finset.sum_range_add, ts10, tsBlock10]
private theorem tsBlock11 : (∑ i ∈ Finset.range 16, ticks (176+i)) = 173860 := by decide +kernel
private theorem ts12 : (∑ i ∈ Finset.range 192, ticks i) = 65514288 := by
  rw [show (192:ℕ) = 176+16 by rfl, Finset.sum_range_add, ts11, tsBlock11]
private theorem tsBlock12 : (∑ i ∈ Finset.range 16, ticks (192+i)) = 129878 := by decide +kernel
private theorem ts13 : (∑ i ∈ Finset.range 208, ticks i) = 65644166 := by
  rw [show (208:ℕ) = 192+16 by rfl, Finset.sum_range_add, ts12, tsBlock12]
private theorem tsBlock13 : (∑ i ∈ Finset.range 16, ticks (208+i)) = 147648 := by decide +kernel
private theorem ts14 : (∑ i ∈ Finset.range 224, ticks i) = 65791814 := by
  rw [show (224:ℕ) = 208+16 by rfl, Finset.sum_range_add, ts13, tsBlock13]
private theorem tsBlock14 : (∑ i ∈ Finset.range 16, ticks (224+i)) = 118530 := by decide +kernel
private theorem ts15 : (∑ i ∈ Finset.range 240, ticks i) = 65910344 := by
  rw [show (240:ℕ) = 224+16 by rfl, Finset.sum_range_add, ts14, tsBlock14]
private theorem tsBlock15 : (∑ i ∈ Finset.range 16, ticks (240+i)) = 66642 := by decide +kernel
private theorem ts16 : (∑ i ∈ Finset.range 256, ticks i) = 65976986 := by
  rw [show (256:ℕ) = 240+16 by rfl, Finset.sum_range_add, ts15, tsBlock15]
private theorem tsBlock16 : (∑ i ∈ Finset.range 16, ticks (256+i)) = 53968 := by decide +kernel
private theorem ts17 : (∑ i ∈ Finset.range 272, ticks i) = 66030954 := by
  rw [show (272:ℕ) = 256+16 by rfl, Finset.sum_range_add, ts16, tsBlock16]
private theorem tsBlock17 : (∑ i ∈ Finset.range 16, ticks (272+i)) = 65269 := by decide +kernel
private theorem ts18 : (∑ i ∈ Finset.range 288, ticks i) = 66096223 := by
  rw [show (288:ℕ) = 272+16 by rfl, Finset.sum_range_add, ts17, tsBlock17]
private theorem tsBlock18 : (∑ i ∈ Finset.range 16, ticks (288+i)) = 55238 := by decide +kernel
private theorem ts19 : (∑ i ∈ Finset.range 304, ticks i) = 66151461 := by
  rw [show (304:ℕ) = 288+16 by rfl, Finset.sum_range_add, ts18, tsBlock18]
private theorem tsBlock19 : (∑ i ∈ Finset.range 16, ticks (304+i)) = 32540 := by decide +kernel
private theorem ts20 : (∑ i ∈ Finset.range 320, ticks i) = 66184001 := by
  rw [show (320:ℕ) = 304+16 by rfl, Finset.sum_range_add, ts19, tsBlock19]
private theorem tsBlock20 : (∑ i ∈ Finset.range 16, ticks (320+i)) = 27564 := by decide +kernel
private theorem ts21 : (∑ i ∈ Finset.range 336, ticks i) = 66211565 := by
  rw [show (336:ℕ) = 320+16 by rfl, Finset.sum_range_add, ts20, tsBlock20]
private theorem tsBlock21 : (∑ i ∈ Finset.range 16, ticks (336+i)) = 34560 := by decide +kernel
private theorem ts22 : (∑ i ∈ Finset.range 352, ticks i) = 66246125 := by
  rw [show (352:ℕ) = 336+16 by rfl, Finset.sum_range_add, ts21, tsBlock21]
private theorem tsBlock22 : (∑ i ∈ Finset.range 16, ticks (352+i)) = 30196 := by decide +kernel
private theorem ts23 : (∑ i ∈ Finset.range 368, ticks i) = 66276321 := by
  rw [show (368:ℕ) = 352+16 by rfl, Finset.sum_range_add, ts22, tsBlock22]
private theorem tsBlock23 : (∑ i ∈ Finset.range 16, ticks (368+i)) = 18314 := by decide +kernel
private theorem ts24 : (∑ i ∈ Finset.range 384, ticks i) = 66294635 := by
  rw [show (384:ℕ) = 368+16 by rfl, Finset.sum_range_add, ts23, tsBlock23]
private theorem tsBlock24 : (∑ i ∈ Finset.range 16, ticks (384+i)) = 15970 := by decide +kernel
private theorem ts25 : (∑ i ∈ Finset.range 400, ticks i) = 66310605 := by
  rw [show (400:ℕ) = 384+16 by rfl, Finset.sum_range_add, ts24, tsBlock24]
private theorem tsBlock25 : (∑ i ∈ Finset.range 16, ticks (400+i)) = 20504 := by decide +kernel
private theorem ts26 : (∑ i ∈ Finset.range 416, ticks i) = 66331109 := by
  rw [show (416:ℕ) = 400+16 by rfl, Finset.sum_range_add, ts25, tsBlock25]
private theorem tsBlock26 : (∑ i ∈ Finset.range 16, ticks (416+i)) = 18307 := by decide +kernel
private theorem ts27 : (∑ i ∈ Finset.range 432, ticks i) = 66349416 := by
  rw [show (432:ℕ) = 416+16 by rfl, Finset.sum_range_add, ts26, tsBlock26]
private theorem tsBlock27 : (∑ i ∈ Finset.range 16, ticks (432+i)) = 11327 := by decide +kernel
private theorem ts28 : (∑ i ∈ Finset.range 448, ticks i) = 66360743 := by
  rw [show (448:ℕ) = 432+16 by rfl, Finset.sum_range_add, ts27, tsBlock27]
private theorem tsBlock28 : (∑ i ∈ Finset.range 16, ticks (448+i)) = 10078 := by decide +kernel
private theorem ts29 : (∑ i ∈ Finset.range 464, ticks i) = 66370821 := by
  rw [show (464:ℕ) = 448+16 by rfl, Finset.sum_range_add, ts28, tsBlock28]
private theorem tsBlock29 : (∑ i ∈ Finset.range 16, ticks (464+i)) = 13164 := by decide +kernel
private theorem ts30 : (∑ i ∈ Finset.range 480, ticks i) = 66383985 := by
  rw [show (480:ℕ) = 464+16 by rfl, Finset.sum_range_add, ts29, tsBlock29]
private theorem tsBlock30 : (∑ i ∈ Finset.range 16, ticks (480+i)) = 11935 := by decide +kernel
private theorem ts31 : (∑ i ∈ Finset.range 496, ticks i) = 66395920 := by
  rw [show (496:ℕ) = 480+16 by rfl, Finset.sum_range_add, ts30, tsBlock30]
private theorem tsBlock31 : (∑ i ∈ Finset.range 16, ticks (496+i)) = 7494 := by decide +kernel
private theorem ts32 : (∑ i ∈ Finset.range 512, ticks i) = 66403414 := by
  rw [show (512:ℕ) = 496+16 by rfl, Finset.sum_range_add, ts31, tsBlock31]
private theorem tsBlock32 : (∑ i ∈ Finset.range 16, ticks (512+i)) = 6770 := by decide +kernel
private theorem ts33 : (∑ i ∈ Finset.range 528, ticks i) = 66410184 := by
  rw [show (528:ℕ) = 512+16 by rfl, Finset.sum_range_add, ts32, tsBlock32]
private theorem tsBlock33 : (∑ i ∈ Finset.range 16, ticks (528+i)) = 8952 := by decide +kernel
private theorem ts34 : (∑ i ∈ Finset.range 544, ticks i) = 66419136 := by
  rw [show (544:ℕ) = 528+16 by rfl, Finset.sum_range_add, ts33, tsBlock33]
private theorem tsBlock34 : (∑ i ∈ Finset.range 16, ticks (544+i)) = 8215 := by decide +kernel
private theorem ts35 : (∑ i ∈ Finset.range 560, ticks i) = 66427351 := by
  rw [show (560:ℕ) = 544+16 by rfl, Finset.sum_range_add, ts34, tsBlock34]
private theorem tsBlock35 : (∑ i ∈ Finset.range 16, ticks (560+i)) = 5217 := by decide +kernel
private theorem ts36 : (∑ i ∈ Finset.range 576, ticks i) = 66432568 := by
  rw [show (576:ℕ) = 560+16 by rfl, Finset.sum_range_add, ts35, tsBlock35]
private theorem tsBlock36 : (∑ i ∈ Finset.range 16, ticks (576+i)) = 4768 := by decide +kernel
private theorem ts37 : (∑ i ∈ Finset.range 592, ticks i) = 66437336 := by
  rw [show (592:ℕ) = 576+16 by rfl, Finset.sum_range_add, ts36, tsBlock36]
private theorem tsBlock37 : (∑ i ∈ Finset.range 16, ticks (592+i)) = 6366 := by decide +kernel
private theorem ts38 : (∑ i ∈ Finset.range 608, ticks i) = 66443702 := by
  rw [show (608:ℕ) = 592+16 by rfl, Finset.sum_range_add, ts37, tsBlock37]
private theorem tsBlock38 : (∑ i ∈ Finset.range 16, ticks (608+i)) = 5895 := by decide +kernel
private theorem ts39 : (∑ i ∈ Finset.range 624, ticks i) = 66449597 := by
  rw [show (624:ℕ) = 608+16 by rfl, Finset.sum_range_add, ts38, tsBlock38]
private theorem tsBlock39 : (∑ i ∈ Finset.range 16, ticks (624+i)) = 3778 := by decide +kernel
private theorem ts40 : (∑ i ∈ Finset.range 640, ticks i) = 66453375 := by
  rw [show (640:ℕ) = 624+16 by rfl, Finset.sum_range_add, ts39, tsBlock39]
private theorem tsBlock40 : (∑ i ∈ Finset.range 16, ticks (640+i)) = 3484 := by decide +kernel
private theorem ts41 : (∑ i ∈ Finset.range 656, ticks i) = 66456859 := by
  rw [show (656:ℕ) = 640+16 by rfl, Finset.sum_range_add, ts40, tsBlock40]
private theorem tsBlock41 : (∑ i ∈ Finset.range 16, ticks (656+i)) = 4689 := by decide +kernel
private theorem ts42 : (∑ i ∈ Finset.range 672, ticks i) = 66461548 := by
  rw [show (672:ℕ) = 656+16 by rfl, Finset.sum_range_add, ts41, tsBlock41]
private theorem tsBlock42 : (∑ i ∈ Finset.range 16, ticks (672+i)) = 4374 := by decide +kernel
private theorem ts43 : (∑ i ∈ Finset.range 688, ticks i) = 66465922 := by
  rw [show (688:ℕ) = 672+16 by rfl, Finset.sum_range_add, ts42, tsBlock42]
private theorem tsBlock43 : (∑ i ∈ Finset.range 16, ticks (688+i)) = 2823 := by decide +kernel
private theorem ts44 : (∑ i ∈ Finset.range 704, ticks i) = 66468745 := by
  rw [show (704:ℕ) = 688+16 by rfl, Finset.sum_range_add, ts43, tsBlock43]
private theorem tsBlock44 : (∑ i ∈ Finset.range 16, ticks (704+i)) = 2625 := by decide +kernel
private theorem ts45 : (∑ i ∈ Finset.range 720, ticks i) = 66471370 := by
  rw [show (720:ℕ) = 704+16 by rfl, Finset.sum_range_add, ts44, tsBlock44]
private theorem tsBlock45 : (∑ i ∈ Finset.range 16, ticks (720+i)) = 3555 := by decide +kernel
private theorem ts46 : (∑ i ∈ Finset.range 736, ticks i) = 66474925 := by
  rw [show (736:ℕ) = 720+16 by rfl, Finset.sum_range_add, ts45, tsBlock45]
private theorem tsBlock46 : (∑ i ∈ Finset.range 16, ticks (736+i)) = 3336 := by decide +kernel
private theorem ts47 : (∑ i ∈ Finset.range 752, ticks i) = 66478261 := by
  rw [show (752:ℕ) = 736+16 by rfl, Finset.sum_range_add, ts46, tsBlock46]
private theorem tsBlock47 : (∑ i ∈ Finset.range 16, ticks (752+i)) = 2168 := by decide +kernel
private theorem ts48 : (∑ i ∈ Finset.range 768, ticks i) = 66480429 := by
  rw [show (768:ℕ) = 752+16 by rfl, Finset.sum_range_add, ts47, tsBlock47]
private theorem tsBlock48 : (∑ i ∈ Finset.range 16, ticks (768+i)) = 2026 := by decide +kernel
private theorem ts49 : (∑ i ∈ Finset.range 784, ticks i) = 66482455 := by
  rw [show (784:ℕ) = 768+16 by rfl, Finset.sum_range_add, ts48, tsBlock48]
private theorem tsBlock49 : (∑ i ∈ Finset.range 16, ticks (784+i)) = 2758 := by decide +kernel
private theorem ts50 : (∑ i ∈ Finset.range 800, ticks i) = 66485213 := by
  rw [show (800:ℕ) = 784+16 by rfl, Finset.sum_range_add, ts49, tsBlock49]
private theorem tsBlock50 : (∑ i ∈ Finset.range 16, ticks (800+i)) = 2603 := by decide +kernel
private theorem ts51 : (∑ i ∈ Finset.range 816, ticks i) = 66487816 := by
  rw [show (816:ℕ) = 800+16 by rfl, Finset.sum_range_add, ts50, tsBlock50]
private theorem tsBlock51 : (∑ i ∈ Finset.range 16, ticks (816+i)) = 1702 := by decide +kernel
private theorem ts52 : (∑ i ∈ Finset.range 832, ticks i) = 66489518 := by
  rw [show (832:ℕ) = 816+16 by rfl, Finset.sum_range_add, ts51, tsBlock51]
private theorem tsBlock52 : (∑ i ∈ Finset.range 16, ticks (832+i)) = 1599 := by decide +kernel
private theorem ts53 : (∑ i ∈ Finset.range 848, ticks i) = 66491117 := by
  rw [show (848:ℕ) = 832+16 by rfl, Finset.sum_range_add, ts52, tsBlock52]
private theorem tsBlock53 : (∑ i ∈ Finset.range 16, ticks (848+i)) = 2183 := by decide +kernel
private theorem ts54 : (∑ i ∈ Finset.range 864, ticks i) = 66493300 := by
  rw [show (864:ℕ) = 848+16 by rfl, Finset.sum_range_add, ts53, tsBlock53]
private theorem tsBlock54 : (∑ i ∈ Finset.range 16, ticks (864+i)) = 2070 := by decide +kernel
private theorem ts55 : (∑ i ∈ Finset.range 880, ticks i) = 66495370 := by
  rw [show (880:ℕ) = 864+16 by rfl, Finset.sum_range_add, ts54, tsBlock54]
private theorem tsBlock55 : (∑ i ∈ Finset.range 16, ticks (880+i)) = 1359 := by decide +kernel
private theorem ts56 : (∑ i ∈ Finset.range 896, ticks i) = 66496729 := by
  rw [show (896:ℕ) = 880+16 by rfl, Finset.sum_range_add, ts55, tsBlock55]
private theorem tsBlock56 : (∑ i ∈ Finset.range 16, ticks (896+i)) = 1284 := by decide +kernel
private theorem ts57 : (∑ i ∈ Finset.range 912, ticks i) = 66498013 := by
  rw [show (912:ℕ) = 896+16 by rfl, Finset.sum_range_add, ts56, tsBlock56]
private theorem tsBlock57 : (∑ i ∈ Finset.range 16, ticks (912+i)) = 1758 := by decide +kernel
private theorem ts58 : (∑ i ∈ Finset.range 928, ticks i) = 66499771 := by
  rw [show (928:ℕ) = 912+16 by rfl, Finset.sum_range_add, ts57, tsBlock57]
private theorem tsBlock58 : (∑ i ∈ Finset.range 16, ticks (928+i)) = 1673 := by decide +kernel
private theorem ts59 : (∑ i ∈ Finset.range 944, ticks i) = 66501444 := by
  rw [show (944:ℕ) = 928+16 by rfl, Finset.sum_range_add, ts58, tsBlock58]
private theorem tsBlock59 : (∑ i ∈ Finset.range 16, ticks (944+i)) = 1102 := by decide +kernel
private theorem ts60 : (∑ i ∈ Finset.range 960, ticks i) = 66502546 := by
  rw [show (960:ℕ) = 944+16 by rfl, Finset.sum_range_add, ts59, tsBlock59]
private theorem tsBlock60 : (∑ i ∈ Finset.range 16, ticks (960+i)) = 1046 := by decide +kernel
private theorem ts61 : (∑ i ∈ Finset.range 976, ticks i) = 66503592 := by
  rw [show (976:ℕ) = 960+16 by rfl, Finset.sum_range_add, ts60, tsBlock60]
private theorem tsBlock61 : (∑ i ∈ Finset.range 16, ticks (976+i)) = 1439 := by decide +kernel
private theorem ts62 : (∑ i ∈ Finset.range 992, ticks i) = 66505031 := by
  rw [show (992:ℕ) = 976+16 by rfl, Finset.sum_range_add, ts61, tsBlock61]
private theorem tsBlock62 : (∑ i ∈ Finset.range 16, ticks (992+i)) = 1373 := by decide +kernel
private theorem ts63 : (∑ i ∈ Finset.range 1008, ticks i) = 66506404 := by
  rw [show (1008:ℕ) = 992+16 by rfl, Finset.sum_range_add, ts62, tsBlock62]
private theorem tsBlock63 : (∑ i ∈ Finset.range 16, ticks (1008+i)) = 909 := by decide +kernel
private theorem ts64 : (∑ i ∈ Finset.range 1024, ticks i) = 66507313 := by
  rw [show (1024:ℕ) = 1008+16 by rfl, Finset.sum_range_add, ts63, tsBlock63]
theorem tick_sum_bound : (∑ i ∈ Finset.range 1024, (b i : ℝ)) ≤ 66.508 := by
  simp only [b, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, ← Finset.sum_div]
  rw [← Nat.cast_sum, ts64]
  norm_num
#print axioms tick_sum_bound
