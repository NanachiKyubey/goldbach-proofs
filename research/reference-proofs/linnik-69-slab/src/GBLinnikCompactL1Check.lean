import GBLinnikCompactL1Table

namespace GBLinnikCompactL1

set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

theorem block0 : (List.range' 0 16).all check = true := by decide +kernel
theorem blockSum0 : ((List.range' 0 16).map ticks).sum = 15394483 := by decide +kernel
theorem block1 : (List.range' 16 16).all check = true := by decide +kernel
theorem blockSum1 : ((List.range' 16 16).map ticks).sum = 14213282 := by decide +kernel
theorem block2 : (List.range' 32 16).all check = true := by decide +kernel
theorem blockSum2 : ((List.range' 32 16).map ticks).sum = 12052834 := by decide +kernel
theorem block3 : (List.range' 48 16).all check = true := by decide +kernel
theorem blockSum3 : ((List.range' 48 16).map ticks).sum = 9330615 := by decide +kernel
theorem block4 : (List.range' 64 16).all check = true := by decide +kernel
theorem blockSum4 : ((List.range' 64 16).map ticks).sum = 6457003 := by decide +kernel
theorem block5 : (List.range' 80 16).all check = true := by decide +kernel
theorem blockSum5 : ((List.range' 80 16).map ticks).sum = 3906153 := by decide +kernel
theorem block6 : (List.range' 96 16).all check = true := by decide +kernel
theorem blockSum6 : ((List.range' 96 16).map ticks).sum = 1935625 := by decide +kernel
theorem block7 : (List.range' 112 16).all check = true := by decide +kernel
theorem blockSum7 : ((List.range' 112 16).map ticks).sum = 771634 := by decide +kernel
theorem block8 : (List.range' 128 16).all check = true := by decide +kernel
theorem blockSum8 : ((List.range' 128 16).map ticks).sum = 472387 := by decide +kernel
theorem block9 : (List.range' 144 16).all check = true := by decide +kernel
theorem blockSum9 : ((List.range' 144 16).map ticks).sum = 468511 := by decide +kernel
theorem block10 : (List.range' 160 16).all check = true := by decide +kernel
theorem blockSum10 : ((List.range' 160 16).map ticks).sum = 337901 := by decide +kernel
theorem block11 : (List.range' 176 16).all check = true := by decide +kernel
theorem blockSum11 : ((List.range' 176 16).map ticks).sum = 173860 := by decide +kernel
theorem block12 : (List.range' 192 16).all check = true := by decide +kernel
theorem blockSum12 : ((List.range' 192 16).map ticks).sum = 129878 := by decide +kernel
theorem block13 : (List.range' 208 16).all check = true := by decide +kernel
theorem blockSum13 : ((List.range' 208 16).map ticks).sum = 147648 := by decide +kernel
theorem block14 : (List.range' 224 16).all check = true := by decide +kernel
theorem blockSum14 : ((List.range' 224 16).map ticks).sum = 118530 := by decide +kernel
theorem block15 : (List.range' 240 16).all check = true := by decide +kernel
theorem blockSum15 : ((List.range' 240 16).map ticks).sum = 66642 := by decide +kernel
theorem block16 : (List.range' 256 16).all check = true := by decide +kernel
theorem blockSum16 : ((List.range' 256 16).map ticks).sum = 53968 := by decide +kernel
theorem block17 : (List.range' 272 16).all check = true := by decide +kernel
theorem blockSum17 : ((List.range' 272 16).map ticks).sum = 65269 := by decide +kernel
theorem block18 : (List.range' 288 16).all check = true := by decide +kernel
theorem blockSum18 : ((List.range' 288 16).map ticks).sum = 55238 := by decide +kernel
theorem block19 : (List.range' 304 16).all check = true := by decide +kernel
theorem blockSum19 : ((List.range' 304 16).map ticks).sum = 32540 := by decide +kernel
theorem block20 : (List.range' 320 16).all check = true := by decide +kernel
theorem blockSum20 : ((List.range' 320 16).map ticks).sum = 27564 := by decide +kernel
theorem block21 : (List.range' 336 16).all check = true := by decide +kernel
theorem blockSum21 : ((List.range' 336 16).map ticks).sum = 34560 := by decide +kernel
theorem block22 : (List.range' 352 16).all check = true := by decide +kernel
theorem blockSum22 : ((List.range' 352 16).map ticks).sum = 30196 := by decide +kernel
theorem block23 : (List.range' 368 16).all check = true := by decide +kernel
theorem blockSum23 : ((List.range' 368 16).map ticks).sum = 18314 := by decide +kernel
theorem block24 : (List.range' 384 16).all check = true := by decide +kernel
theorem blockSum24 : ((List.range' 384 16).map ticks).sum = 15970 := by decide +kernel
theorem block25 : (List.range' 400 16).all check = true := by decide +kernel
theorem blockSum25 : ((List.range' 400 16).map ticks).sum = 20504 := by decide +kernel
theorem block26 : (List.range' 416 16).all check = true := by decide +kernel
theorem blockSum26 : ((List.range' 416 16).map ticks).sum = 18307 := by decide +kernel
theorem block27 : (List.range' 432 16).all check = true := by decide +kernel
theorem blockSum27 : ((List.range' 432 16).map ticks).sum = 11327 := by decide +kernel
theorem block28 : (List.range' 448 16).all check = true := by decide +kernel
theorem blockSum28 : ((List.range' 448 16).map ticks).sum = 10078 := by decide +kernel
theorem block29 : (List.range' 464 16).all check = true := by decide +kernel
theorem blockSum29 : ((List.range' 464 16).map ticks).sum = 13164 := by decide +kernel
theorem block30 : (List.range' 480 16).all check = true := by decide +kernel
theorem blockSum30 : ((List.range' 480 16).map ticks).sum = 11935 := by decide +kernel
theorem block31 : (List.range' 496 16).all check = true := by decide +kernel
theorem blockSum31 : ((List.range' 496 16).map ticks).sum = 7494 := by decide +kernel
theorem block32 : (List.range' 512 16).all check = true := by decide +kernel
theorem blockSum32 : ((List.range' 512 16).map ticks).sum = 6770 := by decide +kernel
theorem block33 : (List.range' 528 16).all check = true := by decide +kernel
theorem blockSum33 : ((List.range' 528 16).map ticks).sum = 8952 := by decide +kernel
theorem block34 : (List.range' 544 16).all check = true := by decide +kernel
theorem blockSum34 : ((List.range' 544 16).map ticks).sum = 8215 := by decide +kernel
theorem block35 : (List.range' 560 16).all check = true := by decide +kernel
theorem blockSum35 : ((List.range' 560 16).map ticks).sum = 5217 := by decide +kernel
theorem block36 : (List.range' 576 16).all check = true := by decide +kernel
theorem blockSum36 : ((List.range' 576 16).map ticks).sum = 4768 := by decide +kernel
theorem block37 : (List.range' 592 16).all check = true := by decide +kernel
theorem blockSum37 : ((List.range' 592 16).map ticks).sum = 6366 := by decide +kernel
theorem block38 : (List.range' 608 16).all check = true := by decide +kernel
theorem blockSum38 : ((List.range' 608 16).map ticks).sum = 5895 := by decide +kernel
theorem block39 : (List.range' 624 16).all check = true := by decide +kernel
theorem blockSum39 : ((List.range' 624 16).map ticks).sum = 3778 := by decide +kernel
theorem block40 : (List.range' 640 16).all check = true := by decide +kernel
theorem blockSum40 : ((List.range' 640 16).map ticks).sum = 3484 := by decide +kernel
theorem block41 : (List.range' 656 16).all check = true := by decide +kernel
theorem blockSum41 : ((List.range' 656 16).map ticks).sum = 4689 := by decide +kernel
theorem block42 : (List.range' 672 16).all check = true := by decide +kernel
theorem blockSum42 : ((List.range' 672 16).map ticks).sum = 4374 := by decide +kernel
theorem block43 : (List.range' 688 16).all check = true := by decide +kernel
theorem blockSum43 : ((List.range' 688 16).map ticks).sum = 2823 := by decide +kernel
theorem block44 : (List.range' 704 16).all check = true := by decide +kernel
theorem blockSum44 : ((List.range' 704 16).map ticks).sum = 2625 := by decide +kernel
theorem block45 : (List.range' 720 16).all check = true := by decide +kernel
theorem blockSum45 : ((List.range' 720 16).map ticks).sum = 3555 := by decide +kernel
theorem block46 : (List.range' 736 16).all check = true := by decide +kernel
theorem blockSum46 : ((List.range' 736 16).map ticks).sum = 3336 := by decide +kernel
theorem block47 : (List.range' 752 16).all check = true := by decide +kernel
theorem blockSum47 : ((List.range' 752 16).map ticks).sum = 2168 := by decide +kernel
theorem block48 : (List.range' 768 16).all check = true := by decide +kernel
theorem blockSum48 : ((List.range' 768 16).map ticks).sum = 2026 := by decide +kernel
theorem block49 : (List.range' 784 16).all check = true := by decide +kernel
theorem blockSum49 : ((List.range' 784 16).map ticks).sum = 2758 := by decide +kernel
theorem block50 : (List.range' 800 16).all check = true := by decide +kernel
theorem blockSum50 : ((List.range' 800 16).map ticks).sum = 2603 := by decide +kernel
theorem block51 : (List.range' 816 16).all check = true := by decide +kernel
theorem blockSum51 : ((List.range' 816 16).map ticks).sum = 1702 := by decide +kernel
theorem block52 : (List.range' 832 16).all check = true := by decide +kernel
theorem blockSum52 : ((List.range' 832 16).map ticks).sum = 1599 := by decide +kernel
theorem block53 : (List.range' 848 16).all check = true := by decide +kernel
theorem blockSum53 : ((List.range' 848 16).map ticks).sum = 2183 := by decide +kernel
theorem block54 : (List.range' 864 16).all check = true := by decide +kernel
theorem blockSum54 : ((List.range' 864 16).map ticks).sum = 2070 := by decide +kernel
theorem block55 : (List.range' 880 16).all check = true := by decide +kernel
theorem blockSum55 : ((List.range' 880 16).map ticks).sum = 1359 := by decide +kernel
theorem block56 : (List.range' 896 16).all check = true := by decide +kernel
theorem blockSum56 : ((List.range' 896 16).map ticks).sum = 1284 := by decide +kernel
theorem block57 : (List.range' 912 16).all check = true := by decide +kernel
theorem blockSum57 : ((List.range' 912 16).map ticks).sum = 1758 := by decide +kernel
theorem block58 : (List.range' 928 16).all check = true := by decide +kernel
theorem blockSum58 : ((List.range' 928 16).map ticks).sum = 1673 := by decide +kernel
theorem block59 : (List.range' 944 16).all check = true := by decide +kernel
theorem blockSum59 : ((List.range' 944 16).map ticks).sum = 1102 := by decide +kernel
theorem block60 : (List.range' 960 16).all check = true := by decide +kernel
theorem blockSum60 : ((List.range' 960 16).map ticks).sum = 1046 := by decide +kernel
theorem block61 : (List.range' 976 16).all check = true := by decide +kernel
theorem blockSum61 : ((List.range' 976 16).map ticks).sum = 1439 := by decide +kernel
theorem block62 : (List.range' 992 16).all check = true := by decide +kernel
theorem blockSum62 : ((List.range' 992 16).map ticks).sum = 1373 := by decide +kernel
theorem block63 : (List.range' 1008 16).all check = true := by decide +kernel
theorem blockSum63 : ((List.range' 1008 16).map ticks).sum = 909 := by decide +kernel

theorem checkBlocks (j : ℕ) (hj : j < 64) :
    (List.range' (j*16) 16).all check = true := by
  interval_cases j
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55
  · exact block56
  · exact block57
  · exact block58
  · exact block59
  · exact block60
  · exact block61
  · exact block62
  · exact block63

theorem checker_at (i : ℕ) (hi : i < 1024) : check i = true := by
  have hj : i/16 < 64 := by omega
  apply List.all_eq_true.mp (checkBlocks (i/16) hj)
  show i ∈ List.range' (i/16*16) 16
  rw [List.mem_range'_1]
  exact ⟨by omega, by omega⟩

end GBLinnikCompactL1
