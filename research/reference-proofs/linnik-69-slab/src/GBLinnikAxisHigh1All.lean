import GBLinnikAxisHighNum1W128
import GBLinnikAxisHighBaseComplete
import GBLinnikDir6PureSharedPowerLink

namespace GBLinnikAxisHigh
open GBLinnikGateFree GBLinnikDir6
private theorem bound_1_0 :
    dominated (pairedBody w1_3 (pairedStart 11 w1_1 w1_2) 0) u1_0 :=
  dom_of_check (a:=pairedStart 11 w1_1 w1_2) (b:=u1_0) step1_0
private theorem bound_1_8 :
    dominated (pairedBody w1_3 (pairedStart 11 w1_1 w1_2) 8) u1_8 :=
  paired_checkpoint_push (w:=w1_3) (u:=pairedStart 11 w1_1 w1_2)
    (a:=u1_0) (b:=u1_8) (start:=0) (len:=8) bound_1_0 step1_8
private theorem bound_1_16 :
    dominated (pairedBody w1_3 (pairedStart 11 w1_1 w1_2) 16) u1_16 :=
  paired_checkpoint_push (w:=w1_3) (u:=pairedStart 11 w1_1 w1_2)
    (a:=u1_8) (b:=u1_16) (start:=8) (len:=8) bound_1_8 step1_16
private theorem bound_1_24 :
    dominated (pairedBody w1_3 (pairedStart 11 w1_1 w1_2) 24) u1_24 :=
  paired_checkpoint_push (w:=w1_3) (u:=pairedStart 11 w1_1 w1_2)
    (a:=u1_16) (b:=u1_24) (start:=16) (len:=8) bound_1_16 step1_24
private theorem bound_1_32 :
    dominated (pairedBody w1_3 (pairedStart 11 w1_1 w1_2) 32) u1_32 :=
  paired_checkpoint_push (w:=w1_3) (u:=pairedStart 11 w1_1 w1_2)
    (a:=u1_24) (b:=u1_32) (start:=24) (len:=8) bound_1_24 step1_32
private theorem bound_1_40 :
    dominated (pairedBody w1_3 (pairedStart 11 w1_1 w1_2) 40) u1_40 :=
  paired_checkpoint_push (w:=w1_3) (u:=pairedStart 11 w1_1 w1_2)
    (a:=u1_32) (b:=u1_40) (start:=32) (len:=8) bound_1_32 step1_40
private theorem bound_1_48 :
    dominated (pairedBody w1_3 (pairedStart 11 w1_1 w1_2) 48) u1_48 :=
  paired_checkpoint_push (w:=w1_3) (u:=pairedStart 11 w1_1 w1_2)
    (a:=u1_40) (b:=u1_48) (start:=40) (len:=8) bound_1_40 step1_48
private theorem bound_1_56 :
    dominated (pairedBody w1_3 (pairedStart 11 w1_1 w1_2) 56) u1_56 :=
  paired_checkpoint_push (w:=w1_3) (u:=pairedStart 11 w1_1 w1_2)
    (a:=u1_48) (b:=u1_56) (start:=48) (len:=8) bound_1_48 step1_56
private theorem bound_1_64 :
    dominated (pairedBody w1_3 (pairedStart 11 w1_1 w1_2) 64) u1_64 :=
  paired_checkpoint_push (w:=w1_3) (u:=pairedStart 11 w1_1 w1_2)
    (a:=u1_56) (b:=u1_64) (start:=56) (len:=8) bound_1_56 step1_64
private theorem bound_1_72 :
    dominated (pairedBody w1_3 (pairedStart 11 w1_1 w1_2) 72) u1_72 :=
  paired_checkpoint_push (w:=w1_3) (u:=pairedStart 11 w1_1 w1_2)
    (a:=u1_64) (b:=u1_72) (start:=64) (len:=8) bound_1_64 step1_72
private theorem bound_1_80 :
    dominated (pairedBody w1_3 (pairedStart 11 w1_1 w1_2) 80) u1_80 :=
  paired_checkpoint_push (w:=w1_3) (u:=pairedStart 11 w1_1 w1_2)
    (a:=u1_72) (b:=u1_80) (start:=72) (len:=8) bound_1_72 step1_80
private theorem bound_1_88 :
    dominated (pairedBody w1_3 (pairedStart 11 w1_1 w1_2) 88) u1_88 :=
  paired_checkpoint_push (w:=w1_3) (u:=pairedStart 11 w1_1 w1_2)
    (a:=u1_80) (b:=u1_88) (start:=80) (len:=8) bound_1_80 step1_88
private theorem bound_1_96 :
    dominated (pairedBody w1_3 (pairedStart 11 w1_1 w1_2) 96) u1_96 :=
  paired_checkpoint_push (w:=w1_3) (u:=pairedStart 11 w1_1 w1_2)
    (a:=u1_88) (b:=u1_96) (start:=88) (len:=8) bound_1_88 step1_96
private theorem bound_1_104 :
    dominated (pairedBody w1_3 (pairedStart 11 w1_1 w1_2) 104) u1_104 :=
  paired_checkpoint_push (w:=w1_3) (u:=pairedStart 11 w1_1 w1_2)
    (a:=u1_96) (b:=u1_104) (start:=96) (len:=8) bound_1_96 step1_104
private theorem bound_1_112 :
    dominated (pairedBody w1_3 (pairedStart 11 w1_1 w1_2) 112) u1_112 :=
  paired_checkpoint_push (w:=w1_3) (u:=pairedStart 11 w1_1 w1_2)
    (a:=u1_104) (b:=u1_112) (start:=104) (len:=8) bound_1_104 step1_112
private theorem bound_1_120 :
    dominated (pairedBody w1_3 (pairedStart 11 w1_1 w1_2) 120) u1_120 :=
  paired_checkpoint_push (w:=w1_3) (u:=pairedStart 11 w1_1 w1_2)
    (a:=u1_112) (b:=u1_120) (start:=112) (len:=8) bound_1_112 step1_120
private theorem bound_1_128 :
    dominated (pairedBody w1_3 (pairedStart 11 w1_1 w1_2) 128) u1_128 :=
  paired_checkpoint_push (w:=w1_3) (u:=pairedStart 11 w1_1 w1_2)
    (a:=u1_120) (b:=u1_128) (start:=120) (len:=8) bound_1_120 step1_128
set_option maxHeartbeats 1000000 in
theorem axisMoment1_86 : moment 1 0 ((26:ℚ)/20) 82 ≤ (51665768744396630661783:ℝ) := by
  have hd := bound_1_80
  have hc := cap1_80
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=80) (j:=2)
    (p:=1) (q:=0) (base:=base) (state:=u1_80) (caps:=caps1_80)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 2<caps1_80.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_80[2] = 51665768744396630661783 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_87 : moment 1 0 ((26:ℚ)/20) 83 ≤ (97169771261898601398993:ℝ) := by
  have hd := bound_1_80
  have hc := cap1_80
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=80) (j:=3)
    (p:=1) (q:=0) (base:=base) (state:=u1_80) (caps:=caps1_80)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 3<caps1_80.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_80[3] = 97169771261898601398993 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_88 : moment 1 0 ((26:ℚ)/20) 84 ≤ (182750875029100636554135:ℝ) := by
  have hd := bound_1_80
  have hc := cap1_80
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=80) (j:=4)
    (p:=1) (q:=0) (base:=base) (state:=u1_80) (caps:=caps1_80)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 4<caps1_80.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_80[4] = 182750875029100636554135 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_89 : moment 1 0 ((26:ℚ)/20) 85 ≤ (343706503475094626283716:ℝ) := by
  have hd := bound_1_80
  have hc := cap1_80
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=80) (j:=5)
    (p:=1) (q:=0) (base:=base) (state:=u1_80) (caps:=caps1_80)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 5<caps1_80.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_80[5] = 343706503475094626283716 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_90 : moment 1 0 ((26:ℚ)/20) 86 ≤ (646421859880363829910706:ℝ) := by
  have hd := bound_1_80
  have hc := cap1_80
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=80) (j:=6)
    (p:=1) (q:=0) (base:=base) (state:=u1_80) (caps:=caps1_80)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 6<caps1_80.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_80[6] = 646421859880363829910706 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_91 : moment 1 0 ((26:ℚ)/20) 87 ≤ (1215750114432930342618424:ℝ) := by
  have hd := bound_1_80
  have hc := cap1_80
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=80) (j:=7)
    (p:=1) (q:=0) (base:=base) (state:=u1_80) (caps:=caps1_80)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 7<caps1_80.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_80[7] = 1215750114432930342618424 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_92 : moment 1 0 ((26:ℚ)/20) 88 ≤ (2286507360735689564530284:ℝ) := by
  have hd := bound_1_88
  have hc := cap1_88
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=88) (j:=0)
    (p:=1) (q:=0) (base:=base) (state:=u1_88) (caps:=caps1_88)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 0<caps1_88.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_88[0] = 2286507360735689564530284 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_93 : moment 1 0 ((26:ℚ)/20) 89 ≤ (4300321133911498088415034:ℝ) := by
  have hd := bound_1_88
  have hc := cap1_88
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=88) (j:=1)
    (p:=1) (q:=0) (base:=base) (state:=u1_88) (caps:=caps1_88)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 1<caps1_88.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_88[1] = 4300321133911498088415034 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_94 : moment 1 0 ((26:ℚ)/20) 90 ≤ (8087777092839515511722603:ℝ) := by
  have hd := bound_1_88
  have hc := cap1_88
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=88) (j:=2)
    (p:=1) (q:=0) (base:=base) (state:=u1_88) (caps:=caps1_88)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 2<caps1_88.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_88[2] = 8087777092839515511722603 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_95 : moment 1 0 ((26:ℚ)/20) 91 ≤ (15210989195116922292782779:ℝ) := by
  have hd := bound_1_88
  have hc := cap1_88
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=88) (j:=3)
    (p:=1) (q:=0) (base:=base) (state:=u1_88) (caps:=caps1_88)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 3<caps1_88.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_88[3] = 15210989195116922292782779 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_96 : moment 1 0 ((26:ℚ)/20) 92 ≤ (28607884420901173696418447:ℝ) := by
  have hd := bound_1_88
  have hc := cap1_88
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=88) (j:=4)
    (p:=1) (q:=0) (base:=base) (state:=u1_88) (caps:=caps1_88)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 4<caps1_88.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_88[4] = 28607884420901173696418447 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_97 : moment 1 0 ((26:ℚ)/20) 93 ≤ (53803933494500815703012264:ℝ) := by
  have hd := bound_1_88
  have hc := cap1_88
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=88) (j:=5)
    (p:=1) (q:=0) (base:=base) (state:=u1_88) (caps:=caps1_88)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 5<caps1_88.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_88[5] = 53803933494500815703012264 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_98 : moment 1 0 ((26:ℚ)/20) 94 ≤ (101191098820493535855822001:ℝ) := by
  have hd := bound_1_88
  have hc := cap1_88
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=88) (j:=6)
    (p:=1) (q:=0) (base:=base) (state:=u1_88) (caps:=caps1_88)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 6<caps1_88.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_88[6] = 101191098820493535855822001 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_99 : moment 1 0 ((26:ℚ)/20) 95 ≤ (190313938320986535196322698:ℝ) := by
  have hd := bound_1_88
  have hc := cap1_88
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=88) (j:=7)
    (p:=1) (q:=0) (base:=base) (state:=u1_88) (caps:=caps1_88)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 7<caps1_88.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_88[7] = 190313938320986535196322698 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_100 : moment 1 0 ((26:ℚ)/20) 96 ≤ (357930643523799269985547259:ℝ) := by
  have hd := bound_1_96
  have hc := cap1_96
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=96) (j:=0)
    (p:=1) (q:=0) (base:=base) (state:=u1_96) (caps:=caps1_96)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 0<caps1_96.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_96[0] = 357930643523799269985547259 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_101 : moment 1 0 ((26:ℚ)/20) 97 ≤ (673173739674735999368043747:ℝ) := by
  have hd := bound_1_96
  have hc := cap1_96
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=96) (j:=1)
    (p:=1) (q:=0) (base:=base) (state:=u1_96) (caps:=caps1_96)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 1<caps1_96.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_96[1] = 673173739674735999368043747 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_102 : moment 1 0 ((26:ℚ)/20) 98 ≤ (1266063389617266557101297459:ℝ) := by
  have hd := bound_1_96
  have hc := cap1_96
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=96) (j:=2)
    (p:=1) (q:=0) (base:=base) (state:=u1_96) (caps:=caps1_96)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 2<caps1_96.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_96[2] = 1266063389617266557101297459 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_103 : moment 1 0 ((26:ℚ)/20) 99 ≤ (2381133446030770776257692822:ℝ) := by
  have hd := bound_1_96
  have hc := cap1_96
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=96) (j:=3)
    (p:=1) (q:=0) (base:=base) (state:=u1_96) (caps:=caps1_96)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 3<caps1_96.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_96[3] = 2381133446030770776257692822 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_104 : moment 1 0 ((26:ℚ)/20) 100 ≤ (4478288002246336750662724713:ℝ) := by
  have hd := bound_1_96
  have hc := cap1_96
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=96) (j:=4)
    (p:=1) (q:=0) (base:=base) (state:=u1_96) (caps:=caps1_96)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 4<caps1_96.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_96[4] = 4478288002246336750662724713 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_105 : moment 1 0 ((26:ℚ)/20) 101 ≤ (8422486133439611071486899831:ℝ) := by
  have hd := bound_1_96
  have hc := cap1_96
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=96) (j:=5)
    (p:=1) (q:=0) (base:=base) (state:=u1_96) (caps:=caps1_96)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 5<caps1_96.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_96[5] = 8422486133439611071486899831 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_106 : moment 1 0 ((26:ℚ)/20) 102 ≤ (15840489185242086070378811558:ℝ) := by
  have hd := bound_1_96
  have hc := cap1_96
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=96) (j:=6)
    (p:=1) (q:=0) (base:=base) (state:=u1_96) (caps:=caps1_96)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 6<caps1_96.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_96[6] = 15840489185242086070378811558 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_107 : moment 1 0 ((26:ℚ)/20) 103 ≤ (29791808932940231800406301711:ℝ) := by
  have hd := bound_1_96
  have hc := cap1_96
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=96) (j:=7)
    (p:=1) (q:=0) (base:=base) (state:=u1_96) (caps:=caps1_96)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 7<caps1_96.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_96[7] = 29791808932940231800406301711 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_108 : moment 1 0 ((26:ℚ)/20) 104 ≤ (56030585238010827376353599824:ℝ) := by
  have hd := bound_1_104
  have hc := cap1_104
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=104) (j:=0)
    (p:=1) (q:=0) (base:=base) (state:=u1_104) (caps:=caps1_104)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 0<caps1_104.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_104[0] = 56030585238010827376353599824 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_109 : moment 1 0 ((26:ℚ)/20) 105 ≤ (105378847224422083279010496823:ℝ) := by
  have hd := bound_1_104
  have hc := cap1_104
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=104) (j:=1)
    (p:=1) (q:=0) (base:=base) (state:=u1_104) (caps:=caps1_104)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 1<caps1_104.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_104[1] = 105378847224422083279010496823 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_110 : moment 1 0 ((26:ℚ)/20) 106 ≤ (198189995610009529741221904199:ℝ) := by
  have hd := bound_1_104
  have hc := cap1_104
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=104) (j:=2)
    (p:=1) (q:=0) (base:=base) (state:=u1_104) (caps:=caps1_104)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 2<caps1_104.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_104[2] = 198189995610009529741221904199 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_111 : moment 1 0 ((26:ℚ)/20) 107 ≤ (372743443247612022118687949852:ℝ) := by
  have hd := bound_1_104
  have hc := cap1_104
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=104) (j:=3)
    (p:=1) (q:=0) (base:=base) (state:=u1_104) (caps:=caps1_104)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 3<caps1_104.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_104[3] = 372743443247612022118687949852 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_112 : moment 1 0 ((26:ℚ)/20) 108 ≤ (701032734051225164681498310349:ℝ) := by
  have hd := bound_1_104
  have hc := cap1_104
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=104) (j:=4)
    (p:=1) (q:=0) (base:=base) (state:=u1_104) (caps:=caps1_104)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 4<caps1_104.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_104[4] = 701032734051225164681498310349 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_113 : moment 1 0 ((26:ℚ)/20) 109 ≤ (1318458857195427632322101206402:ℝ) := by
  have hd := bound_1_104
  have hc := cap1_104
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=104) (j:=5)
    (p:=1) (q:=0) (base:=base) (state:=u1_104) (caps:=caps1_104)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 5<caps1_104.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_104[5] = 1318458857195427632322101206402 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_114 : moment 1 0 ((26:ℚ)/20) 110 ≤ (2479675589571043761263767684785:ℝ) := by
  have hd := bound_1_104
  have hc := cap1_104
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=104) (j:=6)
    (p:=1) (q:=0) (base:=base) (state:=u1_104) (caps:=caps1_104)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 6<caps1_104.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_104[6] = 2479675589571043761263767684785 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_115 : moment 1 0 ((26:ℚ)/20) 111 ≤ (4663619949881456690875890297220:ℝ) := by
  have hd := bound_1_104
  have hc := cap1_104
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=104) (j:=7)
    (p:=1) (q:=0) (base:=base) (state:=u1_104) (caps:=caps1_104)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 7<caps1_104.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_104[7] = 4663619949881456690875890297220 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_116 : moment 1 0 ((26:ℚ)/20) 112 ≤ (8771046958140256943233051553297:ℝ) := by
  have hd := bound_1_112
  have hc := cap1_112
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=112) (j:=0)
    (p:=1) (q:=0) (base:=base) (state:=u1_112) (caps:=caps1_112)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 0<caps1_112.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_112[0] = 8771046958140256943233051553297 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_117 : moment 1 0 ((26:ℚ)/20) 113 ≤ (16496040751202574483481890354957:ℝ) := by
  have hd := bound_1_112
  have hc := cap1_112
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=112) (j:=1)
    (p:=1) (q:=0) (base:=base) (state:=u1_112) (caps:=caps1_112)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 1<caps1_112.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_112[1] = 16496040751202574483481890354957 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_118 : moment 1 0 ((26:ℚ)/20) 114 ≤ (31024729631940303726557428315533:ℝ) := by
  have hd := bound_1_112
  have hc := cap1_112
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=112) (j:=2)
    (p:=1) (q:=0) (base:=base) (state:=u1_112) (caps:=caps1_112)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 2<caps1_112.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_112[2] = 31024729631940303726557428315533 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_119 : moment 1 0 ((26:ℚ)/20) 115 ≤ (58349385967953724988194800555150:ℝ) := by
  have hd := bound_1_112
  have hc := cap1_112
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=112) (j:=3)
    (p:=1) (q:=0) (base:=base) (state:=u1_112) (caps:=caps1_112)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 3<caps1_112.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_112[3] = 58349385967953724988194800555150 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_120 : moment 1 0 ((26:ℚ)/20) 116 ≤ (109739903722871699409538749462984:ℝ) := by
  have hd := bound_1_112
  have hc := cap1_112
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=112) (j:=4)
    (p:=1) (q:=0) (base:=base) (state:=u1_112) (caps:=caps1_112)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 4<caps1_112.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_112[4] = 109739903722871699409538749462984 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_121 : moment 1 0 ((26:ℚ)/20) 117 ≤ (206392000006979759456453863807597:ℝ) := by
  have hd := bound_1_112
  have hc := cap1_112
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=112) (j:=5)
    (p:=1) (q:=0) (base:=base) (state:=u1_112) (caps:=caps1_112)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 5<caps1_112.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_112[5] = 206392000006979759456453863807597 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_122 : moment 1 0 ((26:ℚ)/20) 118 ≤ (388169264066914466318071114406999:ℝ) := by
  have hd := bound_1_112
  have hc := cap1_112
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=112) (j:=6)
    (p:=1) (q:=0) (base:=base) (state:=u1_112) (caps:=caps1_112)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 6<caps1_112.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_112[6] = 388169264066914466318071114406999 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_123 : moment 1 0 ((26:ℚ)/20) 119 ≤ (730044660457549039810487104767654:ℝ) := by
  have hd := bound_1_112
  have hc := cap1_112
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=112) (j:=7)
    (p:=1) (q:=0) (base:=base) (state:=u1_112) (caps:=caps1_112)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 7<caps1_112.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_112[7] = 730044660457549039810487104767654 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_124 : moment 1 0 ((26:ℚ)/20) 120 ≤ (1373022687796057736612258617015550:ℝ) := by
  have hd := bound_1_120
  have hc := cap1_120
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=120) (j:=0)
    (p:=1) (q:=0) (base:=base) (state:=u1_120) (caps:=caps1_120)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 0<caps1_120.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_120[0] = 1373022687796057736612258617015550 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_125 : moment 1 0 ((26:ℚ)/20) 121 ≤ (2582295855706408718544101217759424:ℝ) := by
  have hd := bound_1_120
  have hc := cap1_120
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=120) (j:=1)
    (p:=1) (q:=0) (base:=base) (state:=u1_120) (caps:=caps1_120)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 1<caps1_120.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_120[1] = 2582295855706408718544101217759424 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_126 : moment 1 0 ((26:ℚ)/20) 122 ≤ (4856621777388206136679411880172542:ℝ) := by
  have hd := bound_1_120
  have hc := cap1_120
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=120) (j:=2)
    (p:=1) (q:=0) (base:=base) (state:=u1_120) (caps:=caps1_120)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 2<caps1_120.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_120[2] = 4856621777388206136679411880172542 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_127 : moment 1 0 ((26:ℚ)/20) 123 ≤ (9134032816758303647472961270841193:ℝ) := by
  have hd := bound_1_120
  have hc := cap1_120
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=120) (j:=3)
    (p:=1) (q:=0) (base:=base) (state:=u1_120) (caps:=caps1_120)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 3<caps1_120.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_120[3] = 9134032816758303647472961270841193 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_128 : moment 1 0 ((26:ℚ)/20) 124 ≤ (17178722025680334016964001793576760:ℝ) := by
  have hd := bound_1_120
  have hc := cap1_120
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=120) (j:=4)
    (p:=1) (q:=0) (base:=base) (state:=u1_120) (caps:=caps1_120)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 4<caps1_120.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_120[4] = 17178722025680334016964001793576760 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_129 : moment 1 0 ((26:ℚ)/20) 125 ≤ (32308674202938703803024142462254293:ℝ) := by
  have hd := bound_1_120
  have hc := cap1_120
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=120) (j:=5)
    (p:=1) (q:=0) (base:=base) (state:=u1_120) (caps:=caps1_120)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 5<caps1_120.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_120[5] = 32308674202938703803024142462254293 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_130 : moment 1 0 ((26:ℚ)/20) 126 ≤ (60764149230146057604206102018610791:ℝ) := by
  have hd := bound_1_120
  have hc := cap1_120
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=120) (j:=6)
    (p:=1) (q:=0) (base:=base) (state:=u1_120) (caps:=caps1_120)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 6<caps1_120.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_120[6] = 60764149230146057604206102018610791 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_131 : moment 1 0 ((26:ℚ)/20) 127 ≤ (114281440596148644110366512573230796:ℝ) := by
  have hd := bound_1_120
  have hc := cap1_120
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=120) (j:=7)
    (p:=1) (q:=0) (base:=base) (state:=u1_120) (caps:=caps1_120)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 7<caps1_120.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_120[7] = 114281440596148644110366512573230796 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_132 : moment 1 0 ((26:ℚ)/20) 128 ≤ (214933440693751872949504063134340514:ℝ) := by
  have hd := bound_1_128
  have hc := cap1_128
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=128) (j:=0)
    (p:=1) (q:=0) (base:=base) (state:=u1_128) (caps:=caps1_128)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 0<caps1_128.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_128[0] = 214933440693751872949504063134340514 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_133 : moment 1 0 ((26:ℚ)/20) 129 ≤ (404233475593262026124306509699029610:ℝ) := by
  have hd := bound_1_128
  have hc := cap1_128
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=128) (j:=1)
    (p:=1) (q:=0) (base:=base) (state:=u1_128) (caps:=caps1_128)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 1<caps1_128.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_128[1] = 404233475593262026124306509699029610 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_134 : moment 1 0 ((26:ℚ)/20) 130 ≤ (760257232484507607304486881074738874:ℝ) := by
  have hd := bound_1_128
  have hc := cap1_128
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=128) (j:=2)
    (p:=1) (q:=0) (base:=base) (state:=u1_128) (caps:=caps1_128)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 2<caps1_128.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_128[2] = 760257232484507607304486881074738874 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_135 : moment 1 0 ((26:ℚ)/20) 131 ≤ (1429844618129972361915179533764472971:ℝ) := by
  have hd := bound_1_128
  have hc := cap1_128
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=128) (j:=3)
    (p:=1) (q:=0) (base:=base) (state:=u1_128) (caps:=caps1_128)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 3<caps1_128.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_128[3] = 1429844618129972361915179533764472971 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_136 : moment 1 0 ((26:ℚ)/20) 132 ≤ (2689163015672993901989588892591667363:ℝ) := by
  have hd := bound_1_128
  have hc := cap1_128
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=128) (j:=4)
    (p:=1) (q:=0) (base:=base) (state:=u1_128) (caps:=caps1_128)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 4<caps1_128.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_128[4] = 2689163015672993901989588892591667363 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_137 : moment 1 0 ((26:ℚ)/20) 133 ≤ (5057610899232770579415211687976421752:ℝ) := by
  have hd := bound_1_128
  have hc := cap1_128
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=128) (j:=5)
    (p:=1) (q:=0) (base:=base) (state:=u1_128) (caps:=caps1_128)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 5<caps1_128.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_128[5] = 5057610899232770579415211687976421752 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_138 : moment 1 0 ((26:ℚ)/20) 134 ≤ (9512040682902432628487361305149427713:ℝ) := by
  have hd := bound_1_128
  have hc := cap1_128
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=128) (j:=6)
    (p:=1) (q:=0) (base:=base) (state:=u1_128) (caps:=caps1_128)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 6<caps1_128.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_128[6] = 9512040682902432628487361305149427713 by decide] using h
set_option maxHeartbeats 1000000 in
theorem axisMoment1_139 : moment 1 0 ((26:ℚ)/20) 135 ≤ (17889655759583332628731140285209791857:ℝ) := by
  have hd := bound_1_128
  have hc := cap1_128
  simp only [w1_1,w1_2,w1_3,pureSharedPower_eq] at hd hc
  have h := GBLinnikHighAxisShared.shared_pair_moment (B:=11) (m:=26) (start:=128) (j:=7)
    (p:=1) (q:=0) (base:=base) (state:=u1_128) (caps:=caps1_128)
    (by decide) (by decide) (by norm_num) base_raw base_len hd hc (show 7<caps1_128.length by decide)
  simpa only [Nat.cast_ofNat,Nat.reduceAdd,show caps1_128[7] = 17889655759583332628731140285209791857 by decide] using h
#print axioms axisMoment1_86
end GBLinnikAxisHigh
