import GBLinnikDir6HighReplay1W128
import GBLinnikDir6BaseComplete
import GBLinnikDir6HighPairMoment
import GBLinnikDir6PureSharedPowerLink
import GBLinnikDir6HighCellPilot
namespace GBLinnikDir6
open GBLinnikGateFree
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem hdom_1_0 :
    dominated (pairedBody hrw1_3 (pairedStart 11 hrw1_1 hrw1_2) 0) (decode hrs1_0) :=
  dom_of_check (a:=pairedStart 11 hrw1_1 hrw1_2) (b:=decode hrs1_0) hrst1
private theorem hdom_1_8 :
    dominated (pairedBody hrw1_3 (pairedStart 11 hrw1_1 hrw1_2) 8) (decode hrs1_8) :=
  paired_checkpoint_push (w:=hrw1_3) (u:=pairedStart 11 hrw1_1 hrw1_2)
    (a:=decode hrs1_0) (b:=decode hrs1_8) (start:=0) (len:=8)
    hdom_1_0 hstep1_8
private theorem hdom_1_16 :
    dominated (pairedBody hrw1_3 (pairedStart 11 hrw1_1 hrw1_2) 16) (decode hrs1_16) :=
  paired_checkpoint_push (w:=hrw1_3) (u:=pairedStart 11 hrw1_1 hrw1_2)
    (a:=decode hrs1_8) (b:=decode hrs1_16) (start:=8) (len:=8)
    hdom_1_8 hstep1_16
private theorem hdom_1_24 :
    dominated (pairedBody hrw1_3 (pairedStart 11 hrw1_1 hrw1_2) 24) (decode hrs1_24) :=
  paired_checkpoint_push (w:=hrw1_3) (u:=pairedStart 11 hrw1_1 hrw1_2)
    (a:=decode hrs1_16) (b:=decode hrs1_24) (start:=16) (len:=8)
    hdom_1_16 hstep1_24
private theorem hdom_1_32 :
    dominated (pairedBody hrw1_3 (pairedStart 11 hrw1_1 hrw1_2) 32) (decode hrs1_32) :=
  paired_checkpoint_push (w:=hrw1_3) (u:=pairedStart 11 hrw1_1 hrw1_2)
    (a:=decode hrs1_24) (b:=decode hrs1_32) (start:=24) (len:=8)
    hdom_1_24 hstep1_32
private theorem hdom_1_40 :
    dominated (pairedBody hrw1_3 (pairedStart 11 hrw1_1 hrw1_2) 40) (decode hrs1_40) :=
  paired_checkpoint_push (w:=hrw1_3) (u:=pairedStart 11 hrw1_1 hrw1_2)
    (a:=decode hrs1_32) (b:=decode hrs1_40) (start:=32) (len:=8)
    hdom_1_32 hstep1_40
private theorem hdom_1_48 :
    dominated (pairedBody hrw1_3 (pairedStart 11 hrw1_1 hrw1_2) 48) (decode hrs1_48) :=
  paired_checkpoint_push (w:=hrw1_3) (u:=pairedStart 11 hrw1_1 hrw1_2)
    (a:=decode hrs1_40) (b:=decode hrs1_48) (start:=40) (len:=8)
    hdom_1_40 hstep1_48
private theorem hdom_1_56 :
    dominated (pairedBody hrw1_3 (pairedStart 11 hrw1_1 hrw1_2) 56) (decode hrs1_56) :=
  paired_checkpoint_push (w:=hrw1_3) (u:=pairedStart 11 hrw1_1 hrw1_2)
    (a:=decode hrs1_48) (b:=decode hrs1_56) (start:=48) (len:=8)
    hdom_1_48 hstep1_56
private theorem hdom_1_64 :
    dominated (pairedBody hrw1_3 (pairedStart 11 hrw1_1 hrw1_2) 64) (decode hrs1_64) :=
  paired_checkpoint_push (w:=hrw1_3) (u:=pairedStart 11 hrw1_1 hrw1_2)
    (a:=decode hrs1_56) (b:=decode hrs1_64) (start:=56) (len:=8)
    hdom_1_56 hstep1_64
private theorem hdom_1_72 :
    dominated (pairedBody hrw1_3 (pairedStart 11 hrw1_1 hrw1_2) 72) (decode hrs1_72) :=
  paired_checkpoint_push (w:=hrw1_3) (u:=pairedStart 11 hrw1_1 hrw1_2)
    (a:=decode hrs1_64) (b:=decode hrs1_72) (start:=64) (len:=8)
    hdom_1_64 hstep1_72
private theorem hdom_1_80 :
    dominated (pairedBody hrw1_3 (pairedStart 11 hrw1_1 hrw1_2) 80) (decode hrs1_80) :=
  paired_checkpoint_push (w:=hrw1_3) (u:=pairedStart 11 hrw1_1 hrw1_2)
    (a:=decode hrs1_72) (b:=decode hrs1_80) (start:=72) (len:=8)
    hdom_1_72 hstep1_80
private theorem hdom_1_88 :
    dominated (pairedBody hrw1_3 (pairedStart 11 hrw1_1 hrw1_2) 88) (decode hrs1_88) :=
  paired_checkpoint_push (w:=hrw1_3) (u:=pairedStart 11 hrw1_1 hrw1_2)
    (a:=decode hrs1_80) (b:=decode hrs1_88) (start:=80) (len:=8)
    hdom_1_80 hstep1_88
private theorem hdom_1_96 :
    dominated (pairedBody hrw1_3 (pairedStart 11 hrw1_1 hrw1_2) 96) (decode hrs1_96) :=
  paired_checkpoint_push (w:=hrw1_3) (u:=pairedStart 11 hrw1_1 hrw1_2)
    (a:=decode hrs1_88) (b:=decode hrs1_96) (start:=88) (len:=8)
    hdom_1_88 hstep1_96
private theorem hdom_1_104 :
    dominated (pairedBody hrw1_3 (pairedStart 11 hrw1_1 hrw1_2) 104) (decode hrs1_104) :=
  paired_checkpoint_push (w:=hrw1_3) (u:=pairedStart 11 hrw1_1 hrw1_2)
    (a:=decode hrs1_96) (b:=decode hrs1_104) (start:=96) (len:=8)
    hdom_1_96 hstep1_104
private theorem hdom_1_112 :
    dominated (pairedBody hrw1_3 (pairedStart 11 hrw1_1 hrw1_2) 112) (decode hrs1_112) :=
  paired_checkpoint_push (w:=hrw1_3) (u:=pairedStart 11 hrw1_1 hrw1_2)
    (a:=decode hrs1_104) (b:=decode hrs1_112) (start:=104) (len:=8)
    hdom_1_104 hstep1_112
private theorem hdom_1_120 :
    dominated (pairedBody hrw1_3 (pairedStart 11 hrw1_1 hrw1_2) 120) (decode hrs1_120) :=
  paired_checkpoint_push (w:=hrw1_3) (u:=pairedStart 11 hrw1_1 hrw1_2)
    (a:=decode hrs1_112) (b:=decode hrs1_120) (start:=112) (len:=8)
    hdom_1_112 hstep1_120
private theorem hdom_1_128 :
    dominated (pairedBody hrw1_3 (pairedStart 11 hrw1_1 hrw1_2) 128) (decode hrs1_128) :=
  paired_checkpoint_push (w:=hrw1_3) (u:=pairedStart 11 hrw1_1 hrw1_2)
    (a:=decode hrs1_120) (b:=decode hrs1_128) (start:=120) (len:=8)
    hdom_1_120 hstep1_128
theorem highMoment_1_86 : moment p q (hiTilt 1) 82 ≤ ((499472506993797220859442612055857:ℕ):ℝ) := by
  have hd := hdom_1_80
  have hc := hrwin1_80
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=80) (j:=2)
    (base:=sharedBase) (state:=decode hrs1_80) (caps:=hrc1_80)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 2<hrc1_80.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_80[2] = 499472506993797220859442612055857 by decide] using h
theorem highMoment_1_87 : moment p q (hiTilt 1) 83 ≤ ((1230013629981979165625143193772870:ℕ):ℝ) := by
  have hd := hdom_1_80
  have hc := hrwin1_80
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=80) (j:=3)
    (base:=sharedBase) (state:=decode hrs1_80) (caps:=hrc1_80)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 3<hrc1_80.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_80[3] = 1230013629981979165625143193772870 by decide] using h
theorem highMoment_1_88 : moment p q (hiTilt 1) 84 ≤ ((3029062772104961788399906805988859:ℕ):ℝ) := by
  have hd := hdom_1_80
  have hc := hrwin1_80
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=80) (j:=4)
    (base:=sharedBase) (state:=decode hrs1_80) (caps:=hrc1_80)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 4<hrc1_80.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_80[4] = 3029062772104961788399906805988859 by decide] using h
theorem highMoment_1_89 : moment p q (hiTilt 1) 85 ≤ ((7459447047355622071176303023081394:ℕ):ℝ) := by
  have hd := hdom_1_80
  have hc := hrwin1_80
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=80) (j:=5)
    (base:=sharedBase) (state:=decode hrs1_80) (caps:=hrc1_80)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 5<hrc1_80.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_80[5] = 7459447047355622071176303023081394 by decide] using h
theorem highMoment_1_90 : moment p q (hiTilt 1) 86 ≤ ((18369824569424832576149574323003227:ℕ):ℝ) := by
  have hd := hdom_1_80
  have hc := hrwin1_80
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=80) (j:=6)
    (base:=sharedBase) (state:=decode hrs1_80) (caps:=hrc1_80)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 6<hrc1_80.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_80[6] = 18369824569424832576149574323003227 by decide] using h
theorem highMoment_1_91 : moment p q (hiTilt 1) 87 ≤ ((45237999667442239814559952582795072:ℕ):ℝ) := by
  have hd := hdom_1_80
  have hc := hrwin1_80
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=80) (j:=7)
    (base:=sharedBase) (state:=decode hrs1_80) (caps:=hrc1_80)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 7<hrc1_80.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_80[7] = 45237999667442239814559952582795072 by decide] using h
theorem highMoment_1_92 : moment p q (hiTilt 1) 88 ≤ ((111404260787840612731349900078301624:ℕ):ℝ) := by
  have hd := hdom_1_88
  have hc := hrwin1_88
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=88) (j:=0)
    (base:=sharedBase) (state:=decode hrs1_88) (caps:=hrc1_88)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 0<hrc1_88.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_88[0] = 111404260787840612731349900078301624 by decide] using h
theorem highMoment_1_93 : moment p q (hiTilt 1) 89 ≤ ((274346993193250091770750151399109914:ℕ):ℝ) := by
  have hd := hdom_1_88
  have hc := hrwin1_88
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=88) (j:=1)
    (base:=sharedBase) (state:=decode hrs1_88) (caps:=hrc1_88)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 1<hrc1_88.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_88[1] = 274346993193250091770750151399109914 by decide] using h
theorem highMoment_1_94 : moment p q (hiTilt 1) 90 ≤ ((675613963254390932233904177394868337:ℕ):ℝ) := by
  have hd := hdom_1_88
  have hc := hrwin1_88
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=88) (j:=2)
    (base:=sharedBase) (state:=decode hrs1_88) (caps:=hrc1_88)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 2<hrc1_88.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_88[2] = 675613963254390932233904177394868337 by decide] using h
theorem highMoment_1_95 : moment p q (hiTilt 1) 91 ≤ ((1663784357094469565836154915791003666:ℕ):ℝ) := by
  have hd := hdom_1_88
  have hc := hrwin1_88
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=88) (j:=3)
    (base:=sharedBase) (state:=decode hrs1_88) (caps:=hrc1_88)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 3<hrc1_88.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_88[3] = 1663784357094469565836154915791003666 by decide] using h
theorem highMoment_1_96 : moment p q (hiTilt 1) 92 ≤ ((4097278304674640880162132611762780793:ℕ):ℝ) := by
  have hd := hdom_1_88
  have hc := hrwin1_88
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=88) (j:=4)
    (base:=sharedBase) (state:=decode hrs1_88) (caps:=hrc1_88)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 4<hrc1_88.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_88[4] = 4097278304674640880162132611762780793 by decide] using h
theorem highMoment_1_97 : moment p q (hiTilt 1) 93 ≤ ((10090063474654815268741285686009121023:ℕ):ℝ) := by
  have hd := hdom_1_88
  have hc := hrwin1_88
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=88) (j:=5)
    (base:=sharedBase) (state:=decode hrs1_88) (caps:=hrc1_88)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 5<hrc1_88.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_88[5] = 10090063474654815268741285686009121023 by decide] using h
theorem highMoment_1_98 : moment p q (hiTilt 1) 94 ≤ ((24848051522552106959416565158906614252:ℕ):ℝ) := by
  have hd := hdom_1_88
  have hc := hrwin1_88
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=88) (j:=6)
    (base:=sharedBase) (state:=decode hrs1_88) (caps:=hrc1_88)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 6<hrc1_88.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_88[6] = 24848051522552106959416565158906614252 by decide] using h
theorem highMoment_1_99 : moment p q (hiTilt 1) 95 ≤ ((61191455775305299196278435827656884491:ℕ):ℝ) := by
  have hd := hdom_1_88
  have hc := hrwin1_88
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=88) (j:=7)
    (base:=sharedBase) (state:=decode hrs1_88) (caps:=hrc1_88)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 7<hrc1_88.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_88[7] = 61191455775305299196278435827656884491 by decide] using h
theorem highMoment_1_100 : moment p q (hiTilt 1) 96 ≤ ((150691673261356628638370682121405094916:ℕ):ℝ) := by
  have hd := hdom_1_96
  have hc := hrwin1_96
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=96) (j:=0)
    (base:=sharedBase) (state:=decode hrs1_96) (caps:=hrc1_96)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 0<hrc1_96.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_96[0] = 150691673261356628638370682121405094916 by decide] using h
theorem highMoment_1_101 : moment p q (hiTilt 1) 97 ≤ ((371097229843583650336004590853947748714:ℕ):ℝ) := by
  have hd := hdom_1_96
  have hc := hrwin1_96
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=96) (j:=1)
    (base:=sharedBase) (state:=decode hrs1_96) (caps:=hrc1_96)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 1<hrc1_96.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_96[1] = 371097229843583650336004590853947748714 by decide] using h
theorem highMoment_1_102 : moment p q (hiTilt 1) 98 ≤ ((913873689765422392016435835297725318467:ℕ):ℝ) := by
  have hd := hdom_1_96
  have hc := hrwin1_96
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=96) (j:=2)
    (base:=sharedBase) (state:=decode hrs1_96) (caps:=hrc1_96)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 2<hrc1_96.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_96[2] = 913873689765422392016435835297725318467 by decide] using h
theorem highMoment_1_103 : moment p q (hiTilt 1) 99 ≤ ((2250529139220567261425206402877907933260:ℕ):ℝ) := by
  have hd := hdom_1_96
  have hc := hrwin1_96
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=96) (j:=3)
    (base:=sharedBase) (state:=decode hrs1_96) (caps:=hrc1_96)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 3<hrc1_96.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_96[3] = 2250529139220567261425206402877907933260 by decide] using h
theorem highMoment_1_104 : moment p q (hiTilt 1) 100 ≤ ((5542211698272530287885528648421822236015:ℕ):ℝ) := by
  have hd := hdom_1_96
  have hc := hrwin1_96
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=96) (j:=4)
    (base:=sharedBase) (state:=decode hrs1_96) (caps:=hrc1_96)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 4<hrc1_96.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_96[4] = 5542211698272530287885528648421822236015 by decide] using h
theorem highMoment_1_105 : moment p q (hiTilt 1) 101 ≤ ((13648395056122018340568397243902153970928:ℕ):ℝ) := by
  have hd := hdom_1_96
  have hc := hrwin1_96
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=96) (j:=5)
    (base:=sharedBase) (state:=decode hrs1_96) (caps:=hrc1_96)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 5<hrc1_96.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_96[5] = 13648395056122018340568397243902153970928 by decide] using h
theorem highMoment_1_106 : moment p q (hiTilt 1) 102 ≤ ((33610893856509169524464171762053831381675:ℕ):ℝ) := by
  have hd := hdom_1_96
  have hc := hrwin1_96
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=96) (j:=6)
    (base:=sharedBase) (state:=decode hrs1_96) (caps:=hrc1_96)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 6<hrc1_96.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_96[6] = 33610893856509169524464171762053831381675 by decide] using h
theorem highMoment_1_107 : moment p q (hiTilt 1) 103 ≤ ((82771064999979267764518834227786570215770:ℕ):ℝ) := by
  have hd := hdom_1_96
  have hc := hrwin1_96
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=96) (j:=7)
    (base:=sharedBase) (state:=decode hrs1_96) (caps:=hrc1_96)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 7<hrc1_96.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_96[7] = 82771064999979267764518834227786570215770 by decide] using h
theorem highMoment_1_108 : moment p q (hiTilt 1) 104 ≤ ((203834194659576503522205298656922050983320:ℕ):ℝ) := by
  have hd := hdom_1_104
  have hc := hrwin1_104
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=104) (j:=0)
    (base:=sharedBase) (state:=decode hrs1_104) (caps:=hrc1_104)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 0<hrc1_104.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_104[0] = 203834194659576503522205298656922050983320 by decide] using h
theorem highMoment_1_109 : moment p q (hiTilt 1) 105 ≤ ((501967418015843719212508120373344194181832:ℕ):ℝ) := by
  have hd := hdom_1_104
  have hc := hrwin1_104
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=104) (j:=1)
    (base:=sharedBase) (state:=decode hrs1_104) (caps:=hrc1_104)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 1<hrc1_104.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_104[1] = 501967418015843719212508120373344194181832 by decide] using h
theorem highMoment_1_110 : moment p q (hiTilt 1) 106 ≤ ((1236158097351783990811636194213220887793367:ℕ):ℝ) := by
  have hd := hdom_1_104
  have hc := hrwin1_104
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=104) (j:=2)
    (base:=sharedBase) (state:=decode hrs1_104) (caps:=hrc1_104)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 2<hrc1_104.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_104[2] = 1236158097351783990811636194213220887793367 by decide] using h
theorem highMoment_1_111 : moment p q (hiTilt 1) 107 ≤ ((3044195290768369476345527300764277848700605:ℕ):ℝ) := by
  have hd := hdom_1_104
  have hc := hrwin1_104
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=104) (j:=3)
    (base:=sharedBase) (state:=decode hrs1_104) (caps:=hrc1_104)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 3<hrc1_104.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_104[3] = 3044195290768369476345527300764277848700605 by decide] using h
theorem highMoment_1_112 : moment p q (hiTilt 1) 108 ≤ ((7496715052597463719298751036280581151255845:ℕ):ℝ) := by
  have hd := hdom_1_104
  have hc := hrwin1_104
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=104) (j:=4)
    (base:=sharedBase) (state:=decode hrs1_104) (caps:=hrc1_104)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 4<hrc1_104.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_104[4] = 7496715052597463719298751036280581151255845 by decide] using h
theorem highMoment_1_113 : moment p q (hiTilt 1) 109 ≤ ((18461606920934240798236417323281132006578294:ℕ):ℝ) := by
  have hd := hdom_1_104
  have hc := hrwin1_104
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=104) (j:=5)
    (base:=sharedBase) (state:=decode hrs1_104) (caps:=hrc1_104)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 5<hrc1_104.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_104[5] = 18461606920934240798236417323281132006578294 by decide] using h
theorem highMoment_1_114 : moment p q (hiTilt 1) 110 ≤ ((45464037145894602703617368469215155085380151:ℕ):ℝ) := by
  have hd := hdom_1_104
  have hc := hrwin1_104
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=104) (j:=6)
    (base:=sharedBase) (state:=decode hrs1_104) (caps:=hrc1_104)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 6<hrc1_104.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_104[6] = 45464037145894602703617368469215155085380151 by decide] using h
theorem highMoment_1_115 : moment p q (hiTilt 1) 111 ≤ ((111960930108822559732482959342569465162670853:ℕ):ℝ) := by
  have hd := hdom_1_104
  have hc := hrwin1_104
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=104) (j:=7)
    (base:=sharedBase) (state:=decode hrs1_104) (caps:=hrc1_104)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 7<hrc1_104.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_104[7] = 111960930108822559732482959342569465162670853 by decide] using h
theorem highMoment_1_116 : moment p q (hiTilt 1) 112 ≤ ((275717931719071725481547699915809278230133367:ℕ):ℝ) := by
  have hd := hdom_1_112
  have hc := hrwin1_112
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=112) (j:=0)
    (base:=sharedBase) (state:=decode hrs1_112) (caps:=hrc1_112)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 0<hrc1_112.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_112[0] = 275717931719071725481547699915809278230133367 by decide] using h
theorem highMoment_1_117 : moment p q (hiTilt 1) 113 ≤ ((678990214178945516383922180415092425042663800:ℕ):ℝ) := by
  have hd := hdom_1_112
  have hc := hrwin1_112
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=112) (j:=1)
    (base:=sharedBase) (state:=decode hrs1_112) (caps:=hrc1_112)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 1<hrc1_112.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_112[1] = 678990214178945516383922180415092425042663800 by decide] using h
theorem highMoment_1_118 : moment p q (hiTilt 1) 114 ≤ ((1672099125138375606971248328057676163303735103:ℕ):ℝ) := by
  have hd := hdom_1_112
  have hc := hrwin1_112
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=112) (j:=2)
    (base:=sharedBase) (state:=decode hrs1_112) (caps:=hrc1_112)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 2<hrc1_112.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_112[2] = 1672099125138375606971248328057676163303735103 by decide] using h
theorem highMoment_1_119 : moment p q (hiTilt 1) 115 ≤ ((4117755211054653474872369307955579991343071238:ℕ):ℝ) := by
  have hd := hdom_1_112
  have hc := hrwin1_112
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=112) (j:=3)
    (base:=sharedBase) (state:=decode hrs1_112) (caps:=hrc1_112)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 3<hrc1_112.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_112[3] = 4117755211054653474872369307955579991343071238 by decide] using h
theorem highMoment_1_120 : moment p q (hiTilt 1) 116 ≤ ((10140492134257739571584608543938487253946564417:ℕ):ℝ) := by
  have hd := hdom_1_112
  have hc := hrwin1_112
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=112) (j:=4)
    (base:=sharedBase) (state:=decode hrs1_112) (caps:=hrc1_112)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 4<hrc1_112.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_112[4] = 10140492134257739571584608543938487253946564417 by decide] using h
theorem highMoment_1_121 : moment p q (hiTilt 1) 117 ≤ ((24972242332775092635831991043799653371851832350:ℕ):ℝ) := by
  have hd := hdom_1_112
  have hc := hrwin1_112
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=112) (j:=5)
    (base:=sharedBase) (state:=decode hrs1_112) (caps:=hrc1_112)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 5<hrc1_112.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_112[5] = 24972242332775092635831991043799653371851832350 by decide] using h
theorem highMoment_1_122 : moment p q (hiTilt 1) 118 ≤ ((61497300171421430719144556575193001052971374558:ℕ):ℝ) := by
  have hd := hdom_1_112
  have hc := hrwin1_112
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=112) (j:=6)
    (base:=sharedBase) (state:=decode hrs1_112) (caps:=hrc1_112)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 6<hrc1_112.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_112[6] = 61497300171421430719144556575193001052971374558 by decide] using h
theorem highMoment_1_123 : moment p q (hiTilt 1) 119 ≤ ((151444867731067214518442178666088725515922495316:ℕ):ℝ) := by
  have hd := hdom_1_112
  have hc := hrwin1_112
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=112) (j:=7)
    (base:=sharedBase) (state:=decode hrs1_112) (caps:=hrc1_112)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 7<hrc1_112.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_112[7] = 151444867731067214518442178666088725515922495316 by decide] using h
theorem highMoment_1_124 : moment p q (hiTilt 1) 120 ≤ ((372952125903130082814701469052161674973022678637:ℕ):ℝ) := by
  have hd := hdom_1_120
  have hc := hrwin1_120
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=120) (j:=0)
    (base:=sharedBase) (state:=decode hrs1_120) (caps:=hrc1_120)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 0<hrc1_120.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_120[0] = 372952125903130082814701469052161674973022678637 by decide] using h
theorem highMoment_1_125 : moment p q (hiTilt 1) 121 ≤ ((918441711331139598763311037966160676536225018451:ℕ):ℝ) := by
  have hd := hdom_1_120
  have hc := hrwin1_120
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=120) (j:=1)
    (base:=sharedBase) (state:=decode hrs1_120) (caps:=hrc1_120)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 1<hrc1_120.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_120[1] = 918441711331139598763311037966160676536225018451 by decide] using h
theorem highMoment_1_126 : moment p q (hiTilt 1) 122 ≤ ((2261778710746344785534907054827061975703582787050:ℕ):ℝ) := by
  have hd := hdom_1_120
  have hc := hrwin1_120
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=120) (j:=2)
    (base:=sharedBase) (state:=decode hrs1_120) (caps:=hrc1_120)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 2<hrc1_120.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_120[2] = 2261778710746344785534907054827061975703582787050 by decide] using h
theorem highMoment_1_127 : moment p q (hiTilt 1) 123 ≤ ((5569915740924788687422222813977332505087013860212:ℕ):ℝ) := by
  have hd := hdom_1_120
  have hc := hrwin1_120
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=120) (j:=3)
    (base:=sharedBase) (state:=decode hrs1_120) (caps:=hrc1_120)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 3<hrc1_120.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_120[3] = 5569915740924788687422222813977332505087013860212 by decide] using h
theorem highMoment_1_128 : moment p q (hiTilt 1) 124 ≤ ((13716621022223688422177785803237476294035429307599:ℕ):ℝ) := by
  have hd := hdom_1_120
  have hc := hrwin1_120
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=120) (j:=4)
    (base:=sharedBase) (state:=decode hrs1_120) (caps:=hrc1_120)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 4<hrc1_120.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_120[4] = 13716621022223688422177785803237476294035429307599 by decide] using h
theorem highMoment_1_129 : moment p q (hiTilt 1) 125 ≤ ((33778911800919927973265536835318577993526731274762:ℕ):ℝ) := by
  have hd := hdom_1_120
  have hc := hrwin1_120
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=120) (j:=5)
    (base:=sharedBase) (state:=decode hrs1_120) (caps:=hrc1_120)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 5<hrc1_120.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_120[5] = 33778911800919927973265536835318577993526731274762 by decide] using h
theorem highMoment_1_130 : moment p q (hiTilt 1) 126 ≤ ((83184837008208775914468320664765044888956175678455:ℕ):ℝ) := by
  have hd := hdom_1_120
  have hc := hrwin1_120
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=120) (j:=6)
    (base:=sharedBase) (state:=decode hrs1_120) (caps:=hrc1_120)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 6<hrc1_120.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_120[6] = 83184837008208775914468320664765044888956175678455 by decide] using h
theorem highMoment_1_131 : moment p q (hiTilt 1) 127 ≤ ((204853168677238072864034468008088681836175352485163:ℕ):ℝ) := by
  have hd := hdom_1_120
  have hc := hrwin1_120
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=120) (j:=7)
    (base:=sharedBase) (state:=decode hrs1_120) (caps:=hrc1_120)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 7<hrc1_120.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_120[7] = 204853168677238072864034468008088681836175352485163 by decide] using h
theorem highMoment_1_132 : moment p q (hiTilt 1) 128 ≤ ((504476819386085535186775251722145851343660030985058:ℕ):ℝ) := by
  have hd := hdom_1_128
  have hc := hrwin1_128
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=128) (j:=0)
    (base:=sharedBase) (state:=decode hrs1_128) (caps:=hrc1_128)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 0<hrc1_128.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_128[0] = 504476819386085535186775251722145851343660030985058 by decide] using h
theorem highMoment_1_133 : moment p q (hiTilt 1) 129 ≤ ((1242337894249153180748014908067240193075621329308182:ℕ):ℝ) := by
  have hd := hdom_1_128
  have hc := hrwin1_128
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=128) (j:=1)
    (base:=sharedBase) (state:=decode hrs1_128) (caps:=hrc1_128)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 1<hrc1_128.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_128[1] = 1242337894249153180748014908067240193075621329308182 by decide] using h
theorem highMoment_1_134 : moment p q (hiTilt 1) 130 ≤ ((3059414001925830348410228233696065161173506373739407:ℕ):ℝ) := by
  have hd := hdom_1_128
  have hc := hrwin1_128
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=128) (j:=2)
    (base:=sharedBase) (state:=decode hrs1_128) (caps:=hrc1_128)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 2<hrc1_128.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_128[2] = 3059414001925830348410228233696065161173506373739407 by decide] using h
theorem highMoment_1_135 : moment p q (hiTilt 1) 131 ≤ ((7534193463958932754757545150534659005457967937539049:ℕ):ℝ) := by
  have hd := hdom_1_128
  have hc := hrwin1_128
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=128) (j:=3)
    (base:=sharedBase) (state:=decode hrs1_128) (caps:=hrc1_128)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 3<hrc1_128.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_128[3] = 7534193463958932754757545150534659005457967937539049 by decide] using h
theorem highMoment_1_136 : moment p q (hiTilt 1) 132 ≤ ((18553903186017493674296406266686843162356121088106905:ℕ):ℝ) := by
  have hd := hdom_1_128
  have hc := hrwin1_128
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=128) (j:=4)
    (base:=sharedBase) (state:=decode hrs1_128) (caps:=hrc1_128)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 4<hrc1_128.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_128[4] = 18553903186017493674296406266686843162356121088106905 by decide] using h
theorem highMoment_1_137 : moment p q (hiTilt 1) 133 ≤ ((45691330512054530280267950891214139754115208979520909:ℕ):ℝ) := by
  have hd := hdom_1_128
  have hc := hrwin1_128
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=128) (j:=5)
    (base:=sharedBase) (state:=decode hrs1_128) (caps:=hrc1_128)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 5<hrc1_128.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_128[5] = 45691330512054530280267950891214139754115208979520909 by decide] using h
theorem highMoment_1_138 : moment p q (hiTilt 1) 134 ≤ ((112520673659886787030604496941987372933862491314347181:ℕ):ℝ) := by
  have hd := hdom_1_128
  have hc := hrwin1_128
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=128) (j:=6)
    (base:=sharedBase) (state:=decode hrs1_128) (caps:=hrc1_128)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 6<hrc1_128.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_128[6] = 112520673659886787030604496941987372933862491314347181 by decide] using h
theorem highMoment_1_139 : moment p q (hiTilt 1) 135 ≤ ((277096374034159684581561508122361155149854460567873764:ℕ):ℝ) := by
  have hd := hdom_1_128
  have hc := hrwin1_128
  simp only [hrw1_1,hrw1_2,hrw1_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=38) (start:=128) (j:=7)
    (base:=sharedBase) (state:=decode hrs1_128) (caps:=hrc1_128)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 7<hrc1_128.length by decide)
  rw [show hiTilt 1=((38:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc1_128[7] = 277096374034159684581561508122361155149854460567873764 by decide] using h
end GBLinnikDir6
