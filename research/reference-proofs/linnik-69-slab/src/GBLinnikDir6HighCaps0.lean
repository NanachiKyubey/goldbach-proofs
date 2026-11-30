import GBLinnikDir6HighReplay0W128
import GBLinnikDir6BaseComplete
import GBLinnikDir6HighPairMoment
import GBLinnikDir6PureSharedPowerLink
import GBLinnikDir6HighCellPilot
namespace GBLinnikDir6
open GBLinnikGateFree
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem hdom_0_0 :
    dominated (pairedBody hrw0_3 (pairedStart 11 hrw0_1 hrw0_2) 0) (decode hrs0_0) :=
  dom_of_check (a:=pairedStart 11 hrw0_1 hrw0_2) (b:=decode hrs0_0) hrst0
private theorem hdom_0_8 :
    dominated (pairedBody hrw0_3 (pairedStart 11 hrw0_1 hrw0_2) 8) (decode hrs0_8) :=
  paired_checkpoint_push (w:=hrw0_3) (u:=pairedStart 11 hrw0_1 hrw0_2)
    (a:=decode hrs0_0) (b:=decode hrs0_8) (start:=0) (len:=8)
    hdom_0_0 hstep0_8
private theorem hdom_0_16 :
    dominated (pairedBody hrw0_3 (pairedStart 11 hrw0_1 hrw0_2) 16) (decode hrs0_16) :=
  paired_checkpoint_push (w:=hrw0_3) (u:=pairedStart 11 hrw0_1 hrw0_2)
    (a:=decode hrs0_8) (b:=decode hrs0_16) (start:=8) (len:=8)
    hdom_0_8 hstep0_16
private theorem hdom_0_24 :
    dominated (pairedBody hrw0_3 (pairedStart 11 hrw0_1 hrw0_2) 24) (decode hrs0_24) :=
  paired_checkpoint_push (w:=hrw0_3) (u:=pairedStart 11 hrw0_1 hrw0_2)
    (a:=decode hrs0_16) (b:=decode hrs0_24) (start:=16) (len:=8)
    hdom_0_16 hstep0_24
private theorem hdom_0_32 :
    dominated (pairedBody hrw0_3 (pairedStart 11 hrw0_1 hrw0_2) 32) (decode hrs0_32) :=
  paired_checkpoint_push (w:=hrw0_3) (u:=pairedStart 11 hrw0_1 hrw0_2)
    (a:=decode hrs0_24) (b:=decode hrs0_32) (start:=24) (len:=8)
    hdom_0_24 hstep0_32
private theorem hdom_0_40 :
    dominated (pairedBody hrw0_3 (pairedStart 11 hrw0_1 hrw0_2) 40) (decode hrs0_40) :=
  paired_checkpoint_push (w:=hrw0_3) (u:=pairedStart 11 hrw0_1 hrw0_2)
    (a:=decode hrs0_32) (b:=decode hrs0_40) (start:=32) (len:=8)
    hdom_0_32 hstep0_40
private theorem hdom_0_48 :
    dominated (pairedBody hrw0_3 (pairedStart 11 hrw0_1 hrw0_2) 48) (decode hrs0_48) :=
  paired_checkpoint_push (w:=hrw0_3) (u:=pairedStart 11 hrw0_1 hrw0_2)
    (a:=decode hrs0_40) (b:=decode hrs0_48) (start:=40) (len:=8)
    hdom_0_40 hstep0_48
private theorem hdom_0_56 :
    dominated (pairedBody hrw0_3 (pairedStart 11 hrw0_1 hrw0_2) 56) (decode hrs0_56) :=
  paired_checkpoint_push (w:=hrw0_3) (u:=pairedStart 11 hrw0_1 hrw0_2)
    (a:=decode hrs0_48) (b:=decode hrs0_56) (start:=48) (len:=8)
    hdom_0_48 hstep0_56
private theorem hdom_0_64 :
    dominated (pairedBody hrw0_3 (pairedStart 11 hrw0_1 hrw0_2) 64) (decode hrs0_64) :=
  paired_checkpoint_push (w:=hrw0_3) (u:=pairedStart 11 hrw0_1 hrw0_2)
    (a:=decode hrs0_56) (b:=decode hrs0_64) (start:=56) (len:=8)
    hdom_0_56 hstep0_64
private theorem hdom_0_72 :
    dominated (pairedBody hrw0_3 (pairedStart 11 hrw0_1 hrw0_2) 72) (decode hrs0_72) :=
  paired_checkpoint_push (w:=hrw0_3) (u:=pairedStart 11 hrw0_1 hrw0_2)
    (a:=decode hrs0_64) (b:=decode hrs0_72) (start:=64) (len:=8)
    hdom_0_64 hstep0_72
private theorem hdom_0_80 :
    dominated (pairedBody hrw0_3 (pairedStart 11 hrw0_1 hrw0_2) 80) (decode hrs0_80) :=
  paired_checkpoint_push (w:=hrw0_3) (u:=pairedStart 11 hrw0_1 hrw0_2)
    (a:=decode hrs0_72) (b:=decode hrs0_80) (start:=72) (len:=8)
    hdom_0_72 hstep0_80
private theorem hdom_0_88 :
    dominated (pairedBody hrw0_3 (pairedStart 11 hrw0_1 hrw0_2) 88) (decode hrs0_88) :=
  paired_checkpoint_push (w:=hrw0_3) (u:=pairedStart 11 hrw0_1 hrw0_2)
    (a:=decode hrs0_80) (b:=decode hrs0_88) (start:=80) (len:=8)
    hdom_0_80 hstep0_88
private theorem hdom_0_96 :
    dominated (pairedBody hrw0_3 (pairedStart 11 hrw0_1 hrw0_2) 96) (decode hrs0_96) :=
  paired_checkpoint_push (w:=hrw0_3) (u:=pairedStart 11 hrw0_1 hrw0_2)
    (a:=decode hrs0_88) (b:=decode hrs0_96) (start:=88) (len:=8)
    hdom_0_88 hstep0_96
private theorem hdom_0_104 :
    dominated (pairedBody hrw0_3 (pairedStart 11 hrw0_1 hrw0_2) 104) (decode hrs0_104) :=
  paired_checkpoint_push (w:=hrw0_3) (u:=pairedStart 11 hrw0_1 hrw0_2)
    (a:=decode hrs0_96) (b:=decode hrs0_104) (start:=96) (len:=8)
    hdom_0_96 hstep0_104
private theorem hdom_0_112 :
    dominated (pairedBody hrw0_3 (pairedStart 11 hrw0_1 hrw0_2) 112) (decode hrs0_112) :=
  paired_checkpoint_push (w:=hrw0_3) (u:=pairedStart 11 hrw0_1 hrw0_2)
    (a:=decode hrs0_104) (b:=decode hrs0_112) (start:=104) (len:=8)
    hdom_0_104 hstep0_112
private theorem hdom_0_120 :
    dominated (pairedBody hrw0_3 (pairedStart 11 hrw0_1 hrw0_2) 120) (decode hrs0_120) :=
  paired_checkpoint_push (w:=hrw0_3) (u:=pairedStart 11 hrw0_1 hrw0_2)
    (a:=decode hrs0_112) (b:=decode hrs0_120) (start:=112) (len:=8)
    hdom_0_112 hstep0_120
private theorem hdom_0_128 :
    dominated (pairedBody hrw0_3 (pairedStart 11 hrw0_1 hrw0_2) 128) (decode hrs0_128) :=
  paired_checkpoint_push (w:=hrw0_3) (u:=pairedStart 11 hrw0_1 hrw0_2)
    (a:=decode hrs0_120) (b:=decode hrs0_128) (start:=120) (len:=8)
    hdom_0_120 hstep0_128
theorem highMoment_0_86 : moment p q (hiTilt 0) 82 ≤ ((424650085450495609832528162196090972410585370760:ℕ):ℝ) := by
  have hd := hdom_0_80
  have hc := hrwin0_80
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=80) (j:=2)
    (base:=sharedBase) (state:=decode hrs0_80) (caps:=hrc0_80)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 2<hrc0_80.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_80[2] = 424650085450495609832528162196090972410585370760 by decide] using h
theorem highMoment_0_87 : moment p q (hiTilt 0) 83 ≤ ((1573559149085526919768790819252012176126665070075:ℕ):ℝ) := by
  have hd := hdom_0_80
  have hc := hrwin0_80
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=80) (j:=3)
    (base:=sharedBase) (state:=decode hrs0_80) (caps:=hrc0_80)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 3<hrc0_80.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_80[3] = 1573559149085526919768790819252012176126665070075 by decide] using h
theorem highMoment_0_88 : moment p q (hiTilt 0) 84 ≤ ((5830892272385410957906070165361494908207050651457:ℕ):ℝ) := by
  have hd := hdom_0_80
  have hc := hrwin0_80
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=80) (j:=4)
    (base:=sharedBase) (state:=decode hrs0_80) (caps:=hrc0_80)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 4<hrc0_80.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_80[4] = 5830892272385410957906070165361494908207050651457 by decide] using h
theorem highMoment_0_89 : moment p q (hiTilt 0) 85 ≤ ((21606630655827105649921235118669296002919058188711:ℕ):ℝ) := by
  have hd := hdom_0_80
  have hc := hrwin0_80
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=80) (j:=5)
    (base:=sharedBase) (state:=decode hrs0_80) (caps:=hrc0_80)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 5<hrc0_80.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_80[5] = 21606630655827105649921235118669296002919058188711 by decide] using h
theorem highMoment_0_90 : moment p q (hiTilt 0) 86 ≤ ((80064345911177030192969500044550610315254553595950:ℕ):ℝ) := by
  have hd := hdom_0_80
  have hc := hrwin0_80
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=80) (j:=6)
    (base:=sharedBase) (state:=decode hrs0_80) (caps:=hrc0_80)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 6<hrc0_80.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_80[6] = 80064345911177030192969500044550610315254553595950 by decide] using h
theorem highMoment_0_91 : moment p q (hiTilt 0) 87 ≤ ((296682103753594280664287253886939112217003049752463:ℕ):ℝ) := by
  have hd := hdom_0_80
  have hc := hrwin0_80
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=80) (j:=7)
    (base:=sharedBase) (state:=decode hrs0_80) (caps:=hrc0_80)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 7<hrc0_80.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_80[7] = 296682103753594280664287253886939112217003049752463 by decide] using h
theorem highMoment_0_92 : moment p q (hiTilt 0) 88 ≤ ((1099369358925558342619912163476547690877660763907286:ℕ):ℝ) := by
  have hd := hdom_0_88
  have hc := hrwin0_88
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=88) (j:=0)
    (base:=sharedBase) (state:=decode hrs0_88) (caps:=hrc0_88)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 0<hrc0_88.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_88[0] = 1099369358925558342619912163476547690877660763907286 by decide] using h
theorem highMoment_0_93 : moment p q (hiTilt 0) 89 ≤ ((4073764926918540694536094563522386667915588762032086:ℕ):ℝ) := by
  have hd := hdom_0_88
  have hc := hrwin0_88
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=88) (j:=1)
    (base:=sharedBase) (state:=decode hrs0_88) (caps:=hrc0_88)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 1<hrc0_88.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_88[1] = 4073764926918540694536094563522386667915588762032086 by decide] using h
theorem highMoment_0_94 : moment p q (hiTilt 0) 90 ≤ ((15095530144597084377410187637989338309522710346474701:ℕ):ℝ) := by
  have hd := hdom_0_88
  have hc := hrwin0_88
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=88) (j:=2)
    (base:=sharedBase) (state:=decode hrs0_88) (caps:=hrc0_88)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 2<hrc0_88.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_88[2] = 15095530144597084377410187637989338309522710346474701 by decide] using h
theorem highMoment_0_95 : moment p q (hiTilt 0) 91 ≤ ((55937215052673749357931746497186101180037195475243745:ℕ):ℝ) := by
  have hd := hdom_0_88
  have hc := hrwin0_88
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=88) (j:=3)
    (base:=sharedBase) (state:=decode hrs0_88) (caps:=hrc0_88)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 3<hrc0_88.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_88[3] = 55937215052673749357931746497186101180037195475243745 by decide] using h
theorem highMoment_0_96 : moment p q (hiTilt 0) 92 ≤ ((207278078419011158100909764380229447389704954163584793:ℕ):ℝ) := by
  have hd := hdom_0_88
  have hc := hrwin0_88
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=88) (j:=4)
    (base:=sharedBase) (state:=decode hrs0_88) (caps:=hrc0_88)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 4<hrc0_88.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_88[4] = 207278078419011158100909764380229447389704954163584793 by decide] using h
theorem highMoment_0_97 : moment p q (hiTilt 0) 93 ≤ ((768079135083526027483564137066649884284563536218843258:ℕ):ℝ) := by
  have hd := hdom_0_88
  have hc := hrwin0_88
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=88) (j:=5)
    (base:=sharedBase) (state:=decode hrs0_88) (caps:=hrc0_88)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 5<hrc0_88.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_88[5] = 768079135083526027483564137066649884284563536218843258 by decide] using h
theorem highMoment_0_98 : moment p q (hiTilt 0) 94 ≤ ((2846155467603756603049705737515586823698575769586113725:ℕ):ℝ) := by
  have hd := hdom_0_88
  have hc := hrwin0_88
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=88) (j:=6)
    (base:=sharedBase) (state:=decode hrs0_88) (caps:=hrc0_88)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 6<hrc0_88.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_88[6] = 2846155467603756603049705737515586823698575769586113725 by decide] using h
theorem highMoment_0_99 : moment p q (hiTilt 0) 95 ≤ ((10546572101473131706357709993392989188132274818943293505:ℕ):ℝ) := by
  have hd := hdom_0_88
  have hc := hrwin0_88
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=88) (j:=7)
    (base:=sharedBase) (state:=decode hrs0_88) (caps:=hrc0_88)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 7<hrc0_88.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_88[7] = 10546572101473131706357709993392989188132274818943293505 by decide] using h
theorem highMoment_0_100 : moment p q (hiTilt 0) 96 ≤ ((39080858664860128241422483654957042755160837619739773872:ℕ):ℝ) := by
  have hd := hdom_0_96
  have hc := hrwin0_96
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=96) (j:=0)
    (base:=sharedBase) (state:=decode hrs0_96) (caps:=hrc0_96)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 0<hrc0_96.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_96[0] = 39080858664860128241422483654957042755160837619739773872 by decide] using h
theorem highMoment_0_101 : moment p q (hiTilt 0) 97 ≤ ((144816120257446473968699532379576144710022936662526307354:ℕ):ℝ) := by
  have hd := hdom_0_96
  have hc := hrwin0_96
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=96) (j:=1)
    (base:=sharedBase) (state:=decode hrs0_96) (caps:=hrc0_96)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 1<hrc0_96.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_96[1] = 144816120257446473968699532379576144710022936662526307354 by decide] using h
theorem highMoment_0_102 : moment p q (hiTilt 0) 98 ≤ ((536623599070533709278045756737028473558573723482429900439:ℕ):ℝ) := by
  have hd := hdom_0_96
  have hc := hrwin0_96
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=96) (j:=2)
    (base:=sharedBase) (state:=decode hrs0_96) (caps:=hrc0_96)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 2<hrc0_96.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_96[2] = 536623599070533709278045756737028473558573723482429900439 by decide] using h
theorem highMoment_0_103 : moment p q (hiTilt 0) 99 ≤ ((1988486622885563625257820074054189013363989973185660099052:ℕ):ℝ) := by
  have hd := hdom_0_96
  have hc := hrwin0_96
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=96) (j:=3)
    (base:=sharedBase) (state:=decode hrs0_96) (caps:=hrc0_96)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 3<hrc0_96.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_96[3] = 1988486622885563625257820074054189013363989973185660099052 by decide] using h
theorem highMoment_0_104 : moment p q (hiTilt 0) 100 ≤ ((7368441235064692973455613270224979319694659686531020434986:ℕ):ℝ) := by
  have hd := hdom_0_96
  have hc := hrwin0_96
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=96) (j:=4)
    (base:=sharedBase) (state:=decode hrs0_96) (caps:=hrc0_96)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 4<hrc0_96.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_96[4] = 7368441235064692973455613270224979319694659686531020434986 by decide] using h
theorem highMoment_0_105 : moment p q (hiTilt 0) 101 ≤ ((27304147259413986723183713281692112059939507945221350020284:ℕ):ℝ) := by
  have hd := hdom_0_96
  have hc := hrwin0_96
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=96) (j:=5)
    (base:=sharedBase) (state:=decode hrs0_96) (caps:=hrc0_96)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 5<hrc0_96.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_96[5] = 27304147259413986723183713281692112059939507945221350020284 by decide] using h
theorem highMoment_0_106 : moment p q (hiTilt 0) 102 ≤ ((101176965935974903137454891142093020547939295220729861232136:ℕ):ℝ) := by
  have hd := hdom_0_96
  have hc := hrwin0_96
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=96) (j:=6)
    (base:=sharedBase) (state:=decode hrs0_96) (caps:=hrc0_96)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 6<hrc0_96.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_96[6] = 101176965935974903137454891142093020547939295220729861232136 by decide] using h
theorem highMoment_0_107 : moment p q (hiTilt 0) 103 ≤ ((374916647766968902912482166702111893283815614688323459942899:ℕ):ℝ) := by
  have hd := hdom_0_96
  have hc := hrwin0_96
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=96) (j:=7)
    (base:=sharedBase) (state:=decode hrs0_96) (caps:=hrc0_96)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 7<hrc0_96.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_96[7] = 374916647766968902912482166702111893283815614688323459942899 by decide] using h
theorem highMoment_0_108 : moment p q (hiTilt 0) 104 ≤ ((1389273839530778059222939605582138640134650220269723829141504:ℕ):ℝ) := by
  have hd := hdom_0_104
  have hc := hrwin0_104
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=104) (j:=0)
    (base:=sharedBase) (state:=decode hrs0_104) (caps:=hrc0_104)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 0<hrc0_104.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_104[0] = 1389273839530778059222939605582138640134650220269723829141504 by decide] using h
theorem highMoment_0_109 : moment p q (hiTilt 0) 105 ≤ ((5148029240430226049802115035820859157422319693785513745621433:ℕ):ℝ) := by
  have hd := hdom_0_104
  have hc := hrwin0_104
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=104) (j:=1)
    (base:=sharedBase) (state:=decode hrs0_104) (caps:=hrc0_104)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 1<hrc0_104.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_104[1] = 5148029240430226049802115035820859157422319693785513745621433 by decide] using h
theorem highMoment_0_110 : moment p q (hiTilt 0) 106 ≤ ((19076301879069441791057169801142585039188977455317329475904374:ℕ):ℝ) := by
  have hd := hdom_0_104
  have hc := hrwin0_104
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=104) (j:=2)
    (base:=sharedBase) (state:=decode hrs0_104) (caps:=hrc0_104)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 2<hrc0_104.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_104[2] = 19076301879069441791057169801142585039188977455317329475904374 by decide] using h
theorem highMoment_0_111 : moment p q (hiTilt 0) 107 ≤ ((70688277794656901146220449373702197404228213353772124387117394:ℕ):ℝ) := by
  have hd := hdom_0_104
  have hc := hrwin0_104
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=104) (j:=3)
    (base:=sharedBase) (state:=decode hrs0_104) (caps:=hrc0_104)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 3<hrc0_104.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_104[3] = 70688277794656901146220449373702197404228213353772124387117394 by decide] using h
theorem highMoment_0_112 : moment p q (hiTilt 0) 108 ≤ ((261939290624290908584317622158928365559194045537395984400416726:ℕ):ℝ) := by
  have hd := hdom_0_104
  have hc := hrwin0_104
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=104) (j:=4)
    (base:=sharedBase) (state:=decode hrs0_104) (caps:=hrc0_104)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 4<hrc0_104.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_104[4] = 261939290624290908584317622158928365559194045537395984400416726 by decide] using h
theorem highMoment_0_113 : moment p q (hiTilt 0) 109 ≤ ((970630476615291912964800003609679982363553110984519313639491477:ℕ):ℝ) := by
  have hd := hdom_0_104
  have hc := hrwin0_104
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=104) (j:=5)
    (base:=sharedBase) (state:=decode hrs0_104) (caps:=hrc0_104)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 5<hrc0_104.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_104[5] = 970630476615291912964800003609679982363553110984519313639491477 by decide] using h
theorem highMoment_0_114 : moment p q (hiTilt 0) 110 ≤ ((3596724962254944043229766903010765768404743649681836461561437760:ℕ):ℝ) := by
  have hd := hdom_0_104
  have hc := hrwin0_104
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=104) (j:=6)
    (base:=sharedBase) (state:=decode hrs0_104) (caps:=hrc0_104)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 6<hrc0_104.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_104[6] = 3596724962254944043229766903010765768404743649681836461561437760 by decide] using h
theorem highMoment_0_115 : moment p q (hiTilt 0) 111 ≤ ((13327864305478805865060199122583921166775795546906490764358456524:ℕ):ℝ) := by
  have hd := hdom_0_104
  have hc := hrwin0_104
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=104) (j:=7)
    (base:=sharedBase) (state:=decode hrs0_104) (caps:=hrc0_104)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 7<hrc0_104.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_104[7] = 13327864305478805865060199122583921166775795546906490764358456524 by decide] using h
theorem highMoment_0_116 : moment p q (hiTilt 0) 112 ≤ ((49387147070255587034279502537747734989325201449657977730238513152:ℕ):ℝ) := by
  have hd := hdom_0_112
  have hc := hrwin0_112
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=112) (j:=0)
    (base:=sharedBase) (state:=decode hrs0_112) (caps:=hrc0_112)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 0<hrc0_112.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_112[0] = 49387147070255587034279502537747734989325201449657977730238513152 by decide] using h
theorem highMoment_0_117 : moment p q (hiTilt 0) 113 ≤ ((183006841163529391560663786232668163686402338340082653329331877749:ℕ):ℝ) := by
  have hd := hdom_0_112
  have hc := hrwin0_112
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=112) (j:=1)
    (base:=sharedBase) (state:=decode hrs0_112) (caps:=hrc0_112)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 1<hrc0_112.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_112[1] = 183006841163529391560663786232668163686402338340082653329331877749 by decide] using h
theorem highMoment_0_118 : moment p q (hiTilt 0) 114 ≤ ((678142143843820141951328500299787332362086654848886092273625444108:ℕ):ℝ) := by
  have hd := hdom_0_112
  have hc := hrwin0_112
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=112) (j:=2)
    (base:=sharedBase) (state:=decode hrs0_112) (caps:=hrc0_112)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 2<hrc0_112.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_112[2] = 678142143843820141951328500299787332362086654848886092273625444108 by decide] using h
theorem highMoment_0_119 : moment p q (hiTilt 0) 115 ≤ ((2512893993979439508839067111437083902099803410576850999742440682827:ℕ):ℝ) := by
  have hd := hdom_0_112
  have hc := hrwin0_112
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=112) (j:=3)
    (base:=sharedBase) (state:=decode hrs0_112) (caps:=hrc0_112)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 3<hrc0_112.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_112[3] = 2512893993979439508839067111437083902099803410576850999742440682827 by decide] using h
theorem highMoment_0_120 : moment p q (hiTilt 0) 116 ≤ ((9311671023965632192219076888618711316623500680384180945212781332694:ℕ):ℝ) := by
  have hd := hdom_0_112
  have hc := hrwin0_112
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=112) (j:=4)
    (base:=sharedBase) (state:=decode hrs0_112) (caps:=hrc0_112)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 4<hrc0_112.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_112[4] = 9311671023965632192219076888618711316623500680384180945212781332694 by decide] using h
theorem highMoment_0_121 : moment p q (hiTilt 0) 117 ≤ ((34504926095915936606230647468807188117024376915496381072071164035093:ℕ):ℝ) := by
  have hd := hdom_0_112
  have hc := hrwin0_112
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=112) (j:=5)
    (base:=sharedBase) (state:=decode hrs0_112) (caps:=hrc0_112)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 5<hrc0_112.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_112[5] = 34504926095915936606230647468807188117024376915496381072071164035093 by decide] using h
theorem highMoment_0_122 : moment p q (hiTilt 0) 118 ≤ ((127859970382822868561922065168710025508976377662261745222483404928195:ℕ):ℝ) := by
  have hd := hdom_0_112
  have hc := hrwin0_112
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=112) (j:=6)
    (base:=sharedBase) (state:=decode hrs0_112) (caps:=hrc0_112)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 6<hrc0_112.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_112[6] = 127859970382822868561922065168710025508976377662261745222483404928195 by decide] using h
theorem highMoment_0_123 : moment p q (hiTilt 0) 119 ≤ ((473792429620481455941329029402454844628293245392038780904817530031715:ℕ):ℝ) := by
  have hd := hdom_0_112
  have hc := hrwin0_112
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=112) (j:=7)
    (base:=sharedBase) (state:=decode hrs0_112) (caps:=hrc0_112)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 7<hrc0_112.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_112[7] = 473792429620481455941329029402454844628293245392038780904817530031715 by decide] using h
theorem highMoment_0_124 : moment p q (hiTilt 0) 120 ≤ ((1755665099965750850167840046741197712244137990055023819490099600556032:ℕ):ℝ) := by
  have hd := hdom_0_120
  have hc := hrwin0_120
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=120) (j:=0)
    (base:=sharedBase) (state:=decode hrs0_120) (caps:=hrc0_120)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 0<hrc0_120.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_120[0] = 1755665099965750850167840046741197712244137990055023819490099600556032 by decide] using h
theorem highMoment_0_125 : moment p q (hiTilt 0) 121 ≤ ((6505717948596161457392763721643601857913778879202102070499859759608099:ℕ):ℝ) := by
  have hd := hdom_0_120
  have hc := hrwin0_120
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=120) (j:=1)
    (base:=sharedBase) (state:=decode hrs0_120) (caps:=hrc0_120)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 1<hrc0_120.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_120[1] = 6505717948596161457392763721643601857913778879202102070499859759608099 by decide] using h
theorem highMoment_0_126 : moment p q (hiTilt 0) 122 ≤ ((24107312783405521985251770862825644231859035485863241178082257203006124:ℕ):ℝ) := by
  have hd := hdom_0_120
  have hc := hrwin0_120
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=120) (j:=2)
    (base:=sharedBase) (state:=decode hrs0_120) (caps:=hrc0_120)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 2<hrc0_120.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_120[2] = 24107312783405521985251770862825644231859035485863241178082257203006124 by decide] using h
theorem highMoment_0_127 : moment p q (hiTilt 0) 123 ≤ ((89331040239474749899615467080219413246878256031596779076510417147016040:ℕ):ℝ) := by
  have hd := hdom_0_120
  have hc := hrwin0_120
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=120) (j:=3)
    (base:=sharedBase) (state:=decode hrs0_120) (caps:=hrc0_120)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 3<hrc0_120.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_120[3] = 89331040239474749899615467080219413246878256031596779076510417147016040 by decide] using h
theorem highMoment_0_128 : moment p q (hiTilt 0) 124 ≤ ((331021342555237460700763702362422523431952306178641697829072016118409089:ℕ):ℝ) := by
  have hd := hdom_0_120
  have hc := hrwin0_120
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=120) (j:=4)
    (base:=sharedBase) (state:=decode hrs0_120) (caps:=hrc0_120)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 4<hrc0_120.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_120[4] = 331021342555237460700763702362422523431952306178641697829072016118409089 by decide] using h
theorem highMoment_0_129 : moment p q (hiTilt 0) 125 ≤ ((1226618796604470708763020141601622111324564036833205472848662878792758481:ℕ):ℝ) := by
  have hd := hdom_0_120
  have hc := hrwin0_120
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=120) (j:=5)
    (base:=sharedBase) (state:=decode hrs0_120) (caps:=hrc0_120)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 5<hrc0_120.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_120[5] = 1226618796604470708763020141601622111324564036833205472848662878792758481 by decide] using h
theorem highMoment_0_130 : moment p q (hiTilt 0) 126 ≤ ((4545307294106581923029371568399627092560653944606173980304117352745347913:ℕ):ℝ) := by
  have hd := hdom_0_120
  have hc := hrwin0_120
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=120) (j:=6)
    (base:=sharedBase) (state:=decode hrs0_120) (caps:=hrc0_120)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 6<hrc0_120.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_120[6] = 4545307294106581923029371568399627092560653944606173980304117352745347913 by decide] using h
theorem highMoment_0_131 : moment p q (hiTilt 0) 127 ≤ ((16842901087712317731887010156727631838702663614863266644767729031943976638:ℕ):ℝ) := by
  have hd := hdom_0_120
  have hc := hrwin0_120
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=120) (j:=7)
    (base:=sharedBase) (state:=decode hrs0_120) (caps:=hrc0_120)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 7<hrc0_120.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_120[7] = 16842901087712317731887010156727631838702663614863266644767729031943976638 by decide] using h
theorem highMoment_0_132 : moment p q (hiTilt 0) 128 ≤ ((62412355665755961861253011687986590681877846374149993095530129072614014976:ℕ):ℝ) := by
  have hd := hdom_0_128
  have hc := hrwin0_128
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=128) (j:=0)
    (base:=sharedBase) (state:=decode hrs0_128) (caps:=hrc0_128)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 0<hrc0_128.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_128[0] = 62412355665755961861253011687986590681877846374149993095530129072614014976 by decide] using h
theorem highMoment_0_133 : moment p q (hiTilt 0) 129 ≤ ((231272635459849717323440153466215263293576111070113570680591312082496115952:ℕ):ℝ) := by
  have hd := hdom_0_128
  have hc := hrwin0_128
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=128) (j:=1)
    (base:=sharedBase) (state:=decode hrs0_128) (caps:=hrc0_128)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 1<hrc0_128.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_128[1] = 231272635459849717323440153466215263293576111070113570680591312082496115952 by decide] using h
theorem highMoment_0_134 : moment p q (hiTilt 0) 130 ≤ ((856994305797325627687149977423750130048794254788200164839528089102035243269:ℕ):ℝ) := by
  have hd := hdom_0_128
  have hc := hrwin0_128
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=128) (j:=2)
    (base:=sharedBase) (state:=decode hrs0_128) (caps:=hrc0_128)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 2<hrc0_128.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_128[2] = 856994305797325627687149977423750130048794254788200164839528089102035243269 by decide] using h
theorem highMoment_0_135 : moment p q (hiTilt 0) 131 ≤ ((3175642715225096839560100351606160043029444020798707974820876195408753014574:ℕ):ℝ) := by
  have hd := hdom_0_128
  have hc := hrwin0_128
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=128) (j:=3)
    (base:=sharedBase) (state:=decode hrs0_128) (caps:=hrc0_128)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 3<hrc0_128.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_128[3] = 3175642715225096839560100351606160043029444020798707974820876195408753014574 by decide] using h
theorem highMoment_0_136 : moment p q (hiTilt 0) 132 ≤ ((11767530832233549612444663500103384868495075660927124584833522828677321959074:ℕ):ℝ) := by
  have hd := hdom_0_128
  have hc := hrwin0_128
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=128) (j:=4)
    (base:=sharedBase) (state:=decode hrs0_128) (caps:=hrc0_128)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 4<hrc0_128.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_128[4] = 11767530832233549612444663500103384868495075660927124584833522828677321959074 by decide] using h
theorem highMoment_0_137 : moment p q (hiTilt 0) 133 ≤ ((43605278600861695707575467910553806306802719282360137881791317328827198544310:ℕ):ℝ) := by
  have hd := hdom_0_128
  have hc := hrwin0_128
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=128) (j:=5)
    (base:=sharedBase) (state:=decode hrs0_128) (caps:=hrc0_128)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 5<hrc0_128.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_128[5] = 43605278600861695707575467910553806306802719282360137881791317328827198544310 by decide] using h
theorem highMoment_0_138 : moment p q (hiTilt 0) 134 ≤ ((161581932039520896993124057453019825474954134638932000406197504847729835386295:ℕ):ℝ) := by
  have hd := hdom_0_128
  have hc := hrwin0_128
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=128) (j:=6)
    (base:=sharedBase) (state:=decode hrs0_128) (caps:=hrc0_128)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 6<hrc0_128.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_128[6] = 161581932039520896993124057453019825474954134638932000406197504847729835386295 by decide] using h
theorem highMoment_0_139 : moment p q (hiTilt 0) 135 ≤ ((598751394228201241776301080432655448767955322572765155002419985629757183270145:ℕ):ℝ) := by
  have hd := hdom_0_128
  have hc := hrwin0_128
  simp only [hrw0_1,hrw0_2,hrw0_3,rw0_1,rw0_2,rw0_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=49) (start:=128) (j:=7)
    (base:=sharedBase) (state:=decode hrs0_128) (caps:=hrc0_128)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 7<hrc0_128.length by decide)
  rw [show hiTilt 0=((49:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc0_128[7] = 598751394228201241776301080432655448767955322572765155002419985629757183270145 by decide] using h
end GBLinnikDir6
