import GBLinnikDir6HighReplay2W128
import GBLinnikDir6BaseComplete
import GBLinnikDir6HighPairMoment
import GBLinnikDir6PureSharedPowerLink
import GBLinnikDir6HighCellPilot
namespace GBLinnikDir6
open GBLinnikGateFree
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem hdom_2_0 :
    dominated (pairedBody hrw2_3 (pairedStart 11 hrw2_1 hrw2_2) 0) (decode hrs2_0) :=
  dom_of_check (a:=pairedStart 11 hrw2_1 hrw2_2) (b:=decode hrs2_0) hrst2
private theorem hdom_2_8 :
    dominated (pairedBody hrw2_3 (pairedStart 11 hrw2_1 hrw2_2) 8) (decode hrs2_8) :=
  paired_checkpoint_push (w:=hrw2_3) (u:=pairedStart 11 hrw2_1 hrw2_2)
    (a:=decode hrs2_0) (b:=decode hrs2_8) (start:=0) (len:=8)
    hdom_2_0 hstep2_8
private theorem hdom_2_16 :
    dominated (pairedBody hrw2_3 (pairedStart 11 hrw2_1 hrw2_2) 16) (decode hrs2_16) :=
  paired_checkpoint_push (w:=hrw2_3) (u:=pairedStart 11 hrw2_1 hrw2_2)
    (a:=decode hrs2_8) (b:=decode hrs2_16) (start:=8) (len:=8)
    hdom_2_8 hstep2_16
private theorem hdom_2_24 :
    dominated (pairedBody hrw2_3 (pairedStart 11 hrw2_1 hrw2_2) 24) (decode hrs2_24) :=
  paired_checkpoint_push (w:=hrw2_3) (u:=pairedStart 11 hrw2_1 hrw2_2)
    (a:=decode hrs2_16) (b:=decode hrs2_24) (start:=16) (len:=8)
    hdom_2_16 hstep2_24
private theorem hdom_2_32 :
    dominated (pairedBody hrw2_3 (pairedStart 11 hrw2_1 hrw2_2) 32) (decode hrs2_32) :=
  paired_checkpoint_push (w:=hrw2_3) (u:=pairedStart 11 hrw2_1 hrw2_2)
    (a:=decode hrs2_24) (b:=decode hrs2_32) (start:=24) (len:=8)
    hdom_2_24 hstep2_32
private theorem hdom_2_40 :
    dominated (pairedBody hrw2_3 (pairedStart 11 hrw2_1 hrw2_2) 40) (decode hrs2_40) :=
  paired_checkpoint_push (w:=hrw2_3) (u:=pairedStart 11 hrw2_1 hrw2_2)
    (a:=decode hrs2_32) (b:=decode hrs2_40) (start:=32) (len:=8)
    hdom_2_32 hstep2_40
private theorem hdom_2_48 :
    dominated (pairedBody hrw2_3 (pairedStart 11 hrw2_1 hrw2_2) 48) (decode hrs2_48) :=
  paired_checkpoint_push (w:=hrw2_3) (u:=pairedStart 11 hrw2_1 hrw2_2)
    (a:=decode hrs2_40) (b:=decode hrs2_48) (start:=40) (len:=8)
    hdom_2_40 hstep2_48
private theorem hdom_2_56 :
    dominated (pairedBody hrw2_3 (pairedStart 11 hrw2_1 hrw2_2) 56) (decode hrs2_56) :=
  paired_checkpoint_push (w:=hrw2_3) (u:=pairedStart 11 hrw2_1 hrw2_2)
    (a:=decode hrs2_48) (b:=decode hrs2_56) (start:=48) (len:=8)
    hdom_2_48 hstep2_56
private theorem hdom_2_64 :
    dominated (pairedBody hrw2_3 (pairedStart 11 hrw2_1 hrw2_2) 64) (decode hrs2_64) :=
  paired_checkpoint_push (w:=hrw2_3) (u:=pairedStart 11 hrw2_1 hrw2_2)
    (a:=decode hrs2_56) (b:=decode hrs2_64) (start:=56) (len:=8)
    hdom_2_56 hstep2_64
private theorem hdom_2_72 :
    dominated (pairedBody hrw2_3 (pairedStart 11 hrw2_1 hrw2_2) 72) (decode hrs2_72) :=
  paired_checkpoint_push (w:=hrw2_3) (u:=pairedStart 11 hrw2_1 hrw2_2)
    (a:=decode hrs2_64) (b:=decode hrs2_72) (start:=64) (len:=8)
    hdom_2_64 hstep2_72
private theorem hdom_2_80 :
    dominated (pairedBody hrw2_3 (pairedStart 11 hrw2_1 hrw2_2) 80) (decode hrs2_80) :=
  paired_checkpoint_push (w:=hrw2_3) (u:=pairedStart 11 hrw2_1 hrw2_2)
    (a:=decode hrs2_72) (b:=decode hrs2_80) (start:=72) (len:=8)
    hdom_2_72 hstep2_80
private theorem hdom_2_88 :
    dominated (pairedBody hrw2_3 (pairedStart 11 hrw2_1 hrw2_2) 88) (decode hrs2_88) :=
  paired_checkpoint_push (w:=hrw2_3) (u:=pairedStart 11 hrw2_1 hrw2_2)
    (a:=decode hrs2_80) (b:=decode hrs2_88) (start:=80) (len:=8)
    hdom_2_80 hstep2_88
private theorem hdom_2_96 :
    dominated (pairedBody hrw2_3 (pairedStart 11 hrw2_1 hrw2_2) 96) (decode hrs2_96) :=
  paired_checkpoint_push (w:=hrw2_3) (u:=pairedStart 11 hrw2_1 hrw2_2)
    (a:=decode hrs2_88) (b:=decode hrs2_96) (start:=88) (len:=8)
    hdom_2_88 hstep2_96
private theorem hdom_2_104 :
    dominated (pairedBody hrw2_3 (pairedStart 11 hrw2_1 hrw2_2) 104) (decode hrs2_104) :=
  paired_checkpoint_push (w:=hrw2_3) (u:=pairedStart 11 hrw2_1 hrw2_2)
    (a:=decode hrs2_96) (b:=decode hrs2_104) (start:=96) (len:=8)
    hdom_2_96 hstep2_104
private theorem hdom_2_112 :
    dominated (pairedBody hrw2_3 (pairedStart 11 hrw2_1 hrw2_2) 112) (decode hrs2_112) :=
  paired_checkpoint_push (w:=hrw2_3) (u:=pairedStart 11 hrw2_1 hrw2_2)
    (a:=decode hrs2_104) (b:=decode hrs2_112) (start:=104) (len:=8)
    hdom_2_104 hstep2_112
private theorem hdom_2_120 :
    dominated (pairedBody hrw2_3 (pairedStart 11 hrw2_1 hrw2_2) 120) (decode hrs2_120) :=
  paired_checkpoint_push (w:=hrw2_3) (u:=pairedStart 11 hrw2_1 hrw2_2)
    (a:=decode hrs2_112) (b:=decode hrs2_120) (start:=112) (len:=8)
    hdom_2_112 hstep2_120
private theorem hdom_2_128 :
    dominated (pairedBody hrw2_3 (pairedStart 11 hrw2_1 hrw2_2) 128) (decode hrs2_128) :=
  paired_checkpoint_push (w:=hrw2_3) (u:=pairedStart 11 hrw2_1 hrw2_2)
    (a:=decode hrs2_120) (b:=decode hrs2_128) (start:=120) (len:=8)
    hdom_2_120 hstep2_128
theorem highMoment_2_86 : moment p q (hiTilt 2) 82 ≤ ((824384060354943672922391087172156268645719943311117664164441319068:ℕ):ℝ) := by
  have hd := hdom_2_80
  have hc := hrwin2_80
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=80) (j:=2)
    (base:=sharedBase) (state:=decode hrs2_80) (caps:=hrc2_80)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 2<hrc2_80.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_80[2] = 824384060354943672922391087172156268645719943311117664164441319068 by decide] using h
theorem highMoment_2_87 : moment p q (hiTilt 2) 83 ≤ ((5035197105729496970448579890289999576258632192763698528685415641359:ℕ):ℝ) := by
  have hd := hdom_2_80
  have hc := hrwin2_80
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=80) (j:=3)
    (base:=sharedBase) (state:=decode hrs2_80) (caps:=hrc2_80)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 3<hrc2_80.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_80[3] = 5035197105729496970448579890289999576258632192763698528685415641359 by decide] using h
theorem highMoment_2_88 : moment p q (hiTilt 2) 84 ≤ ((30754138770399285217273206396700295719521168489689741295706824660044:ℕ):ℝ) := by
  have hd := hdom_2_80
  have hc := hrwin2_80
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=80) (j:=4)
    (base:=sharedBase) (state:=decode hrs2_80) (caps:=hrc2_80)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 4<hrc2_80.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_80[4] = 30754138770399285217273206396700295719521168489689741295706824660044 by decide] using h
theorem highMoment_2_89 : moment p q (hiTilt 2) 85 ≤ ((187841203753914829496454529850566701593435895760001542811300175559977:ℕ):ℝ) := by
  have hd := hdom_2_80
  have hc := hrwin2_80
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=80) (j:=5)
    (base:=sharedBase) (state:=decode hrs2_80) (caps:=hrc2_80)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 5<hrc2_80.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_80[5] = 187841203753914829496454529850566701593435895760001542811300175559977 by decide] using h
theorem highMoment_2_90 : moment p q (hiTilt 2) 86 ≤ ((1147303584670562403030946247198542048083808922212375075212104985821793:ℕ):ℝ) := by
  have hd := hdom_2_80
  have hc := hrwin2_80
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=80) (j:=6)
    (base:=sharedBase) (state:=decode hrs2_80) (caps:=hrc2_80)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 6<hrc2_80.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_80[6] = 1147303584670562403030946247198542048083808922212375075212104985821793 by decide] using h
theorem highMoment_2_91 : moment p q (hiTilt 2) 87 ≤ ((7007547153007272293225171251077752017159268828834869582959139233032189:ℕ):ℝ) := by
  have hd := hdom_2_80
  have hc := hrwin2_80
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=80) (j:=7)
    (base:=sharedBase) (state:=decode hrs2_80) (caps:=hrc2_80)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 7<hrc2_80.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_80[7] = 7007547153007272293225171251077752017159268828834869582959139233032189 by decide] using h
theorem highMoment_2_92 : moment p q (hiTilt 2) 88 ≤ ((42800999333852299042378115065807046262925838551493667310641734232309760:ℕ):ℝ) := by
  have hd := hdom_2_88
  have hc := hrwin2_88
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=88) (j:=0)
    (base:=sharedBase) (state:=decode hrs2_88) (caps:=hrc2_88)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 0<hrc2_88.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_88[0] = 42800999333852299042378115065807046262925838551493667310641734232309760 by decide] using h
theorem highMoment_2_93 : moment p q (hiTilt 2) 89 ≤ ((261421893413002709694321352981597427346741577288079983066554430397218978:ℕ):ℝ) := by
  have hd := hdom_2_88
  have hc := hrwin2_88
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=88) (j:=1)
    (base:=sharedBase) (state:=decode hrs2_88) (caps:=hrc2_88)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 1<hrc2_88.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_88[1] = 261421893413002709694321352981597427346741577288079983066554430397218978 by decide] using h
theorem highMoment_2_94 : moment p q (hiTilt 2) 90 ≤ ((1596725202605384567586010270679060907932454215511984940470900019915041939:ℕ):ℝ) := by
  have hd := hdom_2_88
  have hc := hrwin2_88
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=88) (j:=2)
    (base:=sharedBase) (state:=decode hrs2_88) (caps:=hrc2_88)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 2<hrc2_88.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_88[2] = 1596725202605384567586010270679060907932454215511984940470900019915041939 by decide] using h
theorem highMoment_2_95 : moment p q (hiTilt 2) 91 ≤ ((9752558823014028007560673871466450823918447688100687690683767202369982730:ℕ):ℝ) := by
  have hd := hdom_2_88
  have hc := hrwin2_88
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=88) (j:=3)
    (base:=sharedBase) (state:=decode hrs2_88) (caps:=hrc2_88)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 3<hrc2_88.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_88[3] = 9752558823014028007560673871466450823918447688100687690683767202369982730 by decide] using h
theorem highMoment_2_96 : moment p q (hiTilt 2) 92 ≤ ((59567194569891333847727839334629274960846327129838104850539390123752139861:ℕ):ℝ) := by
  have hd := hdom_2_88
  have hc := hrwin2_88
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=88) (j:=4)
    (base:=sharedBase) (state:=decode hrs2_88) (caps:=hrc2_88)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 4<hrc2_88.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_88[4] = 59567194569891333847727839334629274960846327129838104850539390123752139861 by decide] using h
theorem highMoment_2_97 : moment p q (hiTilt 2) 93 ≤ ((363827800571661833002483208054036173183463683358533338848215892301091312412:ℕ):ℝ) := by
  have hd := hdom_2_88
  have hc := hrwin2_88
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=88) (j:=5)
    (base:=sharedBase) (state:=decode hrs2_88) (caps:=hrc2_88)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 5<hrc2_88.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_88[5] = 363827800571661833002483208054036173183463683358533338848215892301091312412 by decide] using h
theorem highMoment_2_98 : moment p q (hiTilt 2) 94 ≤ ((2222208363808141000902686328247018476284566517864701129730693506899837675974:ℕ):ℝ) := by
  have hd := hdom_2_88
  have hc := hrwin2_88
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=88) (j:=6)
    (base:=sharedBase) (state:=decode hrs2_88) (caps:=hrc2_88)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 6<hrc2_88.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_88[6] = 2222208363808141000902686328247018476284566517864701129730693506899837675974 by decide] using h
theorem highMoment_2_99 : moment p q (hiTilt 2) 95 ≤ ((13572937005090676495646182181552926042952045947288555074353978960580168592064:ℕ):ℝ) := by
  have hd := hdom_2_88
  have hc := hrwin2_88
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=88) (j:=7)
    (base:=sharedBase) (state:=decode hrs2_88) (caps:=hrc2_88)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 7<hrc2_88.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_88[7] = 13572937005090676495646182181552926042952045947288555074353978960580168592064 by decide] using h
theorem highMoment_2_100 : moment p q (hiTilt 2) 96 ≤ ((82901628398567622522449923140316553453513135147778007596697410453470554619904:ℕ):ℝ) := by
  have hd := hdom_2_96
  have hc := hrwin2_96
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=96) (j:=0)
    (base:=sharedBase) (state:=decode hrs2_96) (caps:=hrc2_96)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 0<hrc2_96.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_96[0] = 82901628398567622522449923140316553453513135147778007596697410453470554619904 by decide] using h
theorem highMoment_2_101 : moment p q (hiTilt 2) 97 ≤ ((506351876899438352424193381745124329174025617398391905511486305029457310851584:ℕ):ℝ) := by
  have hd := hdom_2_96
  have hc := hrwin2_96
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=96) (j:=1)
    (base:=sharedBase) (state:=decode hrs2_96) (caps:=hrc2_96)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 1<hrc2_96.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_96[1] = 506351876899438352424193381745124329174025617398391905511486305029457310851584 by decide] using h
theorem highMoment_2_102 : moment p q (hiTilt 2) 98 ≤ ((3092729487758657218372085367478315129942503520560884053910095084558004865084134:ℕ):ℝ) := by
  have hd := hdom_2_96
  have hc := hrwin2_96
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=96) (j:=2)
    (base:=sharedBase) (state:=decode hrs2_96) (caps:=hrc2_96)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 2<hrc2_96.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_96[2] = 3092729487758657218372085367478315129942503520560884053910095084558004865084134 by decide] using h
theorem highMoment_2_103 : moment p q (hiTilt 2) 99 ≤ ((18889984046686601531944483779351139852586403300136884523539373686531566017371609:ℕ):ℝ) := by
  have hd := hdom_2_96
  have hc := hrwin2_96
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=96) (j:=3)
    (base:=sharedBase) (state:=decode hrs2_96) (caps:=hrc2_96)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 3<hrc2_96.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_96[3] = 18889984046686601531944483779351139852586403300136884523539373686531566017371609 by decide] using h
theorem highMoment_2_104 : moment p q (hiTilt 2) 100 ≤ ((115377570248230112336532914760466654858891532984940134173184568107892821402663963:ℕ):ℝ) := by
  have hd := hdom_2_96
  have hc := hrwin2_96
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=96) (j:=4)
    (base:=sharedBase) (state:=decode hrs2_96) (caps:=hrc2_96)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 4<hrc2_96.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_96[4] = 115377570248230112336532914760466654858891532984940134173184568107892821402663963 by decide] using h
theorem highMoment_2_105 : moment p q (hiTilt 2) 101 ≤ ((704711445541938925432602846048537224958224403308459352101281073639047972091263460:ℕ):ℝ) := by
  have hd := hdom_2_96
  have hc := hrwin2_96
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=96) (j:=5)
    (base:=sharedBase) (state:=decode hrs2_96) (caps:=hrc2_96)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 5<hrc2_96.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_96[5] = 704711445541938925432602846048537224958224403308459352101281073639047972091263460 by decide] using h
theorem highMoment_2_106 : moment p q (hiTilt 2) 102 ≤ ((4304288739288406260383121730378520610432148661343595743252268100070105950651114013:ℕ):ℝ) := by
  have hd := hdom_2_96
  have hc := hrwin2_96
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=96) (j:=6)
    (base:=sharedBase) (state:=decode hrs2_96) (caps:=hrc2_96)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 6<hrc2_96.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_96[6] = 4304288739288406260383121730378520610432148661343595743252268100070105950651114013 by decide] using h
theorem highMoment_2_107 : moment p q (hiTilt 2) 103 ≤ ((26290061439412037543127457226677165737139776843580528533805777976124799578414622450:ℕ):ℝ) := by
  have hd := hdom_2_96
  have hc := hrwin2_96
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=96) (j:=7)
    (base:=sharedBase) (state:=decode hrs2_96) (caps:=hrc2_96)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 7<hrc2_96.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_96[7] = 26290061439412037543127457226677165737139776843580528533805777976124799578414622450 by decide] using h
theorem highMoment_2_108 : moment p q (hiTilt 2) 104 ≤ ((160576487256446171408146546986588220850924014796725422550037851054336406497875984384:ℕ):ℝ) := by
  have hd := hdom_2_104
  have hc := hrwin2_104
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=104) (j:=0)
    (base:=sharedBase) (state:=decode hrs2_104) (caps:=hrc2_104)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 0<hrc2_104.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_104[0] = 160576487256446171408146546986588220850924014796725422550037851054336406497875984384 by decide] using h
theorem highMoment_2_109 : moment p q (hiTilt 2) 105 ≤ ((980781834668601414420368200693986608422249054065887806340526246760217833873388601344:ℕ):ℝ) := by
  have hd := hdom_2_104
  have hc := hrwin2_104
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=104) (j:=1)
    (base:=sharedBase) (state:=decode hrs2_104) (caps:=hrc2_104)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 1<hrc2_104.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_104[1] = 980781834668601414420368200693986608422249054065887806340526246760217833873388601344 by decide] using h
theorem highMoment_2_110 : moment p q (hiTilt 2) 106 ≤ ((5990498966135098773301980169049693712268723885220096137294406121543791731395365177556:ℕ):ℝ) := by
  have hd := hdom_2_104
  have hc := hrwin2_104
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=104) (j:=2)
    (base:=sharedBase) (state:=decode hrs2_104) (caps:=hrc2_104)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 2<hrc2_104.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_104[2] = 5990498966135098773301980169049693712268723885220096137294406121543791731395365177556 by decide] using h
theorem highMoment_2_111 : moment p q (hiTilt 2) 107 ≤ ((36589266419635033833587837015275809972487446700640793697689196537815483029218033116309:ℕ):ℝ) := by
  have hd := hdom_2_104
  have hc := hrwin2_104
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=104) (j:=3)
    (base:=sharedBase) (state:=decode hrs2_104) (caps:=hrc2_104)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 3<hrc2_104.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_104[3] = 36589266419635033833587837015275809972487446700640793697689196537815483029218033116309 by decide] using h
theorem highMoment_2_112 : moment p q (hiTilt 2) 108 ≤ ((223483016849421273512985887958358221157137102796724443947306251013311992530115464754200:ℕ):ℝ) := by
  have hd := hdom_2_104
  have hc := hrwin2_104
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=104) (j:=4)
    (base:=sharedBase) (state:=decode hrs2_104) (caps:=hrc2_104)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 4<hrc2_104.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_104[4] = 223483016849421273512985887958358221157137102796724443947306251013311992530115464754200 by decide] using h
theorem highMoment_2_113 : moment p q (hiTilt 2) 109 ≤ ((1365008839865673551132817090981548767249916389778060312325011440024186173687656701913975:ℕ):ℝ) := by
  have hd := hdom_2_104
  have hc := hrwin2_104
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=104) (j:=5)
    (base:=sharedBase) (state:=decode hrs2_104) (caps:=hrc2_104)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 5<hrc2_104.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_104[5] = 1365008839865673551132817090981548767249916389778060312325011440024186173687656701913975 by decide] using h
theorem highMoment_2_114 : moment p q (hiTilt 2) 110 ≤ ((8337320856782663107064709073981243912860903933838486847732379482447596700455512939282952:ℕ):ℝ) := by
  have hd := hdom_2_104
  have hc := hrwin2_104
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=104) (j:=6)
    (base:=sharedBase) (state:=decode hrs2_104) (caps:=hrc2_104)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 6<hrc2_104.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_104[6] = 8337320856782663107064709073981243912860903933838486847732379482447596700455512939282952 by decide] using h
theorem highMoment_2_115 : moment p q (hiTilt 2) 111 ≤ ((50923433396015006221477677503635059937733251513784195334939536973806340201278174442098404:ℕ):ℝ) := by
  have hd := hdom_2_104
  have hc := hrwin2_104
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=104) (j:=7)
    (base:=sharedBase) (state:=decode hrs2_104) (caps:=hrc2_104)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 7<hrc2_104.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_104[7] = 50923433396015006221477677503635059937733251513784195334939536973806340201278174442098404 by decide] using h
theorem highMoment_2_116 : moment p q (hiTilt 2) 112 ≤ ((311034790274517188138757353490190079818601592473429756520616549509567115683202694389956608:ℕ):ℝ) := by
  have hd := hdom_2_112
  have hc := hrwin2_112
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=112) (j:=0)
    (base:=sharedBase) (state:=decode hrs2_112) (caps:=hrc2_112)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 0<hrc2_112.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_112[0] = 311034790274517188138757353490190079818601592473429756520616549509567115683202694389956608 by decide] using h
theorem highMoment_2_117 : moment p q (hiTilt 2) 113 ≤ ((1899767022427465456061223091832115286869461523347490888080984882584746846827074350984724480:ℕ):ℝ) := by
  have hd := hdom_2_112
  have hc := hrwin2_112
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=112) (j:=1)
    (base:=sharedBase) (state:=decode hrs2_112) (caps:=hrc2_112)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 1<hrc2_112.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_112[1] = 1899767022427465456061223091832115286869461523347490888080984882584746846827074350984724480 by decide] using h
theorem highMoment_2_118 : moment p q (hiTilt 2) 114 ≤ ((11603575253722067838958887263469916699507475402007213619243890705593843500815506247501837645:ℕ):ℝ) := by
  have hd := hdom_2_112
  have hc := hrwin2_112
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=112) (j:=2)
    (base:=sharedBase) (state:=decode hrs2_112) (caps:=hrc2_112)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 2<hrc2_112.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_112[2] = 11603575253722067838958887263469916699507475402007213619243890705593843500815506247501837645 by decide] using h
theorem highMoment_2_119 : moment p q (hiTilt 2) 115 ≤ ((70873422013124815538869364578662767867159596367203355862547564033689089423287900648700251593:ℕ):ℝ) := by
  have hd := hdom_2_112
  have hc := hrwin2_112
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=112) (j:=3)
    (base:=sharedBase) (state:=decode hrs2_112) (caps:=hrc2_112)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 3<hrc2_112.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_112[3] = 70873422013124815538869364578662767867159596367203355862547564033689089423287900648700251593 by decide] using h
theorem highMoment_2_120 : moment p q (hiTilt 2) 116 ≤ ((432887534892575089129212640202156847426489219235141624824311304792374144267704112204165719258:ℕ):ℝ) := by
  have hd := hdom_2_112
  have hc := hrwin2_112
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=112) (j:=4)
    (base:=sharedBase) (state:=decode hrs2_112) (caps:=hrc2_112)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 4<hrc2_112.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_112[4] = 432887534892575089129212640202156847426489219235141624824311304792374144267704112204165719258 by decide] using h
theorem highMoment_2_121 : moment p q (hiTilt 2) 117 ≤ ((2644032898558584715678770403809368701965882862845844204867732154505657302695236798608171564994:ℕ):ℝ) := by
  have hd := hdom_2_112
  have hc := hrwin2_112
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=112) (j:=5)
    (base:=sharedBase) (state:=decode hrs2_112) (caps:=hrc2_112)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 5<hrc2_112.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_112[5] = 2644032898558584715678770403809368701965882862845844204867732154505657302695236798608171564994 by decide] using h
theorem highMoment_2_122 : moment p q (hiTilt 2) 118 ≤ ((16149486694186608841415419365165324404864431388469918058922842954442783676983230814283477803927:ℕ):ℝ) := by
  have hd := hdom_2_112
  have hc := hrwin2_112
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=112) (j:=6)
    (base:=sharedBase) (state:=decode hrs2_112) (caps:=hrc2_112)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 6<hrc2_112.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_112[6] = 16149486694186608841415419365165324404864431388469918058922842954442783676983230814283477803927 by decide] using h
theorem highMoment_2_123 : moment p q (hiTilt 2) 119 ≤ ((98639459410230215366925652021096149024365575887654304514571507963016410073361700456491206796792:ℕ):ℝ) := by
  have hd := hdom_2_112
  have hc := hrwin2_112
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=112) (j:=7)
    (base:=sharedBase) (state:=decode hrs2_112) (caps:=hrc2_112)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 7<hrc2_112.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_112[7] = 98639459410230215366925652021096149024365575887654304514571507963016410073361700456491206796792 by decide] using h
theorem highMoment_2_124 : moment p q (hiTilt 2) 120 ≤ ((602480171743878281665568087492844359847308238644330823501211672332112996511846133085362257395712:ℕ):ℝ) := by
  have hd := hdom_2_120
  have hc := hrwin2_120
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=120) (j:=0)
    (base:=sharedBase) (state:=decode hrs2_120) (caps:=hrc2_120)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 0<hrc2_120.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_120[0] = 602480171743878281665568087492844359847308238644330823501211672332112996511846133085362257395712 by decide] using h
theorem highMoment_2_125 : moment p q (hiTilt 2) 121 ≤ ((3679890509603798470599221467210518462176552962197466186412080304372864474405849337566942778621952:ℕ):ℝ) := by
  have hd := hdom_2_120
  have hc := hrwin2_120
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=120) (j:=1)
    (base:=sharedBase) (state:=decode hrs2_120) (caps:=hrc2_120)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 1<hrc2_120.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_120[1] = 3679890509603798470599221467210518462176552962197466186412080304372864474405849337566942778621952 by decide] using h
theorem highMoment_2_126 : moment p q (hiTilt 2) 122 ≤ ((22476419099863711845987112993007739243141949623449949388990758091864528483011201991544514852567040:ℕ):ℝ) := by
  have hd := hdom_2_120
  have hc := hrwin2_120
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=120) (j:=2)
    (base:=sharedBase) (state:=decode hrs2_120) (caps:=hrc2_120)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 2<hrc2_120.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_120[2] = 22476419099863711845987112993007739243141949623449949388990758091864528483011201991544514852567040 by decide] using h
theorem highMoment_2_127 : moment p q (hiTilt 2) 123 ≤ ((137283843627493834214480186289507267492155727427117875284209270924743009272931827192192645224678143:ℕ):ℝ) := by
  have hd := hdom_2_120
  have hc := hrwin2_120
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=120) (j:=3)
    (base:=sharedBase) (state:=decode hrs2_120) (caps:=hrc2_120)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 3<hrc2_120.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_120[3] = 137283843627493834214480186289507267492155727427117875284209270924743009272931827192192645224678143 by decide] using h
theorem highMoment_2_128 : moment p q (hiTilt 2) 124 ≤ ((838516900923210298729199441892613994879696047287536074825247799720048976721000096152089198256247329:ℕ):ℝ) := by
  have hd := hdom_2_120
  have hc := hrwin2_120
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=120) (j:=4)
    (base:=sharedBase) (state:=decode hrs2_120) (caps:=hrc2_120)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 4<hrc2_120.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_120[4] = 838516900923210298729199441892613994879696047287536074825247799720048976721000096152089198256247329 by decide] using h
theorem highMoment_2_129 : moment p q (hiTilt 2) 125 ≤ ((5121583899764293076920256158019516441581839048329408201529361019762428693650994068779412915060422334:ℕ):ℝ) := by
  have hd := hdom_2_120
  have hc := hrwin2_120
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=120) (j:=5)
    (base:=sharedBase) (state:=decode hrs2_120) (caps:=hrc2_120)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 5<hrc2_120.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_120[5] = 5121583899764293076920256158019516441581839048329408201529361019762428693650994068779412915060422334 by decide] using h
theorem highMoment_2_130 : moment p q (hiTilt 2) 126 ≤ ((31282167786328358182443215042809234879703254094780509164345351552907089593875238852146238245734371923:ℕ):ℝ) := by
  have hd := hdom_2_120
  have hc := hrwin2_120
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=120) (j:=6)
    (base:=sharedBase) (state:=decode hrs2_120) (caps:=hrc2_120)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 6<hrc2_120.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_120[6] = 31282167786328358182443215042809234879703254094780509164345351552907089593875238852146238245734371923 by decide] using h
theorem highMoment_2_131 : moment p q (hiTilt 2) 127 ≤ ((191068664216817113391644437828292989956378444639038425658205141268409610768423239859713470265756660558:ℕ):ℝ) := by
  have hd := hdom_2_120
  have hc := hrwin2_120
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=120) (j:=7)
    (base:=sharedBase) (state:=decode hrs2_120) (caps:=hrc2_120)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 7<hrc2_120.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_120[7] = 191068664216817113391644437828292989956378444639038425658205141268409610768423239859713470265756660558 by decide] using h
theorem highMoment_2_132 : moment p q (hiTilt 2) 128 ≤ ((1167030435874005594024802238784835608967737601401030293276473305201533134785841171107937120170648010752:ℕ):ℝ) := by
  have hd := hdom_2_128
  have hc := hrwin2_128
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=128) (j:=0)
    (base:=sharedBase) (state:=decode hrs2_128) (caps:=hrc2_128)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 0<hrc2_128.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_128[0] = 1167030435874005594024802238784835608967737601401030293276473305201533134785841171107937120170648010752 by decide] using h
theorem highMoment_2_133 : moment p q (hiTilt 2) 129 ≤ ((7128119262269174109600123097702272297032596494897698340698402002912647528738215180091852214359860183040:ℕ):ℝ) := by
  have hd := hdom_2_128
  have hc := hrwin2_128
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=128) (j:=1)
    (base:=sharedBase) (state:=decode hrs2_128) (caps:=hrc2_128)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 1<hrc2_128.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_128[1] = 7128119262269174109600123097702272297032596494897698340698402002912647528738215180091852214359860183040 by decide] using h
theorem highMoment_2_134 : moment p q (hiTilt 2) 130 ≤ ((43537932716127790372377039950653000130859604156251929932535042682407145912400444544025225266515685670912:ℕ):ℝ) := by
  have hd := hdom_2_128
  have hc := hrwin2_128
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=128) (j:=2)
    (base:=sharedBase) (state:=decode hrs2_128) (caps:=hrc2_128)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 2<hrc2_128.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_128[2] = 43537932716127790372377039950653000130859604156251929932535042682407145912400444544025225266515685670912 by decide] using h
theorem highMoment_2_135 : moment p q (hiTilt 2) 131 ≤ ((265925950614150417519125445535516356722850102306902390118034302302727939312878471328411896507487316738723:ℕ):ℝ) := by
  have hd := hdom_2_128
  have hc := hrwin2_128
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=128) (j:=3)
    (base:=sharedBase) (state:=decode hrs2_128) (caps:=hrc2_128)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 3<hrc2_128.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_128[3] = 265925950614150417519125445535516356722850102306902390118034302302727939312878471328411896507487316738723 by decide] using h
theorem highMoment_2_136 : moment p q (hiTilt 2) 132 ≤ ((1624253104175158144522715398406952670179677589264375119624476335591740493893453990180002801449657579431124:ℕ):ℝ) := by
  have hd := hdom_2_128
  have hc := hrwin2_128
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=128) (j:=4)
    (base:=sharedBase) (state:=decode hrs2_128) (caps:=hrc2_128)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 4<hrc2_128.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_128[4] = 1624253104175158144522715398406952670179677589264375119624476335591740493893453990180002801449657579431124 by decide] using h
theorem highMoment_2_137 : moment p q (hiTilt 2) 133 ≤ ((9920801438054638037908511776572854476356580624718756063400656471606614295429623513145849328511061946583616:ℕ):ℝ) := by
  have hd := hdom_2_128
  have hc := hrwin2_128
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=128) (j:=5)
    (base:=sharedBase) (state:=decode hrs2_128) (caps:=hrc2_128)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 5<hrc2_128.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_128[5] = 9920801438054638037908511776572854476356580624718756063400656471606614295429623513145849328511061946583616 by decide] using h
theorem highMoment_2_138 : moment p q (hiTilt 2) 134 ≤ ((60595430452992102264648166387532027469848791730439547824135024887671232389599730642382927213436604825705873:ℕ):ℝ) := by
  have hd := hdom_2_128
  have hc := hrwin2_128
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=128) (j:=6)
    (base:=sharedBase) (state:=decode hrs2_128) (caps:=hrc2_128)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 6<hrc2_128.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_128[6] = 60595430452992102264648166387532027469848791730439547824135024887671232389599730642382927213436604825705873 by decide] using h
theorem highMoment_2_139 : moment p q (hiTilt 2) 135 ≤ ((370111906367059488557362289750864951168375511556132330802150138756039599938824149337016812738667386512656336:ℕ):ℝ) := by
  have hd := hdom_2_128
  have hc := hrwin2_128
  simp only [hrw2_1,hrw2_2,hrw2_3,rw2_1,rw2_2,rw2_3,pureSharedPower_eq] at hd hc
  have h := shared_pair_moment (m:=62) (start:=128) (j:=7)
    (base:=sharedBase) (state:=decode hrs2_128) (caps:=hrc2_128)
    (by decide) sharedBase_rawCap sharedBase_length hd hc
    (show 7<hrc2_128.length by decide)
  rw [show hiTilt 2=((62:ℕ):ℚ)/20 by norm_num [hiTilt]]
  simpa only [show hrc2_128[7] = 370111906367059488557362289750864951168375511556132330802150138756039599938824149337016812738667386512656336 by decide] using h
end GBLinnikDir6
