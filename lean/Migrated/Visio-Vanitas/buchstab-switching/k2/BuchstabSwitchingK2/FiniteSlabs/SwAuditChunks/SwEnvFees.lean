import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvFast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def feeGridRat (i : Nat) : RatQ :=
  if i ≤ 40 then ⟨60 + (i : Int), 4⟩
  else if i ≤ 65 then ⟨26 + ((i - 41 : Nat) : Int), 1⟩
  else if i == 66 then ⟨60, 1⟩
  else if i == 67 then ⟨80, 1⟩
  else ⟨100, 1⟩

private theorem fee_0_eq : higherPrimePowerFeeHi18 (feeGridRat 0) = 64677502318767012 := by decide +kernel
private theorem fee_1_eq : higherPrimePowerFeeHi18 (feeGridRat 1) = 61726817913649537 := by decide +kernel
private theorem fee_2_eq : higherPrimePowerFeeHi18 (feeGridRat 2) = 58919923635093331 := by decide +kernel
private theorem fee_3_eq : higherPrimePowerFeeHi18 (feeGridRat 3) = 56251856863213252 := by decide +kernel
private theorem fee_4_eq : higherPrimePowerFeeHi18 (feeGridRat 4) = 53714257838594843 := by decide +kernel
private theorem fee_5_eq : higherPrimePowerFeeHi18 (feeGridRat 5) = 51298787384938577 := by decide +kernel
private theorem fee_6_eq : higherPrimePowerFeeHi18 (feeGridRat 6) = 49000356768683158 := by decide +kernel
private theorem fee_7_eq : higherPrimePowerFeeHi18 (feeGridRat 7) = 46811892483856746 := by decide +kernel
private theorem fee_8_eq : higherPrimePowerFeeHi18 (feeGridRat 8) = 44727401077749092 := by decide +kernel
private theorem fee_9_eq : higherPrimePowerFeeHi18 (feeGridRat 9) = 42742083583085897 := by decide +kernel
private theorem fee_10_eq : higherPrimePowerFeeHi18 (feeGridRat 10) = 40850666622457849 := by decide +kernel
private theorem fee_11_eq : higherPrimePowerFeeHi18 (feeGridRat 11) = 39048206807634523 := by decide +kernel
private theorem fee_12_eq : higherPrimePowerFeeHi18 (feeGridRat 12) = 37330065820681574 := by decide +kernel
private theorem fee_13_eq : higherPrimePowerFeeHi18 (feeGridRat 13) = 35691887712445610 := by decide +kernel
private theorem fee_14_eq : higherPrimePowerFeeHi18 (feeGridRat 14) = 34129578197526516 := by decide +kernel
private theorem fee_15_eq : higherPrimePowerFeeHi18 (feeGridRat 15) = 32639285748385017 := by decide +kernel
private theorem fee_16_eq : higherPrimePowerFeeHi18 (feeGridRat 16) = 31217384312158354 := by decide +kernel
private theorem fee_17_eq : higherPrimePowerFeeHi18 (feeGridRat 17) = 29860457492374185 := by decide +kernel
private theorem fee_18_eq : higherPrimePowerFeeHi18 (feeGridRat 18) = 28565284054321462 := by decide +kernel
private theorem fee_19_eq : higherPrimePowerFeeHi18 (feeGridRat 19) = 27328824627589082 := by decide +kernel
private theorem fee_20_eq : higherPrimePowerFeeHi18 (feeGridRat 20) = 26148209492421491 := by decide +kernel
private theorem fee_21_eq : higherPrimePowerFeeHi18 (feeGridRat 21) = 25020727348247502 := by decide +kernel
private theorem fee_22_eq : higherPrimePowerFeeHi18 (feeGridRat 22) = 23943814973173558 := by decide +kernel
private theorem fee_23_eq : higherPrimePowerFeeHi18 (feeGridRat 23) = 22915047692538758 := by decide +kernel
private theorem fee_24_eq : higherPrimePowerFeeHi18 (feeGridRat 24) = 21932130582931063 := by decide +kernel
private theorem fee_25_eq : higherPrimePowerFeeHi18 (feeGridRat 25) = 20992890345474976 := by decide +kernel
private theorem fee_26_eq : higherPrimePowerFeeHi18 (feeGridRat 26) = 20095267788818620 := by decide +kernel
private theorem fee_27_eq : higherPrimePowerFeeHi18 (feeGridRat 27) = 19237310868161226 := by decide +kernel
private theorem fee_28_eq : higherPrimePowerFeeHi18 (feeGridRat 28) = 18417168231947886 := by decide +kernel
private theorem fee_29_eq : higherPrimePowerFeeHi18 (feeGridRat 29) = 17633083232586205 := by decide +kernel
private theorem fee_30_eq : higherPrimePowerFeeHi18 (feeGridRat 30) = 16883388361770933 := by decide +kernel
private theorem fee_31_eq : higherPrimePowerFeeHi18 (feeGridRat 31) = 16166500074791496 := by decide +kernel
private theorem fee_32_eq : higherPrimePowerFeeHi18 (feeGridRat 32) = 15480913971592485 := by decide +kernel
private theorem fee_33_eq : higherPrimePowerFeeHi18 (feeGridRat 33) = 14825200305401194 := by decide +kernel
private theorem fee_34_eq : higherPrimePowerFeeHi18 (feeGridRat 34) = 14197999792467252 := by decide +kernel
private theorem fee_35_eq : higherPrimePowerFeeHi18 (feeGridRat 35) = 13598019698911524 := by decide +kernel
private theorem fee_36_eq : higherPrimePowerFeeHi18 (feeGridRat 36) = 13024030182884161 := by decide +kernel
private theorem fee_37_eq : higherPrimePowerFeeHi18 (feeGridRat 37) = 12474860872212357 := by decide +kernel
private theorem fee_38_eq : higherPrimePowerFeeHi18 (feeGridRat 38) = 11949397659500473 := by decide +kernel
private theorem fee_39_eq : higherPrimePowerFeeHi18 (feeGridRat 39) = 11446579698249726 := by decide +kernel
private theorem fee_40_eq : higherPrimePowerFeeHi18 (feeGridRat 40) = 10965396585010715 := by decide +kernel
private theorem fee_41_eq : higherPrimePowerFeeHi18 (feeGridRat 41) = 9238426287157171 := by decide +kernel
private theorem fee_42_eq : higherPrimePowerFeeHi18 (feeGridRat 42) = 7788227857494261 := by decide +kernel
private theorem fee_43_eq : higherPrimePowerFeeHi18 (feeGridRat 43) = 6569390292986890 := by decide +kernel
private theorem fee_44_eq : higherPrimePowerFeeHi18 (feeGridRat 44) = 5544234358637279 := by decide +kernel
private theorem fee_45_eq : higherPrimePowerFeeHi18 (feeGridRat 45) = 4681418537117054 := by decide +kernel
private theorem fee_46_eq : higherPrimePowerFeeHi18 (feeGridRat 46) = 3954818397976313 := by decide +kernel
private theorem fee_47_eq : higherPrimePowerFeeHi18 (feeGridRat 47) = 3342619405874483 := by decide +kernel
private theorem fee_48_eq : higherPrimePowerFeeHi18 (feeGridRat 48) = 2826578151929725 := by decide +kernel
private theorem fee_49_eq : higherPrimePowerFeeHi18 (feeGridRat 49) = 2391417729271796 := by decide +kernel
private theorem fee_50_eq : higherPrimePowerFeeHi18 (feeGridRat 50) = 2024330805667605 := by decide +kernel
private theorem fee_51_eq : higherPrimePowerFeeHi18 (feeGridRat 51) = 1714569749756007 := by decide +kernel
private theorem fee_52_eq : higherPrimePowerFeeHi18 (feeGridRat 52) = 1453107532341467 := by decide +kernel
private theorem fee_53_eq : higherPrimePowerFeeHi18 (feeGridRat 53) = 1232356451985686 := by decide +kernel
private theorem fee_54_eq : higherPrimePowerFeeHi18 (feeGridRat 54) = 1045934302579640 := by decide +kernel
private theorem fee_55_eq : higherPrimePowerFeeHi18 (feeGridRat 55) = 888469604746552 := by decide +kernel
private theorem fee_56_eq : higherPrimePowerFeeHi18 (feeGridRat 56) = 755439101929280 := by decide +kernel
private theorem fee_57_eq : higherPrimePowerFeeHi18 (feeGridRat 57) = 643031976573835 := by decide +kernel
private theorem fee_58_eq : higherPrimePowerFeeHi18 (feeGridRat 58) = 548036245932246 := by decide +kernel
private theorem fee_59_eq : higherPrimePowerFeeHi18 (feeGridRat 59) = 467743605799187 := by decide +kernel
private theorem fee_60_eq : higherPrimePowerFeeHi18 (feeGridRat 60) = 399869645567895 := by decide +kernel
private theorem fee_61_eq : higherPrimePowerFeeHi18 (feeGridRat 61) = 342486891108749 := by decide +kernel
private theorem fee_62_eq : higherPrimePowerFeeHi18 (feeGridRat 62) = 293968567657704 := by decide +kernel
private theorem fee_63_eq : higherPrimePowerFeeHi18 (feeGridRat 63) = 252941332261227 := by decide +kernel
private theorem fee_64_eq : higherPrimePowerFeeHi18 (feeGridRat 64) = 218245519378515 := by decide +kernel
private theorem fee_65_eq : higherPrimePowerFeeHi18 (feeGridRat 65) = 188901685888431 := by decide +kernel
private theorem fee_66_eq : higherPrimePowerFeeHi18 (feeGridRat 66) = 58021868839773 := by decide +kernel
private theorem fee_67_eq : higherPrimePowerFeeHi18 (feeGridRat 67) = 28756782921481 := by decide +kernel
private theorem fee_68_eq : higherPrimePowerFeeHi18 (feeGridRat 68) = 27715052966565 := by decide +kernel

def feeGridVal (i : Nat) : Int :=
  match i with
  | 0 => 64677502318767012
  | 1 => 61726817913649537
  | 2 => 58919923635093331
  | 3 => 56251856863213252
  | 4 => 53714257838594843
  | 5 => 51298787384938577
  | 6 => 49000356768683158
  | 7 => 46811892483856746
  | 8 => 44727401077749092
  | 9 => 42742083583085897
  | 10 => 40850666622457849
  | 11 => 39048206807634523
  | 12 => 37330065820681574
  | 13 => 35691887712445610
  | 14 => 34129578197526516
  | 15 => 32639285748385017
  | 16 => 31217384312158354
  | 17 => 29860457492374185
  | 18 => 28565284054321462
  | 19 => 27328824627589082
  | 20 => 26148209492421491
  | 21 => 25020727348247502
  | 22 => 23943814973173558
  | 23 => 22915047692538758
  | 24 => 21932130582931063
  | 25 => 20992890345474976
  | 26 => 20095267788818620
  | 27 => 19237310868161226
  | 28 => 18417168231947886
  | 29 => 17633083232586205
  | 30 => 16883388361770933
  | 31 => 16166500074791496
  | 32 => 15480913971592485
  | 33 => 14825200305401194
  | 34 => 14197999792467252
  | 35 => 13598019698911524
  | 36 => 13024030182884161
  | 37 => 12474860872212357
  | 38 => 11949397659500473
  | 39 => 11446579698249726
  | 40 => 10965396585010715
  | 41 => 9238426287157171
  | 42 => 7788227857494261
  | 43 => 6569390292986890
  | 44 => 5544234358637279
  | 45 => 4681418537117054
  | 46 => 3954818397976313
  | 47 => 3342619405874483
  | 48 => 2826578151929725
  | 49 => 2391417729271796
  | 50 => 2024330805667605
  | 51 => 1714569749756007
  | 52 => 1453107532341467
  | 53 => 1232356451985686
  | 54 => 1045934302579640
  | 55 => 888469604746552
  | 56 => 755439101929280
  | 57 => 643031976573835
  | 58 => 548036245932246
  | 59 => 467743605799187
  | 60 => 399869645567895
  | 61 => 342486891108749
  | 62 => 293968567657704
  | 63 => 252941332261227
  | 64 => 218245519378515
  | 65 => 188901685888431
  | 66 => 58021868839773
  | 67 => 28756782921481
  | 68 => 27715052966565
  | _ => 0

theorem feeGridVal_eq {i : Nat} (hi : i < 69) : higherPrimePowerFeeHi18 (feeGridRat i) = feeGridVal i := by
  match i with
  | 0 => exact fee_0_eq
  | 1 => exact fee_1_eq
  | 2 => exact fee_2_eq
  | 3 => exact fee_3_eq
  | 4 => exact fee_4_eq
  | 5 => exact fee_5_eq
  | 6 => exact fee_6_eq
  | 7 => exact fee_7_eq
  | 8 => exact fee_8_eq
  | 9 => exact fee_9_eq
  | 10 => exact fee_10_eq
  | 11 => exact fee_11_eq
  | 12 => exact fee_12_eq
  | 13 => exact fee_13_eq
  | 14 => exact fee_14_eq
  | 15 => exact fee_15_eq
  | 16 => exact fee_16_eq
  | 17 => exact fee_17_eq
  | 18 => exact fee_18_eq
  | 19 => exact fee_19_eq
  | 20 => exact fee_20_eq
  | 21 => exact fee_21_eq
  | 22 => exact fee_22_eq
  | 23 => exact fee_23_eq
  | 24 => exact fee_24_eq
  | 25 => exact fee_25_eq
  | 26 => exact fee_26_eq
  | 27 => exact fee_27_eq
  | 28 => exact fee_28_eq
  | 29 => exact fee_29_eq
  | 30 => exact fee_30_eq
  | 31 => exact fee_31_eq
  | 32 => exact fee_32_eq
  | 33 => exact fee_33_eq
  | 34 => exact fee_34_eq
  | 35 => exact fee_35_eq
  | 36 => exact fee_36_eq
  | 37 => exact fee_37_eq
  | 38 => exact fee_38_eq
  | 39 => exact fee_39_eq
  | 40 => exact fee_40_eq
  | 41 => exact fee_41_eq
  | 42 => exact fee_42_eq
  | 43 => exact fee_43_eq
  | 44 => exact fee_44_eq
  | 45 => exact fee_45_eq
  | 46 => exact fee_46_eq
  | 47 => exact fee_47_eq
  | 48 => exact fee_48_eq
  | 49 => exact fee_49_eq
  | 50 => exact fee_50_eq
  | 51 => exact fee_51_eq
  | 52 => exact fee_52_eq
  | 53 => exact fee_53_eq
  | 54 => exact fee_54_eq
  | 55 => exact fee_55_eq
  | 56 => exact fee_56_eq
  | 57 => exact fee_57_eq
  | 58 => exact fee_58_eq
  | 59 => exact fee_59_eq
  | 60 => exact fee_60_eq
  | 61 => exact fee_61_eq
  | 62 => exact fee_62_eq
  | 63 => exact fee_63_eq
  | 64 => exact fee_64_eq
  | 65 => exact fee_65_eq
  | 66 => exact fee_66_eq
  | 67 => exact fee_67_eq
  | 68 => exact fee_68_eq
  | _ + 69 => exfalso; lia

def feeIdxOf (lo : RatQ) : Nat :=
  let q4 : Nat := (4 * lo.num.toNat) / lo.den
  if q4 < 60 then 0
  else if q4 ≤ 100 then q4 - 60
  else
    let q1 : Nat := lo.num.toNat / lo.den
    if q1 ≤ 50 then 41 + (q1 - 26)
    else if q1 < 60 then 65
    else if q1 < 80 then 66
    else if q1 < 100 then 67
    else 68

structure ChoiceTailCache where
  tsMulQ    : RatQ
  endLo     : Int
  end2Lo    : Int
  logEnd    : Int
  oneHalf18 : Int
  deriving DecidableEq, Repr

def mkChoiceTailCache (ch : PrecompChoice) : ChoiceTailCache :=
  let endLo := ch.endQ.to18Lo
  { tsMulQ := ch.multQ.div ch.width, endLo := endLo, end2Lo := mulLo18 endLo endLo,
    logEnd := logRatHi18 ch.endQ (RatQ.ofNat 1), oneHalf18 := ((RatQ.ofNat 1).add ch.halfW).to18Hi }

def swChoiceTail_0 : ChoiceTailCache := ⟨⟨37, 35⟩, 511500000000000000000, 261632250000000000000000, 6237347585391681172, 1500000000000000000⟩
private theorem swChoiceTail_0_eq : mkChoiceTailCache (swEnvChoice 0) = swChoiceTail_0 := by decide +kernel
def swChoiceTail_1 : ChoiceTailCache := ⟨⟨1513, 1512⟩, 690170000000000000000, 476334628900000000000000, 6536937944057116853, 1675000000000000000⟩
private theorem swChoiceTail_1_eq : mkChoiceTailCache (swEnvChoice 1) = swChoiceTail_1 := by decide +kernel
def swChoiceTail_2 : ChoiceTailCache := ⟨⟨1, 1⟩, 715840000000000000000, 512426905600000000000000, 6573456678301764787, 1700000000000000000⟩
private theorem swChoiceTail_2_eq : mkChoiceTailCache (swEnvChoice 2) = swChoiceTail_2 := by decide +kernel
def swChoiceTail_3 : ChoiceTailCache := ⟨⟨1, 1⟩, 4144562034320982977804, 17177394456334884882836476, 8329552400785647008, 1700000000000000000⟩
private theorem swChoiceTail_3_eq : mkChoiceTailCache (swEnvChoice 3) = swChoiceTail_3 := by decide +kernel
def swChoiceTail_4 : ChoiceTailCache := ⟨⟨1, 1⟩, 920280000000000000000, 846915278400000000000000, 6824677971564768187, 1900000000000000000⟩
private theorem swChoiceTail_4_eq : mkChoiceTailCache (swEnvChoice 4) = swChoiceTail_4 := by decide +kernel
def swChoiceTail_5 : ChoiceTailCache := ⟨⟨1, 1⟩, 4664479010318521315427, 21757364437702052080195117, 8447731426512773832, 1900000000000000000⟩
private theorem swChoiceTail_5_eq : mkChoiceTailCache (swEnvChoice 5) = swChoiceTail_5 := by decide +kernel
def swChoiceTail_6 : ChoiceTailCache := ⟨⟨1, 1⟩, 4243974990231692952476, 18011323717712098291388486, 8353255606745655504, 1900000000000000000⟩
private theorem swChoiceTail_6_eq : mkChoiceTailCache (swEnvChoice 6) = swChoiceTail_6 := by decide +kernel
def swChoiceTail_7 : ChoiceTailCache := ⟨⟨1, 1⟩, 1022500000000000000000, 1045506250000000000000000, 6930005887916956811, 2000000000000000000⟩
private theorem swChoiceTail_7_eq : mkChoiceTailCache (swEnvChoice 7) = swChoiceTail_7 := by decide +kernel
def swChoiceTail_8 : ChoiceTailCache := ⟨⟨1, 1⟩, 4304955837583023366032, 18532644763540150254753608, 8367522158408057406, 2000000000000000000⟩
private theorem swChoiceTail_8_eq : mkChoiceTailCache (swEnvChoice 8) = swChoiceTail_8 := by decide +kernel
def swChoiceTail_9 : ChoiceTailCache := ⟨⟨1, 1⟩, 4230231848317078301910, 17894861490516124566199421, 8350012081015135015, 2000000000000000000⟩
private theorem swChoiceTail_9_eq : mkChoiceTailCache (swEnvChoice 9) = swChoiceTail_9 := by decide +kernel
def swChoiceTail_10 : ChoiceTailCache := ⟨⟨577, 575⟩, 1175950000000000000000, 1382858402500000000000000, 7069831610547895955, 2150000000000000000⟩
private theorem swChoiceTail_10_eq : mkChoiceTailCache (swEnvChoice 10) = swChoiceTail_10 := by decide +kernel
def swChoiceTail_11 : ChoiceTailCache := ⟨⟨577, 575⟩, 4150835986240772531531, 17229439384671406772696360, 8331065035405590498, 2150000000000000000⟩
private theorem swChoiceTail_11_eq : mkChoiceTailCache (swEnvChoice 11) = swChoiceTail_11 := by decide +kernel
def swChoiceTail_12 : ChoiceTailCache := ⟨⟨577, 575⟩, 4125000480176985451450, 17015628961460360544399857, 8324821415175316512, 2150000000000000000⟩
private theorem swChoiceTail_12_eq : mkChoiceTailCache (swEnvChoice 12) = swChoiceTail_12 := by decide +kernel
def swChoiceTail_13 : ChoiceTailCache := ⟨⟨1, 1⟩, 1380350000000000000000, 1905366122500000000000000, 7230092369182732371, 2350000000000000000⟩
private theorem swChoiceTail_13_eq : mkChoiceTailCache (swEnvChoice 13) = swChoiceTail_13 := by decide +kernel
def swChoiceTail_14 : ChoiceTailCache := ⟨⟨1, 1⟩, 4834079769984109573758, 23368327222569621723933993, 8483446062985799095, 2350000000000000000⟩
private theorem swChoiceTail_14_eq : mkChoiceTailCache (swEnvChoice 14) = swChoiceTail_14 := by decide +kernel
def swChoiceTail_15 : ChoiceTailCache := ⟨⟨1, 1⟩, 4261040165472092408522, 18156463291766436653830531, 8357268579757313505, 2350000000000000000⟩
private theorem swChoiceTail_15_eq : mkChoiceTailCache (swEnvChoice 15) = swChoiceTail_15 := by decide +kernel
def swChoiceTail_16 : ChoiceTailCache := ⟨⟨1865, 1856⟩, 1482700000000000000000, 2198399290000000000000000, 7301620029023980405, 2450000000000000000⟩
private theorem swChoiceTail_16_eq : mkChoiceTailCache (swEnvChoice 16) = swChoiceTail_16 := by decide +kernel
def swChoiceTail_17 : ChoiceTailCache := ⟨⟨1865, 1856⟩, 4355329121363773644199, 18968891755399340533196726, 8379155459648949880, 2450000000000000000⟩
private theorem swChoiceTail_17_eq : mkChoiceTailCache (swEnvChoice 17) = swChoiceTail_17 := by decide +kernel
def swChoiceTail_18 : ChoiceTailCache := ⟨⟨1865, 1856⟩, 4275293521965218145500, 18278134698957759209547216, 8360608039122686166, 2450000000000000000⟩
private theorem swChoiceTail_18_eq : mkChoiceTailCache (swEnvChoice 18) = swChoiceTail_18 := by decide +kernel
def swChoiceTail_19 : ChoiceTailCache := ⟨⟨113, 112⟩, 1789400000000000000000, 3201952360000000000000000, 7489635647113495610, 2750000000000000000⟩
private theorem swChoiceTail_19_eq : mkChoiceTailCache (swEnvChoice 19) = swChoiceTail_19 := by decide +kernel

def swChoiceTail (i : Nat) : ChoiceTailCache :=
  match i with
  | 0 => swChoiceTail_0
  | 1 => swChoiceTail_1
  | 2 => swChoiceTail_2
  | 3 => swChoiceTail_3
  | 4 => swChoiceTail_4
  | 5 => swChoiceTail_5
  | 6 => swChoiceTail_6
  | 7 => swChoiceTail_7
  | 8 => swChoiceTail_8
  | 9 => swChoiceTail_9
  | 10 => swChoiceTail_10
  | 11 => swChoiceTail_11
  | 12 => swChoiceTail_12
  | 13 => swChoiceTail_13
  | 14 => swChoiceTail_14
  | 15 => swChoiceTail_15
  | 16 => swChoiceTail_16
  | 17 => swChoiceTail_17
  | 18 => swChoiceTail_18
  | 19 => swChoiceTail_19
  | _ => swChoiceTail_0

theorem swChoiceTail_eq (i : Nat) : mkChoiceTailCache (swEnvChoice i) = swChoiceTail i := by
  match i with
  | 0 => exact swChoiceTail_0_eq
  | 1 => exact swChoiceTail_1_eq
  | 2 => exact swChoiceTail_2_eq
  | 3 => exact swChoiceTail_3_eq
  | 4 => exact swChoiceTail_4_eq
  | 5 => exact swChoiceTail_5_eq
  | 6 => exact swChoiceTail_6_eq
  | 7 => exact swChoiceTail_7_eq
  | 8 => exact swChoiceTail_8_eq
  | 9 => exact swChoiceTail_9_eq
  | 10 => exact swChoiceTail_10_eq
  | 11 => exact swChoiceTail_11_eq
  | 12 => exact swChoiceTail_12_eq
  | 13 => exact swChoiceTail_13_eq
  | 14 => exact swChoiceTail_14_eq
  | 15 => exact swChoiceTail_15_eq
  | 16 => exact swChoiceTail_16_eq
  | 17 => exact swChoiceTail_17_eq
  | 18 => exact swChoiceTail_18_eq
  | 19 => exact swChoiceTail_19_eq
  | _ + 20 => exact swChoiceTail_0_eq

def checkEnvChoiceFast2 (i : Nat) (w : EnvWin) (e : SciHi × SciHi × SciHi) : Bool :=
  let ch := swEnvChoice i
  let tc := swChoiceTail i
  let bCell := w.1; let a := w.2.1; let b := w.2.2.1; let wLo := w.2.2.2.1; let wHi := w.2.2.2.2
  let lo := a.sub wLo; let hi := b.add wHi
  let fIdx := feeIdxOf lo
  if !wLo.isPos || !wHi.isPos || !RatQ.le (feeGridRat fIdx) lo || !RatQ.le ⟨8, 1⟩ (feeGridRat fIdx) || !RatQ.le a b then false
  else
    let zero18 := windowIntegralHi18 a b wLo wHi
    let first18 := ((RatQ.ofNat 2).div a).to18Hi
    let invLo := (RatQ.ofNat 1).div lo; let invA := (RatQ.ofNat 1).div a
    let invB := (RatQ.ofNat 1).div b; let invHi := (RatQ.ofNat 1).div hi
    let jumps := ((invLo.add invA).div wLo).add ((invB.add invHi).div wHi)
    let var1 := (lo.mul ((invLo.mul invLo).sub (invA.mul invA))).div wLo
    let var2 := (invA.mul invA).sub (invB.mul invB)
    let var3 := (hi.mul ((invB.mul invB).sub (invHi.mul invHi))).div wHi
    let secondQ := jumps.add ((var1.add var2).add var3)
    let second18 := secondQ.to18Hi
    let epMass := [((RatQ.ofNat 1).div (wLo.mul lo)).to18Hi, (invLo.sub invA).to18Hi, (invA.sub invB).to18Hi, (invB.sub invHi).to18Hi]
    let epVar := [(invLo.div (wLo.mul lo)).to18Hi, ((RatQ.ofNat 2).mul (invLo.div (wLo.mul lo))).to18Hi, ((RatQ.ofNat 2).mul (invA.mul invA)).to18Hi, ((RatQ.ofNat 2).mul (hi.div (wHi.mul (b.mul b)))).to18Hi]
    let eHalfLo := expNegHi18 lo.num.toNat (2 * lo.den)
    let eTwoLo := expNegHi18 (2 * lo.num.toNat) lo.den
    let trivial18 := if bleInt SW18 eTwoLo then SW18 else mulHi18 zero18 (divHi18 eHalfLo (SW18 - eTwoLo))
    let powers18 := ceilDiv (harmonicsHi18 (lo.div (RatQ.ofNat 2)) (hi.div (RatQ.ofNat 2))) 2 + feeGridVal fIdx
    let omit18 := divHi18 eHalfLo lo.to18Lo
    let bOmit18 := mulHi18 bCell.to18Hi omit18
    let sumPair : Int × Int :=
      if ch.zkMode == 0 then
        let s0 := mulHi18 zero18 ch.short0Mul18
        ch.fixedRows.foldl (fun (acc : Int × Int) row =>
          let env := trapEnvAt18 zero18 first18 second18 epMass epVar row.1 row.2.1
          let wgt := ceilDiv (ch.multQ.num * env) (ch.multQ.den : Int)
          (acc.1 + wgt, acc.2 + mulHi18 wgt row.2.2)) (s0, 0)
      else if ch.zkMode == 1 then
        let s0 := mulHi18 zero18 ch.short0Mul18
        ch.wideRows.foldl (fun (acc : Int × Int) row =>
          let env := trapEnvAt18 zero18 first18 second18 epMass epVar row.1 row.2.1
          let wgt := ceilDiv (row.2.2.2.num * env) (row.2.2.2.den : Int)
          (acc.1 + wgt, acc.2 + mulHi18 wgt row.2.2.1)) (s0, 0)
      else
        let hs := ch.wideRows.map fun row => trapEnvAt18 zero18 first18 second18 epMass epVar row.1 row.2.1
        if !checkCumAbelOkFast ch.wideRows hs then (-1, -1)
        else foldCumAbelFast ch.wideRows hs 0 0
    if bltInt sumPair.1 0 then false
    else
      let ts18 := (tc.tsMulQ.mul secondQ).to18Hi
      let shT := divHi18 ts18 tc.endLo
      let lgT := mulHi18 ts18 (divHi18 (tc.logEnd + SW18) tc.endLo + divHi18 tc.oneHalf18 (2 * tc.end2Lo))
      let A18 := sumPair.1 + shT
      let B0_18 := sumPair.2 + lgT
      let c18 := mulHi18 ch.gAlpha18 A18 + B0_18 + trivial18 + powers18 + bOmit18
      let s18 := A18 + omit18
      SwSci18.le18SciHi c18 e.1 && SwSci18.le18SciHi s18 e.2.1 && SwSci18.le18SciHi A18 e.2.2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
