import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundTheta_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundTheta_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundTheta_02
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundTheta_03
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundTheta_04
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundTheta_05
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundTheta_06
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundTheta_07
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundTheta_08
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundTheta_09
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundTheta_10
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundTheta_11
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundTheta_12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Pure-Init Verification of Chebyshev `θ(x)` & Mertens `S(x)` Bounds on `[e^3.2, e^19]` (`SwQrSoundThetaCheck.lean`)

Zero-Mathlib (`Init`-only) `decide +kernel` proof over all verified prime-count shards
`SwQrSoundTheta_00..12`:
1. `[24.5, 163844]`: `S(x) - log(log x) - C0_SW18/SW18 ≤ (3/25) (log x)/√x` and
   `C0_SW18/SW18 + log(log x) - S(x) + TAIL_U0_SW18/SW18 ≤ (3/25) (log x)/√x`;
2. `[2980, 163844]`: `|θ(x) - x| ≤ (199/5000) √x (log x)^2`;
3. `[163844, 178683908]` (`> e^19`): `|θ(x) - x| ≤ (1/50) √x (log x)^2`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

/-- Fast bit-step on `MidSmallAcc`: exact `logPosLo18/Hi18` for `x0 < 256`, linear-log stepped
    (refreshed every 64 odd integers) for `x0 ≥ 256`. -/
def checkSmallBitFast (isP : Bool) (st : MidSmallAcc) : MidSmallAcc :=
  if !st.ok then st
  else
    let x0 : Nat := 2 * st.pos
    let p  : Nat := 2 * st.pos + 1
    let x2 : Nat := 2 * st.pos + 2
    let x0I : Int := (x0 : Int)
    let pI  : Int := (p : Int)
    let exact := Nat.blt x0 256
    let logPLo := if exact then logPosLo18 p 1 else st.logLo + SW18 / x0I - ceilDiv SW18 (2 * x0I * x0I)
    let logPHi := if exact then logPosHi18 p 1 else st.logHi + ceilDiv SW18 x0I
    let log2Lo := if exact then logPosLo18 x2 1 else logPLo + SW18 / pI - ceilDiv SW18 (2 * pI * pI)
    let log2Hi := if exact then logPosHi18 x2 1 else logPHi + ceilDiv SW18 pI
    let llPLo := if exact then logPosLo18 logPLo.toNat SW18_NAT
                 else
                   let d1Hi := ceilDiv SW18 x0I
                   let d1Lo := SW18 / x0I - ceilDiv SW18 (2 * x0I * x0I)
                   let dl1Hi := divHi18 d1Hi st.logLo
                   st.llLo + divLo18 d1Lo st.logHi - ceilDiv (mulHi18 dl1Hi dl1Hi) 2
    let llPHi := if exact then logPosHi18 logPHi.toNat SW18_NAT
                 else st.llHi + divHi18 (ceilDiv SW18 x0I) st.logLo
    let ll2Lo := if exact then logPosLo18 log2Lo.toNat SW18_NAT
                 else
                   let d2Hi := ceilDiv SW18 pI
                   let d2Lo := SW18 / pI - ceilDiv SW18 (2 * pI * pI)
                   let dl2Hi := divHi18 d2Hi logPLo
                   llPLo + divLo18 d2Lo logPHi - ceilDiv (mulHi18 dl2Hi dl2Hi) 2
    let ll2Hi := if exact then logPosHi18 log2Hi.toNat SW18_NAT
                 else llPHi + divHi18 (ceilDiv SW18 pI) logPLo
    let thLo' := if isP then st.thLo + logPLo else st.thLo
    let thHi' := if isP then st.thHi + logPHi else st.thHi
    let sLo'  := if isP then st.sLo + SW18 / pI else st.sLo
    let sHi'  := if isP then st.sHi + ceilDiv SW18 pI else st.sHi
    let okS1 :=
      if !Nat.ble 25 x0 then true
      else
        let sqHi1000 : Int := (Nat.sqrt (p * 1000000) + 1 : Int)
        let budS := (120 * logPLo) / sqHi1000
        bleInt (st.sHi - st.llLo - C0_SW18) budS &&
        bleInt (C0_SW18 + llPHi - st.sLo + TAIL_U0_SW18) budS
    let okS2 :=
      if !Nat.ble 25 p then true
      else
        let sqHi1000 : Int := (Nat.sqrt (x2 * 1000000) + 1 : Int)
        let budS := (120 * log2Lo) / sqHi1000
        bleInt (sHi' - llPLo - C0_SW18) budS &&
        bleInt (C0_SW18 + ll2Hi - sLo' + TAIL_U0_SW18) budS
    let okT1 :=
      if !Nat.ble 2980 x0 then true
      else
        let sqLo : Int := (Nat.sqrt x0 : Int)
        let budT := (199 * sqLo * mulLo18 st.logLo st.logLo) / 5000
        bleInt (st.thHi - x0I * SW18) budT && bleInt (pI * SW18 - st.thLo) budT
    let okT2 :=
      if !Nat.ble 2980 x0 then true
      else
        let sqLo : Int := (Nat.sqrt p : Int)
        let budT := (199 * sqLo * mulLo18 logPLo logPLo) / 5000
        bleInt (thHi' - pI * SW18) budT && bleInt ((x2 : Int) * SW18 - thLo') budT
    { ok := okS1 && okS2 && okT1 && okT2, pos := st.pos + 1,
      thLo := thLo', thHi := thHi', sLo := sLo', sHi := sHi',
      logLo := log2Lo, logHi := log2Hi, llLo := ll2Lo, llHi := ll2Hi }

def scanSmallBitsFast : Nat → Nat → MidSmallAcc → MidSmallAcc
  | 0, _, st => st
  | k + 1, w, st =>
    if !st.ok then st else scanSmallBitsFast k (w >>> 1) (checkSmallBitFast (w &&& 1 == 1) st)

def walkSmallFast : Nat → Nat → MidSmallAcc → MidSmallAcc
  | 0, w, st => scanSmallBitsFast 64 w (refreshMidSmall st)
  | d + 1, x, st =>
    if !st.ok then st
    else
      let half := 64 <<< d
      let mask := (1 <<< half) - 1
      walkSmallFast d (x >>> half) (walkSmallFast d (x &&& mask) st)

structure ChainOut where
  ok   : Bool
  pos  : Nat
  thLo : Int
  thHi : Int
  deriving DecidableEq, Repr

def runChainLarge : List (Nat × Nat × List Nat) → Nat → Int → Int → ChainOut
  | [], pos, tL, tH => ⟨true, pos, tL, tH⟩
  | (L0, lw, cs) :: rest, pos, tL, tH =>
    if L0 != pos then ⟨false, pos, tL, tH⟩
    else
      let st := checkLargeThetaSeg lw cs pos tL tH
      if !st.ok then ⟨false, st.pos, st.thLo, st.thHi⟩
      else runChainLarge rest st.pos st.thLo st.thHi

def smallInitSt : MidSmallAcc :=
  refreshMidSmall ⟨true, 2,
    logPosLo18 2 1 + logPosLo18 3 1,
    logPosHi18 2 1 + logPosHi18 3 1,
    SW18 / 2 + SW18 / 3,
    ceilDiv SW18 2 + ceilDiv SW18 3,
    0, 0, 0, 0⟩

/-- Exact check of `[24.5, 25)` using `S(24)` extracted from first 10 odd bits `[2, 12)`. -/
theorem small_245_ok :
    let st24 := scanSmallBitsFast 10 (pmSmall2048 &&& 1023) smallInitSt
    st24.ok = true ∧ st24.pos = 12 ∧ checkInterval245 st24.sLo st24.sHi = true := by
  decide +kernel

/-- Exact per-integer check of `[4, 4100]` (`pos = 2..2050`). -/
def smallEndA : MidSmallAcc := walkSmallFast 5 pmSmall2048 smallInitSt

theorem smallA_ok :
    smallEndA.ok = true ∧ smallEndA.pos = 2050 ∧
    smallEndA.thLo = 4035725375679979992757 ∧ smallEndA.thHi = 4035744512653654881148 ∧
    smallEndA.sLo = 2382291072353533242 ∧ smallEndA.sHi = 2382291072353533805 := by
  decide +kernel

/-- Mid-small checks `[4100, 163844]` (`ms0..ms6`). -/
def mkMidSt (pos : Nat) (thLo thHi sLo sHi : Int) : MidSmallAcc :=
  refreshMidSmall ⟨true, pos, thLo, thHi, sLo, sHi, 0, 0, 0, 0⟩

theorem midSmall_0_ok :
    let st := checkMidSmallList 8 ms0Cnts (mkMidSt 2050 4035725375679979992757 4035744512653654881148 2382291072353533242 2382291072353533805)
    st.ok = true ∧ st.pos = 4098 ∧
    st.thLo = 8063519319576508742818 ∧ st.thHi = 8065072374865429016547 ∧
    st.sLo = 2460786680408594256 ∧ st.sHi = 2460980915388071330 := by decide +kernel

theorem midSmall_1_ok :
    let st := checkMidSmallList 8 ms1Cnts (mkMidSt 4098 8063519319576508742818 8065072374865429016547 2460786680408594256 2460980915388071330)
    st.ok = true ∧ st.pos = 8194 ∧
    st.thLo = 16253864214449294160787 ∧ st.thHi = 16256861956483910864147 ∧
    st.sLo = 2534829467783529320 ∧ st.sHi = 2535115443791276095 := by decide +kernel

theorem midSmall_2_ok :
    let st := checkMidSmallList 8 ms2Cnts (mkMidSt 8194 16253864214449294160787 16256861956483910864147 2534829467783529320 2535115443791276095)
    st.ok = true ∧ st.pos = 16386 ∧
    st.thLo = 32523459665921182513886 ∧ st.thHi = 32527792992987547088632 ∧
    st.sLo = 2603282706951697919 ∧ st.sHi = 2603611024521284656 := by decide +kernel

theorem midSmall_3_ok :
    let st := checkMidSmallList 16 ms3Cnts (mkMidSt 16386 32523459665921182513886 32527792992987547088632 2603282706951697919 2603611024521284656)
    st.ok = true ∧ st.pos = 32770 ∧
    st.thLo = 65193642828986996903655 ∧ st.thHi = 65200487196388136950009 ∧
    st.sLo = 2667668725431688299 ∧ st.sHi = 2668039773770115887 := by decide +kernel

theorem midSmall_4_ok :
    let st := checkMidSmallList 16 ms4Cnts (mkMidSt 32770 65193642828986996903655 65200487196388136950009 2667668725431688299 2668039773770115887)
    st.ok = true ∧ st.pos = 49154 ∧
    st.thLo = 97921860626054812126557 ∧ st.thHi = 97929985900132506622789 ∧
    st.sLo = 2703536353111256920 ∧ st.sHi = 2703920921189531240 := by decide +kernel

theorem midSmall_5_ok :
    let st := checkMidSmallList 16 ms5Cnts (mkMidSt 49154 97921860626054812126557 97929985900132506622789 2703536353111256920 2703920921189531240)
    st.ok = true ∧ st.pos = 65538 ∧
    st.thLo = 130670303979775894306600 ∧ st.thHi = 130679282177393827041292 ∧
    st.sLo = 2728232163612393362 ∧ st.sHi = 2728623285271003773 := by decide +kernel

theorem midSmall_6_ok :
    let st := checkMidSmallList 16 ms6Cnts (mkMidSt 65538 130670303979775894306600 130679282177393827041292 2728232163612393362 2728623285271003773)
    st.ok = true ∧ st.pos = 81922 ∧
    st.thLo = 163379400476072239633335 ∧ st.thHi = 163389013965223341946139 ∧
    st.sLo = 2746960836955363539 ∧ st.sHi = 2747355803136950781 := by decide +kernel

theorem midSmall_end_c0_bound :
    let lLo := logPosLo18 163844 1
    let llLo := logPosLo18 lLo.toNat SW18_NAT
    bleInt (2747355803136950781 - llLo - C0_SW18) 200000000000000 = true := by decide +kernel

/-- Large `|θ(x) - x| ≤ (1/50) √x (log x)^2` shard lists covering `[163844, 178683908]`. -/
def lgShard_01 : List (Nat × Nat × List Nat) :=
  [(81922, 64, lgCnts_000), (212994, 256, lgCnts_001), (737282, 256, lgCnts_002),
   (1261570, 2048, lgCnts_003), (1785858, 2048, lgCnts_004), (2310146, 2048, lgCnts_005)]
def lgShard_02 : List (Nat × Nat × List Nat) :=
  [(2834434, 2048, lgCnts_006), (3358722, 2048, lgCnts_007), (3883010, 2048, lgCnts_008),
   (4407298, 2048, lgCnts_009), (4931586, 2048, lgCnts_010), (5455874, 2048, lgCnts_011),
   (5980162, 2048, lgCnts_012), (6504450, 2048, lgCnts_013), (7028738, 2048, lgCnts_014),
   (7553026, 2048, lgCnts_015), (8077314, 2048, lgCnts_016), (8601602, 2048, lgCnts_017),
   (9125890, 2048, lgCnts_018), (9650178, 2048, lgCnts_019), (10174466, 8192, lgCnts_020)]
def lgShard_03 : List (Nat × Nat × List Nat) :=
  [(10698754, 8192, lgCnts_021), (11223042, 8192, lgCnts_022), (11747330, 8192, lgCnts_023),
   (12271618, 8192, lgCnts_024), (12795906, 8192, lgCnts_025), (13320194, 8192, lgCnts_026),
   (13844482, 8192, lgCnts_027), (14368770, 8192, lgCnts_028), (14893058, 8192, lgCnts_029),
   (15417346, 8192, lgCnts_030), (15941634, 8192, lgCnts_031), (16465922, 8192, lgCnts_032),
   (16990210, 8192, lgCnts_033), (17514498, 8192, lgCnts_034), (18038786, 8192, lgCnts_035)]
def lgShard_04 : List (Nat × Nat × List Nat) :=
  [(18563074, 8192, lgCnts_036), (19087362, 8192, lgCnts_037), (19611650, 8192, lgCnts_038),
   (20135938, 8192, lgCnts_039), (20660226, 8192, lgCnts_040), (21184514, 8192, lgCnts_041),
   (21708802, 8192, lgCnts_042), (22233090, 8192, lgCnts_043), (22757378, 8192, lgCnts_044),
   (23281666, 8192, lgCnts_045), (23805954, 8192, lgCnts_046), (24330242, 8192, lgCnts_047),
   (24854530, 8192, lgCnts_048), (25378818, 8192, lgCnts_049), (25903106, 8192, lgCnts_050)]
def lgShard_05 : List (Nat × Nat × List Nat) :=
  [(26427394, 8192, lgCnts_051), (26951682, 8192, lgCnts_052), (27475970, 8192, lgCnts_053),
   (28000258, 8192, lgCnts_054), (28524546, 8192, lgCnts_055), (29048834, 8192, lgCnts_056),
   (29573122, 8192, lgCnts_057), (30097410, 8192, lgCnts_058), (30621698, 8192, lgCnts_059),
   (31145986, 8192, lgCnts_060), (31670274, 8192, lgCnts_061), (32194562, 8192, lgCnts_062),
   (32718850, 8192, lgCnts_063), (33243138, 8192, lgCnts_064), (33767426, 8192, lgCnts_065)]
def lgShard_06 : List (Nat × Nat × List Nat) :=
  [(34291714, 8192, lgCnts_066), (34816002, 8192, lgCnts_067), (35340290, 8192, lgCnts_068),
   (35864578, 8192, lgCnts_069), (36388866, 8192, lgCnts_070), (36913154, 8192, lgCnts_071),
   (37437442, 8192, lgCnts_072), (37961730, 8192, lgCnts_073), (38486018, 8192, lgCnts_074),
   (39010306, 8192, lgCnts_075), (39534594, 8192, lgCnts_076), (40058882, 8192, lgCnts_077),
   (40583170, 8192, lgCnts_078), (41107458, 8192, lgCnts_079), (41631746, 8192, lgCnts_080)]
def lgShard_07 : List (Nat × Nat × List Nat) :=
  [(42156034, 8192, lgCnts_081), (42680322, 8192, lgCnts_082), (43204610, 8192, lgCnts_083),
   (43728898, 8192, lgCnts_084), (44253186, 8192, lgCnts_085), (44777474, 8192, lgCnts_086),
   (45301762, 8192, lgCnts_087), (45826050, 8192, lgCnts_088), (46350338, 8192, lgCnts_089),
   (46874626, 8192, lgCnts_090), (47398914, 8192, lgCnts_091), (47923202, 8192, lgCnts_092),
   (48447490, 8192, lgCnts_093), (48971778, 8192, lgCnts_094), (49496066, 8192, lgCnts_095)]
def lgShard_08 : List (Nat × Nat × List Nat) :=
  [(50020354, 8192, lgCnts_096), (50544642, 8192, lgCnts_097), (51068930, 8192, lgCnts_098),
   (51593218, 8192, lgCnts_099), (52117506, 8192, lgCnts_100), (52641794, 8192, lgCnts_101),
   (53166082, 8192, lgCnts_102), (53690370, 8192, lgCnts_103), (54214658, 8192, lgCnts_104),
   (54738946, 8192, lgCnts_105), (55263234, 8192, lgCnts_106), (55787522, 8192, lgCnts_107),
   (56311810, 8192, lgCnts_108), (56836098, 8192, lgCnts_109), (57360386, 8192, lgCnts_110)]
def lgShard_09 : List (Nat × Nat × List Nat) :=
  [(57884674, 8192, lgCnts_111), (58408962, 8192, lgCnts_112), (58933250, 8192, lgCnts_113),
   (59457538, 8192, lgCnts_114), (59981826, 8192, lgCnts_115), (60506114, 8192, lgCnts_116),
   (61030402, 8192, lgCnts_117), (61554690, 8192, lgCnts_118), (62078978, 8192, lgCnts_119),
   (62603266, 8192, lgCnts_120), (63127554, 8192, lgCnts_121), (63651842, 8192, lgCnts_122),
   (64176130, 8192, lgCnts_123), (64700418, 8192, lgCnts_124), (65224706, 8192, lgCnts_125)]
def lgShard_10 : List (Nat × Nat × List Nat) :=
  [(65748994, 8192, lgCnts_126), (66273282, 8192, lgCnts_127), (66797570, 8192, lgCnts_128),
   (67321858, 8192, lgCnts_129), (67846146, 8192, lgCnts_130), (68370434, 8192, lgCnts_131),
   (68894722, 8192, lgCnts_132), (69419010, 8192, lgCnts_133), (69943298, 8192, lgCnts_134),
   (70467586, 8192, lgCnts_135), (70991874, 8192, lgCnts_136), (71516162, 8192, lgCnts_137),
   (72040450, 8192, lgCnts_138), (72564738, 8192, lgCnts_139), (73089026, 8192, lgCnts_140)]
def lgShard_11 : List (Nat × Nat × List Nat) :=
  [(73613314, 8192, lgCnts_141), (74137602, 8192, lgCnts_142), (74661890, 8192, lgCnts_143),
   (75186178, 8192, lgCnts_144), (75710466, 8192, lgCnts_145), (76234754, 8192, lgCnts_146),
   (76759042, 8192, lgCnts_147), (77283330, 8192, lgCnts_148), (77807618, 8192, lgCnts_149),
   (78331906, 8192, lgCnts_150), (78856194, 8192, lgCnts_151), (79380482, 8192, lgCnts_152),
   (79904770, 8192, lgCnts_153), (80429058, 8192, lgCnts_154), (80953346, 8192, lgCnts_155)]
def lgShard_12 : List (Nat × Nat × List Nat) :=
  [(81477634, 8192, lgCnts_156), (82001922, 8192, lgCnts_157), (82526210, 8192, lgCnts_158),
   (83050498, 8192, lgCnts_159), (83574786, 8192, lgCnts_160), (84099074, 8192, lgCnts_161),
   (84623362, 8192, lgCnts_162), (85147650, 8192, lgCnts_163), (85671938, 8192, lgCnts_164),
   (86196226, 8192, lgCnts_165), (86720514, 8192, lgCnts_166), (87244802, 8192, lgCnts_167),
   (87769090, 8192, lgCnts_168), (88293378, 8192, lgCnts_169), (88817666, 8192, lgCnts_170)]

theorem lgShard_01_ok : runChainLarge lgShard_01 81922 163379400476072239633335 163389013965223341946139 = ⟨true, 2834434, 5665511007445900107439967, 5665861250677650071884114⟩ := by decide +kernel
theorem lgShard_02_ok : runChainLarge lgShard_02 2834434 5665511007445900107439967 5665861250677650071884114 = ⟨true, 10698754, 21391951415769647353297279, 21392683489302885904101799⟩ := by decide +kernel
theorem lgShard_03_ok : runChainLarge lgShard_03 10698754 21391951415769647353297279 21392683489302885904101799 = ⟨true, 18563074, 37117325374876513158929723, 37118588817153534957147661⟩ := by decide +kernel
theorem lgShard_04_ok : runChainLarge lgShard_04 18563074 37117325374876513158929723 37118588817153534957147661 = ⟨true, 26427394, 52846978208898788750284182, 52848572399156791270091987⟩ := by decide +kernel
theorem lgShard_05_ok : runChainLarge lgShard_05 26427394 52846978208898788750284182 52848572399156791270091987 = ⟨true, 34291714, 68575132688331620307214405, 68576966196507001607875496⟩ := by decide +kernel
theorem lgShard_06_ok : runChainLarge lgShard_06 34291714 68575132688331620307214405 68576966196507001607875496 = ⟨true, 42156034, 84301655154702575938463790, 84303675715441790457483090⟩ := by decide +kernel
theorem lgShard_07_ok : runChainLarge lgShard_07 42156034 84301655154702575938463790 84303675715441790457483090 = ⟨true, 50020354, 100027459803950212007625245, 100029633629093301877322460⟩ := by decide +kernel
theorem lgShard_08_ok : runChainLarge lgShard_08 50020354 100027459803950212007625245 100029633629093301877322460 = ⟨true, 57884674, 115757130737618908675660722, 115759434258814168021684917⟩ := by decide +kernel
theorem lgShard_09_ok : runChainLarge lgShard_09 57884674 115757130737618908675660722 115759434258814168021684917 = ⟨true, 65748994, 131487244074976678864593378, 131489659877097900471815759⟩ := by decide +kernel
theorem lgShard_10_ok : runChainLarge lgShard_10 65748994 131487244074976678864593378 131489659877097900471815759 = ⟨true, 73613314, 147216374107469175612862281, 147218888819745634063590467⟩ := by decide +kernel
theorem lgShard_11_ok : runChainLarge lgShard_11 73613314 147216374107469175612862281 147218888819745634063590467 = ⟨true, 81477634, 162937486202702415645857150, 162940089209432546527965438⟩ := by decide +kernel
theorem lgShard_12_ok : runChainLarge lgShard_12 81477634 162937486202702415645857150 162940089209432546527965438 = ⟨true, 89341954, 178673676816917545679263038, 178676359631300216829453528⟩ := by decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
