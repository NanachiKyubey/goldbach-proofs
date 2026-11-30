import GBLinnikSelbergChecked18000
import GBLinnikSelbergPackedGrid000
import GBLinnikSelbergPackedGrid001
import GBLinnikSelbergPackedGrid002
import GBLinnikSelbergPackedGrid003
import GBLinnikSelbergPackedGrid004
import GBLinnikSelbergPackedGrid005
import GBLinnikSelbergPackedGrid006
import GBLinnikSelbergPackedGrid007
import GBLinnikSelbergPackedGrid008
import GBLinnikSelbergPackedGrid009
import GBLinnikSelbergPackedGrid010
import GBLinnikSelbergPackedGrid011
import GBLinnikSelbergPackedGrid012
import GBLinnikSelbergPackedGrid013
import GBLinnikSelbergPackedGrid014
import GBLinnikSelbergPackedGrid015
import GBLinnikSelbergPackedGrid016
import GBLinnikSelbergPackedGrid017
import GBLinnikSelbergPackedGrid018
import GBLinnikSelbergPackedGrid019
import GBLinnikSelbergPackedGrid020
import GBLinnikSelbergPackedGrid021
import GBLinnikSelbergPackedGrid022
import GBLinnikSelbergPackedGrid023
import GBLinnikSelbergPackedGrid024
import GBLinnikSelbergPackedGrid025
import GBLinnikSelbergPackedGrid026
import GBLinnikSelbergPackedGrid027
import GBLinnikSelbergPackedGrid028
import GBLinnikSelbergPackedGrid029
import GBLinnikSelbergPackedGrid030
import GBLinnikSelbergPackedGrid031
import GBLinnikSelbergPackedGrid032
import GBLinnikSelbergPackedGrid033
import GBLinnikSelbergPackedGrid034
import GBLinnikSelbergPackedGrid035
import GBLinnikSelbergPackedGrid036
import GBLinnikSelbergPackedGrid037
import GBLinnikSelbergPackedGrid038
import GBLinnikSelbergPackedGrid039
import GBLinnikSelbergPackedGrid040
import GBLinnikSelbergPackedGrid041
import GBLinnikSelbergPackedGrid042
import GBLinnikSelbergPackedGrid043
import GBLinnikSelbergPackedGrid044
import GBLinnikSelbergPackedGrid045
import GBLinnikSelbergPackedGrid046
import GBLinnikSelbergPackedGrid047
import GBLinnikSelbergPackedGrid048
import GBLinnikSelbergPackedGrid049
import GBLinnikSelbergPackedGrid050
import GBLinnikSelbergPackedGrid051
import GBLinnikSelbergPackedGrid052
import GBLinnikSelbergPackedGrid053
import GBLinnikSelbergPackedGrid054
import GBLinnikSelbergPackedGrid055
import GBLinnikSelbergPackedGrid056
import GBLinnikSelbergPackedGrid057
import GBLinnikSelbergPackedGrid058
import GBLinnikSelbergPackedGrid059
import GBLinnikSelbergPackedGrid060
import GBLinnikSelbergPackedGrid061
import GBLinnikSelbergPackedGrid062
import GBLinnikSelbergPackedGrid063
import GBLinnikSelbergPackedGrid064
import GBLinnikSelbergPackedGrid065
import GBLinnikSelbergPackedGrid066
import GBLinnikSelbergPackedGrid067
import GBLinnikSelbergPackedGrid068
import GBLinnikSelbergPackedGrid069
import GBLinnikSelbergPackedGrid070
import GBLinnikSelbergPackedGrid071
import GBLinnikSelbergPackedGrid072
import GBLinnikSelbergPackedGrid073
import GBLinnikSelbergPackedGrid074
import GBLinnikSelbergPackedGrid075
import GBLinnikSelbergPackedGrid076
import GBLinnikSelbergPackedGrid077
import GBLinnikSelbergPackedGrid078
import GBLinnikSelbergPackedGrid079
import GBLinnikSelbergPackedGrid080
import GBLinnikSelbergPackedGrid081
import GBLinnikSelbergPackedGrid082
import GBLinnikSelbergPackedGrid083
import GBLinnikSelbergPackedGrid084
import GBLinnikSelbergPackedGrid085
import GBLinnikSelbergPackedGrid086
import GBLinnikSelbergPackedGrid087
import GBLinnikSelbergPackedGrid088
import GBLinnikSelbergPackedGrid089
import GBLinnikSelbergPackedGrid090
import GBLinnikSelbergPackedGrid091
import GBLinnikSelbergPackedGrid092
import GBLinnikSelbergPackedGrid093
import GBLinnikSelbergPackedGrid094
import GBLinnikSelbergPackedGrid095
import GBLinnikSelbergPackedGrid096
import GBLinnikSelbergPackedGrid097
import GBLinnikSelbergPackedGrid098
import GBLinnikSelbergPackedGrid099
import GBLinnikSelbergPackedGrid100
import GBLinnikSelbergPackedGrid101
import GBLinnikSelbergPackedGrid102
import GBLinnikSelbergPackedGrid103
import GBLinnikSelbergPackedGrid104
import GBLinnikSelbergPackedGrid105
import GBLinnikSelbergPackedGrid106
import GBLinnikSelbergPackedGrid107
import GBLinnikSelbergPackedGrid108
import GBLinnikSelbergPackedGrid109
import GBLinnikSelbergPackedGrid110
import GBLinnikSelbergPackedGrid111
import GBLinnikSelbergPackedGrid112
import GBLinnikSelbergPackedGrid113
import GBLinnikSelbergPackedGrid114
import GBLinnikSelbergPackedGrid115
import GBLinnikSelbergPackedGrid116
import GBLinnikSelbergPackedGrid117
import GBLinnikSelbergPackedGrid118
import GBLinnikSelbergPackedGrid119
import GBLinnikSelbergPackedGrid120
import GBLinnikSelbergPackedGrid121
import GBLinnikSelbergPackedGrid122
import GBLinnikSelbergPackedGrid123
import GBLinnikSelbergPackedGrid124
import GBLinnikSelbergPackedGrid125
import GBLinnikSelbergPackedGrid126
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted GBLinnikSelbergPackedGrid
namespace GBLinnikSelbergPackedGridSlim

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem peel_batch {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) {v : Vector ℕ 10}
    (h : batchVector b c = v) :
    batchVector a c = (batchVector a b).zipWith (·+·) v := by
  rw [← batchVector_add hab hbc, h]

local macro "linnik_peel " t:term : tactic =>
  `(tactic| rw [peel_batch (a := 1) (by decide) (by decide) $t])

theorem selbergRow12000 : DirectedRows scale 12000 := GBLinnikSelbergChecked18000.selbergRow12000
theorem selbergPrefix18000 : batchVector 1 18000 = #v[7296, 8382847589257, 13633847286519695, 6819174145862423, 10225678481421135, 5115182144299828, 11369595308402686, 5682895716372777, 8516386989170224, 4260504552798320] :=
  GBLinnikSelbergChecked18000.selbergPrefix18000
theorem selbergRow18000 : DirectedRows scale 18000 := GBLinnikSelbergChecked18000.selbergRow18000

theorem selbergPrefix24000 : batchVector 1 24000 = #v[9731, 8601227531424, 18188552095665446, 9095481533489914, 13643259590102778, 6821486646422880, 15154133319318145, 7576334599949933, 11360837044493267, 5681620181037190] := by
  linnik_peel selbergBlock23600_24000
  linnik_peel selbergBlock22800_23600
  linnik_peel selbergBlock22000_22800
  linnik_peel selbergBlock21200_22000
  linnik_peel selbergBlock20400_21200
  linnik_peel selbergBlock19600_20400
  linnik_peel selbergBlock18800_19600
  linnik_peel selbergBlock18000_18800
  rw [selbergPrefix18000]
  decide +kernel
theorem selbergRow24000 : DirectedRows scale 24000 := by
  refine directedRows_of_vector (by decide) selbergPrefix24000 ?_
  unfold DirectedVector
  decide +kernel

theorem selbergPrefix32000 : batchVector 1 32000 = #v[12967, 8818792744507, 24236062254120713, 12117373362919048, 18180530335364987, 9086966618212533, 20190697849792256, 10092760392869224, 15137602915903725, 7572689709399584] := by
  linnik_peel selbergBlock31200_32000
  linnik_peel selbergBlock30400_31200
  linnik_peel selbergBlock29600_30400
  linnik_peel selbergBlock28800_29600
  linnik_peel selbergBlock28000_28800
  linnik_peel selbergBlock27200_28000
  linnik_peel selbergBlock26400_27200
  linnik_peel selbergBlock25600_26400
  linnik_peel selbergBlock24800_25600
  linnik_peel selbergBlock24000_24800
  rw [selbergPrefix24000]
  decide +kernel
theorem selbergRow32000 : DirectedRows scale 32000 := by
  refine directedRows_of_vector (by decide) selbergPrefix32000 ?_
  unfold DirectedVector
  decide +kernel

theorem selbergPrefix44000 : batchVector 1 44000 = #v[17834, 9060168807462, 33334180252619404, 16667059400932830, 24996904017398069, 12494838562207994, 27778596560218796, 13886672286819854, 20829873951749695, 10414490783421303] := by
  linnik_peel selbergBlock43200_44000
  linnik_peel selbergBlock42400_43200
  linnik_peel selbergBlock41600_42400
  linnik_peel selbergBlock40800_41600
  linnik_peel selbergBlock40000_40800
  linnik_peel selbergBlock39200_40000
  linnik_peel selbergBlock38400_39200
  linnik_peel selbergBlock37600_38400
  linnik_peel selbergBlock36800_37600
  linnik_peel selbergBlock36000_36800
  linnik_peel selbergBlock35200_36000
  linnik_peel selbergBlock34400_35200
  linnik_peel selbergBlock33600_34400
  linnik_peel selbergBlock32800_33600
  linnik_peel selbergBlock32000_32800
  rw [selbergPrefix32000]
  decide +kernel
theorem selbergRow44000 : DirectedRows scale 44000 := by
  refine directedRows_of_vector (by decide) selbergPrefix44000 ?_
  unfold DirectedVector
  decide +kernel

theorem selbergPrefix60000 : batchVector 1 60000 = #v[24312, 9294695131859, 45429367822785392, 22721049449054175, 34086467474888874, 17039706018150345, 37849920589097988, 18930084922665374, 28401797914861659, 14199319109425971] := by
  linnik_peel selbergBlock59200_60000
  linnik_peel selbergBlock58400_59200
  linnik_peel selbergBlock57600_58400
  linnik_peel selbergBlock56800_57600
  linnik_peel selbergBlock56000_56800
  linnik_peel selbergBlock55200_56000
  linnik_peel selbergBlock54400_55200
  linnik_peel selbergBlock53600_54400
  linnik_peel selbergBlock52800_53600
  linnik_peel selbergBlock52000_52800
  linnik_peel selbergBlock51200_52000
  linnik_peel selbergBlock50400_51200
  linnik_peel selbergBlock49600_50400
  linnik_peel selbergBlock48800_49600
  linnik_peel selbergBlock48000_48800
  linnik_peel selbergBlock47200_48000
  linnik_peel selbergBlock46400_47200
  linnik_peel selbergBlock45600_46400
  linnik_peel selbergBlock44800_45600
  linnik_peel selbergBlock44000_44800
  rw [selbergPrefix44000]
  decide +kernel
theorem selbergRow60000 : DirectedRows scale 60000 := by
  refine directedRows_of_vector (by decide) selbergPrefix60000 ?_
  unfold DirectedVector
  decide +kernel

theorem selbergPrefix90000 : batchVector 1 90000 = #v[36472, 9602023685943, 68162476294428150, 34082063708469542, 51119678825394939, 25556760134638045, 56793233095137003, 28400359493774499, 42599254779855102, 21299518572445350] := by
  linnik_peel selbergBlock89600_90000
  linnik_peel selbergBlock88800_89600
  linnik_peel selbergBlock88000_88800
  linnik_peel selbergBlock87200_88000
  linnik_peel selbergBlock86400_87200
  linnik_peel selbergBlock85600_86400
  linnik_peel selbergBlock84800_85600
  linnik_peel selbergBlock84000_84800
  linnik_peel selbergBlock83200_84000
  linnik_peel selbergBlock82400_83200
  linnik_peel selbergBlock81600_82400
  linnik_peel selbergBlock80800_81600
  linnik_peel selbergBlock80000_80800
  linnik_peel selbergBlock79200_80000
  linnik_peel selbergBlock78400_79200
  linnik_peel selbergBlock77600_78400
  linnik_peel selbergBlock76800_77600
  linnik_peel selbergBlock76000_76800
  linnik_peel selbergBlock75200_76000
  linnik_peel selbergBlock74400_75200
  linnik_peel selbergBlock73600_74400
  linnik_peel selbergBlock72800_73600
  linnik_peel selbergBlock72000_72800
  linnik_peel selbergBlock71200_72000
  linnik_peel selbergBlock70400_71200
  linnik_peel selbergBlock69600_70400
  linnik_peel selbergBlock68800_69600
  linnik_peel selbergBlock68000_68800
  linnik_peel selbergBlock67200_68000
  linnik_peel selbergBlock66400_67200
  linnik_peel selbergBlock65600_66400
  linnik_peel selbergBlock64800_65600
  linnik_peel selbergBlock64000_64800
  linnik_peel selbergBlock63200_64000
  linnik_peel selbergBlock62400_63200
  linnik_peel selbergBlock61600_62400
  linnik_peel selbergBlock60800_61600
  linnik_peel selbergBlock60000_60800
  rw [selbergPrefix60000]
  decide +kernel
theorem selbergRow90000 : DirectedRows scale 90000 := by
  refine directedRows_of_vector (by decide) selbergPrefix90000 ?_
  unfold DirectedVector
  decide +kernel

theorem selbergPrefix140000 : batchVector 1 140000 = #v[56741, 9936831021516, 106050308451306003, 53012055168963811, 79528537998082999, 39760084894150781, 88372001597457213, 44182798524627187, 66283588246437631, 33132261451612953] := by
  linnik_peel selbergBlock139600_140000
  linnik_peel selbergBlock138800_139600
  linnik_peel selbergBlock138000_138800
  linnik_peel selbergBlock137200_138000
  linnik_peel selbergBlock136400_137200
  linnik_peel selbergBlock135600_136400
  linnik_peel selbergBlock134800_135600
  linnik_peel selbergBlock134000_134800
  linnik_peel selbergBlock133200_134000
  linnik_peel selbergBlock132400_133200
  linnik_peel selbergBlock131600_132400
  linnik_peel selbergBlock130800_131600
  linnik_peel selbergBlock130000_130800
  linnik_peel selbergBlock129200_130000
  linnik_peel selbergBlock128400_129200
  linnik_peel selbergBlock127600_128400
  linnik_peel selbergBlock126800_127600
  linnik_peel selbergBlock126000_126800
  linnik_peel selbergBlock125200_126000
  linnik_peel selbergBlock124400_125200
  linnik_peel selbergBlock123600_124400
  linnik_peel selbergBlock122800_123600
  linnik_peel selbergBlock122000_122800
  linnik_peel selbergBlock121200_122000
  linnik_peel selbergBlock120400_121200
  linnik_peel selbergBlock119600_120400
  linnik_peel selbergBlock118800_119600
  linnik_peel selbergBlock118000_118800
  linnik_peel selbergBlock117200_118000
  linnik_peel selbergBlock116400_117200
  linnik_peel selbergBlock115600_116400
  linnik_peel selbergBlock114800_115600
  linnik_peel selbergBlock114000_114800
  linnik_peel selbergBlock113200_114000
  linnik_peel selbergBlock112400_113200
  linnik_peel selbergBlock111600_112400
  linnik_peel selbergBlock110800_111600
  linnik_peel selbergBlock110000_110800
  linnik_peel selbergBlock109200_110000
  linnik_peel selbergBlock108400_109200
  linnik_peel selbergBlock107600_108400
  linnik_peel selbergBlock106800_107600
  linnik_peel selbergBlock106000_106800
  linnik_peel selbergBlock105200_106000
  linnik_peel selbergBlock104400_105200
  linnik_peel selbergBlock103600_104400
  linnik_peel selbergBlock102800_103600
  linnik_peel selbergBlock102000_102800
  linnik_peel selbergBlock101200_102000
  linnik_peel selbergBlock100400_101200
  linnik_peel selbergBlock99600_100400
  linnik_peel selbergBlock98800_99600
  linnik_peel selbergBlock98000_98800
  linnik_peel selbergBlock97200_98000
  linnik_peel selbergBlock96400_97200
  linnik_peel selbergBlock95600_96400
  linnik_peel selbergBlock94800_95600
  linnik_peel selbergBlock94000_94800
  linnik_peel selbergBlock93200_94000
  linnik_peel selbergBlock92400_93200
  linnik_peel selbergBlock91600_92400
  linnik_peel selbergBlock90800_91600
  linnik_peel selbergBlock90000_90800
  rw [selbergPrefix90000]
  decide +kernel
theorem selbergRow140000 : DirectedRows scale 140000 := by
  refine directedRows_of_vector (by decide) selbergPrefix140000 ?_
  unfold DirectedVector
  decide +kernel

theorem selbergPrefix220000 : batchVector 1 220000 = #v[89157, 10279065295805, 166624318176419665, 83304222877870439, 124962811480761212, 62479491940860968, 138857235491386059, 69423508638328295, 104140778905140980, 52066023999296182] := by
  linnik_peel selbergBlock219200_220000
  linnik_peel selbergBlock218400_219200
  linnik_peel selbergBlock217600_218400
  linnik_peel selbergBlock216800_217600
  linnik_peel selbergBlock216000_216800
  linnik_peel selbergBlock215200_216000
  linnik_peel selbergBlock214400_215200
  linnik_peel selbergBlock213600_214400
  linnik_peel selbergBlock212800_213600
  linnik_peel selbergBlock212000_212800
  linnik_peel selbergBlock211200_212000
  linnik_peel selbergBlock210400_211200
  linnik_peel selbergBlock209600_210400
  linnik_peel selbergBlock208800_209600
  linnik_peel selbergBlock208000_208800
  linnik_peel selbergBlock207200_208000
  linnik_peel selbergBlock206400_207200
  linnik_peel selbergBlock205600_206400
  linnik_peel selbergBlock204800_205600
  linnik_peel selbergBlock204000_204800
  linnik_peel selbergBlock203200_204000
  linnik_peel selbergBlock202400_203200
  linnik_peel selbergBlock201600_202400
  linnik_peel selbergBlock200800_201600
  linnik_peel selbergBlock200000_200800
  linnik_peel selbergBlock199200_200000
  linnik_peel selbergBlock198400_199200
  linnik_peel selbergBlock197600_198400
  linnik_peel selbergBlock196800_197600
  linnik_peel selbergBlock196000_196800
  linnik_peel selbergBlock195200_196000
  linnik_peel selbergBlock194400_195200
  linnik_peel selbergBlock193600_194400
  linnik_peel selbergBlock192800_193600
  linnik_peel selbergBlock192000_192800
  linnik_peel selbergBlock191200_192000
  linnik_peel selbergBlock190400_191200
  linnik_peel selbergBlock189600_190400
  linnik_peel selbergBlock188800_189600
  linnik_peel selbergBlock188000_188800
  linnik_peel selbergBlock187200_188000
  linnik_peel selbergBlock186400_187200
  linnik_peel selbergBlock185600_186400
  linnik_peel selbergBlock184800_185600
  linnik_peel selbergBlock184000_184800
  linnik_peel selbergBlock183200_184000
  linnik_peel selbergBlock182400_183200
  linnik_peel selbergBlock181600_182400
  linnik_peel selbergBlock180800_181600
  linnik_peel selbergBlock180000_180800
  linnik_peel selbergBlock179200_180000
  linnik_peel selbergBlock178400_179200
  linnik_peel selbergBlock177600_178400
  linnik_peel selbergBlock176800_177600
  linnik_peel selbergBlock176000_176800
  linnik_peel selbergBlock175200_176000
  linnik_peel selbergBlock174400_175200
  linnik_peel selbergBlock173600_174400
  linnik_peel selbergBlock172800_173600
  linnik_peel selbergBlock172000_172800
  linnik_peel selbergBlock171200_172000
  linnik_peel selbergBlock170400_171200
  linnik_peel selbergBlock169600_170400
  linnik_peel selbergBlock168800_169600
  linnik_peel selbergBlock168000_168800
  linnik_peel selbergBlock167200_168000
  linnik_peel selbergBlock166400_167200
  linnik_peel selbergBlock165600_166400
  linnik_peel selbergBlock164800_165600
  linnik_peel selbergBlock164000_164800
  linnik_peel selbergBlock163200_164000
  linnik_peel selbergBlock162400_163200
  linnik_peel selbergBlock161600_162400
  linnik_peel selbergBlock160800_161600
  linnik_peel selbergBlock160000_160800
  linnik_peel selbergBlock159200_160000
  linnik_peel selbergBlock158400_159200
  linnik_peel selbergBlock157600_158400
  linnik_peel selbergBlock156800_157600
  linnik_peel selbergBlock156000_156800
  linnik_peel selbergBlock155200_156000
  linnik_peel selbergBlock154400_155200
  linnik_peel selbergBlock153600_154400
  linnik_peel selbergBlock152800_153600
  linnik_peel selbergBlock152000_152800
  linnik_peel selbergBlock151200_152000
  linnik_peel selbergBlock150400_151200
  linnik_peel selbergBlock149600_150400
  linnik_peel selbergBlock148800_149600
  linnik_peel selbergBlock148000_148800
  linnik_peel selbergBlock147200_148000
  linnik_peel selbergBlock146400_147200
  linnik_peel selbergBlock145600_146400
  linnik_peel selbergBlock144800_145600
  linnik_peel selbergBlock144000_144800
  linnik_peel selbergBlock143200_144000
  linnik_peel selbergBlock142400_143200
  linnik_peel selbergBlock141600_142400
  linnik_peel selbergBlock140800_141600
  linnik_peel selbergBlock140000_140800
  rw [selbergPrefix140000]
  decide +kernel
theorem selbergRow220000 : DirectedRows scale 220000 := by
  refine directedRows_of_vector (by decide) selbergPrefix220000 ?_
  unfold DirectedVector
  decide +kernel

theorem grid_directedRows {z : ℕ} (hz : z ∈ selbergGrid) : DirectedRows scale z := by
  simp only [selbergGrid, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact selbergRow12000
  · exact selbergRow18000
  · exact selbergRow24000
  · exact selbergRow32000
  · exact selbergRow44000
  · exact selbergRow60000
  · exact selbergRow90000
  · exact selbergRow140000
  · exact selbergRow220000
end GBLinnikSelbergPackedGridSlim
#print axioms GBLinnikSelbergPackedGridSlim.grid_directedRows
