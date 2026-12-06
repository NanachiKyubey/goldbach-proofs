import Goldbach.DoubleSieve7Data150DegreeD5Page010
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD5Part0029
import Goldbach.DoubleSieve7Data150SamplesD5Part0030
import Goldbach.DoubleSieve7Data150SamplesD5Part0031

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Charge0145 : Component → Lanes × Lanes
  | .rough => (⟨1376252302782292640000000, 0⟩, ⟨1376252469402171600000000, 0⟩)
  | .score .first => (⟨0, 1926753457163040240⟩, ⟨0, 1926753223895209696⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨550499269610153717248832, 0⟩, ⟨550499336257905357394080, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨504628367482729068869840, 0⟩, ⟨504628428576990157314600, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1156550688171654120452736, 0⟩, ⟨1156550828192735490987840, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0145_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0145 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0145_first hr
  · exact w150D5Samples0145_second hr
  · exact w150D5Samples0145_third hr
  · exact w150D5Samples0145_fourth hr
  · exact w150D5Samples0145_fifth hr

theorem w150D5Charge0145_checked :
    blockCheck w150D5Packet0145 w150D5Samples0145 MeshSide.shared 20000000 w150D5Charge0145 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0145_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0145 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0145 b :=
  blockPrices_sound w150D5Charge0145_checked w150D5Charge0145_columns hb

theorem w150D5Charge0145_peak :
    packetPeaks w150D5Packet0145 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0145_checked w150D5Charge0145_columns (by decide)

def w150D5Charge0146 : Component → Lanes × Lanes
  | .rough => (⟨343178572983710760000000, 0⟩, ⟨343178670623336880000000, 0⟩)
  | .score .first => (⟨0, 480450138872671632⟩, ⟨0, 480450002177195064⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨108934111044632897543028, 0⟩, ⟨108934156305416632126206, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨198777721404657637328644, 0⟩, ⟨198777747895996173710250, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨407324394105364141551072, 0⟩, ⟨407324472311031248487618, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0146_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0146 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0146_first hr
  · exact w150D5Samples0146_second hr
  · exact w150D5Samples0146_third hr
  · exact w150D5Samples0146_fourth hr
  · exact w150D5Samples0146_fifth hr

theorem w150D5Charge0146_checked :
    blockCheck w150D5Packet0146 w150D5Samples0146 MeshSide.shared 20000000 w150D5Charge0146 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0146_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0146 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0146 b :=
  blockPrices_sound w150D5Charge0146_checked w150D5Charge0146_columns hb

theorem w150D5Charge0146_peak :
    packetPeaks w150D5Packet0146 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0146_checked w150D5Charge0146_columns (by decide)

def w150D5Charge0147 : Component → Lanes × Lanes
  | .rough => (⟨176021467894604300000000, 0⟩, ⟨176021481241411180000000, 0⟩)
  | .score .first => (⟨0, 246430073737975652⟩, ⟨0, 246430055052446020⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨88010522721540676474840, 0⟩, ⟨88010529394928100306584, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨316838642210287740, 0⟩, ⟨316838666234540124, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨146120243487531341587820, 0⟩, ⟨146120254567081435184332, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0147_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0147 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0147_first hr
  · exact w150D5Samples0147_second hr
  · exact w150D5Samples0147_third hr
  · exact w150D5Samples0147_fourth hr
  · exact w150D5Samples0147_fifth hr

theorem w150D5Charge0147_checked :
    blockCheck w150D5Packet0147 w150D5Samples0147 MeshSide.shared 20000000 w150D5Charge0147 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0147_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0147 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0147 b :=
  blockPrices_sound w150D5Charge0147_checked w150D5Charge0147_columns hb

theorem w150D5Charge0147_peak :
    packetPeaks w150D5Packet0147 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0147_checked w150D5Charge0147_columns (by decide)

def w150D5Charge0148 : Component → Lanes × Lanes
  | .rough => (⟨24071558502576660000000, 0⟩, ⟨24071560007915180000000, 0⟩)
  | .score .first => (⟨0, 33700184011081252⟩, ⟨0, 33700181903607324⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨8795350296126219049110, 0⟩, ⟨8795350846152076171530, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨7756433866934261691840, 0⟩, ⟨7756434351990460960320, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨31633503805433503309704, 0⟩, ⟨31633505783665689471992, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0148_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0148 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0148_first hr
  · exact w150D5Samples0148_second hr
  · exact w150D5Samples0148_third hr
  · exact w150D5Samples0148_fourth hr
  · exact w150D5Samples0148_fifth hr

theorem w150D5Charge0148_checked :
    blockCheck w150D5Packet0148 w150D5Samples0148 MeshSide.shared 20000000 w150D5Charge0148 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0148_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0148 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0148 b :=
  blockPrices_sound w150D5Charge0148_checked w150D5Charge0148_columns hb

theorem w150D5Charge0148_peak :
    packetPeaks w150D5Packet0148 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0148_checked w150D5Charge0148_columns (by decide)

def w150D5Charge0149 : Component → Lanes × Lanes
  | .rough => (⟨8866243938302683920000000, 0⟩, ⟨8866245671184784920000000, 0⟩)
  | .score .first => (⟨0, 545626098731010308541324⟩, ⟨0, 545625992089965677631624⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨1807338608978916773404008, 0⟩, ⟨1807338962218095363538908, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨6107872993028092737527544, 0⟩, ⟨6107874186794456312888244, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨11742270827262945548359248, 0⟩, ⟨11742273122256302741478648, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0149_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0149 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0149_first hr
  · exact w150D5Samples0149_second hr
  · exact w150D5Samples0149_third hr
  · exact w150D5Samples0149_fourth hr
  · exact w150D5Samples0149_fifth hr

theorem w150D5Charge0149_checked :
    blockCheck w150D5Packet0149 w150D5Samples0149 MeshSide.shared 20000000 w150D5Charge0149 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0149_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0149 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0149 b :=
  blockPrices_sound w150D5Charge0149_checked w150D5Charge0149_columns hb

theorem w150D5Charge0149_peak :
    packetPeaks w150D5Packet0149 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0149_checked w150D5Charge0149_columns (by decide)

def w150D5Charge0150 : Component → Lanes × Lanes
  | .rough => (⟨4450308363291368440000000, 0⟩, ⟨4450312721228759040000000, 0⟩)
  | .score .first => (⟨0, 273870909770601462693888⟩, ⟨0, 273870641584441826387068⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨910572783551761296514956, 0⟩, ⟨910573672107063539632896, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨1286786070576213852099966, 0⟩, ⟨1286787329614460658043836, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨5893548717681429145875036, 0⟩, ⟨5893554489222238503241176, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0150_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0150 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0150_first hr
  · exact w150D5Samples0150_second hr
  · exact w150D5Samples0150_third hr
  · exact w150D5Samples0150_fourth hr
  · exact w150D5Samples0150_fifth hr

theorem w150D5Charge0150_checked :
    blockCheck w150D5Packet0150 w150D5Samples0150 MeshSide.shared 20000000 w150D5Charge0150 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0150_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0150 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0150 b :=
  blockPrices_sound w150D5Charge0150_checked w150D5Charge0150_columns hb

theorem w150D5Charge0150_peak :
    packetPeaks w150D5Packet0150 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0150_checked w150D5Charge0150_columns (by decide)

def w150D5Charge0151 : Component → Lanes × Lanes
  | .rough => (⟨4159249361078020100000000, 0⟩, ⟨4159251246366944820000000, 0⟩)
  | .score .first => (⟨1863283022892449110278878, 0⟩, ⟨1863283838391741810041382, 0⟩)
  | .residual .first => (⟨1863283022892449110278878, 0⟩, ⟨1863283838391741810041382, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 4330723355887243960087248⟩, ⟨0, 4330721452978218620083864⟩)
  | .residual .third => (⟨6194004475870667730362742, 0⟩, ⟨6194007194278985770128630, 0⟩)
  | .score .fourth => (⟨9884507644311131937426130, 0⟩, ⟨9884512074313713501028266, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨6237055533355089063523962, 0⟩, ⟨6237058293493327584456330, 0⟩)
  | .residual .fifth => (⟨3915008787827305840, 0⟩, ⟨3915010436383008960, 0⟩)

private theorem w150D5Charge0151_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0151 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0151_first hr
  · exact w150D5Samples0151_second hr
  · exact w150D5Samples0151_third hr
  · exact w150D5Samples0151_fourth hr
  · exact w150D5Samples0151_fifth hr

theorem w150D5Charge0151_checked :
    blockCheck w150D5Packet0151 w150D5Samples0151 MeshSide.shared 20000000 w150D5Charge0151 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0151_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0151 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0151 b :=
  blockPrices_sound w150D5Charge0151_checked w150D5Charge0151_columns hb

theorem w150D5Charge0151_peak :
    packetPeaks w150D5Packet0151 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0151_checked w150D5Charge0151_columns (by decide)

def w150D5Charge0152 : Component → Lanes × Lanes
  | .rough => (⟨8883245638310800000000, 0⟩, ⟨8883252429691340000000, 0⟩)
  | .score .first => (⟨917596987061143377868, 7301903622339894⟩, ⟨917597036537597778824, 7301892497545572⟩)
  | .residual .first => (⟨917596987061143377868, 0⟩, ⟨917597036537597778824, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨35285503896224532912, 495612413128895399430⟩, ⟨35285505798804477216, 495611658040024790340⟩)
  | .residual .third => (⟨1377923141204943635296, 0⟩, ⟨1377923943867688701038, 0⟩)
  | .score .fourth => (⟨12225064994243057717428, 0⟩, ⟨12225075753261077424926, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨5694566105242915521420, 0⟩, ⟨5694569366165081867292, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0152_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0152 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0152_first hr
  · exact w150D5Samples0152_second hr
  · exact w150D5Samples0152_third hr
  · exact w150D5Samples0152_fourth hr
  · exact w150D5Samples0152_fifth hr

theorem w150D5Charge0152_checked :
    blockCheck w150D5Packet0152 w150D5Samples0152 MeshSide.shared 20000000 w150D5Charge0152 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0152_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0152 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0152 b :=
  blockPrices_sound w150D5Charge0152_checked w150D5Charge0152_columns hb

theorem w150D5Charge0152_peak :
    packetPeaks w150D5Packet0152 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0152_checked w150D5Charge0152_columns (by decide)

def w150D5Charge0153 : Component → Lanes × Lanes
  | .rough => (⟨1474050963091952120000000, 0⟩, ⟨1474053112145276140000000, 0⟩)
  | .score .first => (⟨340163645245707297632948, 0⟩, ⟨340164141178229869747906, 0⟩)
  | .residual .first => (⟨340163645245707297632948, 0⟩, ⟨340164141178229869747906, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 873095367017590008790102⟩, ⟨0, 873094094113319995830716⟩)
  | .residual .third => (⟨1213257739359027293463664, 0⟩, ⟨1213259508195819878538008, 0⟩)
  | .score .fourth => (⟨1179242686739813715537756, 0⟩, ⟨1179244405985266700858982, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1473104769778743395934172, 0⟩, ⟨1473106917452590087245734, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0153_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0153 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0153_first hr
  · exact w150D5Samples0153_second hr
  · exact w150D5Samples0153_third hr
  · exact w150D5Samples0153_fourth hr
  · exact w150D5Samples0153_fifth hr

theorem w150D5Charge0153_checked :
    blockCheck w150D5Packet0153 w150D5Samples0153 MeshSide.shared 20000000 w150D5Charge0153 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0153_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0153 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0153 b :=
  blockPrices_sound w150D5Charge0153_checked w150D5Charge0153_columns hb

theorem w150D5Charge0153_peak :
    packetPeaks w150D5Packet0153 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0153_checked w150D5Charge0153_columns (by decide)

def w150D5Charge0154 : Component → Lanes × Lanes
  | .rough => (⟨88537733635284800000000, 0⟩, ⟨88537747240354640000000, 0⟩)
  | .score .first => (⟨36266764420338104271726, 5650811180306370⟩, ⟨36266767091429827865346, 5650801554713718⟩)
  | .residual .first => (⟨36266764420338104271726, 0⟩, ⟨36266767091429827865346, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 41301924779317799606986⟩, ⟨0, 41301920919966654703318⟩)
  | .residual .third => (⟨77568685340304758975044, 0⟩, ⟨77568691870747627472332, 0⟩)
  | .score .fourth => (⟨70830302007281565870240, 0⟩, ⟨70830312891355124461032, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨117258672653370635210496, 0⟩, ⟨117258684604631544275568, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0154_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0154 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0154_first hr
  · exact w150D5Samples0154_second hr
  · exact w150D5Samples0154_third hr
  · exact w150D5Samples0154_fourth hr
  · exact w150D5Samples0154_fifth hr

theorem w150D5Charge0154_checked :
    blockCheck w150D5Packet0154 w150D5Samples0154 MeshSide.shared 20000000 w150D5Charge0154 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0154_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0154 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0154 b :=
  blockPrices_sound w150D5Charge0154_checked w150D5Charge0154_columns hb

theorem w150D5Charge0154_peak :
    packetPeaks w150D5Packet0154 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0154_checked w150D5Charge0154_columns (by decide)

def w150D5Charge0155 : Component → Lanes × Lanes
  | .rough => (⟨4627062233469047920000000, 0⟩, ⟨4627068014282359460000000, 0⟩)
  | .score .first => (⟨1985944878275494685206544, 0⟩, ⟨1985947367953207003638390, 0⟩)
  | .residual .first => (⟨1985944878275494685206544, 0⟩, ⟨1985947367953207003638390, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 2156679756025892373831238⟩, ⟨0, 2156677044503762922175846⟩)
  | .residual .third => (⟨4142621922779257607382390, 0⟩, ⟨4142627123979099377469628, 0⟩)
  | .score .fourth => (⟨5386733934122670348879386, 0⟩, ⟨5386740677600496486136136, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨6159236732006815967476998, 0⟩, ⟨6159244445444697644699632, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0155_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0155 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0155_first hr
  · exact w150D5Samples0155_second hr
  · exact w150D5Samples0155_third hr
  · exact w150D5Samples0155_fourth hr
  · exact w150D5Samples0155_fifth hr

theorem w150D5Charge0155_checked :
    blockCheck w150D5Packet0155 w150D5Samples0155 MeshSide.shared 20000000 w150D5Charge0155 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0155_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0155 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0155 b :=
  blockPrices_sound w150D5Charge0155_checked w150D5Charge0155_columns hb

theorem w150D5Charge0155_peak :
    packetPeaks w150D5Packet0155 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0155_checked w150D5Charge0155_columns (by decide)

def w150D5Charge0156 : Component → Lanes × Lanes
  | .rough => (⟨3355941546060711240000000, 0⟩, ⟨3355942495415817820000000, 0⟩)
  | .score .first => (⟨671183946488132369075388, 0⟩, ⟨671184136357919523436834, 0⟩)
  | .residual .first => (⟨671183946488132369075388, 0⟩, ⟨671184136357919523436834, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨25809875242443718004592, 0⟩, ⟨25809882543743971690056, 0⟩)
  | .residual .third => (⟨645374071245688651070796, 0⟩, ⟨645374253814175551746778, 0⟩)
  | .score .fourth => (⟨2681247692586417676948320, 0⟩, ⟨2681248501759095040423760, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2887963519454360986673652, 0⟩, ⟨2887964328505375403533886, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0156_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0156 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0156_first hr
  · exact w150D5Samples0156_second hr
  · exact w150D5Samples0156_third hr
  · exact w150D5Samples0156_fourth hr
  · exact w150D5Samples0156_fifth hr

theorem w150D5Charge0156_checked :
    blockCheck w150D5Packet0156 w150D5Samples0156 MeshSide.shared 20000000 w150D5Charge0156 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0156_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0156 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0156 b :=
  blockPrices_sound w150D5Charge0156_checked w150D5Charge0156_columns hb

theorem w150D5Charge0156_peak :
    packetPeaks w150D5Packet0156 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0156_checked w150D5Charge0156_columns (by decide)

def w150D5Charge0157 : Component → Lanes × Lanes
  | .rough => (⟨4764777471375111500000000, 0⟩, ⟨4764784271690361720000000, 0⟩)
  | .score .first => (⟨1266183925594889273120850, 0⟩, ⟨1266185540048737228364788, 0⟩)
  | .residual .first => (⟨1266183925594889273120850, 0⟩, ⟨1266185540048737228364788, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 2732504116786563402940148⟩, ⟨0, 2732500113213206936904790⟩)
  | .residual .third => (⟨3998684038808096210025640, 0⟩, ⟨3998689656835300631304936, 0⟩)
  | .score .fourth => (⟨3811828171310801987644950, 0⟩, ⟨3811833611571842573470236, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨5069354395845042543997290, 0⟩, ⟨5069361275171146809038474, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0157_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0157 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0157_first hr
  · exact w150D5Samples0157_second hr
  · exact w150D5Samples0157_third hr
  · exact w150D5Samples0157_fourth hr
  · exact w150D5Samples0157_fifth hr

theorem w150D5Charge0157_checked :
    blockCheck w150D5Packet0157 w150D5Samples0157 MeshSide.shared 20000000 w150D5Charge0157 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0157_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0157 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0157 b :=
  blockPrices_sound w150D5Charge0157_checked w150D5Charge0157_columns hb

theorem w150D5Charge0157_peak :
    packetPeaks w150D5Packet0157 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0157_checked w150D5Charge0157_columns (by decide)

def w150D5Charge0158 : Component → Lanes × Lanes
  | .rough => (⟨3841203279906321480000000, 0⟩, ⟨3841204171322231340000000, 0⟩)
  | .score .first => (⟨177630569117287313305146, 3838958896845516574⟩, ⟨177630618604763998615832, 3838958059675523070⟩)
  | .residual .first => (⟨177630569117287313305146, 0⟩, ⟨177630618604763998615832, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 347573992886123682786644⟩, ⟨0, 347573916676328102867184⟩)
  | .residual .third => (⟨525204485793615416172330, 0⟩, ⟨525204611490887681402476, 0⟩)
  | .score .fourth => (⟨1536486305526792470217924, 0⟩, ⟨1536486662094315254900742, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2365512264236687743234662, 0⟩, ⟨2365512828453663350117708, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0158_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0158 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0158_first hr
  · exact w150D5Samples0158_second hr
  · exact w150D5Samples0158_third hr
  · exact w150D5Samples0158_fourth hr
  · exact w150D5Samples0158_fifth hr

theorem w150D5Charge0158_checked :
    blockCheck w150D5Packet0158 w150D5Samples0158 MeshSide.shared 20000000 w150D5Charge0158 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0158_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0158 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0158 b :=
  blockPrices_sound w150D5Charge0158_checked w150D5Charge0158_columns hb

theorem w150D5Charge0158_peak :
    packetPeaks w150D5Packet0158 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0158_checked w150D5Charge0158_columns (by decide)

def w150D5Charge0159 : Component → Lanes × Lanes
  | .rough => (⟨1723209021754075720000000, 0⟩, ⟨1723209872292045200000000, 0⟩)
  | .score .first => (⟨918146085270995639111548, 191294681176000548810⟩, ⟨918146509025550399147254, 191294449163395605440⟩)
  | .residual .first => (⟨918146085270995639111548, 0⟩, ⟨918146509025550399147254, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨12442469836612876928524, 575212408143587180574850⟩, ⟨12442491770631053238674, 575212168910129347254046⟩)
  | .residual .third => (⟨1481524331809030979570270, 0⟩, ⟨1481524973526803679095152, 0⟩)
  | .score .fourth => (⟨2008703997006959453929504, 0⟩, ⟨2008704987408271513771106, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2246945822436072057665818, 0⟩, ⟨2246946863842283688177530, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0159_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0159 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0159_first hr
  · exact w150D5Samples0159_second hr
  · exact w150D5Samples0159_third hr
  · exact w150D5Samples0159_fourth hr
  · exact w150D5Samples0159_fifth hr

theorem w150D5Charge0159_checked :
    blockCheck w150D5Packet0159 w150D5Samples0159 MeshSide.shared 20000000 w150D5Charge0159 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0159_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0159 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0159 b :=
  blockPrices_sound w150D5Charge0159_checked w150D5Charge0159_columns hb

theorem w150D5Charge0159_peak :
    packetPeaks w150D5Packet0159 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0159_checked w150D5Charge0159_columns (by decide)

def w150D5Charge0160 : Component → Lanes × Lanes
  | .rough => (⟨9422585864823176360000000, 0⟩, ⟨9422596319722577400000000, 0⟩)
  | .score .first => (⟨2473946066626288612119692, 0⟩, ⟨2473949064657604958109316, 0⟩)
  | .residual .first => (⟨2473946066626288612119692, 0⟩, ⟨2473949064657604958109316, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨2188434371065250958193222, 0⟩, ⟨2188436276296295465429882, 0⟩)
  | .residual .third => (⟨1397220398626880989380142, 0⟩, ⟨1397222159795195318336162, 0⟩)
  | .score .fourth => (⟨6361176004314383221568480, 0⟩, ⟨6361183501017574322103200, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨7144703028211047203160214, 0⟩, ⟨7144711469844893684375834, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0160_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0160 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0160_first hr
  · exact w150D5Samples0160_second hr
  · exact w150D5Samples0160_third hr
  · exact w150D5Samples0160_fourth hr
  · exact w150D5Samples0160_fifth hr

theorem w150D5Charge0160_checked :
    blockCheck w150D5Packet0160 w150D5Samples0160 MeshSide.shared 20000000 w150D5Charge0160 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0160_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0160 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0160 b :=
  blockPrices_sound w150D5Charge0160_checked w150D5Charge0160_columns hb

theorem w150D5Charge0160_peak :
    packetPeaks w150D5Packet0160 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0160_checked w150D5Charge0160_columns (by decide)

def w150D5ChargePage010 : Component → Lanes × Lanes
  | .rough => (⟨48701576924589248760000000, 0⟩, ⟨48701613076596038680000000, 0⟩)
  | .score .first => (⟨9733666500918643547500588, 819694842428253204715636⟩, ⟨9733675580345722216745872, 819694467367787655864596⟩)
  | .residual .first => (⟨9733666500918643547500588, 0⟩, ⟨9733675580345722216745872, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨5700872647851335357894024, 11057586533939447304016646⟩, ⟨5700875943246030364006032, 11057576322972972604610104⟩)
  | .residual .third => (⟨19676838072773774580038314, 0⟩, ⟨19676856097730883204195140, 0⟩)
  | .score .fourth => (⟨41038803706117765203545692, 0⟩, ⟨41038834254467751592035760, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨53084277678596830313534300, 0⟩, ⟨53084316348511829986639594, 0⟩)
  | .residual .fifth => (⟨3915008787827305840, 0⟩, ⟨3915010436383008960, 0⟩)

theorem w150D5ChargePage010_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D5Page010.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5ChargePage010 b := by
  have h1 := w150D5Charge0145_price hb
  have h2 := w150D5Charge0146_price hb
  have h3 := w150D5Charge0147_price hb
  have h4 := w150D5Charge0148_price hb
  have h5 := w150D5Charge0149_price hb
  have h6 := w150D5Charge0150_price hb
  have h7 := w150D5Charge0151_price hb
  have h8 := w150D5Charge0152_price hb
  have h9 := w150D5Charge0153_price hb
  have h10 := w150D5Charge0154_price hb
  have h11 := w150D5Charge0155_price hb
  have h12 := w150D5Charge0156_price hb
  have h13 := w150D5Charge0157_price hb
  have h14 := w150D5Charge0158_price hb
  have h15 := w150D5Charge0159_price hb
  have h16 := w150D5Charge0160_price hb
  simp only [w150D5Page010, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D5ChargePage010_peak :
    packetPeaks (w150D5Page010.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D5Page010, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D5Charge0145_peak, w150D5Charge0146_peak, w150D5Charge0147_peak, w150D5Charge0148_peak, w150D5Charge0149_peak, w150D5Charge0150_peak, w150D5Charge0151_peak, w150D5Charge0152_peak, w150D5Charge0153_peak, w150D5Charge0154_peak, w150D5Charge0155_peak, w150D5Charge0156_peak, w150D5Charge0157_peak, w150D5Charge0158_peak, w150D5Charge0159_peak, w150D5Charge0160_peak]


end Goldbach.DS7.Finite
