import Goldbach.DoubleSieve7Data150DegreeD5Page015
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD5Part0044
import Goldbach.DoubleSieve7Data150SamplesD5Part0045
import Goldbach.DoubleSieve7Data150SamplesD5Part0046
import Goldbach.DoubleSieve7Data150SamplesD5Part0047

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Charge0225 : Component → Lanes × Lanes
  | .rough => (⟨94196960250196960000000, 0⟩, ⟨94196973027149840000000, 0⟩)
  | .score .first => (⟨19363017212439680565936, 0⟩, ⟨19363020140191276569788, 0⟩)
  | .residual .first => (⟨19363017212439680565936, 0⟩, ⟨19363020140191276569788, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 11069883723277484884094⟩, ⟨0, 11069882523085601498646⟩)
  | .residual .third => (⟨30432899735525282064582, 0⟩, ⟨30432903863468761453882, 0⟩)
  | .score .fourth => (⟨677619385926075841019696, 0⟩, ⟨677619477757371150714984, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨824592357625915998589576, 0⟩, ⟨824592469541835597505504, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0225_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0225 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0225_first hr
  · exact w150D5Samples0225_second hr
  · exact w150D5Samples0225_third hr
  · exact w150D5Samples0225_fourth hr
  · exact w150D5Samples0225_fifth hr

theorem w150D5Charge0225_checked :
    blockCheck w150D5Packet0225 w150D5Samples0225 MeshSide.shared 20000000 w150D5Charge0225 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0225_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0225 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0225 b :=
  blockPrices_sound w150D5Charge0225_checked w150D5Charge0225_columns hb

theorem w150D5Charge0225_peak :
    packetPeaks w150D5Packet0225 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0225_checked w150D5Charge0225_columns (by decide)

def w150D5Charge0226 : Component → Lanes × Lanes
  | .rough => (⟨11749812842950477160000000, 0⟩, ⟨11749817498132247040000000, 0⟩)
  | .score .first => (⟨6117600952563062374081720, 0⟩, ⟨6117604055617148104733800, 0⟩)
  | .residual .first => (⟨6117600952563062374081720, 0⟩, ⟨6117604055617148104733800, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 12643104355369655548835392⟩, ⟨0, 12643097942369061926299460⟩)
  | .residual .third => (⟨18760698894932124300381180, 0⟩, ⟨18760708410986803653569192, 0⟩)
  | .score .fourth => (⟨21733406949027571759353264, 0⟩, ⟨21733416002843602842140268, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨22255543755791671531995378, 0⟩, ⟨22255554420785340989778298, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0226_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0226 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0226_first hr
  · exact w150D5Samples0226_second hr
  · exact w150D5Samples0226_third hr
  · exact w150D5Samples0226_fourth hr
  · exact w150D5Samples0226_fifth hr

theorem w150D5Charge0226_checked :
    blockCheck w150D5Packet0226 w150D5Samples0226 MeshSide.shared 20000000 w150D5Charge0226 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0226_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0226 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0226 b :=
  blockPrices_sound w150D5Charge0226_checked w150D5Charge0226_columns hb

theorem w150D5Charge0226_peak :
    packetPeaks w150D5Packet0226 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0226_checked w150D5Charge0226_columns (by decide)

def w150D5Charge0227 : Component → Lanes × Lanes
  | .rough => (⟨11456404485451607640000000, 0⟩, ⟨11456419638378417120000000, 0⟩)
  | .score .first => (⟨2643766967736902411224464, 0⟩, ⟨2643770464541455210581312, 0⟩)
  | .residual .first => (⟨2643766967736902411224464, 0⟩, ⟨2643770464541455210581312, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 5463847207823807395747440⟩, ⟨0, 5463839981021765247903180⟩)
  | .residual .third => (⟨8107606948758667659127644, 0⟩, ⟨8107617672365262606328752, 0⟩)
  | .score .fourth => (⟨19857778849307122512554052, 0⟩, ⟨19857805114394906773803216, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨12426894839661390045756624, 0⟩, ⟨12426911276216874239702592, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0227_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0227 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0227_first hr
  · exact w150D5Samples0227_second hr
  · exact w150D5Samples0227_third hr
  · exact w150D5Samples0227_fourth hr
  · exact w150D5Samples0227_fifth hr

theorem w150D5Charge0227_checked :
    blockCheck w150D5Packet0227 w150D5Samples0227 MeshSide.shared 20000000 w150D5Charge0227 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0227_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0227 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0227 b :=
  blockPrices_sound w150D5Charge0227_checked w150D5Charge0227_columns hb

theorem w150D5Charge0227_peak :
    packetPeaks w150D5Packet0227 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0227_checked w150D5Charge0227_columns (by decide)

def w150D5Charge0228 : Component → Lanes × Lanes
  | .rough => (⟨3414645329170338980000000, 0⟩, ⟨3414648143140184280000000, 0⟩)
  | .score .first => (⟨391393318813445614170240, 2062320056701134384⟩, ⟨391393626992167896321280, 2062318282475222760⟩)
  | .residual .first => (⟨391393318813445614170240, 0⟩, ⟨391393626992167896321280, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 808888271753550555646684⟩, ⟨0, 808887634844334821857186⟩)
  | .residual .third => (⟨1200280953657780436027426, 0⟩, ⟨1200281898745718451967964, 0⟩)
  | .score .fourth => (⟨1362854467433552749682604, 0⟩, ⟨1362855573947716324479960, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3149025092441468673823578, 0⟩, ⟨3149027644620021490265324, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0228_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0228 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0228_first hr
  · exact w150D5Samples0228_second hr
  · exact w150D5Samples0228_third hr
  · exact w150D5Samples0228_fourth hr
  · exact w150D5Samples0228_fifth hr

theorem w150D5Charge0228_checked :
    blockCheck w150D5Packet0228 w150D5Samples0228 MeshSide.shared 20000000 w150D5Charge0228 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0228_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0228 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0228 b :=
  blockPrices_sound w150D5Charge0228_checked w150D5Charge0228_columns hb

theorem w150D5Charge0228_peak :
    packetPeaks w150D5Packet0228 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0228_checked w150D5Charge0228_columns (by decide)

def w150D5Charge0229 : Component → Lanes × Lanes
  | .rough => (⟨25086928616730056340000000, 0⟩, ⟨25086950549974971580000000, 0⟩)
  | .score .first => (⟨0, 30104340659969965896⟩, ⟨0, 30104314340076067608⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 27595645604972468738⟩, ⟨0, 27595621478403061974⟩)
  | .residual .third => (⟨27595621478403061974, 0⟩, ⟨27595645604972468738, 0⟩)
  | .score .fourth => (⟨6689871045594723972052584, 0⟩, ⟨6689876894480505731306808, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨14548007743863364918785726, 0⟩, ⟨14548020463037630921631162, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0229_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0229 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0229_first hr
  · exact w150D5Samples0229_second hr
  · exact w150D5Samples0229_third hr
  · exact w150D5Samples0229_fourth hr
  · exact w150D5Samples0229_fifth hr

theorem w150D5Charge0229_checked :
    blockCheck w150D5Packet0229 w150D5Samples0229 MeshSide.shared 20000000 w150D5Charge0229 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0229_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0229 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0229 b :=
  blockPrices_sound w150D5Charge0229_checked w150D5Charge0229_columns hb

theorem w150D5Charge0229_peak :
    packetPeaks w150D5Packet0229 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0229_checked w150D5Charge0229_columns (by decide)

def w150D5Charge0230 : Component → Lanes × Lanes
  | .rough => (⟨6047056308612447100000000, 0⟩, ⟨6047056912166106720000000, 0⟩)
  | .score .first => (⟨0, 30265424774191063695728⟩, ⟨0, 30265414232877323177840⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨62533393181350628446200, 6507531981893861380⟩, ⟨62533414965189260868240, 6507531368228319000⟩)
  | .residual .third => (⟨6507531368228319000, 0⟩, ⟨6507531981893861380, 0⟩)
  | .score .fourth => (⟨1577588883536510981604000, 856642356768435656485808⟩, ⟨1577589032304435880852080, 856642058352638663320040⟩)
  | .residual .fourth => (⟨856642058352638663320040, 0⟩, ⟨856642356768435656485808, 0⟩)
  | .score .fifth => (⟨3450368323142410736157040, 0⟩, ⟨3450368653518074961834628, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0230_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0230 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0230_first hr
  · exact w150D5Samples0230_second hr
  · exact w150D5Samples0230_third hr
  · exact w150D5Samples0230_fourth hr
  · exact w150D5Samples0230_fifth hr

theorem w150D5Charge0230_checked :
    blockCheck w150D5Packet0230 w150D5Samples0230 MeshSide.shared 20000000 w150D5Charge0230 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0230_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0230 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0230 b :=
  blockPrices_sound w150D5Charge0230_checked w150D5Charge0230_columns hb

theorem w150D5Charge0230_peak :
    packetPeaks w150D5Packet0230 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0230_checked w150D5Charge0230_columns (by decide)

def w150D5Charge0231 : Component → Lanes × Lanes
  | .rough => (⟨185413851085407680000000, 0⟩, ⟨185413866256975900000000, 0⟩)
  | .score .first => (⟨7472214124180965591728, 34010258798014181025856⟩, ⟨7472214751241143208088, 34010256184804123566048⟩)
  | .residual .first => (⟨7472214124180965591728, 0⟩, ⟨7472214751241143208088, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨70237780936852116832560, 268960713558246765087362⟩, ⟨70237786285174359640920, 268960686005513840379316⟩)
  | .residual .third => (⟨276432900129694805971044, 0⟩, ⟨276432928309487908295450, 0⟩)
  | .score .fourth => (⟨269313139710757935476980, 962184182824875521555464⟩, ⟨269313162613862993063936, 962184109558456705521552⟩)
  | .residual .fourth => (⟨962184109558456705521552, 0⟩, ⟨962184182824875521555464, 0⟩)
  | .score .fifth => (⟨358816582382117922661692, 0⟩, ⟨358816618682190754229634, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0231_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0231 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0231_first hr
  · exact w150D5Samples0231_second hr
  · exact w150D5Samples0231_third hr
  · exact w150D5Samples0231_fourth hr
  · exact w150D5Samples0231_fifth hr

theorem w150D5Charge0231_checked :
    blockCheck w150D5Packet0231 w150D5Samples0231 MeshSide.shared 20000000 w150D5Charge0231 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0231_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0231 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0231 b :=
  blockPrices_sound w150D5Charge0231_checked w150D5Charge0231_columns hb

theorem w150D5Charge0231_peak :
    packetPeaks w150D5Packet0231 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0231_checked w150D5Charge0231_columns (by decide)

def w150D5Charge0232 : Component → Lanes × Lanes
  | .rough => (⟨6227894694312580000000, 0⟩, ⟨6227896945070240000000, 0⟩)
  | .score .first => (⟨492504490131790999042, 0⟩, ⟨492504667707318232716, 0⟩)
  | .residual .first => (⟨492504490131790999042, 0⟩, ⟨492504667707318232716, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨2435742890065206293544, 25970095545639970399738⟩, ⟨2435743936515440268366, 25970082919152206329134⟩)
  | .residual .third => (⟨26218421106436183011304, 0⟩, ⟨26218433805600108382496, 0⟩)
  | .score .fourth => (⟨6692582475903320758258, 20232384120295209147208⟩, ⟨6692589210288150426198, 20232375428009136235872⟩)
  | .residual .fourth => (⟨20232375428009136235872, 0⟩, ⟨20232384120295209147208, 0⟩)
  | .score .fifth => (⟨33266196220052725887228, 0⟩, ⟨33266211738057211303068, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0232_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0232 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0232_first hr
  · exact w150D5Samples0232_second hr
  · exact w150D5Samples0232_third hr
  · exact w150D5Samples0232_fourth hr
  · exact w150D5Samples0232_fifth hr

theorem w150D5Charge0232_checked :
    blockCheck w150D5Packet0232 w150D5Samples0232 MeshSide.shared 20000000 w150D5Charge0232 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0232_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0232 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0232 b :=
  blockPrices_sound w150D5Charge0232_checked w150D5Charge0232_columns hb

theorem w150D5Charge0232_peak :
    packetPeaks w150D5Packet0232 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0232_checked w150D5Charge0232_columns (by decide)

def w150D5Charge0233 : Component → Lanes × Lanes
  | .rough => (⟨22261145180994804920000000, 0⟩, ⟨22261164688580419460000000, 0⟩)
  | .score .first => (⟨7524386474752803641752352, 0⟩, ⟨7524393293406891651223232, 0⟩)
  | .residual .first => (⟨7524386474752803641752352, 0⟩, ⟨7524393293406891651223232, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 15550523825860610732449002⟩, ⟨0, 15550509733878221502768924⟩)
  | .residual .third => (⟨23074896208631025144521276, 0⟩, ⟨23074917119267502383672234, 0⟩)
  | .score .fourth => (⟨54596482909926342802562624, 0⟩, ⟨54596531143152656784223712, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨24855106436706267106853484, 0⟩, ⟨24855128761705719534750726, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0233_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0233 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0233_first hr
  · exact w150D5Samples0233_second hr
  · exact w150D5Samples0233_third hr
  · exact w150D5Samples0233_fourth hr
  · exact w150D5Samples0233_fifth hr

theorem w150D5Charge0233_checked :
    blockCheck w150D5Packet0233 w150D5Samples0233 MeshSide.shared 20000000 w150D5Charge0233 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0233_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0233 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0233 b :=
  blockPrices_sound w150D5Charge0233_checked w150D5Charge0233_columns hb

theorem w150D5Charge0233_peak :
    packetPeaks w150D5Packet0233 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0233_checked w150D5Charge0233_columns (by decide)

def w150D5Charge0234 : Component → Lanes × Lanes
  | .rough => (⟨8800639109104121680000000, 0⟩, ⟨8800644991436708080000000, 0⟩)
  | .score .first => (⟨415024611360154636328640, 11203511861471972320⟩, ⟨415024727603763682491840, 11203503255699821920⟩)
  | .residual .first => (⟨415024611360154636328640, 0⟩, ⟨415024727603763682491840, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 857736628119432755791862⟩, ⟨0, 857736387871549357507502⟩)
  | .residual .third => (⟨1272760999231703993836142, 0⟩, ⟨1272761355723196438283702, 0⟩)
  | .score .fourth => (⟨14989104704568498940864896, 0⟩, ⟨14989115281945803544910976, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3965108774610807475828286, 0⟩, ⟨3965110906241868045616166, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0234_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0234 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0234_first hr
  · exact w150D5Samples0234_second hr
  · exact w150D5Samples0234_third hr
  · exact w150D5Samples0234_fourth hr
  · exact w150D5Samples0234_fifth hr

theorem w150D5Charge0234_checked :
    blockCheck w150D5Packet0234 w150D5Samples0234 MeshSide.shared 20000000 w150D5Charge0234 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0234_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0234 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0234 b :=
  blockPrices_sound w150D5Charge0234_checked w150D5Charge0234_columns hb

theorem w150D5Charge0234_peak :
    packetPeaks w150D5Packet0234 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0234_checked w150D5Charge0234_columns (by decide)

def w150D5Charge0235 : Component → Lanes × Lanes
  | .rough => (⟨134765412937102980000000, 0⟩, ⟨134765453680292020000000, 0⟩)
  | .score .first => (⟨758751581825918805512, 158184653730486504⟩, ⟨758752594771248349664, 158184609849405360⟩)
  | .residual .first => (⟨758751581825918805512, 0⟩, ⟨758752594771248349664, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 21146642963399509488228⟩, ⟨0, 21146613109524295106404⟩)
  | .residual .third => (⟨21905364691350213911916, 0⟩, ⟨21905395558170757837892, 0⟩)
  | .score .fourth => (⟨164167851699205168812750, 0⟩, ⟨164167924109603580659524, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨89836420836956149007602, 0⟩, ⟨89836475428453100634054, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0235_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0235 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0235_first hr
  · exact w150D5Samples0235_second hr
  · exact w150D5Samples0235_third hr
  · exact w150D5Samples0235_fourth hr
  · exact w150D5Samples0235_fifth hr

theorem w150D5Charge0235_checked :
    blockCheck w150D5Packet0235 w150D5Samples0235 MeshSide.shared 20000000 w150D5Charge0235 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0235_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0235 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0235 b :=
  blockPrices_sound w150D5Charge0235_checked w150D5Charge0235_columns hb

theorem w150D5Charge0235_peak :
    packetPeaks w150D5Packet0235 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0235_checked w150D5Charge0235_columns (by decide)

def w150D5Charge0236 : Component → Lanes × Lanes
  | .rough => (⟨11127064671677346300000000, 0⟩, ⟨11127067212852801900000000, 0⟩)
  | .score .first => (⟨147299836234967764272, 13351596850178430936⟩, ⟨147299990349979068656, 13351593801692579832⟩)
  | .residual .first => (⟨147299836234967764272, 0⟩, ⟨147299990349979068656, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 5215319083380117825478⟩, ⟨0, 5215313638598589153486⟩)
  | .residual .third => (⟨5362613474833556917758, 0⟩, ⟨5362619073730096894134, 0⟩)
  | .score .fourth => (⟨5939547221834710507823022, 0⟩, ⟨5939548582472412582895206, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨4913757480243204826747704, 0⟩, ⟨4913758607410347300535192, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0236_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0236 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0236_first hr
  · exact w150D5Samples0236_second hr
  · exact w150D5Samples0236_third hr
  · exact w150D5Samples0236_fourth hr
  · exact w150D5Samples0236_fifth hr

theorem w150D5Charge0236_checked :
    blockCheck w150D5Packet0236 w150D5Samples0236 MeshSide.shared 20000000 w150D5Charge0236 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0236_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0236 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0236 b :=
  blockPrices_sound w150D5Charge0236_checked w150D5Charge0236_columns hb

theorem w150D5Charge0236_peak :
    packetPeaks w150D5Packet0236 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0236_checked w150D5Charge0236_columns (by decide)

def w150D5Charge0237 : Component → Lanes × Lanes
  | .rough => (⟨2408965930958420760000000, 0⟩, ⟨2408966495316692680000000, 0⟩)
  | .score .first => (⟨7907108837378762814968, 3791389988910962000⟩, ⟨7907109827405601356292, 3791389092773062472⟩)
  | .residual .first => (⟨7907108837378762814968, 0⟩, ⟨7907109827405601356292, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 274507195316779211123756⟩, ⟨0, 274507165289554357438514⟩)
  | .residual .third => (⟨282414274126933120253482, 0⟩, ⟨282414305144184812480048, 0⟩)
  | .score .fourth => (⟨5977007597275189124598594, 0⟩, ⟨5977008973290140304171028, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨338683601391585590066388, 710474708095865304⟩, ⟨338683638613600393099440, 710474540070718104⟩)
  | .residual .fifth => (⟨5210146627185266096, 0⟩, ⟨5210147859369678896, 0⟩)

private theorem w150D5Charge0237_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0237 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0237_first hr
  · exact w150D5Samples0237_second hr
  · exact w150D5Samples0237_third hr
  · exact w150D5Samples0237_fourth hr
  · exact w150D5Samples0237_fifth hr

theorem w150D5Charge0237_checked :
    blockCheck w150D5Packet0237 w150D5Samples0237 MeshSide.shared 20000000 w150D5Charge0237 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0237_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0237 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0237 b :=
  blockPrices_sound w150D5Charge0237_checked w150D5Charge0237_columns hb

theorem w150D5Charge0237_peak :
    packetPeaks w150D5Packet0237 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0237_checked w150D5Charge0237_columns (by decide)

def w150D5Charge0238 : Component → Lanes × Lanes
  | .rough => (⟨137506947390542800000000, 0⟩, ⟨137507042647603660000000, 0⟩)
  | .score .first => (⟨116446743337152912371472, 0⟩, ⟨116446837788398872308104, 0⟩)
  | .residual .first => (⟨116446743337152912371472, 0⟩, ⟨116446837788398872308104, 0⟩)
  | .score .second => (⟨56216266095096872000000, 0⟩, ⟨56216319670703776000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨59329206540705447585062, 122512110623278164880804⟩, ⟨59329263076153948493396, 122512028004955516046472⟩)
  | .residual .third => (⟨181791725842406682803304, 0⟩, ⟨181791848437124157636628, 0⟩)
  | .score .fourth => (⟨299693047318588643861304, 41708874175895107413968⟩, ⟨299693249422310883917628, 41708834426259052518196⟩)
  | .residual .fourth => (⟨41708834426259052518196, 0⟩, ⟨41708874175895107413968, 0⟩)
  | .score .fifth => (⟨342836475464938987594722, 0⟩, ⟨342836709137564299458704, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0238_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0238 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0238_first hr
  · exact w150D5Samples0238_second hr
  · exact w150D5Samples0238_third hr
  · exact w150D5Samples0238_fourth hr
  · exact w150D5Samples0238_fifth hr

theorem w150D5Charge0238_checked :
    blockCheck w150D5Packet0238 w150D5Samples0238 MeshSide.shared 20000000 w150D5Charge0238 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0238_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0238 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0238 b :=
  blockPrices_sound w150D5Charge0238_checked w150D5Charge0238_columns hb

theorem w150D5Charge0238_peak :
    packetPeaks w150D5Packet0238 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0238_checked w150D5Charge0238_columns (by decide)

def w150D5Charge0239 : Component → Lanes × Lanes
  | .rough => (⟨45202749381817800000000, 0⟩, ⟨45202779385798940000000, 0⟩)
  | .score .first => (⟨881107890399814139832, 51222727824138680⟩, ⟨881108114251175322624, 51222692466939280⟩)
  | .residual .first => (⟨881107890399814139832, 0⟩, ⟨881108114251175322624, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 1821030805701496931618⟩, ⟨0, 1821030343032375326706⟩)
  | .residual .third => (⟨2702138233432189466538, 0⟩, ⟨2702138919952672254242, 0⟩)
  | .score .fourth => (⟨48950217689040101976906, 0⟩, ⟨48950246535274964284112, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨67660949345401411905192, 0⟩, ⟨67660993355344526371628, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0239_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0239 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0239_first hr
  · exact w150D5Samples0239_second hr
  · exact w150D5Samples0239_third hr
  · exact w150D5Samples0239_fourth hr
  · exact w150D5Samples0239_fifth hr

theorem w150D5Charge0239_checked :
    blockCheck w150D5Packet0239 w150D5Samples0239 MeshSide.shared 20000000 w150D5Charge0239 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0239_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0239 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0239 b :=
  blockPrices_sound w150D5Charge0239_checked w150D5Charge0239_columns hb

theorem w150D5Charge0239_peak :
    packetPeaks w150D5Packet0239 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0239_checked w150D5Charge0239_columns (by decide)

def w150D5Charge0240 : Component → Lanes × Lanes
  | .rough => (⟨363303468272764200000000, 0⟩, ⟨363303718958533000000000, 0⟩)
  | .score .first => (⟨79919652544485244369200, 420723054529537752⟩, ⟨79919676680229727277010, 420722758309520880⟩)
  | .residual .first => (⟨79919652544485244369200, 0⟩, ⟨79919676680229727277010, 0⟩)
  | .score .second => (⟨78747252025280160000000, 0⟩, ⟨78747275806959548000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨82948392518489493542400, 455783309073665898⟩, ⟨82948417568913805382720, 455782988168647620⟩)
  | .residual .third => (⟨455782988168647620, 0⟩, ⟨455783309073665898, 0⟩)
  | .score .fourth => (⟨303855792915496535023200, 75360279267461114331280⟩, ⟨303856006852504520375280, 75360256508654771337600⟩)
  | .residual .fourth => (⟨75360256508654771337600, 0⟩, ⟨75360279267461114331280, 0⟩)
  | .score .fifth => (⟨520511936123136586177560, 0⟩, ⟨520512297465321173146942, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0240_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0240 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0240_first hr
  · exact w150D5Samples0240_second hr
  · exact w150D5Samples0240_third hr
  · exact w150D5Samples0240_fourth hr
  · exact w150D5Samples0240_fifth hr

theorem w150D5Charge0240_checked :
    blockCheck w150D5Packet0240 w150D5Samples0240 MeshSide.shared 20000000 w150D5Charge0240 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0240_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0240 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0240 b :=
  blockPrices_sound w150D5Charge0240_checked w150D5Charge0240_columns hb

theorem w150D5Charge0240_peak :
    packetPeaks w150D5Packet0240 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0240_checked w150D5Charge0240_columns (by decide)

def w150D5ChargePage015 : Component → Lanes × Lanes
  | .rough => (⟨103319279759661765880000000, 0⟩, ⟨103319353860879972460000000, 0⟩)
  | .score .first => (⟨17325560725080598734979378, 64336826862058561350056⟩, ⟨17325574692715972887044406, 64336813666514789364000⟩)
  | .residual .first => (⟨17325560725080598734979378, 0⟩, ⟨17325574692715972887044406, 0⟩)
  | .score .second => (⟨134963518120377032000000, 0⟩, ⟨134963595477663324000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨277484516067462892699766, 36055337839507655649087474⟩, ⟨277484625831946814653642, 36055309040754184437643524⟩)
  | .residual .third => (⟨53243538901487748368322190, 0⟩, ⟨53243581589161098749052632, 0⟩)
  | .score .fourth => (⟨134493934646239290898024734, 1956128077156962608933728⟩, ⟨134494039255333397012224916, 1956127634274018328933260⟩)
  | .residual .fourth => (⟨1956127634274018328933260, 0⟩, ⟨1956128077156962608933728, 0⟩)
  | .score .fifth => (⟨92140016965850690687837780, 710474708095865304⟩, ⟨92140086147498244539863062, 710474540070718104⟩)
  | .residual .fifth => (⟨5210146627185266096, 0⟩, ⟨5210147859369678896, 0⟩)

theorem w150D5ChargePage015_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D5Page015.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5ChargePage015 b := by
  have h1 := w150D5Charge0225_price hb
  have h2 := w150D5Charge0226_price hb
  have h3 := w150D5Charge0227_price hb
  have h4 := w150D5Charge0228_price hb
  have h5 := w150D5Charge0229_price hb
  have h6 := w150D5Charge0230_price hb
  have h7 := w150D5Charge0231_price hb
  have h8 := w150D5Charge0232_price hb
  have h9 := w150D5Charge0233_price hb
  have h10 := w150D5Charge0234_price hb
  have h11 := w150D5Charge0235_price hb
  have h12 := w150D5Charge0236_price hb
  have h13 := w150D5Charge0237_price hb
  have h14 := w150D5Charge0238_price hb
  have h15 := w150D5Charge0239_price hb
  have h16 := w150D5Charge0240_price hb
  simp only [w150D5Page015, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D5ChargePage015_peak :
    packetPeaks (w150D5Page015.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D5Page015, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D5Charge0225_peak, w150D5Charge0226_peak, w150D5Charge0227_peak, w150D5Charge0228_peak, w150D5Charge0229_peak, w150D5Charge0230_peak, w150D5Charge0231_peak, w150D5Charge0232_peak, w150D5Charge0233_peak, w150D5Charge0234_peak, w150D5Charge0235_peak, w150D5Charge0236_peak, w150D5Charge0237_peak, w150D5Charge0238_peak, w150D5Charge0239_peak, w150D5Charge0240_peak]


end Goldbach.DS7.Finite
