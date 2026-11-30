import GBLinnikAngularMomentFiniteGateway
open Finset
namespace GBLinnikAngularMomentHistogram
open GBLinnikAngularFiniteRadii GBLinnikMajorAnalyticCompactGeometryPull GBLinnikTableArithmetic
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def hybridQ31Rows : List Hybrid := [
 ⟨71,9,30133318704,18381085849⟩,
 ⟨72,9,30004750790,18282259503⟩,
 ⟨73,9,29894118801,18200458978⟩,
 ⟨74,9,29773155914,18142185969⟩,
 ⟨75,9,29670012752,18111167715⟩,
 ⟨76,9,29556917109,18089854804⟩,
 ⟨77,9,29459224356,18066314842⟩,
 ⟨78,9,29352350893,18031447252⟩,
 ⟨79,9,29261066433,17984908537⟩,
 ⟨80,9,29160728344,17928599929⟩,
 ⟨81,9,29073862243,17868952823⟩,
 ⟨82,9,28978530356,17813748976⟩,
 ⟨83,9,28897196541,17768383991⟩,
 ⟨84,9,28807728621,17726695934⟩,
 ⟨85,9,28730167615,17687245762⟩,
 ⟨86,9,28644799194,17649886332⟩,
 ⟨87,9,28571661993,17619946737⟩,
 ⟨88,9,28491226160,17592357590⟩,
 ⟨89,9,28421456524,17563027333⟩,
 ⟨90,9,28344571544,17528331787⟩,
 ⟨91,9,28278631045,17494231513⟩,
 ⟨92,9,28205902426,17463865518⟩,
 ⟨93,9,28142874008,17439119887⟩,
 ⟨94,9,28073334851,17413870887⟩,
 ⟨95,9,28013581812,17382860783⟩,
 ⟨96,9,27947516524,15376761543⟩,
 ⟨97,9,27890077548,15342803890⟩,
 ⟨98,9,27826795133,15312677352⟩,
 ⟨99,9,27772448870,15291076286⟩,
 ⟨100,9,27712304604,15274071114⟩,
 ⟨101,9,27659934128,15260029776⟩,
 ⟨102,9,27602035572,15246726798⟩,
 ⟨103,9,27552325093,15234577028⟩,
 ⟨104,9,27497269782,15220159056⟩,
 ⟨105,9,27449286241,15202058194⟩,
 ⟨106,9,27396168188,15181078522⟩,
 ⟨107,9,27350462432,15159744470⟩,
 ⟨108,9,27299918068,15138070334⟩,
 ⟨109,9,27255869127,15116831089⟩,
 ⟨110,9,27207026486,15096718541⟩,
 ⟨111,9,27164908891,15081198360⟩,
 ⟨112,9,27118188127,15068861757⟩,
 ⟨113,9,27077518775,15060176069⟩,
 ⟨114,9,27032437442,15052482852⟩,
 ⟨115,9,26993565406,15045898745⟩,
 ⟨116,9,26950389776,15037733338⟩,
 ⟨117,9,26912704269,15026570017⟩,
 ⟨118,9,26870965083,15011391953⟩,
 ⟨119,9,26834953167,14991691198⟩,
 ⟨120,9,26794902174,14968153469⟩,
 ⟨121,9,26759894369,14946003532⟩,
 ⟨122,9,26721038893,14930969974⟩,
 ⟨123,9,26687584310,14926977924⟩,
 ⟨124,9,26650392929,14928214625⟩,
 ⟨125,9,26617871277,14928395157⟩,
 ⟨126,9,26581702655,14922820153⟩,
 ⟨127,9,26550452398,14913113697⟩,
 ⟨128,9,26515747511,14901694257⟩,
 ⟨129,9,26485405948,14890535171⟩,
 ⟨130,8,15454505492,4451793567⟩,
 ⟨131,8,15437088011,4447314747⟩,
 ⟨132,8,15417648905,4442508459⟩,
 ⟨133,8,15400700040,4438003479⟩,
 ⟨134,8,15381790939,4433799493⟩,
 ⟨135,8,15365502450,4430095673⟩,
 ⟨136,8,15347285157,4426436283⟩,
 ⟨137,8,15331351715,4422798583⟩,
 ⟨138,8,15313618199,4419153872⟩,
 ⟨139,8,15298364080,4415402483⟩]

def entry31 (K d : ℕ) : Hybrid :=
  (hybridQ31Rows.find? (fun r => r.slab = K && r.degree = d)).getD default

def trigQ31 (K d : ℕ) : ℚ := (entry31 K d).trig/10^12
def momQ31 (K d : ℕ) : ℚ := (entry31 K d).moments/10^12

theorem allowance_q31_all (i : Fin 104) :
    let r := manuscriptTable[i.val]!;
    trigQ31 r.cell.L r.degree + momQ31 r.cell.L r.degree ≤ r.exceptionalMajor+(14/100)*r.cutoff+6/1000 := by
  have h : ∀ i : Fin 104,
      let r := manuscriptTable[i.val]!;
      trigQ31 r.cell.L r.degree + momQ31 r.cell.L r.degree ≤ r.exceptionalMajor+(14/100)*r.cutoff+6/1000 := by
    decide +kernel
  exact h i

def trigSet31 (K : ℕ) : Finset ℕ := (cutSet (cutoffFor K)).filter (fun q => q≤31)
def momentSet31 (K : ℕ) : Finset ℕ := (cutSet (cutoffFor K)).filter (fun q => ¬q≤31)

theorem hybrid_allowance31 {N : ℕ} (i : Fin 104)
    (htrig : let r := manuscriptTable[i.val]!
      ∑ q ∈ trigSet31 r.cell.L, actualQ N r.cell.L r.degree q ≤ (trigQ31 r.cell.L r.degree:ℝ))
    (hmom : let r := manuscriptTable[i.val]!
      ∑ q ∈ momentSet31 r.cell.L, actualQ N r.cell.L r.degree q ≤ (momQ31 r.cell.L r.degree:ℝ)) :
    let r := manuscriptTable[i.val]!;
    ∑ q ∈ cutSet (cutoffFor r.cell.L), actualQ N r.cell.L r.degree q ≤ (r.exceptionalMajor:ℝ)+(14/100)*(r.cutoff:ℝ)+6/1000 := by
  let r := manuscriptTable[i.val]!
  change ∑ q ∈ cutSet (cutoffFor r.cell.L), actualQ N r.cell.L r.degree q ≤ (r.exceptionalMajor:ℝ)+(14/100)*(r.cutoff:ℝ)+6/1000
  have h := sum_filter_add_sum_filter_not (s:=cutSet (cutoffFor r.cell.L))
    (p:=fun q => q≤31) (f:=actualQ N r.cell.L r.degree)
  change (∑ q ∈ trigSet31 r.cell.L, actualQ N r.cell.L r.degree q) +
    (∑ q ∈ momentSet31 r.cell.L, actualQ N r.cell.L r.degree q) = _ at h
  rw [← h]
  have hb := (Rat.cast_le (K:=ℝ)).mpr (allowance_q31_all i)
  push_cast at hb
  exact (add_le_add htrig hmom).trans hb

end GBLinnikAngularMomentHistogram
#print axioms GBLinnikAngularMomentHistogram.hybrid_allowance31
