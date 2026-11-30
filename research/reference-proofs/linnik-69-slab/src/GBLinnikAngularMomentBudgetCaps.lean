import GBLinnikAngularFiniteAggregate
import GBLinnikAngularSharedSparse
import GBLinnikTableWitness
open Finset
namespace GBLinnikAngularMomentHistogram
open GBLinnikAngularFiniteRadii GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikTableArithmetic
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure Hybrid where
  slab : ℕ
  degree : ℕ
  trig : ℕ
  moments : ℕ
  deriving Inhabited

def hybridRows : List Hybrid := [
 ⟨71,9,30328523957,3642492507⟩,
 ⟨72,9,30199111949,3603074963⟩,
 ⟨73,9,30087813451,3566605695⟩,
 ⟨74,9,29966283116,3534449345⟩,
 ⟨75,9,29862843888,3508054638⟩,
 ⟨76,9,29749450439,3484900040⟩,
 ⟨77,9,29651410568,3463095326⟩,
 ⟨78,9,29544089171,3440649339⟩,
 ⟨79,9,29452308323,3417656940⟩,
 ⟨80,9,29351477482,3394094975⟩,
 ⟨81,9,29264130631,3370860849⟩,
 ⟨82,9,29168358815,3348487449⟩,
 ⟨83,9,29086670907,3327578599⟩,
 ⟨84,9,28996811884,3307385779⟩,
 ⟨85,9,28918880384,3288207592⟩,
 ⟨86,9,28833114047,3270199382⟩,
 ⟨87,9,28759686050,3253952583⟩,
 ⟨88,9,28678925395,3238578216⟩,
 ⟨89,9,28608842134,3223371845⟩,
 ⟨90,9,28531589218,3207718888⟩,
 ⟨91,9,28465343806,3192183255⟩,
 ⟨92,9,28392335397,3177146074⟩,
 ⟨93,9,28329075127,3163060347⟩,
 ⟨94,9,28259301726,3149263951⟩,
 ⟨95,9,28199283136,3135309300⟩,
 ⟨96,9,28123918510,2023275649⟩,
 ⟨97,9,28066131064,2014932829⟩,
 ⟨98,9,28002506283,2006738191⟩,
 ⟨99,9,27947930065,1998926401⟩,
 ⟨100,9,27887588576,1991362459⟩,
 ⟨101,9,27835077285,1984341701⟩,
 ⟨102,9,27777009216,1978064725⟩,
 ⟨103,9,27727119901,1972761369⟩,
 ⟨104,9,27671830284,1967857817⟩,
 ⟨105,9,27623588972,1962904581⟩,
 ⟨106,9,27570223510,1957614208⟩,
 ⟨107,9,27524315655,1952131190⟩,
 ⟨108,9,27473589618,1946476220⟩,
 ⟨109,9,27429364326,1941006808⟩,
 ⟨110,9,27380326236,1936003920⟩,
 ⟨111,9,27338031109,1931783706⟩,
 ⟨112,9,27291095725,1927871959⟩,
 ⟨113,9,27250237475,1924138925⟩,
 ⟨114,9,27204965017,1920533401⟩,
 ⟨115,9,27165980862,1917293827⟩,
 ⟨116,9,27122696707,1914113781⟩,
 ⟨117,9,27084898873,1910723124⟩,
 ⟨118,9,27043000670,1906979246⟩,
 ⟨119,9,27006791216,1902955722⟩,
 ⟨120,9,26966506911,1898656052⟩,
 ⟨121,9,26931274166,1894643683⟩,
 ⟨122,9,26892243259,1891456954⟩,
 ⟨123,9,26858696443,1889559126⟩,
 ⟨124,9,26821436344,1888287696⟩,
 ⟨125,9,26788834255,1887045398⟩,
 ⟨126,9,26752529232,1885318252⟩,
 ⟨127,9,26721123785,1883316815⟩,
 ⟨128,9,26686246316,1881244118⟩,
 ⟨129,9,26655765624,1879218437⟩,
 ⟨130,8,15594023992,443392992⟩,
 ⟨131,8,15576550475,442956022⟩,
 ⟨132,8,15557042273,442372665⟩,
 ⟨133,8,15540018846,441670484⟩,
 ⟨134,8,15521024173,440870308⟩,
 ⟨135,8,15504658547,439979551⟩,
 ⟨136,8,15486366211,439004992⟩,
 ⟨137,8,15470361933,437933695⟩,
 ⟨138,8,15452561704,436754131⟩,
 ⟨139,8,15437254827,435454710⟩]

def entry (K d : ℕ) : Hybrid :=
  (hybridRows.find? (fun r => r.slab = K && r.degree = d)).getD default

def trigQ (K d : ℕ) : ℚ := (entry K d).trig/10^12
def momQ (K d : ℕ) : ℚ := (entry K d).moments/10^12

theorem allowance_all (i : Fin 104) :
    let r := manuscriptTable[i.val]!;
    trigQ r.cell.L r.degree + momQ r.cell.L r.degree ≤ r.exceptionalMajor+1/250 := by
  have h : ∀ i : Fin 104,
      let r := manuscriptTable[i.val]!;
      trigQ r.cell.L r.degree + momQ r.cell.L r.degree ≤ r.exceptionalMajor+1/250 := by
    decide +kernel
  exact h i

def cutoffFor (K : ℕ) : ℕ := if K<96 then 500 else 255

def retain (q : ℕ) : Prop := q≤70 ∨ (GBLinnikAngularSharedGrid.support 71 q).card≤16

instance (q : ℕ) : Decidable (retain q) := by unfold retain; infer_instance

def trigSet (K : ℕ) : Finset ℕ := (cutSet (cutoffFor K)).filter retain
def momentSet (K : ℕ) : Finset ℕ := (cutSet (cutoffFor K)).filter (fun q => ¬retain q)

noncomputable def actualQ (N K d q : ℕ) : ℝ :=
  (∑ a ∈ aSet q, angularMean N K d q a)/((q.totient:ℝ)^2)

theorem hybrid_allowance {N : ℕ} (i : Fin 104)
    (htrig : let r := manuscriptTable[i.val]!
      ∑ q ∈ trigSet r.cell.L, actualQ N r.cell.L r.degree q ≤ (trigQ r.cell.L r.degree:ℝ))
    (hmom : let r := manuscriptTable[i.val]!
      ∑ q ∈ momentSet r.cell.L, actualQ N r.cell.L r.degree q ≤ (momQ r.cell.L r.degree:ℝ)) :
    let r := manuscriptTable[i.val]!;
    ∑ q ∈ cutSet (cutoffFor r.cell.L), actualQ N r.cell.L r.degree q ≤ (r.exceptionalMajor:ℝ)+1/250 := by
  let r := manuscriptTable[i.val]!
  change ∑ q ∈ cutSet (cutoffFor r.cell.L), actualQ N r.cell.L r.degree q ≤ (r.exceptionalMajor:ℝ)+1/250
  have h := sum_filter_add_sum_filter_not (s:=cutSet (cutoffFor r.cell.L))
    (p:=retain) (f:=actualQ N r.cell.L r.degree)
  change (∑ q ∈ trigSet r.cell.L, actualQ N r.cell.L r.degree q) +
    (∑ q ∈ momentSet r.cell.L, actualQ N r.cell.L r.degree q) = _ at h
  rw [← h]
  have hb := (Rat.cast_le (K:=ℝ)).mpr (allowance_all i)
  push_cast at hb
  exact (add_le_add htrig hmom).trans hb

end GBLinnikAngularMomentHistogram
#print axioms GBLinnikAngularMomentHistogram.allowance_all
#print axioms GBLinnikAngularMomentHistogram.hybrid_allowance
