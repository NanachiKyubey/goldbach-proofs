import GBLinnikAngularMomentAnchorReduce

open Finset
namespace GBLinnikAngularMomentHistogram

structure AnchorRow where
  center : ℕ
  lo : ℕ
  hi : ℕ
  m0 : ℕ
  m2 : ℕ
  m4 : ℕ
  deriving Inhabited

def anchorRows : List AnchorRow := [
  ⟨71,71,73,1408648070299,43939790089,3836213891⟩,
  ⟨75,74,78,1408648070299,43599072112,3811083931⟩,
  ⟨80,79,82,1408648070299,43397560110,3813236339⟩,
  ⟨84,83,87,1408648070299,43114782112,3796308036⟩,
  ⟨89,88,91,1408648070299,42898223641,3793214981⟩,
  ⟨93,92,95,1408648070299,42740864019,3788473176⟩,
  ⟨96,96,99,1075442516208,36939208143,3411466252⟩,
  ⟨102,100,105,1075442516208,36811730882,3404836070⟩,
  ⟨107,106,109,1075442516208,36734182752,3402247491⟩,
  ⟨111,110,113,1075442516208,36654337468,3396155796⟩,
  ⟨115,114,117,1075442516208,36657878935,3399788556⟩,
  ⟨119,118,121,1075442516208,36619009209,3397680390⟩,
  ⟨123,122,125,1075442516208,36570631891,3391234542⟩,
  ⟨127,126,139,1075442516208,36601273700,3397934019⟩]
def anchorRowAt (K : ℕ) : AnchorRow :=
  (anchorRows.find? fun e => decide (e.lo≤K ∧ K≤e.hi)).getD default

def AnchorRow.bound0 (e : AnchorRow) : ℚ := (e.m0:ℚ)/10^12
def AnchorRow.bound2 (e : AnchorRow) : ℚ := (e.m2:ℚ)/10^12
def AnchorRow.bound4 (e : AnchorRow) : ℚ := (e.m4:ℚ)/10^12

def AnchorRow.total (e : AnchorRow) (K d : ℕ) : ℚ :=
  let p := anchorCoeffs e.center K d
  p.1*e.bound4+p.2.1*e.bound2+p.2.2*e.bound0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem anchor_rows_checked (i : Fin 104) :
    let r := manuscriptTable[i.val]!
    let e := anchorRowAt r.cell.L
    4≤e.center ∧ 4≤r.cell.L ∧ r.degree≤10 ∧ cutoffFor e.center=cutoffFor r.cell.L ∧
      trigQ31 r.cell.L r.degree + e.total r.cell.L r.degree ≤
        r.exceptionalMajor+(14/100)*r.cutoff+6/1000 := by
  have h : ∀ i : Fin 104,
    let r := manuscriptTable[i.val]!
    let e := anchorRowAt r.cell.L
    4≤e.center ∧ 4≤r.cell.L ∧ r.degree≤10 ∧ cutoffFor e.center=cutoffFor r.cell.L ∧
      trigQ31 r.cell.L r.degree + e.total r.cell.L r.degree ≤
        r.exceptionalMajor+(14/100)*r.cutoff+6/1000 := by decide +kernel
  exact h i

theorem momentSet31_congr {A K : ℕ} (h : cutoffFor A = cutoffFor K) :
    momentSet31 A = momentSet31 K := by unfold momentSet31; rw [h]

theorem full_anchor_allowance {N : ℕ} (i : Fin 104) (hN : 10^20≤N)
    (hC : let r := manuscriptTable[i.val]!
      (2:ℝ)^r.cell.L≤(101/800)*(N:ℝ))
    (htrig : let r := manuscriptTable[i.val]!
      ∑ q ∈ trigSet31 r.cell.L, actualQ N r.cell.L r.degree q ≤ (trigQ31 r.cell.L r.degree:ℝ))
    (hMoments : let r := manuscriptTable[i.val]!
      let e := anchorRowAt r.cell.L
      anchorMomentR (momentSet31 e.center) e.center 0 ≤ (e.bound0:ℝ) ∧
      anchorMomentR (momentSet31 e.center) e.center 2 ≤ (e.bound2:ℝ) ∧
      anchorMomentR (momentSet31 e.center) e.center 4 ≤ (e.bound4:ℝ)) :
    let r := manuscriptTable[i.val]!;
    ∑ q ∈ GBLinnikAngularFiniteRadii.cutSet (cutoffFor r.cell.L), actualQ N r.cell.L r.degree q ≤
      (r.exceptionalMajor:ℝ)+(14/100)*(r.cutoff:ℝ)+6/1000 := by
  let r := manuscriptTable[i.val]!
  let e := anchorRowAt r.cell.L
  obtain ⟨hA,hK,hd,hCut,hCap⟩ := anchor_rows_checked i
  obtain ⟨h₀,h₂,h₄⟩ := hMoments
  rw [momentSet31_congr hCut] at h₀ h₂ h₄
  have h := sum_filter_add_sum_filter_not (s:=GBLinnikAngularFiniteRadii.cutSet (cutoffFor r.cell.L))
    (p:=fun q => q≤31) (f:=actualQ N r.cell.L r.degree)
  change (∑ q ∈ trigSet31 r.cell.L, actualQ N r.cell.L r.degree q) +
    (∑ q ∈ momentSet31 r.cell.L, actualQ N r.cell.L r.degree q) = _ at h
  change ∑ q ∈ GBLinnikAngularFiniteRadii.cutSet (cutoffFor r.cell.L), actualQ N r.cell.L r.degree q ≤ _
  rw [←h]
  have hBounds := anchorAggregate_le (A:=e.center) (K:=r.cell.L) (d:=r.degree)
    hN hA hK hd hC e.bound0 e.bound2 e.bound4 h₀ h₂ h₄
  have hc := (Rat.cast_le (K:=ℝ)).mpr hCap
  push_cast at hc
  exact (add_le_add htrig hBounds).trans hc

end GBLinnikAngularMomentHistogram
#print axioms GBLinnikAngularMomentHistogram.full_anchor_allowance
