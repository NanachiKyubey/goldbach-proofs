import GBLinnikHighQ1Octant

namespace GBLinnikHighQ1
set_option maxRecDepth 2000
set_option maxHeartbeats 80000
open GBLinnikGateFree.Octant GBLinnikPureDir7 GBLinnikHighQ1Actual

abbrev IBox := (ℤ×ℤ)×(ℤ×ℤ)

def scaleI : ℤ := 2^64

def cut (v : ℤ×ℤ) : ℚ×ℚ := ((v.1:ℚ)/(scaleI:ℚ),(v.2:ℚ)/(scaleI:ℚ))

def negI (v : ℤ×ℤ) : ℤ×ℤ := (-v.2,-v.1)

theorem cut_neg (v : ℤ×ℤ) : cut (negI v) = negB (cut v) := by
  simp [cut,negI,negB,neg_div]

def corner (j : ℕ) : IBox :=
  let (a,b,c,d) := tree4096 (baseIndex 512 j)
  route negI (j / 512) (a,b) (c,d)

theorem cut_route (s : ℕ) (a b : ℤ×ℤ) :
    (cut ((route negI s a b).1), cut ((route negI s a b).2)) =
      route negB s (cut a) (cut b) := by
  match s with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [route,cut_neg]
  | _+8 => rfl

private theorem decoded_corner_eq (s : ℕ) (v : ℤ×ℤ×ℤ×ℤ) :
    let (a,b,c,d) := v
    let r := route negI s (a,b) (c,d)
    (cut r.1,cut r.2) = route negB s (cut (a,b)) (cut (c,d)) := by
  rcases v with ⟨a,b,c,d⟩
  exact cut_route s (a,b) (c,d)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 400000 in
theorem corner_eq (j : ℕ) : (cut (corner j).1,cut (corner j).2) = gridBoundsUsing 512 Ttree j := by
  unfold corner gridBoundsUsing Ttree
  generalize h : tree4096 (baseIndex 512 j) = v
  rcases v with ⟨a,b,c,d⟩
  exact cut_route (j/512) (a,b) (c,d)

def upper (a b : ℤ) (v : IBox) : ℤ :=
  a*(if 0≤a then v.1.2 else v.1.1)+b*(if 0≤b then v.2.2 else v.2.1)
def lower (a b : ℤ) (v : IBox) : ℤ :=
  a*(if 0≤a then v.1.1 else v.1.2)+b*(if 0≤b then v.2.1 else v.2.2)

def dI : ℤ := 181*scaleI

theorem pct_nonneg (m : ℤ) : (0:ℚ) ≤ (m:ℚ)/181 ↔ 0≤m := by
  rw [le_div_iff₀ (by norm_num)]
  norm_num

theorem rat_upper (a b : ℤ) (v : IBox) :
    projectionHi ((a:ℚ)/181) ((b:ℚ)/181) (cut v.1,cut v.2) = (upper a b v:ℚ)/(dI:ℚ) := by
  unfold projectionHi FP.intervalProductHi upper cut dI
  simp only [pct_nonneg]
  push_cast
  split <;> split <;> ring

theorem rat_lower (a b : ℤ) (v : IBox) :
    projectionLo ((a:ℚ)/181) ((b:ℚ)/181) (cut v.1,cut v.2) = (lower a b v:ℚ)/(dI:ℚ) := by
  unfold projectionLo FP.intervalProductLo lower cut dI
  simp only [pct_nonneg]
  push_cast
  split <;> split <;> ring

def pickI (u v a b c d : ℤ) : ℤ :=
  min dI <| if 0≤a ∧ 0≤c then v
  else if b≤0 ∧ d≤0 then u
  else if u≤0 ∧ v≤0 then max u v else dI

theorem pickI_eq (u v a b c d : ℤ) :
    FP.directionCellCap ((u:ℚ)/dI) ((v:ℚ)/dI) ((a:ℚ)/dI) ((b:ℚ)/dI)
      ((c:ℚ)/dI) ((d:ℚ)/dI) = (pickI u v a b c d:ℚ)/dI := by
  have hP : (0:ℚ)<(dI:ℚ) := by norm_num [dI,scaleI]
  have h0 (z : ℤ) : (0:ℚ)≤(z:ℚ)/dI ↔ 0≤z := by
    rw [le_div_iff₀ hP]
    norm_num
  have h1 (z : ℤ) : (z:ℚ)/dI≤(0:ℚ) ↔ z≤0 := by
    rw [div_le_iff₀ hP]
    norm_num
  unfold FP.directionCellCap pickI
  simp only [h0,h1]
  rw [show (1:ℚ)=(dI:ℚ)/dI by rw [div_self hP.ne']]
  by_cases hA : 0≤a ∧ 0≤c
  · simp only [hA,ite_true,true_and,min_div_div_right hP.le,Int.cast_min]
  · by_cases hB : b≤0 ∧ d≤0
    · simp only [hA,hB,ite_false,ite_true,true_and,min_div_div_right hP.le,Int.cast_min]
    · by_cases hC : u≤0 ∧ v≤0
      · simp only [hA,hB,hC,ite_false,ite_true,true_and,max_div_div_right hP.le,min_div_div_right hP.le,Int.cast_min,Int.cast_max]
      · simp only [hA,hB,hC,ite_false,min_div_div_right hP.le,Int.cast_min]

def cellI (j : ℕ) : ℤ :=
  let a := corner j
  let b := corner (j+1)
  pickI (upper 180 19 a) (upper 180 19 b)
    (lower 19 (-180) a) (upper 19 (-180) a) (lower 19 (-180) b) (upper 19 (-180) b)

theorem cellI_eq (j : ℕ) : octantCapUsing p q 512 Ttree j = (cellI j:ℚ)/dI := by
  unfold octantCapUsing cellI
  rw [←corner_eq j,←corner_eq (j+1)]
  rw [show p=((180:ℤ):ℚ)/181 by rfl, show q=((19:ℤ):ℚ)/181 by rfl]
  rw [←neg_div,←Int.cast_neg]
  simp only [rat_upper,rat_lower,pickI_eq]

end GBLinnikHighQ1

namespace GBLinnikHighQ1
open GBLinnikGateFree.Octant GBLinnikPureDir7 GBLinnikHighQ1Actual

def scI : ℤ := 2^60
def ceilI (n d : ℤ) : ℤ := -((-n)/d)

theorem ceil_rat (n d : ℤ) (hd : 0<d) : ⌈(n:ℚ)/(d:ℚ)⌉ = ceilI n d := by
  have hdQ : (0:ℚ)<(d:ℚ) := by exact_mod_cast hd
  have hx := Int.ediv_mul_le (-n) hd.ne'
  have hy := Int.lt_ediv_add_one_mul_self (-n) hd
  apply Int.ceil_eq_iff.mpr
  constructor
  · apply (lt_div_iff₀ hdQ).mpr
    have h : (ceilI n d - 1)*d < n := by unfold ceilI; nlinarith only [hy]
    exact_mod_cast h
  · apply (div_le_iff₀ hdQ).mpr
    have h : n≤ceilI n d*d := by unfold ceilI; nlinarith only [hx]
    exact_mod_cast h

def capScaled (z : ℤ) : ℤ := max (-scI) (min scI (ceilI z 2896))

theorem roundFast_eq (z : ℤ) : FP.compactCapRound ((z:ℚ)/dI) = (capScaled z:ℚ)/scI := by
  have hS : (0:ℚ)<(scI:ℚ) := by norm_num [scI]
  have hR : ((z:ℚ)/dI)*(FP.compactScale:ℚ) = (z:ℚ)/(2896:ℤ) := by
    unfold dI scaleI FP.compactScale
    push_cast
    ring
  unfold FP.compactCapRound capScaled
  rw [hR,ceil_rat z 2896 (by decide)]
  change max (-1) (min 1 ((ceilI z 2896:ℚ)/scI)) = _
  rw [show (1:ℚ)=(scI:ℚ)/scI by rw [div_self hS.ne']]
  rw [←neg_div,min_div_div_right hS.le,max_div_div_right hS.le]
  push_cast
  rfl

def fastExpArg (tn td : ℤ) (j : ℕ) : ℤ := ceilI (tn*capScaled (cellI j)) td

theorem fastExpArg_eq (tn td : ℤ) (hD : 0<td) (j : ℕ) :
    FP.fixedExpArg ((tn:ℚ)/(td:ℚ)) (octantCapUsing p q 512 Ttree j) =
      fastExpArg tn td j := by
  unfold FP.fixedExpArg fastExpArg
  rw [cellI_eq,roundFast_eq]
  have h : ((tn:ℚ)/(td:ℚ))*((capScaled (cellI j):ℚ)/scI)*(FP.fixedScale:ℚ)/16 =
      ((tn*capScaled (cellI j):ℤ):ℚ)/(td:ℚ) := by
    unfold scI FP.fixedScale
    push_cast
    ring
  rw [h,ceil_rat _ _ hD]

def fastWeight (tn td : ℤ) (j : ℕ) : ℕ :=
  FP.ceilDiv ((FP.fixedExpUpperUnits (fastExpArg tn td j))^16*FP.compactScale) (2*FP.fixedScale^16)

theorem fastWeight_eq (tn td : ℤ) (hD : 0<td) (j : ℕ) :
    octantWeightUsing p q ((tn:ℚ)/(td:ℚ)) 512 Ttree j = fastWeight tn td j := by
  unfold octantWeightUsing FP.fixedWeightNat fastWeight
  rw [fastExpArg_eq _ _ hD]

#print axioms fastWeight_eq
end GBLinnikHighQ1
