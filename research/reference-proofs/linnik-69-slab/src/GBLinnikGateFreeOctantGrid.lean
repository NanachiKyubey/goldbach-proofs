import GBLinnikPureDir7FP

namespace GBLinnikGateFree.Octant
open GBLinnikPureDir7

def route {α : Type*} (neg : α → α) : ℕ → α → α → α × α
  | 1, c, s => (s,c)
  | 2, c, s => (neg s,c)
  | 3, c, s => (neg c,s)
  | 4, c, s => (neg c,neg s)
  | 5, c, s => (neg s,neg c)
  | 6, c, s => (s,neg c)
  | 7, c, s => (c,neg s)
  | _, c, s => (c,s)

noncomputable def sectorAngle (k : ℕ) (z : ℝ) : ℝ :=
  if k % 2=0 then z+(k:ℝ)*(Real.pi/4) else ((k:ℝ)+1)*(Real.pi/4)-z

theorem trig_sector (k : ℕ) (hk : k≤8) (z : ℝ) :
    (Real.cos (sectorAngle k z),Real.sin (sectorAngle k z)) =
      route Neg.neg k (Real.cos z) (Real.sin z) := by
  have he : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
  rcases he with e | e | e | e | e | e | e | e | e <;> subst k
  · simp [sectorAngle,route]
  · have h : sectorAngle 1 z = Real.pi/2-z := by norm_num [sectorAngle]; ring
    rw [h,Real.cos_pi_div_two_sub,Real.sin_pi_div_two_sub]; rfl
  · have h : sectorAngle 2 z = z+Real.pi/2 := by norm_num [sectorAngle]; ring
    rw [h,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]; rfl
  · have h : sectorAngle 3 z = Real.pi-z := by norm_num [sectorAngle]; ring
    rw [h,Real.cos_pi_sub,Real.sin_pi_sub]; rfl
  · have h : sectorAngle 4 z = z+Real.pi := by norm_num [sectorAngle]; ring
    rw [h,Real.cos_add_pi,Real.sin_add_pi]; rfl
  · have h : sectorAngle 5 z = (Real.pi-z)+Real.pi/2 := by norm_num [sectorAngle]; ring
    rw [h,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,Real.cos_pi_sub,Real.sin_pi_sub]; rfl
  · have h : sectorAngle 6 z = (z+Real.pi)+Real.pi/2 := by norm_num [sectorAngle]; ring
    rw [h,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,Real.cos_add_pi,Real.sin_add_pi,neg_neg]; rfl
  · have h : sectorAngle 7 z = 2*Real.pi-z := by norm_num [sectorAngle]; ring
    rw [h,Real.cos_two_pi_sub,Real.sin_two_pi_sub]; rfl
  · have h : sectorAngle 8 z = z+2*Real.pi := by norm_num [sectorAngle]; ring
    rw [h,Real.cos_add_two_pi,Real.sin_add_two_pi]; rfl

def baseIndex (O j : ℕ) : ℕ :=
  if (j/O) % 2=0 then j % O else O-j % O

theorem baseIndex_le {O j : ℕ} (hO : 0<O) : baseIndex O j ≤ O := by
  unfold baseIndex
  split
  · exact (Nat.mod_lt _ hO).le
  · omega

theorem sector_le_eight {O j : ℕ} (hO : 0<O) (hj : j≤8*O) : j/O ≤ 8 := by
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hO).mpr
  omega

theorem gridPhase_eq_sector {O j : ℕ} (hO : 0<O) :
    FP.gridPhase (8*O) j = sectorAngle (j/O) (FP.gridPhase (8*O) (baseIndex O j)) := by
  have hO' : (O:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hO)
  have hdiv := Nat.mod_add_div j O
  have hd : (j:ℝ) = (j % O:ℕ)+(O:ℝ)*(j/O:ℕ) := by exact_mod_cast hdiv.symm
  unfold sectorAngle baseIndex
  by_cases h : (j/O) % 2=0
  · simp only [h,ite_true]
    unfold FP.gridPhase
    push_cast
    rw [hd]
    field_simp
    ring
  · simp only [h,ite_false]
    unfold FP.gridPhase
    push_cast [Nat.cast_sub (Nat.mod_lt j hO).le]
    rw [hd]
    field_simp
    ring

abbrev Bounds := (ℚ × ℚ)
def fits (I : Bounds) (x : ℝ) : Prop := ((I.1:ℚ):ℝ) ≤ x ∧ x ≤ ((I.2:ℚ):ℝ)
def negB (I : Bounds) : Bounds := (-I.2,-I.1)

theorem fits_neg {I : Bounds} {x : ℝ} (h : fits I x) : fits (negB I) (-x) := by
  unfold fits negB at *
  dsimp only at *
  push_cast
  exact ⟨neg_le_neg h.2,neg_le_neg h.1⟩

theorem fits_route (k : ℕ) (hk : k≤8) (C S : Bounds) (c s : ℝ)
    (hc : fits C c) (hs : fits S s) :
    fits (route negB k C S).1 (route Neg.neg k c s).1 ∧
      fits (route negB k C S).2 (route Neg.neg k c s).2 := by
  have he : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
  rcases he with e | e | e | e | e | e | e | e | e <;> subst k <;> simp only [route]
  · exact ⟨hc,hs⟩
  · exact ⟨hs,hc⟩
  · exact ⟨fits_neg hs,hc⟩
  · exact ⟨fits_neg hc,hs⟩
  · exact ⟨fits_neg hc,fits_neg hs⟩
  · exact ⟨fits_neg hs,fits_neg hc⟩
  · exact ⟨hs,fits_neg hc⟩
  · exact ⟨hc,fits_neg hs⟩
  · exact ⟨hc,hs⟩

def baseBounds (O j : ℕ) : Bounds × Bounds :=
  let lo := FP.fixedTrigGridLo (8*O) j
  let hi := FP.fixedTrigGridHi (8*O) j
  ((lo.1,hi.1),(lo.2,hi.2))

def gridBounds (O j : ℕ) : Bounds × Bounds :=
  let b := baseBounds O (baseIndex O j)
  route negB (j/O) b.1 b.2

theorem gridBounds_sound {O j : ℕ} (hO : 0<O) (hj : j≤8*O) :
    fits (gridBounds O j).1 (Real.cos (FP.gridPhase (8*O) j)) ∧
    fits (gridBounds O j).2 (Real.sin (FP.gridPhase (8*O) j)) := by
  have hb := baseIndex_le (j:=j) hO
  obtain ⟨hc, hc', hs, hs'⟩ := FP.fixedTrigGrid_sound
    (show 0<8*O by positivity) (show baseIndex O j≤8*O by omega)
  have hout := fits_route (j/O) (sector_le_eight hO hj) (baseBounds O (baseIndex O j)).1
    (baseBounds O (baseIndex O j)).2 (Real.cos (FP.gridPhase (8*O) (baseIndex O j)))
    (Real.sin (FP.gridPhase (8*O) (baseIndex O j))) ⟨hc,hc'⟩ ⟨hs,hs'⟩
  rw [gridPhase_eq_sector hO]
  have hr := trig_sector (j/O) (sector_le_eight hO hj) (FP.gridPhase (8*O) (baseIndex O j))
  rw [← hr] at hout
  exact hout


def gridBoundsUsing (O : ℕ) (T : ℕ → Bounds × Bounds) (j : ℕ) : Bounds × Bounds :=
  let b := T (baseIndex O j)
  route negB (j/O) b.1 b.2

theorem gridBoundsUsing_eq {O j : ℕ} (hO : 0<O) {T : ℕ → Bounds × Bounds}
    (hT : ∀ j≤O, T j = baseBounds O j) :
    gridBoundsUsing O T j = gridBounds O j := by
  unfold gridBoundsUsing gridBounds
  rw [hT _ (baseIndex_le hO)]

def projectionLo (p q : ℚ) (b : Bounds × Bounds) : ℚ :=
  FP.intervalProductLo p b.1.1 b.1.2 + FP.intervalProductLo q b.2.1 b.2.2

def projectionHi (p q : ℚ) (b : Bounds × Bounds) : ℚ :=
  FP.intervalProductHi p b.1.1 b.1.2 + FP.intervalProductHi q b.2.1 b.2.2

private theorem product_sound (p l u : ℚ) {x : ℝ}
    (hl : (l:ℝ) ≤ x) (hu : x ≤ (u:ℝ)) :
    (FP.intervalProductLo p l u:ℝ) ≤ (p:ℝ)*x ∧ (p:ℝ)*x ≤ (FP.intervalProductHi p l u:ℝ) := by
  unfold FP.intervalProductLo FP.intervalProductHi
  by_cases hp : 0 ≤ p
  · have h : (0:ℝ) ≤ p := by exact_mod_cast hp
    simp only [hp,ite_true,Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left hl h,mul_le_mul_of_nonneg_left hu h⟩
  · have h : (p:ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hp
    simp only [hp,ite_false,Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left hu h,mul_le_mul_of_nonpos_left hl h⟩

theorem projection_sound (p q : ℚ) {b : Bounds × Bounds} {x : ℝ}
    (hc : fits b.1 (Real.cos x)) (hs : fits b.2 (Real.sin x)) :
    (projectionLo p q b:ℝ) ≤ FP.dirProj (p:ℝ) (q:ℝ) x ∧
      FP.dirProj (p:ℝ) (q:ℝ) x ≤ (projectionHi p q b:ℝ) := by
  have h1 := product_sound p _ _ hc.1 hc.2
  have h2 := product_sound q _ _ hs.1 hs.2
  unfold FP.dirProj projectionLo projectionHi
  push_cast
  exact ⟨add_le_add h1.1 h2.1, add_le_add h1.2 h2.2⟩

def octantCapUsing (p q : ℚ) (O : ℕ) (T : ℕ → Bounds × Bounds) (j : ℕ) : ℚ :=
  let a := gridBoundsUsing O T j
  let b := gridBoundsUsing O T (j+1)
  FP.directionCellCap (projectionHi p q a) (projectionHi p q b)
    (projectionLo q (-p) a) (projectionHi q (-p) a)
    (projectionLo q (-p) b) (projectionHi q (-p) b)

theorem octantCapUsing_sound (p q : ℚ) (hpq : (p:ℝ)^2+(q:ℝ)^2=1)
    {O j : ℕ} (hO : 0<O) (hj : j < 8*O) {T : ℕ → Bounds × Bounds}
    (hT : ∀ j≤O, T j = baseBounds O j)
    {x : ℝ} (hl : FP.gridPhase (8*O) j ≤ x) (hu : x ≤ FP.gridPhase (8*O) (j+1)) :
    FP.dirProj (p:ℝ) (q:ℝ) x ≤ (octantCapUsing p q O T j:ℝ) := by
  have hN : 2 < 8*O := by omega
  have hN' : (2:ℝ)<(8*O:ℕ) := by exact_mod_cast hN
  have he : FP.gridPhase (8*O) (j+1)-FP.gridPhase (8*O) j =
      2*Real.pi/((8*O:ℕ):ℝ) := by
    unfold FP.gridPhase
    push_cast
    ring
  have hpos : 0 < FP.gridPhase (8*O) (j+1)-FP.gridPhase (8*O) j := by rw [he]; positivity
  have hsmall : FP.gridPhase (8*O) (j+1)-FP.gridPhase (8*O) j < Real.pi := by
    rw [he,div_lt_iff₀ (by positivity)]
    simpa only [mul_comm Real.pi] using mul_lt_mul_of_pos_left hN' Real.pi_pos
  obtain ⟨haC,haS⟩ := gridBounds_sound hO hj.le
  obtain ⟨hbC,hbS⟩ := gridBounds_sound hO (Nat.succ_le_of_lt hj)
  have h1 := (projection_sound p q haC haS).2
  have h2 := (projection_sound p q hbC hbS).2
  have h3 := projection_sound q (-p) haC haS
  have h4 := projection_sound q (-p) hbC hbS
  push_cast at h3 h4
  unfold octantCapUsing
  rw [gridBoundsUsing_eq hO hT,gridBoundsUsing_eq hO hT]
  exact FP.directionCellCap_sound hpq (sub_pos.mp hpos) hsmall hl hu _ _ _ _ _ _
    h1 h2 h3.1 h3.2 h4.1 h4.2

def octantWeightUsing (p q t : ℚ) (O : ℕ) (T : ℕ → Bounds × Bounds) (j : ℕ) : ℕ :=
  FP.fixedWeightNat t (octantCapUsing p q O T j)

theorem octantWeightUsing_sound (p q : ℚ) (hpq : (p:ℝ)^2+(q:ℝ)^2=1)
    {t : ℚ} (ht0 : 0≤t) (ht1 : t≤16)
    {O j : ℕ} (hO : 0<O) (hj : j < 8*O) {T : ℕ → Bounds × Bounds}
    (hT : ∀ j≤O, T j = baseBounds O j)
    {x : ℝ} (hl : FP.gridPhase (8*O) j ≤ x) (hu : x ≤ FP.gridPhase (8*O) (j+1)) :
    Real.exp ((t:ℝ)*FP.dirProj (p:ℝ) (q:ℝ) x)/2 ≤
      (octantWeightUsing p q t O T j:ℝ)/FP.compactScale :=
  FP.fixedWeightNat_sound (octantCapUsing_sound p q hpq hO hj hT hl hu)
    ((abs_le.mp (FP.dirProj_abs hpq x)).2) ht0 ht1

end GBLinnikGateFree.Octant
