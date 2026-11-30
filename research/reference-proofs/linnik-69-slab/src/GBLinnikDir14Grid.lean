import GBLinnikPureDir7FP
namespace GBLinnikDir14
open GBLinnikPureDir7.FP

noncomputable def energy (w e c : ℝ) : ℝ := w/2-(2*w/3)*(c+1/2)^2+e*c
def energyQ (w e c : ℚ) : ℚ := w/2-(2*w/3)*(c+1/2)^2+e*c

def quadCap (w e lo hi : ℚ) : ℚ :=
  if w=0 then max (e*lo) (e*hi)
  else energyQ w e (max lo (min hi (3*e/(4*w)-1/2)))

theorem clamp_sq {l u h x : ℝ} (hl : l≤x) (hu : x≤u) :
    (max l (min u h)-h)^2≤(x-h)^2 := by
  by_cases hleft : h≤l
  · rw [min_eq_right (hleft.trans (hl.trans hu)),max_eq_left hleft]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0≤x+l-2*h by linarith)]
  · by_cases hright : u≤h
    · rw [min_eq_left hright,max_eq_right (hl.trans hu)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0≤2*h-u-x by linarith)]
    · rw [min_eq_right (le_of_not_ge hright),max_eq_right (le_of_not_ge hleft)]
      nlinarith [sq_nonneg (x-h)]

theorem quadCap_sound {w e l u : ℚ} (hw : 0≤w) {x : ℝ}
    (hl : (l:ℝ)≤x) (hu : x≤(u:ℝ)) :
    energy (w:ℝ) (e:ℝ) x ≤ (quadCap w e l u:ℝ) := by
  unfold quadCap
  by_cases h0 : w=0
  · subst w
    simp [energy]
    by_cases he : 0≤(e:ℝ)
    · exact Or.inr (mul_le_mul_of_nonneg_left hu he)
    · exact Or.inl (mul_le_mul_of_nonpos_left hl (le_of_not_ge he))
  · rw [ite_eq_right h0]
    unfold energyQ
    push_cast
    let h : ℝ := 3*(e:ℝ)/(4*(w:ℝ))-1/2
    let y : ℝ := max (l:ℝ) (min (u:ℝ) h)
    change energy (w:ℝ) (e:ℝ) x ≤ (w:ℝ)/2-2*(w:ℝ)/3*(y+1/2)^2+(e:ℝ)*y
    have hwr : (w:ℝ)≠0 := by exact_mod_cast h0
    have hw0 : 0≤(w:ℝ) := by exact_mod_cast hw
    have he : (4*(w:ℝ)/3)*(h+1/2) = (e:ℝ) := by
      unfold h
      field_simp
      ring
    have hg := mul_le_mul_of_nonneg_left (clamp_sq (h:=h) hl hu) (show 0≤2*(w:ℝ)/3 by positivity)
    change (2*(w:ℝ)/3)*(y-h)^2 ≤ (2*(w:ℝ)/3)*(x-h)^2 at hg
    unfold energy
    have hf := congrArg (fun z : ℝ => z*(y-x)) he
    linear_combination hg + hf

def cosLo (N j : ℕ) : ℚ := -fixedDirectionCap (-1) 0 N j
def cosHi (N j : ℕ) : ℚ := fixedDirectionCap 1 0 N j
def gridWeight (w e t : ℚ) (N j : ℕ) : ℕ :=
  fixedWeightNat t (quadCap w e (cosLo N j) (cosHi N j))

theorem gridWeight_sound (w e t : ℚ) (hw : 0≤w) (hw1 : w≤1) (he : |e|≤1/9)
    (ht : 0≤t) (ht1 : t≤16) {N j : ℕ} (hN : 2<N) (hj : j<N) {x : ℝ}
    (hl : gridPhase N j≤x) (hu : x≤gridPhase N (j+1)) :
    Real.exp ((t:ℝ)*energy w e (Real.cos x))/2 ≤ (gridWeight w e t N j:ℝ)/compactScale := by
  have h₁ := fixedDirectionCap_sound (-1) 0 (by norm_num) hN hj hl hu
  have h₂ := fixedDirectionCap_sound 1 0 (by norm_num) hN hj hl hu
  have hlc : (cosLo N j:ℝ)≤Real.cos x := by
    simp only [cosLo,Rat.cast_neg]
    simp [dirProj] at h₁
    linarith
  have huc : Real.cos x≤(cosHi N j:ℝ) := by
    simpa [cosHi,dirProj] using h₂
  have he0 : |(e:ℝ)|≤(1:ℝ)/9 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr he
    push_cast at h
    exact h
  have hw0' : 0≤(w:ℝ) := by exact_mod_cast hw
  have hw1' : (w:ℝ)≤1 := by exact_mod_cast hw1
  have hpos : 0≤(2*(w:ℝ)/3)*(Real.cos x+1/2)^2 := by positivity
  have hh : (e:ℝ)*Real.cos x ≤ (1:ℝ)/9 := by
    calc
      _ ≤ |(e:ℝ)*Real.cos x| := le_abs_self _
      _ = |(e:ℝ)| * |Real.cos x| := abs_mul _ _
      _ ≤ (1:ℝ)/9*1 := mul_le_mul he0 (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  apply fixedWeightNat_sound (quadCap_sound hw hlc huc) _ ht ht1
  unfold energy
  linarith

#print axioms gridWeight_sound
end GBLinnikDir14
