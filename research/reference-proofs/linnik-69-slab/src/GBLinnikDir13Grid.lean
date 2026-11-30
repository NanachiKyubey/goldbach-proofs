import GBLinnikDir14Grid
import GBLinnikDir13Pure

namespace GBLinnikDir13
open GBLinnikPureDir7.FP

noncomputable section

abbrev p : ℚ := 24/25
abbrev q : ℚ := 7/25

def energy (w e c s : ℝ) : ℝ :=
  GBLinnikDir14.energy ((p:ℝ)*w) ((p:ℝ)*e+(q:ℝ)*w*s) c +
    (q:ℝ)*(w/2-3*e/2)*s

theorem affine_endpoints {a b x : ℝ} (ha : a≤x) (hb : x≤b)
    (c d : ℝ) : c+d*x≤max (c+d*a) (c+d*b) := by
  by_cases g : 0≤d
  · exact (add_le_add_right (mul_le_mul_of_nonneg_left hb g) c).trans (le_max_right _ _)
  · exact (add_le_add_right (mul_le_mul_of_nonpos_left ha (le_of_not_ge g)) c).trans (le_max_left _ _)

theorem energy_grid_le {w e : ℚ} (hw : 0≤w) {c s : ℝ}
    {b : (ℚ×ℚ)×(ℚ×ℚ)}
    (hc0 : (b.1.1:ℝ)≤c) (hc1 : c≤(b.1.2:ℝ))
    (hs0 : (b.2.1:ℝ)≤s) (hs1 : s≤(b.2.2:ℝ)) :
    energy w e c s≤(GBLinnikDir13Pure.boxCap w e b:ℝ) := by
  let W := p*w
  let E := p*e
  let F := q*w
  let H := q*(w/2-3*e/2)
  have hw' : 0≤W := by dsimp [W,p]; positivity
  have he (s' : ℝ) : energy w e c s' =
      GBLinnikDir14.energy W E c + ((F:ℝ)*c+(H:ℝ))*s' := by
    unfold energy GBLinnikDir14.energy
    dsimp [W,E,F,H]
    push_cast
    ring
  have hS : energy w e c s ≤ max (energy w e c b.2.1) (energy w e c b.2.2) := by
    simp_rw [he]
    exact affine_endpoints hs0 hs1 _ _
  have hq (x : ℚ) : energy w e c x ≤
      ((GBLinnikDir13Pure.quad W (E+F*x) b.1.1 b.1.2+H*x:ℚ):ℝ) := by
    have h := GBLinnikDir14.quadCap_sound (e:=E+F*x) hw' hc0 hc1
    have heq : GBLinnikDir13Pure.quad W (E+F*x) b.1.1 b.1.2 =
      GBLinnikDir14.quadCap W (E+F*x) b.1.1 b.1.2 := by rfl
    rw [heq,Rat.cast_add]
    unfold energy
    push_cast [W,E,F,H] at h ⊢
    exact add_le_add h (by rfl)
  refine hS.trans ?_
  unfold GBLinnikDir13Pure.boxCap
  rw [Rat.cast_max]
  exact max_le_max (hq b.2.1) (hq b.2.2)

theorem energy_le_one (w e c s : ℝ) (hw : 0≤w) (hw1 : w≤1) (he : |e|≤1/9)
    (hc : |c|≤1) (hs : |s|≤1) : energy w e c s ≤ 1 := by
  let y := c+1/2
  have hy : |y| ≤ y^2+1/4 := by
    nlinarith only [sq_nonneg (|y|-1/2),sq_abs y]
  have hys : y*s ≤ y^2+1/4 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans (by simpa using hy)
  have hec : e*c≤1/9 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul he hc (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hes : -e*s≤1/9 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_neg]
    exact (mul_le_mul he hs (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have h1 := mul_le_mul_of_nonneg_left hys hw
  have h2 : 0≤w*y^2 := by positivity
  unfold energy GBLinnikDir14.energy
  dsimp [p,q]
  push_cast
  dsimp [y] at h1 h2
  norm_num at h1 h2 ⊢
  nlinarith only [h1,h2,hec,hes,hw1]

theorem trig_mirror (S X n : ℕ) (b : Bool) :
    (GBLinnikDir13Pure.trigBounds S X b n).current=(fixedTrigSum S X b n).current ∧
    (GBLinnikDir13Pure.trigBounds S X b n).c=(fixedTrigSum S X b n).cosHi ∧
    (GBLinnikDir13Pure.trigBounds S X b n).s=(fixedTrigSum S X b n).sinHi := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,c,s⟩ := ih
    have h : decide (n%2=0)=decide (Even n) := by simp [Nat.even_iff]
    simp only [GBLinnikDir13Pure.trigBounds,fixedTrigSum,a,c,s,h]
    exact ⟨rfl,rfl,rfl⟩

theorem exp_mirror (S X n : ℕ) (b : Bool) :
    (GBLinnikDir13Pure.expBounds S X b n).current=(fixedExpSum S X b n).current ∧
    (GBLinnikDir13Pure.expBounds S X b n).upper=(fixedExpSum S X b n).upper := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,c⟩ := ih
    have h : decide (n%2=0)=decide (Even n) := by simp [Nat.even_iff]
    simp only [GBLinnikDir13Pure.expBounds,fixedExpSum,a,c,h]
    exact ⟨rfl,rfl⟩

theorem trigInput_eq (N j : ℕ) :
    GBLinnikDir13Pure.trigInput N j=(fixedTrigGridLo N j,fixedTrigGridHi N j) := by
  unfold GBLinnikDir13Pure.trigInput fixedTrigGridLo fixedTrigGridHi
  simp only [trig_mirror,show GBLinnikDir13Pure.trigScale=fixedScale by rfl,
    show GBLinnikDir13Pure.gridX N j=fixedGridX N j by rfl]

theorem weight_eq (t u : ℚ) : GBLinnikDir13Pure.weight t u=fixedWeightNat t u := by
  have hC : GBLinnikDir13Pure.roundedCap u=compactCapRound u := rfl
  unfold GBLinnikDir13Pure.weight fixedWeightNat fixedExpArg
  rw [hC]
  unfold GBLinnikDir13Pure.expUnits fixedExpUpperUnits
  rw [show GBLinnikDir13Pure.trigScale=fixedScale by rfl]
  dsimp only
  rw [(exp_mirror fixedScale _ 16 _).2]
  rfl

theorem directionCap_eq (N j : ℕ) (a b : ℚ) :
    GBLinnikDir13Pure.directionCap a b (GBLinnikDir13Pure.trigInput N j)
      (GBLinnikDir13Pure.trigInput N (j+1)) = fixedDirectionCap a b N j := by
  rw [trigInput_eq,trigInput_eq]
  rfl

theorem box_sound {N j : ℕ} (hN : 2<N) (hj : j<N) {x : ℝ}
    (hl : gridPhase N j≤x) (hu : x≤gridPhase N (j+1)) :
    let b := GBLinnikDir13Pure.box (GBLinnikDir13Pure.trigInput N j)
      (GBLinnikDir13Pure.trigInput N (j+1))
    ((b.1.1:ℝ)≤Real.cos x ∧ Real.cos x≤(b.1.2:ℝ)) ∧
      ((b.2.1:ℝ)≤Real.sin x ∧ Real.sin x≤(b.2.2:ℝ)) := by
  unfold GBLinnikDir13Pure.box
  dsimp only
  simp only [directionCap_eq,Rat.cast_neg]
  have h0 := fixedDirectionCap_sound (-1) 0 (by norm_num) hN hj hl hu
  have h1 := fixedDirectionCap_sound 1 0 (by norm_num) hN hj hl hu
  have h2 := fixedDirectionCap_sound 0 (-1) (by norm_num) hN hj hl hu
  have h3 := fixedDirectionCap_sound 0 1 (by norm_num) hN hj hl hu
  norm_num [dirProj] at h0 h1 h2 h3
  exact ⟨⟨by linarith only [h0],h1⟩,⟨by linarith only [h2],h3⟩⟩

def gridWeight (t w e : ℚ) (N j : ℕ) : ℕ :=
  let b := GBLinnikDir13Pure.box (GBLinnikDir13Pure.trigInput N j)
    (GBLinnikDir13Pure.trigInput N (j+1))
  GBLinnikDir13Pure.weight t (GBLinnikDir13Pure.boxCap w e b)

theorem gridWeight_sound {t w e : ℚ} (hw : 0≤w) (hw1 : w≤1) (he : |e|≤1/9)
    (ht : 0≤t) (ht1 : t≤16) {N j : ℕ} (hN : 2<N) (hj : j<N) {x : ℝ}
    (hl : gridPhase N j≤x) (hu : x≤gridPhase N (j+1)) :
    Real.exp ((t:ℝ)*energy w e (Real.cos x) (Real.sin x))/2 ≤
      (gridWeight t w e N j:ℝ)/compactScale := by
  obtain ⟨⟨hc0,hc1⟩,⟨hs0,hs1⟩⟩ := box_sound hN hj hl hu
  have hb := energy_grid_le (e:=e) hw hc0 hc1 hs0 hs1
  have hE : |(e:ℝ)|≤1/9 := by
    have hh := (Rat.cast_le (K:=ℝ)).mpr he
    push_cast at hh
    exact hh
  have h1 := energy_le_one w e (Real.cos x) (Real.sin x) (by exact_mod_cast hw)
    (by exact_mod_cast hw1) hE (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
  unfold gridWeight
  rw [weight_eq]
  exact fixedWeightNat_sound hb h1 ht ht1

end
end GBLinnikDir13
