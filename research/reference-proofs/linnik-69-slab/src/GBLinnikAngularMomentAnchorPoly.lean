import GBLinnikAngularMomentQCharge
open Finset Real
namespace GBLinnikAngularFiniteRadii
open GBLinnikMajorAnalyticCompactGeometryPull

def orderM (d : ℕ) : ℕ := if d≤8 then 4 else if d=9 then 3 else 2

def anchorMomentsQ (d : ℕ) (c t : ℚ) : ℚ × ℚ × ℚ :=
  if d≤8 then (c^4+10*c^3*t, (2/5)*c^3*t+6*c^2*t^2+10*c*t^3,(2/5)*c*t^3+t^4)
  else if d=9 then ((5/2)*c^3,(1/10)*c^3+3*c^2*t+(15/2)*c*t^2,(3/10)*c*t^2+t^3)
  else (0,c^2+5*c*t,c*t/5+t^2)

theorem anchorMoments_sound (d : ℕ) (r : ℝ) (c t : ℚ) (hc : 0<c) (ht : 0≤t) :
    ((c:ℝ)*r+(t:ℝ))^orderM d ≤ evalMoments (anchorMomentsQ d c t) r := by
  have hc' : 0<(c:ℝ) := by exact_mod_cast hc
  have h := mul_le_mul_of_nonneg_left (moment_power d r (t/c) (div_nonneg ht hc.le))
    (pow_nonneg hc'.le (orderM d))
  have hv : ((c:ℝ)*r+(t:ℝ))^orderM d =
      (c:ℝ)^orderM d*(r+((t/c:ℚ):ℝ))^orderM d := by
    rw [←mul_pow]
    congr 1
    push_cast
    field_simp
  rw [hv]
  apply h.trans
  apply le_of_eq
  unfold anchorMomentsQ evalMoments momentsQ orderM
  split_ifs <;> push_cast <;> field_simp <;> ring

theorem annular_pow_bound (d : ℕ) (r s t : ℝ) (hd : d≤10)
    (hr : 0≤r) (hs : 0≤s) (ht : 0≤t) :
    annularEnvelope d r s t ≤ (r+t)^orderM d := by
  have hm : orderM d≤12-d := by unfold orderM; split_ifs <;> omega
  let A := min 1 (r+t)
  let B := min 1 (5/4*(s+t))
  have hA : 0≤A := le_min (by norm_num) (by positivity)
  have hB : 0≤B := le_min (by norm_num) (by positivity)
  have hA₁ : A≤1 := min_le_left _ _
  have hB₁ : B≤1 := min_le_left _ _
  calc
    _ = A^(12-d)*B^d := rfl
    _ ≤ A^(12-d)*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hB hB₁) (pow_nonneg hA _)
    _ = A^(12-d) := mul_one _
    _ ≤ A^orderM d := pow_le_pow_of_le_one hA hA₁ hm
    _ ≤ (r+t)^orderM d := pow_le_pow_left₀ hA (min_le_right _ _) _

def anchorLump (d : ℕ) (c x δ : ℚ) : ℚ × ℚ × ℚ :=
  let p := anchorMomentsQ d c (x+δ)
  let q := anchorMomentsQ d c (x+2*δ)
  let r := anchorMomentsQ d c (x+3*δ)
  (p.1+0.123*q.1+0.00173*r.1, p.2.1+0.123*q.2.1+0.00173*r.2.1,
    p.2.2+0.123*q.2.2+0.00173*r.2.2+0.000162)

theorem anchorLump_sound (d : ℕ) (r s z : ℝ) (c x δ : ℚ)
    (hd : d≤10) (hr : 0≤r) (hs : 0≤s) (hc : 0<c) (hx : 0≤x) (hδ : 0≤δ)
    (hle : r≤(c:ℝ)*z+(x:ℝ)) : exceptionalEnvelope d r s δ ≤ evalMoments (anchorLump d c x δ) z := by
  have hδr : 0≤(δ:ℝ) := Rat.cast_nonneg.mpr hδ
  have hadd (a : ℚ) (ha : 0≤a) :
      annularEnvelope d r s (a:ℝ) ≤ evalMoments (anchorMomentsQ d c (x+a)) z := by
    have har : 0≤(a:ℝ) := Rat.cast_nonneg.mpr ha
    apply (annular_pow_bound d r s a hd hr hs har).trans
    apply le_trans _ (anchorMoments_sound d z c (x+a) hc (by positivity))
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  have h1 := hadd δ hδ
  have h2 := hadd (2*δ) (by positivity)
  have h3 := hadd (3*δ) (by positivity)
  push_cast at h2 h3
  have hb0 := annular_nonneg d r s (2*(δ:ℝ)) hr hs (by positivity)
  have hc0 := annular_nonneg d r s (3*(δ:ℝ)) hr hs (by positivity)
  have hb' := mul_le_mul mass2_cap h2 hb0 (by norm_num : (0:ℝ)≤0.123)
  have hc' := mul_le_mul mass3_cap h3 hc0 (by norm_num : (0:ℝ)≤0.00173)
  unfold exceptionalEnvelope
  have he : evalMoments (anchorLump d c x δ) z =
      evalMoments (anchorMomentsQ d c (x+δ)) z + 0.123*evalMoments (anchorMomentsQ d c (x+2*δ)) z +
        0.00173*evalMoments (anchorMomentsQ d c (x+3*δ)) z + 0.000162 := by
    unfold evalMoments anchorLump
    dsimp only
    push_cast
    norm_num
    ring
  rw [he]
  linarith [mass4_cap]

end GBLinnikAngularFiniteRadii
#print axioms GBLinnikAngularFiniteRadii.anchorLump_sound
