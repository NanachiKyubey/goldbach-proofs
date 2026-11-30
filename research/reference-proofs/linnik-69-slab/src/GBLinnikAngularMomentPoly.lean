import GBLinnikAngularFiniteEnvelope
open Finset Real
namespace GBLinnikAngularFiniteRadii
open GBLinnikMajorAnalyticCompactGeometryPull

/-- Coefficients of r^4,r²,1 for the 4,3,2-power upper envelopes. -/
def momentsQ (d : ℕ) (t : ℚ) : ℚ × ℚ × ℚ :=
  if d≤8 then (1+10*t, (2/5)*t+6*t^2+10*t^3,(2/5)*t^3+t^4)
  else if d=9 then (5/2,1/10+3*t+(15/2)*t^2,(3/10)*t^2+t^3)
  else (0,1+5*t,t/5+t^2)

noncomputable def evalMoments (p : ℚ × ℚ × ℚ) (r : ℝ) : ℝ :=
  (p.1:ℝ)*r^4+(p.2.1:ℝ)*r^2+p.2.2

private theorem lin_upper (r : ℝ) : r ≤ (5/2)*r^2+1/10 := by nlinarith [sq_nonneg (r-1/5)]
private theorem cube_upper (r : ℝ) : r^3 ≤ (5/2)*r^4+(1/10)*r^2 := by
  nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg (r-1/5))]

theorem moment_power (d : ℕ) (r : ℝ) (t : ℚ) (ht : 0≤t) :
    (r+(t:ℝ))^(if d≤8 then 4 else if d=9 then 3 else 2) ≤ evalMoments (momentsQ d t) r := by
  have ht' : 0≤(t:ℝ) := Rat.cast_nonneg.mpr ht
  unfold evalMoments momentsQ
  split_ifs with hd he <;> push_cast
  · calc
      _ = r^4+4*(t:ℝ)*r^3+6*(t:ℝ)^2*r^2+4*(t:ℝ)^3*r+(t:ℝ)^4 := by ring
      _ ≤ r^4+4*(t:ℝ)*((5/2)*r^4+(1/10)*r^2)+6*(t:ℝ)^2*r^2+
          4*(t:ℝ)^3*((5/2)*r^2+1/10)+(t:ℝ)^4 := by
        have h1 := mul_le_mul_of_nonneg_left (cube_upper r) (show 0≤4*(t:ℝ) by positivity)
        have h2 := mul_le_mul_of_nonneg_left (lin_upper r) (show 0≤4*(t:ℝ)^3 by positivity)
        linarith
      _ = _ := by ring
  · calc
      _ = r^3+3*(t:ℝ)*r^2+3*(t:ℝ)^2*r+(t:ℝ)^3 := by ring
      _ ≤ ((5/2)*r^4+(1/10)*r^2)+3*(t:ℝ)*r^2+
          3*(t:ℝ)^2*((5/2)*r^2+1/10)+(t:ℝ)^3 := by
        have h2 := mul_le_mul_of_nonneg_left (lin_upper r) (show 0≤3*(t:ℝ)^2 by positivity)
        linarith [cube_upper r]
      _ = _ := by ring
  · calc
      _ = r^2+2*(t:ℝ)*r+(t:ℝ)^2 := by ring
      _ ≤ r^2+2*(t:ℝ)*((5/2)*r^2+1/10)+(t:ℝ)^2 := by
        have h2 := mul_le_mul_of_nonneg_left (lin_upper r) (show 0≤2*(t:ℝ) by positivity)
        linarith
      _ = _ := by ring

theorem annular_moments (d : ℕ) (r s : ℝ) (δ : ℚ) (hd : d≤10)
    (hr : 0≤r) (hs : 0≤s) (hδ : 0≤δ) :
    annularEnvelope d r s δ ≤ evalMoments (momentsQ d δ) r := by
  let m := if d≤8 then 4 else if d=9 then 3 else 2
  have hm : m≤12-d := by unfold m; split_ifs <;> omega
  let A := min 1 (r+(δ:ℝ))
  let B := min 1 (5/4*(s+(δ:ℝ)))
  have hδr : 0≤(δ:ℝ) := Rat.cast_nonneg.mpr hδ
  have hA : 0≤A := le_min (by norm_num) (by positivity)
  have hB : 0≤B := le_min (by norm_num) (by positivity)
  have hA₁ : A≤1 := min_le_left _ _
  have hB₁ : B≤1 := min_le_left _ _
  calc
    _ = A^(12-d)*B^d := rfl
    _ ≤ A^(12-d)*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hB hB₁) (pow_nonneg hA _)
    _ = A^(12-d) := mul_one _
    _ ≤ A^m := pow_le_pow_of_le_one hA hA₁ hm
    _ ≤ (r+(δ:ℝ))^m := pow_le_pow_left₀ hA (min_le_right _ _) _
    _ ≤ _ := moment_power d r δ hδ

def lump (d : ℕ) (δ : ℚ) : ℚ × ℚ × ℚ :=
  let p := momentsQ d δ
  let q := momentsQ d (2*δ)
  let r := momentsQ d (3*δ)
  (p.1+0.123*q.1+0.00173*r.1, p.2.1+0.123*q.2.1+0.00173*r.2.1,
    p.2.2+0.123*q.2.2+0.00173*r.2.2+0.000162)

theorem lump_sound (d : ℕ) (r s : ℝ) (δ : ℚ)
    (hd : d≤10) (hr : 0≤r) (hs : 0≤s) (hδ : 0≤δ) :
    exceptionalEnvelope d r s δ ≤ evalMoments (lump d δ) r := by
  have hδr : 0≤(δ:ℝ) := Rat.cast_nonneg.mpr hδ
  have h1 := annular_moments d r s δ hd hr hs hδ
  have h2 := annular_moments d r s (2*δ) hd hr hs (by positivity)
  have h3 := annular_moments d r s (3*δ) hd hr hs (by positivity)
  push_cast at h2 h3
  have hb0 := annular_nonneg d r s (2*(δ:ℝ)) hr hs (by positivity)
  have hc0 := annular_nonneg d r s (3*(δ:ℝ)) hr hs (by positivity)
  have hb' := mul_le_mul mass2_cap h2 hb0 (by norm_num : (0:ℝ)≤0.123)
  have hc' := mul_le_mul mass3_cap h3 hc0 (by norm_num : (0:ℝ)≤0.00173)
  unfold exceptionalEnvelope
  have he : evalMoments (lump d δ) r =
      evalMoments (momentsQ d δ) r + 0.123*evalMoments (momentsQ d (2*δ)) r +
        0.00173*evalMoments (momentsQ d (3*δ)) r + 0.000162 := by
    unfold evalMoments lump
    dsimp only
    push_cast
    norm_num
    ring
  rw [he]
  linarith [mass4_cap]

end GBLinnikAngularFiniteRadii
#print axioms GBLinnikAngularFiniteRadii.lump_sound
