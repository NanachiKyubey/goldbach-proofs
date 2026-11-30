import GBLinnikCombined

namespace GBLinnikPolyTaylor
open GBLinnikFourier

theorem pow_first {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖z^n-1‖ ≤ n*‖z-1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : z^(n+1)-1 = z*(z^n-1)+(z-1) := by rw [pow_succ]; ring
    rw [he]
    have h1 := norm_add_le (z*(z^n-1)) (z-1)
    have h2 : ‖z*(z^n-1)‖ ≤ ‖z^n-1‖ := by
      rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_right hz (norm_nonneg (z^n-1))
    push_cast
    nlinarith only [h1,h2,ih]

theorem pow_second {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖z^n-1-(n:ℂ)*(z-1)‖ ≤ (n:ℝ)*((n:ℝ)-1)/2 * ‖z-1‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : z^(n+1)-1-(↑(n+1:ℕ):ℂ)*(z-1) =
        z*(z^n-1-(n:ℂ)*(z-1)) + (n:ℂ)*(z-1)^2 := by
      rw [pow_succ]
      push_cast
      ring
    change ‖z^(n+1)-1-(↑(n+1:ℕ):ℂ)*(z-1)‖ ≤ _ 
    rw [he]
    have h₁ := norm_add_le (z*(z^n-1-(n:ℂ)*(z-1))) ((n:ℂ)*(z-1)^2)
    have h₂ : ‖z*(z^n-1-(n:ℂ)*(z-1))‖ ≤ ‖z^n-1-(n:ℂ)*(z-1)‖ := by
      rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    have h₃ : ‖(n:ℂ)*(z-1)^2‖ = (n:ℝ)*‖z-1‖^2 := by simp [norm_mul,norm_pow]
    push_cast
    nlinarith only [h₁,h₂,h₃,ih]

theorem two_variable_taylor {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (a b : ℕ) :
    ‖x^a*y^b-1-(a:ℂ)*(x-1)-(b:ℂ)*(y-1)‖ ≤
      ((a:ℝ)*((a:ℝ)-1)/2)*‖x-1‖^2 + ((b:ℝ)*((b:ℝ)-1)/2)*‖y-1‖^2 +
      ((a:ℝ)*‖x-1‖)*((b:ℝ)*‖y-1‖) := by
  have he : x^a*y^b-1-(a:ℂ)*(x-1)-(b:ℂ)*(y-1) =
      (x^a-1-(a:ℂ)*(x-1))+(y^b-1-(b:ℂ)*(y-1))+(x^a-1)*(y^b-1) := by ring
  have hmul : ‖(x^a-1)*(y^b-1)‖ ≤ ((a:ℝ)*‖x-1‖)*((b:ℝ)*‖y-1‖) := by
    rw [norm_mul]
    exact mul_le_mul (pow_first hx a) (pow_first hy b) (norm_nonneg _) (by positivity)
  rw [he]
  apply (norm_add_le _ _).trans
  exact add_le_add ((norm_add_le _ _).trans (add_le_add (pow_second hx a) (pow_second hy b))) hmul

noncomputable def slope (d : ℕ) : ℝ := ((12-d:ℕ):ℝ)+(5/4:ℝ)*d
noncomputable def curvature (d : ℕ) : ℝ :=
  let a : ℝ := (12-d:ℕ)
  let b : ℝ := d
  a*(a-1)/2 + b*(b-1)/2*(5/4)^2 + (5/4)*a*b

theorem slope_nonneg (d : ℕ) : 0 ≤ slope d := by unfold slope; positivity

theorem curvature_nonneg (d : ℕ) : 0 ≤ curvature d := by
  unfold curvature
  dsimp only
  have h (n : ℕ) : 0 ≤ (n:ℝ)*((n:ℝ)-1)/2 := by
    by_cases hz : n=0
    · simp [hz]
    · have hp : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
      exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
  have ha := h (12-d)
  have hb := h d
  positivity

theorem poly_taylor {z : ℂ} (hz : ‖z‖ ≤ 1) (hdisk : ‖(z-1/5)/(4/5)‖ ≤ 1) (d : ℕ) :
    ‖shiftedPolynomial d z - 1 - (slope d:ℂ)*(z-1)‖ ≤ curvature d * ‖z-1‖^2 := by
  let y : ℂ := (z-1/5)/(4/5)
  let a : ℕ := 12-d
  have hy : y-1 = (5/4:ℂ)*(z-1) := by
    dsimp [y]
    ring
  have hn : ‖y-1‖ = (5/4:ℝ)*‖z-1‖ := by rw [hy, norm_mul]; norm_num
  have ht := two_variable_taylor hz hdisk a d
  change ‖z^a*y^d-1-(a:ℂ)*(z-1)-(d:ℂ)*(y-1)‖ ≤ _ at ht
  have hLeft : shiftedPolynomial d z-1-(slope d:ℂ)*(z-1) =
      z^a*y^d-1-(a:ℂ)*(z-1)-(d:ℂ)*(y-1) := by
    change z^a*y^d-1-(slope d:ℂ)*(z-1) = _
    rw [hy]
    unfold slope
    change _ - ((↑((a:ℝ)+(5/4:ℝ)*d)):ℂ)*(z-1) = _
    push_cast
    ring
  rw [hn] at ht
  rw [hLeft]
  unfold curvature
  exact ht.trans_eq (by dsimp [a]; ring)

theorem poly_loss {z : ℂ} (hz : ‖z‖ ≤ 1) (hdisk : ‖(z-1/5)/(4/5)‖ ≤ 1) (d : ℕ) :
    1 - (shiftedPolynomial d z).re ≤ slope d * (1-z.re) + curvature d * ‖z-1‖^2 := by
  have hh := (abs_le.mp ((Complex.abs_re_le_norm _).trans (poly_taylor hz hdisk d))).1
  simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hh
  nlinarith only [hh]

end GBLinnikPolyTaylor
#print axioms GBLinnikPolyTaylor.two_variable_taylor
#print axioms GBLinnikPolyTaylor.poly_loss
