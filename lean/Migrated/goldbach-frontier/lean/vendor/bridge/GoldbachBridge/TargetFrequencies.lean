import GoldbachBridge.ReciprocalAxes

namespace GoldbachBridge.RoughReflection
open Finset

/-- Integer lifts of the target and cofactor phases, after reduction modulo one. -/
def targetLift (U V i j d e : ℤ) : ℤ := d*(i*V+j*U)-e*U*V
def slopeLift (U V i j r s k : ℤ) : ℤ := r*i*V+s*j*U-k*U*V

theorem frequency_determinants (U V i j r s d e k : ℤ) :
    s*targetLift U V i j d e - d*slopeLift U V i j r s k =
      V*((s-r)*d*i + U*(d*k-s*e)) ∧
    d*slopeLift U V i j r s k - r*targetLift U V i j d e =
      U*((s-r)*d*j + V*(r*e-d*k)) := by
  constructor <;> unfold targetLift slopeLift <;> ring

theorem small_multiple_zero {v z : ℤ} (hv : 0 < v) (hd : v ∣ z) (hz : |z| < v) :
    z=0 := by
  obtain ⟨c, rfl⟩ := hd
  rw [abs_mul, abs_of_pos hv] at hz
  by_contra h
  have hc : c ≠ 0 := by intro hc; simp [hc] at h
  have hc' : 1 ≤ |c| := by
    have := abs_pos.mpr hc
    omega
  nlinarith [mul_nonneg hv.le (sub_nonneg.mpr hc')]

/-- A joint rational target arc and a short slope band force both primitive
denominators to divide the same small integer. Shared denominators are permitted. -/
theorem dual_rational_gap {U V i j r s d e k : ℤ} (hu : 0<U) (hv : 0<V)
    (hi : U.gcd i=1) (hj : V.gcd j=1)
    (ha : |s*targetLift U V i j d e - d*slopeLift U V i j r s k| < V)
    (hb : |d*slopeLift U V i j r s k - r*targetLift U V i j d e| < U) :
    U ∣ (s-r)*d ∧ V ∣ (s-r)*d := by
  obtain ⟨a,b⟩ := frequency_determinants U V i j r s d e k
  rw [a] at ha
  rw [b] at hb
  have za := small_multiple_zero hv (dvd_mul_right V _) ha
  have zb := small_multiple_zero hu (dvd_mul_right U _) hb
  have za' := (mul_eq_zero.mp za).resolve_left (ne_of_gt hv)
  have zb' := (mul_eq_zero.mp zb).resolve_left (ne_of_gt hu)
  constructor
  · apply Int.dvd_of_dvd_mul_left_of_gcd_one (c:=i) _ hi
    exact ⟨-(d*k-s*e), by linarith⟩
  · apply Int.dvd_of_dvd_mul_left_of_gcd_one (c:=j) _ hj
    exact ⟨-(r*e-d*k), by linarith⟩

/-- On a fixed branch of the geometric sum endpoint the target frequency has
nonzero slope in the first reduced fraction. -/
theorem boundary_frequency_difference (a b c r s l k : ℝ) :
    ((a+c)-l*(r*a+s*c-k)) - ((b+c)-l*(r*b+s*c-k)) =
      (1-l*r)*(a-b) := by ring

/-- Farey separation in the cross-multiplied form, allowing unequal denominators. -/
theorem rational_spacing {i j U V : ℤ} (hu : 0<U) (hv : 0<V) (hne : i*V≠j*U) :
    (1 : ℚ)/((U : ℚ)*V) ≤ |(i : ℚ)/U - (j : ℚ)/V| := by
  have hg : (1 : ℤ) ≤ |i*V-j*U| := by
    have := abs_pos.mpr (sub_ne_zero.mpr hne)
    omega
  have hg' : (1 : ℚ) ≤ |(i : ℚ)*V-j*U| := by exact_mod_cast hg
  have hp : (0 : ℚ) < U := by exact_mod_cast hu
  have hq : (0 : ℚ) < V := by exact_mod_cast hv
  rw [div_sub_div _ _ hp.ne' hq.ne', abs_div, abs_of_pos (mul_pos hp hq)]
  rw [mul_comm (U : ℚ) (j : ℚ)]
  exact div_le_div_of_nonneg_right hg' (mul_pos hp hq).le

/-- Schur's row bound for a finite symmetric nonnegative majorant. -/
theorem finite_schur {ι : Type*} (I : Finset ι) (G : ι → ι → ℝ) (c : ι → ℝ) (B : ℝ)
    (hpos : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ G i j)
    (hsym : ∀ i ∈ I, ∀ j ∈ I, G i j = G j i)
    (hrow : ∀ i ∈ I, ∑ j ∈ I, G i j ≤ B) :
    ∑ i ∈ I, ∑ j ∈ I, c i*c j*G i j ≤ B * ∑ i ∈ I, (c i)^2 := by
  have hpartial : (∑ i ∈ I, ∑ j ∈ I, (c i)^2*G i j) ≤ B * ∑ i ∈ I, (c i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Finset.mul_sum, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)
  have hs : (∑ i ∈ I, ∑ j ∈ I, (c j)^2*G i j) = ∑ i ∈ I, ∑ j ∈ I, (c i)^2*G i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsym j hj i hi]
  have h : (∑ i ∈ I, ∑ j ∈ I, (2 : ℝ) * (c i*c j*G i j)) ≤
      ∑ i ∈ I, ∑ j ∈ I, ((c i)^2*G i j + (c j)^2*G i j) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    nlinarith [mul_nonneg (sq_nonneg (c i-c j)) (hpos i hi j hj)]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, hs] at h
  simp only [← Finset.mul_sum] at hpartial
  linarith

/-- The phase at a second translated slope, reduced using an independent wrap. -/
theorem two_slope_difference (U V i j r t h k l : ℤ) :
    slopeLift U V i j t (t+h) l - slopeLift U V i j r (r+h) k =
    targetLift U V i j (t-r) (l-k) := by
  unfold slopeLift targetLift
  ring

/-- Parallel pairs of slopes in the short cofactor band must satisfy a common
divisibility condition. No average over the target or the numerators is used. -/
theorem parallel_band_collision {U V i j r t h k l : ℤ} (hu : 0<U) (hv : 0<V)
    (hi : U.gcd i=1) (hj : V.gcd j=1)
    (ha : |(r+h)*slopeLift U V i j t (t+h) l -
      (t+h)*slopeLift U V i j r (r+h) k| < V)
    (hb : |t*slopeLift U V i j r (r+h) k -
      r*slopeLift U V i j t (t+h) l| < U) :
    U ∣ h*(t-r) ∧ V ∣ h*(t-r) := by
  have h₁ : (r+h)*targetLift U V i j (t-r) (l-k) -
        (t-r)*slopeLift U V i j r (r+h) k =
      (r+h)*slopeLift U V i j t (t+h) l - (t+h)*slopeLift U V i j r (r+h) k := by
    rw [← two_slope_difference]; ring
  have h₂ : (t-r)*slopeLift U V i j r (r+h) k -
        r*targetLift U V i j (t-r) (l-k) =
      t*slopeLift U V i j r (r+h) k - r*slopeLift U V i j t (t+h) l := by
    rw [← two_slope_difference]; ring
  have hz := dual_rational_gap hu hv hi hj (h₁ ▸ ha) (h₂ ▸ hb)
  simpa using hz

/-- Exact complex Gram identity before the row majorant is applied. -/
theorem complex_gram_sum {ι κ : Type*} (I : Finset ι) (T : Finset κ)
    (E : ι → κ → ℂ) (c : ι → ℂ) :
    ((∑ t ∈ T, ‖∑ i ∈ I, c i * E i t‖^2 : ℝ) : ℂ) =
    ∑ i ∈ I, ∑ j ∈ I, c i * star (c j) * ∑ t ∈ T, E i t * star (E j t) := by
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro t _
  change _ = c j * star (c i) * (E j t * star (E i t))
  change c j * E j t * (star (c i) * star (E i t)) = _
  ring

/-- A finite complex large sieve with a symmetric absolute Gram majorant.
The local density and geometric progression estimates only enter through B. -/
theorem complex_row_large_sieve {ι κ : Type*} (I : Finset ι) (T : Finset κ)
    (E : ι → κ → ℂ) (c : ι → ℂ) (G : ι → ι → ℝ) (B : ℝ)
    (hG : ∀ i ∈ I, ∀ j ∈ I, ‖∑ t ∈ T, E i t*star (E j t)‖ ≤ G i j)
    (hsym : ∀ i ∈ I, ∀ j ∈ I, G i j = G j i)
    (hrow : ∀ i ∈ I, ∑ j ∈ I, G i j ≤ B) :
    ∑ t ∈ T, ‖∑ i ∈ I, c i*E i t‖^2 ≤ B*∑ i ∈ I, ‖c i‖^2 := by
  have hn : 0 ≤ ∑ t ∈ T, ‖∑ i ∈ I, c i*E i t‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    _ = ‖((∑ t ∈ T, ‖∑ i ∈ I, c i*E i t‖^2 : ℝ) : ℂ)‖ :=
      (Complex.norm_of_nonneg hn).symm
    _ = _ := congrArg (fun z : ℂ => ‖z‖) (complex_gram_sum I T E c)
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, ‖c i‖*‖c j‖*G i j := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i hi
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j hj
      simp only [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (hG i hi j hj) (by positivity)
    _ ≤ _ := finite_schur I G (fun i => ‖c i‖) B
      (fun i hi j hj => (norm_nonneg _).trans (hG i hi j hj)) hsym hrow

/-- The two-slope map is injective over any field away from its determinant. -/
theorem independent_slopes_injective {F : Type*} [Field F] (r s t v : F)
    (hne : r*v-s*t≠0) :
    Function.Injective (fun z : F × F => (r*z.1+s*z.2, t*z.1+v*z.2)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have h₁ : r*a+s*b=r*c+s*d := congrArg Prod.fst h
  have h₂ : t*a+v*b=t*c+v*d := congrArg Prod.snd h
  have hx : (r*v-s*t)*(a-c)=0 := by linear_combination v*h₁ - s*h₂
  have hy : (r*v-s*t)*(b-d)=0 := by linear_combination r*h₂ - t*h₁
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hne))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hne))

/-- On a prime grid every simultaneous hit injects into the product of the two
narrow residue bands. This is the counting step for pointwise overlap removal. -/
theorem simultaneous_band_count {F : Type*} [Field F] [DecidableEq F]
    (r s t v : F) (hne : r*v-s*t≠0) (points : Finset (F × F)) (A B : Finset F)
    (hb : ∀ z ∈ points, r*z.1+s*z.2 ∈ A ∧ t*z.1+v*z.2 ∈ B) :
    points.card ≤ A.card * B.card := by
  rw [← Finset.card_product]
  exact Finset.card_le_card_of_injOn
    (fun z : F × F => (r*z.1+s*z.2, t*z.1+v*z.2))
    (fun z hz => Finset.mem_product.mpr (hb z hz))
    (independent_slopes_injective r s t v hne).injOn

/-- Any integer grid gives the exact simultaneous-occupancy inequality as soon
as different sampled modes have disjoint pixels of the indicated minimum size. -/
theorem disjoint_pixel_packing {ι F : Type*} [DecidableEq F] [Field F]
    (r s t v : F) (hne : r*v-s*t≠0) (I : Finset ι) (pixels : ι → Finset (F × F))
    (A B : Finset F) (m : ℕ)
    (hsize : ∀ i ∈ I, m ≤ (pixels i).card)
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (pixels i) (pixels j))
    (hhit : ∀ i ∈ I, ∀ z ∈ pixels i, r*z.1+s*z.2 ∈ A ∧ t*z.1+v*z.2 ∈ B) :
    I.card*m ≤ A.card*B.card := by
  classical
  calc
    _ = ∑ _i ∈ I, m := by simp
    _ ≤ ∑ i ∈ I, (pixels i).card := Finset.sum_le_sum hsize
    _ = (I.biUnion pixels).card := (Finset.card_biUnion hdis).symm
    _ ≤ _ := simultaneous_band_count r s t v hne _ A B (by
      intro z hz
      obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.mp hz
      exact hhit i hi z hzi)

/-- Three narrow cofactor hits for parallel translations have collinear
nearest-integer lifts. No rationality of the two underlying frequencies is needed. -/
theorem three_hits_collinear (a b c i j k : ℤ) (x y E R : ℝ)
    (hR : 0≤R) (hsmall : 4*R*E < 1)
    (hb : |((b-a : ℤ) : ℝ)| ≤ R) (hc : |((c-a : ℤ) : ℝ)| ≤ R)
    (hi : |(a : ℝ)*x+y-i| ≤ E) (hj : |(b : ℝ)*x+y-j| ≤ E)
    (hk : |(c : ℝ)*x+y-k| ≤ E) :
    (b-a)*(k-i)=(c-a)*(j-i) := by
  let u : ℝ := (a : ℝ)*x+y-i
  let v : ℝ := (b : ℝ)*x+y-j
  let w : ℝ := (c : ℝ)*x+y-k
  have hdiff (v' : ℝ) (h : |v'| ≤ E) : |v'-u| ≤ 2*E := by
    calc
      _ ≤ |v'|+|u| := abs_sub _ _
      _ ≤ 2*E := by linarith
  have hdet : ((((b-a)*(k-i)-(c-a)*(j-i) : ℤ) : ℝ)) =
      ((c-a : ℤ) : ℝ)*(v-u)-((b-a : ℤ) : ℝ)*(w-u) := by
    push_cast; dsimp [u,v,w]; ring
  have hbound : |((((b-a)*(k-i)-(c-a)*(j-i) : ℤ) : ℝ))| < 1 := by
    rw [hdet]
    apply lt_of_le_of_lt (abs_sub _ _) (lt_of_le_of_lt ?_ hsmall)
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul hc (hdiff v hj) (abs_nonneg _) hR,
      mul_le_mul hb (hdiff w hk) (abs_nonneg _) hR]
  have hz : |(b-a)*(k-i)-(c-a)*(j-i)| < (1:ℤ) := by exact_mod_cast hbound
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg _)))

/-- A rational near-resonance realizing two translates, with private primitive
fractions obtainable by taking their numerators from Bézout identities. -/
theorem parallel_resonance_model (r h d m q : ℚ) (hd : d≠0)
    (hu : r+m*d≠0) (hv : r+h+m*d≠0) :
    let U := r+m*d
    let V := r+h+m*d
    let x := q*(r+h)/d - 1/(d*U)
    let y := -q*r/d + 1/(d*V)
    (r*x+(r+h)*y = h*m/(U*V)) ∧
    ((r+d)*x+(r+d+h)*y = q*h+h*(m-1)/(U*V)) := by
  dsimp only
  generalize heU : r+m*d = U at *
  generalize heV : r+h+m*d = V at *
  constructor <;> field_simp [hu,hv,hd] <;> rw [← heU, ← heV] <;> ring

/-- The individual approximation errors lift to integer determinants. -/
def leftDefect (U i r s d a k : ℤ) : ℤ := (s-r)*d*i-U*(s*a-d*k)
def rightDefect (V j r s d a k : ℤ) : ℤ := (s-r)*d*j-V*(d*k-r*a)

theorem two_defect_equations (U V i j r s d a k : ℤ) :
    leftDefect U i r s d a k*V + rightDefect V j r s d a k*U =
      (s-r)*targetLift U V i j d a ∧
    r*V*leftDefect U i r s d a k + s*U*rightDefect V j r s d a k =
      (s-r)*d*slopeLift U V i j r s k := by
  constructor <;> simp only [leftDefect, rightDefect, targetLift, slopeLift] <;> ring

/-- All choices of the rational numerator from the two defect congruences
agree modulo d whenever the two coefficients have a Bézout relation. -/
theorem defect_numerator_unique {A B d a b u v : ℤ} (hbez : u*A+v*B=1)
    (h₁ : d ∣ A*a-A*b) (h₂ : d ∣ B*a-B*b) : d ∣ a-b := by
  obtain ⟨c,hc⟩:=h₁
  obtain ⟨k,hk⟩:=h₂
  exact ⟨u*c+v*k, by linear_combination u*hc+v*hk-(a-b)*hbez⟩

theorem defect_numerator_residues (U V i j r s d a k : ℤ) :
    d ∣ leftDefect U i r s d a k+s*U*a ∧
    d ∣ rightDefect V j r s d a k-r*V*a := by
  constructor
  · exact ⟨(s-r)*i+U*k, by unfold leftDefect; ring⟩
  · exact ⟨(s-r)*j-V*k, by unfold rightDefect; ring⟩

/-- A zero target determinant for a pair of coprime primitive denominators
forces their product to divide the approximation denominator. -/
theorem target_lift_zero_denominator {U V i j d a : ℤ}
    (hu : IsCoprime U i) (hv : IsCoprime V j) (hc : IsCoprime U V)
    (hz : targetLift U V i j d a=0) : U*V ∣ d := by
  unfold targetLift at hz
  have hU : U ∣ d*(i*V) := ⟨a*V-d*j, by linarith only [hz]⟩
  have hV : V ∣ d*(j*U) := ⟨a*U-d*i, by linarith only [hz]⟩
  exact hc.mul_dvd ((hu.mul_right hc).dvd_of_dvd_mul_right hU)
    ((hv.mul_right hc.symm).dvd_of_dvd_mul_right hV)

/-- Distinct integer points on a defect line must be spaced in the first
coordinate by the reduced coefficient of the second coordinate. -/
theorem defect_line_spacing {l m a b u₁ u₂ v₁ v₂ : ℤ}
    (hbez : a*l+b*m=1) (he : l*v₁+m*u₁=l*v₂+m*u₂) : l ∣ u₁-u₂ := by
  exact ⟨a*(u₁-u₂)-b*(v₁-v₂), by linear_combination -(u₁-u₂)*hbez+b*he⟩

/-- A repeated pair lies in a rational arc with denominator given by the
determinant of the two slope directions. -/
theorem cross_row_target_arc (x y r s t v i j : ℝ) :
    (r*v-s*t)*(x+y)-((v-t)*i-(s-r)*j) =
    (v-t)*(r*x+s*y-i)-(s-r)*(t*x+v*y-j) := by ring

theorem uniform_top_row_gaps {rho : ℝ} (hlo : 1/8 ≤ rho) (hhi : rho ≤ 333/1000) :
    let e : ℝ := 1/10000
    rho+2*e < 1-2*rho-5*e ∧ 1-2*rho-5*e < 1-rho-e ∧
      2*rho-1/2+e < 1/2-rho-2*e ∧ 0 < 1/2-rho-2*e := by
  dsimp; constructor
  · linarith
  · exact ⟨by linarith, by linarith, by linarith⟩

end GoldbachBridge.RoughReflection
