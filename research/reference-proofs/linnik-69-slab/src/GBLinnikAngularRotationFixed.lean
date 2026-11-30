import GBLinnikAngularRotationCert
import GBLinnikWeilTrigCertificate
import Mathlib.Data.Rat.Floor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Real Finset
noncomputable section
namespace GBLinnikAngularRotationFixed
open GBLinnikWeilTrigCertificate

def scale : ℕ := 2^48
def pi0 : ℚ := 314159265358979323846/10^20
def ang (q : ℕ) : ℚ := 2*pi0/q
def u (q : ℕ) : ℂ := ⟨Real.cos (2*π/q),Real.sin (2*π/q)⟩
def realC (q : ℕ) : ℚ := qSum (ang q) 0 22
def realS (q : ℕ) : ℚ := qSum (ang q) 1 22

def toScaled (x : ℚ) : ℤ := ⌊x*(scale:ℚ)⌋

def approx (q : ℕ) : ℤ × ℤ := (toScaled (realC q),toScaled (realS q))
def asComplex (n : ℤ × ℤ) : ℂ := ⟨(n.1:ℝ)/scale,(n.2:ℝ)/scale⟩

def step (w z : ℤ × ℤ) : ℤ × ℤ :=
  ( (z.1*w.1-z.2*w.2) / (scale:ℤ), (z.1*w.2+z.2*w.1) / (scale:ℤ) )

def run (q : ℕ) : ℕ → ℤ × ℤ
  | 0 => ((scale:ℤ),0)
  | k+1 => step (approx q) (run q k)

theorem u_norm (q : ℕ) : ‖u q‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← Complex.normSq_eq_norm_sq,one_pow]
  change cos (2*π/(q:ℝ))*cos (2*π/(q:ℝ)) + sin (2*π/(q:ℝ))*sin (2*π/(q:ℝ))=1
  simpa only [pow_two] using Real.cos_sq_add_sin_sq (2*π/(q:ℝ))

private theorem ang_bounds {q : ℕ} (hq : 3≤q) :
    0≤ang q ∧ ang q≤3 ∧ |(ang q:ℝ)-2*π/(q:ℝ)|≤1/10^20 := by
  have hQ : (3:ℝ)≤q := by exact_mod_cast hq
  have hQ' : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
  have hp0 : (0:ℚ)≤pi0 := by norm_num [pi0]
  have hp4 : pi0≤(4:ℚ) := by norm_num [pi0]
  have hAng : ang q ≤ 3 := by
    unfold ang
    apply (div_le_iff₀ hQ').mpr
    have hqq : (3:ℚ) ≤ q := by exact_mod_cast hq
    linarith only [hp4,hqq]
  refine ⟨div_nonneg (by positivity) hQ'.le,hAng,?_⟩
  have hp1 : (pi0:ℝ)≤π := by norm_num [pi0]; linarith [Real.pi_gt_d20]
  have hp2 : π-(pi0:ℝ)≤1/10^20 := by norm_num [pi0]; linarith [Real.pi_lt_d20]
  have h : |(ang q:ℝ)-2*π/(q:ℝ)| =
      (2/(q:ℝ))*(π-(pi0:ℝ)) := by
    unfold ang
    push_cast
    rw [show 2*(pi0:ℝ)/(q:ℝ)-2*π/(q:ℝ)=-(2/(q:ℝ)*(π-(pi0:ℝ))) by ring,
        abs_neg,abs_of_nonneg (by positivity)]
  rw [h]
  have hR : 2/(q:ℝ)≤1 := by exact (div_le_one (by linarith)).2 (by linarith)
  exact (mul_le_mul hR hp2 (sub_nonneg.mpr hp1) (by norm_num : (0:ℝ)≤1)).trans_eq (one_mul _)

private theorem poly_error {q : ℕ} (hq : 3≤q) (p : ℕ) (hp : p=0 ∨ p=1) :
    (qSum (ang q) p 23:ℝ)-(qSum (ang q) p 22:ℝ)≤1/10^20 := by
  have hx := ang_bounds hq
  have he : (qSum (ang q) p 23:ℝ)-(qSum (ang q) p 22:ℝ) =
      (ang q:ℝ)^(44+p) / ((44+p).factorial:ℝ) := by
    simp only [cast_qSum]
    unfold rSum
    rw [show (23:ℕ)=22+1 by decide,sum_range_succ, add_sub_cancel_left]
    norm_num [term]
  rw [he]
  have hc : (0:ℝ)≤(ang q:ℝ) := by exact_mod_cast hx.1
  have hc' : (ang q:ℝ)≤3 := by exact_mod_cast hx.2.1
  rcases hp with h|h <;> subst p
  · norm_num [Nat.factorial]
    have ht := pow_le_pow_left₀ hc hc' 44
    norm_num at ht
    linarith
  · norm_num [Nat.factorial]
    have ht := pow_le_pow_left₀ hc hc' 45
    norm_num at ht
    linarith

private theorem trig_error {q : ℕ} (hq : 3≤q) :
    |(realC q:ℝ)-(u q).re| ≤ 2/10^20 ∧ |(realS q:ℝ)-(u q).im| ≤ 2/10^20 := by
  have hx := ang_bounds hq
  obtain ⟨hl,hu⟩ := cos_bounds hx.1 (hx.2.1.trans (by norm_num)) 10
  obtain ⟨hsl,hsu⟩ := sin_bounds hx.1 (hx.2.1.trans (by norm_num)) 10
  have hp := poly_error hq 0 (Or.inl rfl)
  have hs := poly_error hq 1 (Or.inr rfl)
  have htC := (Real.abs_cos_sub_cos_le (ang q:ℝ) (2*π/q)).trans hx.2.2
  have htS := (Real.abs_sin_sub_sin_le (ang q:ℝ) (2*π/q)).trans hx.2.2
  change (realC q:ℝ) ≤ cos (ang q:ℝ) at hl
  change (realS q:ℝ) ≤ sin (ang q:ℝ) at hsl
  change cos (ang q:ℝ) ≤ (qSum (ang q) 0 23:ℝ) at hu
  change sin (ang q:ℝ) ≤ (qSum (ang q) 1 23:ℝ) at hsu
  change (qSum (ang q) 0 23:ℝ)-(realC q:ℝ)≤1/10^20 at hp
  change (qSum (ang q) 1 23:ℝ)-(realS q:ℝ)≤1/10^20 at hs
  have hc := abs_le.mp htC
  have hs' := abs_le.mp htS
  constructor
  · change |(realC q:ℝ)-cos (2*π/q)|≤_
    rw [abs_le]
    constructor <;> linarith only [hl,hu,hp,hc.1,hc.2]
  · change |(realS q:ℝ)-sin (2*π/q)|≤_
    rw [abs_le]
    constructor <;> linarith only [hsl,hsu,hs,hs'.1,hs'.2]

private theorem approx_floor (x : ℚ) : |((toScaled x:ℤ):ℝ)/scale-(x:ℝ)|≤1/(scale:ℝ) := by
  let S : ℝ := (scale:ℝ)
  have hS : 0<S := by norm_num [S,scale]
  have h1 : ((toScaled x:ℤ):ℝ) ≤ (x:ℝ)*S := by
    unfold toScaled
    dsimp only [S]
    exact_mod_cast (Int.floor_le (x*(scale:ℚ)))
  have h2 : (x:ℝ)*S < ((toScaled x:ℤ):ℝ)+1 := by
    unfold toScaled
    dsimp only [S]
    exact_mod_cast (Int.lt_floor_add_one (x*(scale:ℚ)))
  rw [abs_le]
  constructor
  · have ht : (x:ℝ)-1/S≤((toScaled x:ℤ):ℝ)/S := by
      apply (le_div_iff₀ hS).2
      rw [sub_mul,div_mul_cancel₀ _ hS.ne']
      linarith only [h2]
    linarith only [ht]
  · have ht : ((toScaled x:ℤ):ℝ)/S≤(x:ℝ) := (div_le_iff₀ hS).2 h1
    linarith only [ht,one_div_pos.mpr hS]

theorem approx_sound {q : ℕ} (hq : 3≤q) : ‖asComplex (approx q)-u q‖≤3/(scale:ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  obtain ⟨hC,hS⟩ := trig_error hq
  rw [Complex.sub_re,Complex.sub_im]
  change |((toScaled (realC q):ℤ):ℝ)/scale-(u q).re| +
    |((toScaled (realS q):ℤ):ℝ)/scale-(u q).im|≤_
  have hc := abs_sub_le (((toScaled (realC q):ℤ):ℝ)/scale) (realC q:ℝ) (u q).re
  have hs := abs_sub_le (((toScaled (realS q):ℤ):ℝ)/scale) (realS q:ℝ) (u q).im
  calc
    _ ≤ (1/(scale:ℝ)+2/10^20)+(1/(scale:ℝ)+2/10^20) :=
      add_le_add (hc.trans (add_le_add (approx_floor _) hC))
        (hs.trans (add_le_add (approx_floor _) hS))
    _ ≤ _ := by norm_num [scale]

private lemma divide_round (x : ℤ) :
    |((x/(scale:ℤ):ℤ):ℝ)/(scale:ℝ)-(x:ℝ)/(scale:ℝ)^2|≤1/(scale:ℝ) := by
  have hS : (0:ℝ)<scale := by norm_num [scale]
  have hi : (0:ℤ)<scale := by norm_num [scale]
  have hLo : ((x/(scale:ℤ):ℤ):ℝ)*(scale:ℝ)≤(x:ℝ) := by
    exact_mod_cast Int.ediv_mul_le x hi.ne'
  have hHi : (x:ℝ)<(((x/(scale:ℤ):ℤ):ℝ)+1)*(scale:ℝ) := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self x hi
  have hU : (x:ℝ)/(scale:ℝ)^2≤(((x/(scale:ℤ):ℤ):ℝ)+1)/(scale:ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos hS)).2
    rw [pow_two,← mul_assoc,div_mul_cancel₀ _ hS.ne']
    exact hHi.le
  have hL' : ((x/(scale:ℤ):ℤ):ℝ)/(scale:ℝ)≤(x:ℝ)/(scale:ℝ)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hS)).2
    rw [pow_two,← mul_assoc,div_mul_cancel₀ _ hS.ne']
    exact hLo
  rw [abs_le]
  constructor
  · rw [add_div] at hU
    linarith only [hU]
  · linarith only [hL',one_div_pos.mpr hS]

theorem step_sound (w z : ℤ × ℤ) : ‖asComplex (step w z)-asComplex z*asComplex w‖≤2/(scale:ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  unfold asComplex step
  simp only
  have he1 : (z.1:ℝ)/scale*((w.1:ℝ)/scale)-(z.2:ℝ)/scale*((w.2:ℝ)/scale) =
      ((z.1*w.1-z.2*w.2:ℤ):ℝ)/(scale:ℝ)^2 := by push_cast; ring
  have he2 : (z.1:ℝ)/scale*((w.2:ℝ)/scale)+(z.2:ℝ)/scale*((w.1:ℝ)/scale) =
      ((z.1*w.2+z.2*w.1:ℤ):ℝ)/(scale:ℝ)^2 := by push_cast; ring
  rw [he1,he2,show (2:ℝ)/scale=1/scale+1/scale by ring]
  exact add_le_add (divide_round _) (divide_round _)

theorem run_sound {q k : ℕ} (hq : 3≤q) (hCut : q≤2000) (hk : k≤q) :
    ‖asComplex (run q k)-u q^k‖≤8*(k:ℝ)/(scale:ℝ) := by
  have hqR : (q:ℝ)≤2000 := by exact_mod_cast hCut
  have h := GBLinnikAngularRotationCert.rotation_error (fun j => asComplex (run q j)) (Q:=q)
    (u_norm q) (δ:=3/(scale:ℝ)) (eps:=2/(scale:ℝ)) (by positivity) (by positivity)
    (approx_sound hq) (by apply Complex.ext <;> norm_num [run,asComplex,scale,Complex.one_re,Complex.one_im])
    (fun j _ => step_sound (approx q) (run q j)) (by norm_num [scale] at ⊢; linarith)
    k hk
  convert h using 1 <;> ring

#print axioms approx_sound
#print axioms run_sound
end GBLinnikAngularRotationFixed
